"""
Airport storyboard integration: received_media -> StoryboardService -> existing Bot API sender.

AirportReceivedMediaRepository and AirportBotApiSender adapt the existing
stores and request Bot. register_storyboard_handler uses the existing Dispatcher.

Usage in main_airport.py (no separate executable or Telegram login):
    USERBOT_ENABLED=true
    STORYBOARD_ENABLED=true
    STORYBOARD_RANGE_PORT=8090  # loopback only; port conflicts fail explicitly
    STORYBOARD_CHUNK_KIB=256  # default; restart after changing
    STORYBOARD_INDEX_CONCURRENCY=3  # set 1 to compare sequential index reads
    /storyboard <file_unique_id> [4|8] [refresh]

Only ADMIN_USER_IDS may invoke the private-chat command; refresh is explicit.
Video documents without Telegram thumbnails schedule a background first-frame
preview; the returned photo identifiers can also be used for channel publication.
This independent path copies the source to the existing userbot with a tagged
receipt, without claiming or accepting a received_media row. It does not wait
for upload confirmation; the manual command still requires an accepted row.
The existing userbot's on_ready callback starts one service; on_disconnect
drains handlers, stops Range/FFmpeg, then the provider disconnects its client.
Final PNGs live under USER_EXPIRE_DB_PATH.parent/cache/storyboard (5 GiB LRU).
Start with one renderer, 256 KiB chunks, 128 MiB temporary range cache and the
service's 120-second renderer timeout. FFmpeg and FFprobe must be on PATH.

Repository mapping / investigation:
    utils/airport_async_stores.py: AirportDatabaseStores._database.transaction,
        received_media.get_by_file_unique_id returns a list without status;
        the adapter therefore selects a single row with the existing SQL helper.
        get_backup_locations respects the storage_userbot_id/copy-table ownership.
    telethon_userbot.py: TelethonUserbot.client, run, run_until_shutdown.
    main_airport.py: dp, ADMIN_USER_IDS, _telegram_call_with_retry,
        _prepare_airport_groups and main own registration and lifecycle.
    media_storyboard/{service,cache,mtproto_range,mp4_index,vthumb,i18n}.py:
        rendering, final PNG cache and local Range reads; see UPSTREAM/LICENSE.

No schema/status/thumbnail changes; PNG cache IDs never overwrite video IDs.
Cache hits avoid Telegram reads; file-reference expiry refreshes at most once.
Small MP4s may require their entire byte range; fetched_bytes is the measured
network read budget, not a promise to read fewer bytes than the source size.

This file deliberately does NOT:
- create TelegramClient / Telethon Session
- create SQLite connections
- create Bot API HTTP clients
- register a parallel plugin framework
- modify received_media
"""

from __future__ import annotations

import asyncio
import logging
import shutil
import secrets
from io import BytesIO
from dataclasses import dataclass
from time import perf_counter
from pathlib import Path
from typing import Any, Mapping, Protocol, runtime_checkable

from aiogram import Bot, F
from aiogram.filters import Command, CommandObject
from aiogram.types import BufferedInputFile, FSInputFile, Message
from PIL import Image
from telethon.errors import FloodWaitError

from media_storyboard import StoryboardConfig, StoryboardResult, StoryboardService
from media_storyboard.mtproto_range import FetchBudgetExceeded
from media_storyboard.service import StorageMessageNotFoundError, SUPPORTED_VIDEO_EXTENSIONS
from utils.user_manager import UserManager

logger = logging.getLogger(__name__)


@dataclass(frozen=True)
class GeneratedVideoPreview:
    message: Message | None
    path: Path


class MediaNotFoundError(Exception):
    """No received_media row exists for this file_unique_id."""


class MediaNotReadyError(Exception):
    """The row is not accepted or has no Userbot storage message."""


class UnsupportedMediaError(Exception):
    """The received_media row is not a supported video document."""


@runtime_checkable
class ReceivedMediaRepository(Protocol):
    """
    Adapt this contract to the existing SQLite Repository.

    The implementation must use the project's existing DB connection/helper.
    Do not open another sqlite3 connection for this integration.
    Return a mapping with at least:
      file_unique_id, status, media_type, storage_chat_id, storage_message_id
    """

    async def get_by_file_unique_id(
        self,
        file_unique_id: str,
    ) -> Mapping[str, Any] | None:
        ...


@runtime_checkable
class ExistingBotApiSender(Protocol):
    """
    Adapt this contract to the existing Bot API HTTP module.

    It must use the existing Bot token resolver, HTTP session/client,
    multipart upload helper and error handling.
    """

    async def send_storyboard_photo(
        self,
        *,
        bot_id: str | int,
        chat_id: int | str,
        photo_path: Path,
        caption: str,
    ) -> Any:
        ...


def _required_id(record: Mapping[str, Any], field: str) -> int:
    value = record.get(field)
    if value is None:
        raise MediaNotReadyError(
            f"received_media.{field} is empty"
        )
    try:
        if isinstance(value, bool):
            raise ValueError
        result = int(value)
        if result == 0 or (field == "storage_message_id" and result < 0):
            raise ValueError
        return result
    except (TypeError, ValueError) as exc:
        raise MediaNotReadyError(
            f"received_media.{field} is invalid"
        ) from exc


def validate_record(
    record: Mapping[str, Any],
    *,
    expected_file_unique_id: str,
) -> tuple[int, int]:
    """Validate existing record fields; do not mutate the row."""

    if record.get("file_unique_id") != expected_file_unique_id:
        raise MediaNotReadyError(
            "received_media file_unique_id mismatch"
        )

    # Preserve the existing pending -> accepted business lifecycle.
    # If the project has a canonical readiness helper, use it instead.
    if record.get("status") != "accepted":
        raise MediaNotReadyError(
            "Media has not reached the accepted state"
        )

    # Existing schema uses document/photo. Video sources are expected
    # to be document records; StoryboardService validates the real Message.
    if record.get("media_type") != "document":
        raise UnsupportedMediaError(
            "Storyboard generation requires a video document"
        )
    if record.get("file_type") not in {"video", "document"}:
        raise UnsupportedMediaError("Media is not a video document")

    storage_chat_id = _required_id(record, "storage_chat_id")
    storage_message_id = _required_id(record, "storage_message_id")

    return storage_chat_id, storage_message_id


async def create_and_send_storyboard(
    *,
    file_unique_id: str,
    target_chat_id: int | str,
    sending_bot_id: str | int,
    received_media_repository: ReceivedMediaRepository,
    storyboard_service: StoryboardService,
    bot_api_sender: ExistingBotApiSender,
    count: int = 16,
    cols: int = 4,
    width: int = 1920,
    theme: str = "potplayer",
    lang: str = "zh",
    watermark: str = "",
    force_refresh: bool = False,
) -> StoryboardResult:
    """
    Call this function from the existing plugin handler.

    1. Query received_media by file_unique_id.
    2. Validate accepted status and Userbot storage IDs.
    3. StoryboardService uses the already-connected Telethon Userbot to
       retrieve the stored Message and its Document.
    4. VThumb reads only the requested MTProto ranges and renders a PNG.
    5. The existing Bot API HTTP sender uploads the PNG.
    """

    record = await received_media_repository.get_by_file_unique_id(
        file_unique_id
    )
    if record is None:
        raise MediaNotFoundError(
            f"No received_media row for {file_unique_id}"
        )

    storage_chat_id, storage_message_id = validate_record(
        record,
        expected_file_unique_id=file_unique_id,
    )

    # storyboard_service must be constructed ONCE during application startup
    # with the existing Telethon Userbot. Never create a Client here.
    result = await storyboard_service.generate_from_storage(
        storage_chat_id=storage_chat_id,
        storage_message_id=storage_message_id,
        file_unique_id=file_unique_id,
        count=count,
        cols=cols,
        width=width,
        theme=theme,
        lang=lang,
        watermark=watermark,
        force_refresh=force_refresh,
    )

    # Use the Bot selected by the current plugin/request context.
    # Do not blindly use received_media.bot_id as the sending Bot.
    try:
        await bot_api_sender.send_storyboard_photo(
            bot_id=sending_bot_id,
            chat_id=target_chat_id,
            photo_path=result.path,
            caption=(
                "视频分镜预览"
                if lang.lower().startswith("zh")
                else "Video storyboard preview"
            ),
        )
    except Exception as exc:
        # Keep the persistent PNG cache. A retry should resend the cached PNG
        # and must not repeat the Telegram video read / FFmpeg render.
        logger.warning(
            "Storyboard generated but delivery failed: "
            "file_unique_id=%s cache_key=%s error=%s",
            file_unique_id,
            result.cache_key,
            type(exc).__name__,
        )
        raise

    logger.info(
        "Storyboard delivered: file_unique_id=%s cache_hit=%s "
        "fetched_bytes=%s output_bytes=%s",
        file_unique_id,
        result.cache_hit,
        result.fetched_bytes,
        result.file_size,
    )
    return result


class AirportReceivedMediaRepository:
    """Read accepted-media metadata using the application's existing stores."""

    def __init__(self, stores: Any, userbot_id: int) -> None:
        self.stores = stores
        self.userbot_id = userbot_id

    async def get_by_file_unique_id(self, file_unique_id: str) -> Mapping[str, Any] | None:
        async with self.stores._database.transaction() as conn:
            row = await conn.fetchrow("""
                SELECT file_unique_id, file_type, duration, status, media_type,
                       storage_userbot_id, storage_chat_id, storage_message_id
                FROM received_media WHERE file_unique_id = $1
            """, file_unique_id)
        if row is None:
            return None
        record = dict(row)
        # Message IDs from another user session must not be used in this session.
        owner = record.get("storage_userbot_id")
        if owner not in (None, 0, self.userbot_id):
            locations = await self.stores.received_media.get_backup_locations(
                file_unique_id, self.userbot_id,
            )
            record["storage_chat_id"], record["storage_message_id"] = (
                locations[0] if locations else (None, None)
            )
        return record


class AirportBotApiSender:
    """Upload through the request's existing aiogram Bot and HTTP session."""

    def __init__(self, bot: Bot, telegram_call: Any) -> None:
        self.bot = bot
        self.telegram_call = telegram_call

    @staticmethod
    def _encode_jpeg(photo_path: Path) -> bytes:
        with Image.open(photo_path) as image, BytesIO() as buffer:
            image.convert("RGB").save(buffer, format="JPEG", quality=85)
            return buffer.getvalue()

    async def send_storyboard_photo(self, *, bot_id, chat_id, photo_path, caption, as_jpeg=False):
        if str(bot_id) != str(self.bot.id):
            raise ValueError("Sending bot does not match the request context")
        if not Path(photo_path).is_file():
            raise FileNotFoundError("Storyboard PNG is unavailable")
        photo_path = Path(photo_path)
        source_bytes = photo_path.stat().st_size
        if as_jpeg:
            started = perf_counter()
            data = await asyncio.to_thread(self._encode_jpeg, photo_path)
            convert_s = perf_counter() - started
            upload_bytes = len(data)
            photo = BufferedInputFile(data, filename="storyboard.jpg")
        else:
            convert_s = 0.0
            upload_bytes = source_bytes
            photo = FSInputFile(photo_path)
        logger.debug(f"[STORYBOARD] 🖼 图片上传准备 bot_id={bot_id} chat_id={chat_id} "
              f"format={'JPEG' if as_jpeg else 'PNG'} source_bytes={source_bytes} "
              f"upload_bytes={upload_bytes} convert_s={convert_s:.3f}")
        return await self.telegram_call(
            "send storyboard photo",
            lambda: self.bot.send_photo(
                chat_id=chat_id, photo=photo, caption=caption,
            ),
        )


class StoryboardIntegration:
    """One service per application; owns no Telegram client or DB connection."""

    def __init__(self) -> None:
        self.service: StoryboardService | None = None
        self.repository: AirportReceivedMediaRepository | None = None
        self.accepting = False
        self._requests: set[asyncio.Task] = set()
        self.userbot: Any = None
        self._video_tasks: dict[tuple[int, int, str, bool, bool], asyncio.Task] = {}
        self._incoming_slot = asyncio.Semaphore(1)

    async def start(self, *, userbot: Any, stores: Any, config: StoryboardConfig) -> None:
        if self.accepting:
            return
        client = userbot.client
        if not client.is_connected() or not await client.is_user_authorized() or not userbot.user_id:
            raise RuntimeError("Existing userbot is not ready")
        if not shutil.which("ffmpeg") or not shutil.which("ffprobe"):
            raise RuntimeError("Storyboard requires ffmpeg and ffprobe on PATH")
        service = StoryboardService(userbot=client, config=config)
        await service.start()
        self.repository = AirportReceivedMediaRepository(stores, userbot.user_id)
        self.userbot = userbot
        self.service = service
        self.accepting = True

    async def stop(self) -> None:
        self.accepting = False
        requests = [task for task in self._requests if task is not asyncio.current_task()]
        if requests:
            await asyncio.gather(*requests, return_exceptions=True)
        if self.service is not None:
            await self.service.stop()
        self.service = None
        self.repository = None
        self.userbot = None

    def enqueue_video(self, message: Message, *, bot: Bot, telegram_call: Any,
                      file_unique_id: str, receipt_timeout: float = 30,
                      first_frame_only: bool = False, send_preview: bool = False) -> asyncio.Task | None:
        """Schedule previews; the task returns GeneratedVideoPreview on success.

        first_frame_only=True extracts the frame at time zero.
        send_preview=True also sends the image to the user; by default only generate.
        """
        context = dict(bot_id=bot.id, chat_id=message.chat.id, file_unique_id=file_unique_id,
                       first_frame_only=first_frame_only)
        if not self.accepting or self.service is None or self.userbot is None:
            self._log_video_status("⏭ 服务未就绪", **context, accepting=self.accepting,
                                     service_ready=self.service is not None,
                                     userbot_ready=self.userbot is not None)
            return None
        media = message.video
        if media is None and message.document and not message.animation:
            document = message.document
            if ((document.mime_type or "").lower().startswith("video/")
                    or Path(document.file_name or "").suffix.lower() in SUPPORTED_VIDEO_EXTENSIONS):
                media = document
        if media is None:
            self._log_video_status("⏭ 非视频跳过", **context)
            return None
        key = (bot.id, message.chat.id, file_unique_id, first_frame_only, send_preview)
        if key in self._video_tasks:
            self._log_video_status("🔁 复用任务", **context)
            return self._video_tasks[key]
        enqueued_at = perf_counter()
        task = asyncio.create_task(
            self._send_received_video(
                message, bot=bot, telegram_call=telegram_call, file_unique_id=file_unique_id,
                file_id=media.file_id, as_document=message.video is None,
                receipt_timeout=receipt_timeout,
                first_frame_only=first_frame_only,
                send_preview=send_preview,
                enqueued_at=enqueued_at,
            ), name="received-video-storyboard",
        )
        # Register synchronously so shutdown also drains tasks not yet started.
        self._requests.add(task)
        self._video_tasks[key] = task
        self._log_video_status("⏳ 已加入队列", **context)

        def completed(finished):
            self._requests.discard(finished)
            self._video_tasks.pop(key, None)
            if finished.cancelled():
                self._log_video_status("🛑 任务已取消", **context,
                                         total_s=f"{perf_counter() - enqueued_at:.3f}")
            else:
                error = finished.exception()
                if error is not None:
                    self._log_video_status("❌ 任务异常", **context, error=type(error).__name__)
                    logger.warning("Automatic storyboard task failed: %s", type(error).__name__)
        task.add_done_callback(completed)
        return task

    @staticmethod
    def _log_video_status(status: str, *, bot_id: int, chat_id: int,
                            file_unique_id: str, first_frame_only: bool, **details: Any) -> None:
        """Record diagnostic stages only when DEBUG logging is enabled."""
        mode = "首帧" if first_frame_only else "分镜"
        extra = " ".join(f"{key}={value}" for key, value in details.items())
        logger.debug(f"[STORYBOARD] {status} bot_id={bot_id} chat_id={chat_id} "
              f"file_unique_id={file_unique_id} mode={mode} {extra}".rstrip())

    async def _send_received_video(self, message, *, bot, telegram_call, file_unique_id,
                                   file_id, as_document, receipt_timeout, first_frame_only, enqueued_at,
                                   send_preview):
        context = dict(bot_id=bot.id, chat_id=message.chat.id, file_unique_id=file_unique_id,
                       first_frame_only=first_frame_only)
        stage = "等待执行"
        stage_started = enqueued_at
        timings = {}
        outcome = "失败"
        try:
            # Serialize source copies too, avoiding a burst of Bot -> Userbot sends.
            async with self._incoming_slot:
                timings["queue_s"] = f"{perf_counter() - enqueued_at:.3f}"
                self._log_video_status("▶ 开始执行", **context, **timings)
                stage = "检查缓存"
                stage_started = perf_counter()
                self._log_video_status("🔎 检查缓存", **context)
                service, userbot = self.service, self.userbot
                if service is None or userbot is None or not userbot.user_id:
                    raise MediaNotReadyError("Existing userbot is unavailable")
                options = dict(file_unique_id=file_unique_id, count=1 if first_frame_only else 4,
                               cols=1 if first_frame_only else 2, width=480 if first_frame_only else 1280,
                               first_frame_only=first_frame_only)
                result = await service.get_cached_result(**options)
                timings["cache_s"] = f"{perf_counter() - stage_started:.3f}"
                self._log_video_status("🔎 缓存查询完成", **context, elapsed_s=timings["cache_s"])
                if result is None:
                    stage = "复制源视频"
                    stage_started = perf_counter()
                    self._log_video_status("📤 复制源视频", **context)
                    tag = "storyboard:" + secrets.token_urlsafe(18)
                    async with userbot.observe_bot_upload(bot.id, tag, None) as receipt:
                        sender = bot.send_document if as_document else bot.send_video
                        media_field = "document" if as_document else "video"
                        await telegram_call(
                            "copy storyboard source to existing userbot",
                            lambda: sender(chat_id=userbot.user_id, caption=tag, **{media_field: file_id}),
                        )
                        timings["copy_s"] = f"{perf_counter() - stage_started:.3f}"
                        self._log_video_status("📤 视频复制完成", **context, elapsed_s=timings["copy_s"])
                        stage = "等待回执"
                        stage_started = perf_counter()
                        self._log_video_status("⏳ 等待回执", **context, timeout=receipt_timeout)
                        chat_id, message_id = await asyncio.wait_for(
                            asyncio.shield(receipt), timeout=receipt_timeout,
                        )
                        timings["receipt_s"] = f"{perf_counter() - stage_started:.3f}"
                    self._log_video_status("📥 已收到回执", **context,
                                             storage_chat_id=chat_id, storage_message_id=message_id,
                                             elapsed_s=timings["receipt_s"])
                    stage = "生成预览"
                    stage_started = perf_counter()
                    self._log_video_status("🎞 正在生成预览", **context)
                    result = await service.generate_from_storage(chat_id, message_id, **options)
                    timings["render_s"] = f"{perf_counter() - stage_started:.3f}"
                    self._log_video_status("✅ 预览已就绪", **context,
                                             cache_hit=result.cache_hit, fetched_bytes=result.fetched_bytes,
                                             elapsed_s=timings["render_s"])
                else:
                    self._log_video_status("💾 命中缓存", **context)
                if not send_preview:
                    outcome = "成功"
                    return GeneratedVideoPreview(message=None, path=result.path)
                stage = "发送预览"
                stage_started = perf_counter()
                self._log_video_status("📨 正在发送预览", **context)
                sent_preview = await AirportBotApiSender(bot, telegram_call).send_storyboard_photo(
                    bot_id=bot.id, chat_id=message.chat.id, photo_path=result.path,
                    caption="🖼 视频首帧预览" if first_frame_only else "🎞 视频分镜预览",
                    as_jpeg=first_frame_only,
                )
                timings["send_s"] = f"{perf_counter() - stage_started:.3f}"
                outcome = "成功"
                self._log_video_status("✅ 预览已送达", **context,
                                         cache_hit=result.cache_hit, fetched_bytes=result.fetched_bytes,
                                         elapsed_s=timings["send_s"])
                logger.info("Automatic storyboard delivered: cache_hit=%s fetched_bytes=%s",
                            result.cache_hit, result.fetched_bytes)
                return GeneratedVideoPreview(message=sent_preview, path=result.path)
        except asyncio.CancelledError:
            outcome = "取消"
            raise
        except Exception as exc:
            timings["stage_elapsed_s"] = f"{perf_counter() - stage_started:.3f}"
            self._log_video_status("❌ 执行失败", **context, stage=stage, error=type(exc).__name__,
                                     elapsed_s=timings["stage_elapsed_s"])
            logger.warning("Automatic storyboard failed: %s", type(exc).__name__)
            if not send_preview:
                return None
            try:
                await message.reply("⚠️ 分镜生成或发送失败，可稍后重试")
            except Exception as notify_error:
                self._log_video_status("❌ 失败通知未送达", **context, error=type(notify_error).__name__)
                logger.warning("Automatic storyboard notice failed: %s", type(notify_error).__name__)
        finally:
            self._log_video_status("⏱ 耗时汇总", **context, outcome=outcome, stage=stage,
                                     **timings, total_s=f"{perf_counter() - enqueued_at:.3f}")

    async def send(self, *, file_unique_id, bot, telegram_call, chat_id, count=4, force_refresh=False):
        if not self.accepting or self.service is None or self.repository is None:
            raise MediaNotReadyError("Storyboard service is unavailable")
        task = asyncio.current_task()
        self._requests.add(task)
        try:
            return await create_and_send_storyboard(
                file_unique_id=file_unique_id, target_chat_id=chat_id,
                sending_bot_id=bot.id, received_media_repository=self.repository,
                storyboard_service=self.service,
                bot_api_sender=AirportBotApiSender(bot, telegram_call),
                count=count, cols=2 if count == 4 else 4, width=1280,
                force_refresh=force_refresh,
            )
        finally:
            self._requests.discard(task)


def register_storyboard_handler(dispatcher, *, get_integration, admin_user_ids, telegram_call):
    """Register on the existing Dispatcher before its generic text handler."""

    async def on_storyboard(message: Message, bot: Bot, command: CommandObject):
        if not UserManager._is_admin_message(message, admin_user_ids):
            await message.reply("❌ 无效指令")
            return
        args = (command.args or "").split()
        refresh = bool(args and args[-1] == "refresh")
        if refresh:
            args.pop()
        if not 1 <= len(args) <= 2 or (len(args) == 2 and args[1] not in {"4", "8"}):
            await message.reply("用法：/storyboard 文件唯一ID [4|8] [refresh]")
            return
        integration = get_integration()
        if not integration.accepting:
            await message.reply("⚠️ 分镜服务未就绪")
            return
        progress = await message.reply("🎞 正在生成分镜")
        try:
            result = await integration.send(
                file_unique_id=args[0], bot=bot, telegram_call=telegram_call,
                chat_id=message.chat.id, count=int(args[1]) if len(args) == 2 else 4,
                force_refresh=refresh,
            )
        except MediaNotFoundError:
            text = "❌ 找不到媒体"
        except MediaNotReadyError:
            text = "⚠️ 媒体未入库或无可用存储位置"
        except StorageMessageNotFoundError:
            text = "⚠️ 原存储消息不可用"
        except (UnsupportedMediaError, ValueError):
            text = "⚠️ 仅支持已保存的视频"
        except FetchBudgetExceeded:
            text = "⚠️ 视频读取预算超限"
        except FloodWaitError:
            text = "⏳ Telegram 限流，请稍后再试"
        except Exception as exc:
            logger.warning("Storyboard request failed: %s", type(exc).__name__)
            text = "⚠️ 分镜生成或发送失败，请稍后重试"
        else:
            text = "✅ 缓存分镜已送达" if result.cache_hit else "✅ 视频分镜已送达"
        try:
            await progress.edit_text(text)
        except Exception as exc:
            logger.warning("Storyboard progress update failed: %s", type(exc).__name__)

    dispatcher.message.register(on_storyboard, F.chat.type == "private", Command("storyboard"))
    return on_storyboard


