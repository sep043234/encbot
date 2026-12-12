"""
Storyboard Service.

Adapts VThumb's MTProtoRangeServer and synchronous FFmpeg renderer to an
existing Telethon Userbot.

Expected sibling modules copied from the SAME VThumb revision:
    mtproto_range.py
    mp4_index.py
    vthumb.py

This module does not create or own a Telegram client.
"""

from __future__ import annotations

import asyncio
import inspect
import logging
import subprocess
import tempfile

from contextlib import asynccontextmanager, contextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable
from time import perf_counter
from telethon.errors import FileReferenceExpiredError
from telethon.tl.types import Document

from .cache import StoryboardCache
from .i18n import normalize_lang
from .managed_range import ManagedMTProtoRangeServer
from .vthumb import (
    SourceInfo,
    THEME_BY_NAME,
    create_contact_sheet,
    ffmpeg_frame_args,
)

logger = logging.getLogger(__name__)

MB = 1024 * 1024


@contextmanager
def _stage_timer(stage: str, *, file_unique_id: str):
    started = perf_counter()
    outcome = "失败"
    try:
        yield
        outcome = "成功"
    finally:
        logger.debug(f"[STORYBOARD] ⏱ {stage} file_unique_id={file_unique_id} "
              f"elapsed_s={perf_counter() - started:.3f} outcome={outcome}")

SUPPORTED_VIDEO_EXTENSIONS = {
    ".3g2", ".3gp", ".asf", ".avi", ".divx", ".flv",
    ".m2ts", ".m4v", ".mkv", ".mov", ".mpeg", ".mpg",
    ".mts", ".ogm", ".ogv", ".rm", ".rmvb", ".ts",
    ".vob", ".webm", ".wmv", ".mp4",
}


class StorageMessageNotFoundError(RuntimeError):
    """The saved message is no longer accessible to the existing userbot."""


@dataclass(frozen=True)
class StoryboardConfig:
    """Runtime settings for the storyboard service."""

    cache_dir: Path = Path("storage/storyboard")
    range_port: int = 8090
    chunk_size: int = 256 * 1024
    index_concurrency: int = 3
    range_cache_bytes: int = 128 * MB
    cache_max_bytes: int | None = 5 * 1024 * MB

    small_file_limit: int = 64 * MB
    initial_budget_ratio: float = 0.35
    hard_budget_ratio: float = 0.55
    max_fetch_bytes: int = 256 * MB
    budget_growth_bytes: int = 16 * MB

    ffmpeg_timeout: int = 120
    max_concurrent_jobs: int = 2

    def __post_init__(self) -> None:
        if not 1 <= self.range_port <= 65535:
            raise ValueError("range_port must be between 1 and 65535")

        # Telethon's upload.getFile request sizes must be aligned to 4 KiB
        # and should not exceed 1 MiB. VThumb's default is 512 KiB.
        if not 4096 <= self.chunk_size <= MB:
            raise ValueError("chunk_size must be between 4 KiB and 1 MiB")
        if self.chunk_size % 4096:
            raise ValueError("chunk_size must be a multiple of 4096")
        if type(self.index_concurrency) is not int or not 1 <= self.index_concurrency <= 3:
            raise ValueError("index_concurrency must be between 1 and 3")

        if self.range_cache_bytes < 0:
            raise ValueError("range_cache_bytes must be non-negative")
        if self.small_file_limit < 0:
            raise ValueError("small_file_limit must be non-negative")
        if self.max_fetch_bytes <= 0:
            raise ValueError("max_fetch_bytes must be positive")
        if self.budget_growth_bytes <= 0:
            raise ValueError("budget_growth_bytes must be positive")
        if not 0 < self.initial_budget_ratio <= 1:
            raise ValueError("initial_budget_ratio must be in (0, 1]")
        if not 0 < self.hard_budget_ratio <= 1:
            raise ValueError("hard_budget_ratio must be in (0, 1]")
        if self.hard_budget_ratio < self.initial_budget_ratio:
            raise ValueError(
                "hard_budget_ratio must be >= initial_budget_ratio"
            )
        if self.ffmpeg_timeout <= 0:
            raise ValueError("ffmpeg_timeout must be positive")
        if self.max_concurrent_jobs <= 0:
            raise ValueError("max_concurrent_jobs must be positive")


@dataclass(frozen=True)
class StoryboardResult:
    """Metadata for a generated or cached storyboard."""

    path: Path
    cache_key: str
    cache_hit: bool
    filename: str
    file_size: int
    fetched_bytes: int = 0


class StoryboardService:
    """Generate cached storyboards using an existing Telethon Userbot."""

    def __init__(
        self,
        userbot: Any,
        config: StoryboardConfig | None = None,
        cache: StoryboardCache | None = None,
    ) -> None:
        self.userbot = userbot
        self.config = config or StoryboardConfig()

        self.cache = cache or StoryboardCache(
            root=self.config.cache_dir,
            max_bytes=self.config.cache_max_bytes,
        )

        # Reuse the application's existing Telethon client.
        self.range_server = ManagedMTProtoRangeServer(
            userbot,
            port=self.config.range_port,
            chunk_size=self.config.chunk_size,
            index_concurrency=self.config.index_concurrency,
            cache_bytes=self.config.range_cache_bytes,
        )

        self._semaphore = asyncio.Semaphore(
            self.config.max_concurrent_jobs
        )

        # Per-cache-key lock entries are reference-counted so completed keys
        # do not accumulate forever, while waiters still share the same lock.
        self._key_locks: dict[str, tuple[asyncio.Lock, int]] = {}
        self._key_locks_guard = asyncio.Lock()

        # Lifecycle state. stop() rejects new jobs and waits for active jobs.
        self._state_lock = asyncio.Lock()
        self._stop_lock = asyncio.Lock()
        self._started = False
        self._closing = False
        self._active_jobs = 0
        self._jobs_drained = asyncio.Event()
        self._jobs_drained.set()

    # ------------------------------------------------------------------
    # Lifecycle
    # ------------------------------------------------------------------

    async def _start_locked(self) -> None:
        """Start RangeServer while _state_lock is held."""
        if self._closing:
            raise RuntimeError("Storyboard service is shutting down")

        if self._started:
            return

        try:
            await self.range_server.start()
        except BaseException:
            # start() may have created an AppRunner before site startup failed.
            cleanup_task = asyncio.create_task(self.range_server.stop())
            await self._wait_task_after_cancellation(cleanup_task)
            raise

        self._started = True
        logger.info(
            "Storyboard service started on 127.0.0.1:%s",
            self.config.range_port,
        )

    async def start(self) -> None:
        """Start the local HTTP Range server once."""
        async with self._state_lock:
            await self._start_locked()

    async def _enter_job(self) -> None:
        """Atomically ensure the service is started and register an active job."""
        async with self._state_lock:
            await self._start_locked()
            self._active_jobs += 1
            self._jobs_drained.clear()

    async def _leave_job(self) -> None:
        async with self._state_lock:
            if self._active_jobs > 0:
                self._active_jobs -= 1
            if self._active_jobs == 0:
                self._jobs_drained.set()

    async def _stop_impl(self) -> None:
        async with self._stop_lock:
            async with self._state_lock:
                if not self._started:
                    return
                self._closing = True

            # Existing jobs include jobs queued on per-key locks or semaphore.
            await self._jobs_drained.wait()

            async with self._state_lock:
                try:
                    await self.range_server.stop()
                except BaseException:
                    # Keep _started=True so a later stop() can retry cleanup.
                    self._closing = False
                    raise
                else:
                    self._started = False
                    self._closing = False

            logger.info("Storyboard service stopped")

    async def stop(self) -> None:
        """Gracefully stop after all accepted jobs have completed.

        If the caller is cancelled, shutdown is still allowed to finish before
        the cancellation is re-raised.
        """
        shutdown_task = asyncio.create_task(self._stop_impl())

        try:
            await asyncio.shield(shutdown_task)
        except asyncio.CancelledError:
            await self._wait_task_after_cancellation(shutdown_task)
            raise

    @staticmethod
    async def _wait_task_after_cancellation(task: asyncio.Task) -> None:
        """Wait for a shielded worker task even if another cancel arrives."""
        current = asyncio.current_task()

        while not task.done():
            try:
                await asyncio.shield(task)
            except asyncio.CancelledError:
                # A second cancellation should not abandon resource cleanup.
                if current is not None and hasattr(current, "uncancel"):
                    current.uncancel()
                continue
            except BaseException:
                break

        if task.done():
            try:
                task.result()
            except BaseException:
                logger.exception("Background task failed while cancellation was pending")

    # ------------------------------------------------------------------
    # Per-key locking
    # ------------------------------------------------------------------

    @asynccontextmanager
    async def _key_lock(self, key: str):
        """Serialize identical storyboard requests without leaking locks."""
        async with self._key_locks_guard:
            entry = self._key_locks.get(key)
            if entry is None:
                lock = asyncio.Lock()
                users = 0
            else:
                lock, users = entry
            self._key_locks[key] = (lock, users + 1)

        try:
            async with lock:
                yield
        finally:
            async with self._key_locks_guard:
                entry = self._key_locks.get(key)
                if entry is not None and entry[0] is lock:
                    if entry[1] <= 1:
                        self._key_locks.pop(key, None)
                    else:
                        self._key_locks[key] = (lock, entry[1] - 1)

    # ------------------------------------------------------------------
    # Validation and budget
    # ------------------------------------------------------------------

    @staticmethod
    def _safe_filename(filename: str | None) -> str:
        # Treat both POSIX and Windows separators as path separators.
        name = (filename or "telegram-video.mp4").replace("\\", "/")
        name = name.rsplit("/", 1)[-1].strip()
        return name or "telegram-video.mp4"

    @staticmethod
    def _is_video_message(message: Any, filename: str, mime_type: str) -> bool:
        if getattr(message, "video", None) is not None:
            return True
        if mime_type.lower().startswith("video/"):
            return True
        return Path(filename).suffix.lower() in SUPPORTED_VIDEO_EXTENSIONS

    def _calculate_budget(self, file_size: int) -> tuple[int, int]:
        """Return (initial_budget, hard_budget) matching VThumb's policy."""
        cfg = self.config

        if file_size <= cfg.small_file_limit:
            return file_size, file_size

        initial = min(
            file_size,
            cfg.max_fetch_bytes,
            max(32 * MB, int(file_size * cfg.initial_budget_ratio)),
        )
        hard = min(
            file_size,
            cfg.max_fetch_bytes,
            max(64 * MB, int(file_size * cfg.hard_budget_ratio)),
        )
        hard = max(initial, hard)
        return initial, hard

    # ------------------------------------------------------------------
    # Thread-safe progress callback
    # ------------------------------------------------------------------

    @staticmethod
    def _consume_callback_task(task: asyncio.Task) -> None:
        try:
            task.result()
        except asyncio.CancelledError:
            pass
        except Exception:
            logger.exception("Storyboard progress callback failed")

    @classmethod
    def _make_progress_adapter(
        cls,
        callback: Callable[[str, int, int], Any] | None,
        loop: asyncio.AbstractEventLoop,
    ) -> Callable[[str, int, int], None] | None:
        """Marshal VThumb's worker-thread callbacks back to the event loop.

        Both synchronous and async user callbacks are supported. The callback
        itself is always invoked on the asyncio event-loop thread.
        """
        if callback is None:
            return None

        def from_worker(stage: str, current: int, total: int) -> None:
            def invoke_on_loop() -> None:
                try:
                    result = callback(stage, current, total)
                    if inspect.isawaitable(result):
                        task = asyncio.ensure_future(result, loop=loop)
                        task.add_done_callback(cls._consume_callback_task)
                except Exception:
                    logger.exception("Storyboard progress callback failed")

            try:
                loop.call_soon_threadsafe(invoke_on_loop)
            except RuntimeError:
                logger.debug("Event loop closed before progress callback delivery")

        return from_worker

    # ------------------------------------------------------------------
    # Renderer execution
    # ------------------------------------------------------------------

    async def _run_blocking(self, func: Callable[..., Any], *args: Any, **kwargs: Any) -> Any:
        """Run blocking work in a thread and wait for it before propagating cancellation.

        This is important for cache.put() as well as FFmpeg: both may still be
        reading a TemporaryDirectory file when their awaiting coroutine is
        cancelled.
        """
        worker = asyncio.create_task(
            asyncio.to_thread(func, *args, **kwargs)
        )
        try:
            return await asyncio.shield(worker)
        except asyncio.CancelledError:
            await self._wait_task_after_cancellation(worker)
            raise

    async def _run_renderer(
        self,
        source: SourceInfo,
        output_path: Path,
        *,
        count: int,
        cols: int,
        width: int,
        timeout: int,
        theme: Any,
        progress_callback: Callable[[str, int, int], None] | None,
        lang: str,
        watermark: str,
        first_frame_only: bool = False,
    ) -> Path:
        """Run VThumb's synchronous renderer without premature cleanup.

        Cancelling asyncio.to_thread() does not stop its worker thread. Shield
        the thread task and wait for it before the caller unregisters the
        Range URL or deletes the temporary directory.
        """
        if first_frame_only:
            return await self._run_blocking(
                self._render_first_frame, source, output_path, width=width, timeout=timeout,
            )
        logger.debug("Starting VThumb contact-sheet renderer")
        return await self._run_blocking(
            create_contact_sheet,
            source,
            output_path,
            count=count,
            cols=cols,
            width=width,
            timeout=timeout,
            theme=theme,
            progress_callback=progress_callback,
            lang=lang,
            watermark=watermark,
        )

    @staticmethod
    def _render_first_frame(source: SourceInfo, output_path: Path, *, width: int, timeout: int) -> Path:
        """Decode time zero, preserving aspect ratio within 480 pixels without upscaling."""
        args = ffmpeg_frame_args(source.url, output_path, input_ss=0)
        limit = min(width, 480)
        args[args.index("-vf") + 1] = (
            f"scale=w='min(iw,{limit})':h='min(ih,{limit})':force_original_aspect_ratio=decrease"
        )
        # Probe less data first. Keep the original input options as a fallback,
        # and share one overall timeout between the two attempts.
        input_index = args.index("-i")
        fast_args = args[:input_index] + [
            "-probesize", "262144", "-analyzeduration", "500000",
        ] + args[input_index:]
        started = perf_counter()
        try:
            subprocess.run(fast_args, check=True, capture_output=True, timeout=min(10, timeout / 2))
            if not output_path.is_file() or output_path.stat().st_size == 0:
                raise RuntimeError("Fast probe produced no frame")
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired, RuntimeError) as exc:
            elapsed = perf_counter() - started
            logger.debug(f"[STORYBOARD] ⚡ 首帧快速探测 outcome=回退 error={type(exc).__name__} "
                  f"elapsed_s={elapsed:.3f}")
            output_path.unlink(missing_ok=True)
            remaining = timeout - elapsed
            if remaining <= 0:
                raise subprocess.TimeoutExpired(args, timeout) from exc
            subprocess.run(args, check=True, capture_output=True, timeout=remaining)
        else:
            logger.debug(f"[STORYBOARD] ⚡ 首帧快速探测 outcome=成功 "
                  f"elapsed_s={perf_counter() - started:.3f}")
        return output_path

    async def _finish_range_reads(self, key: str):
        """Never leave HTTP readers running when cancellation triggers cleanup."""
        task = asyncio.create_task(self.range_server.finish_reads(key))
        try:
            return await asyncio.shield(task)
        except asyncio.CancelledError:
            await self._wait_task_after_cancellation(task)
            raise

    # ------------------------------------------------------------------
    # Public generation API
    # ------------------------------------------------------------------

    async def generate(
        self,
        message: Any,
        *,
        file_unique_id: str,
        count: int = 16,
        cols: int = 4,
        width: int = 1920,
        timeout: int | None = None,
        theme: str = "potplayer",
        lang: str = "zh",
        watermark: str = "",
        force_refresh: bool = False,
        first_frame_only: bool = False,
        progress_callback: Callable[[str, int, int], Any] | None = None,
        _job_entered: bool = False,
    ) -> StoryboardResult:
        """Generate a contact sheet from an existing Telethon Message.

        The video is exposed to FFmpeg through VThumb's local HTTP Range
        server. This does not proactively download the complete source file.
        Small files may still be fully read if FFmpeg requests all their bytes.
        first_frame_only emits a plain first-frame PNG instead of a contact sheet.
        """
        if not file_unique_id:
            raise ValueError("file_unique_id is required")
        if not isinstance(count, int) or isinstance(count, bool) or count <= 0:
            raise ValueError("count must be a positive integer")
        if not isinstance(cols, int) or isinstance(cols, bool) or not 1 <= cols <= count:
            raise ValueError("cols must be between 1 and count")
        if not isinstance(width, int) or isinstance(width, bool) or width <= 0:
            raise ValueError("width must be a positive integer")

        render_timeout = (
            self.config.ffmpeg_timeout if timeout is None else timeout
        )
        if not isinstance(render_timeout, int) or render_timeout <= 0:
            raise ValueError("timeout must be a positive integer")

        document = getattr(message, "document", None)
        if not isinstance(document, Document):
            raise ValueError("Message does not contain a Telegram document")

        file_info = getattr(message, "file", None)
        if file_info is None:
            raise ValueError("Telegram file information is unavailable")

        file_size = (
            getattr(file_info, "size", None)
            or getattr(document, "size", None)
        )
        if not isinstance(file_size, int) or file_size <= 0:
            raise ValueError("Invalid Telegram file size")

        filename = self._safe_filename(
            getattr(file_info, "name", None)
        )
        mime_type = (
            getattr(file_info, "mime_type", None)
            or getattr(document, "mime_type", "")
            or ""
        )
        if not self._is_video_message(message, filename, mime_type):
            raise ValueError("The Telegram document is not a supported video")

        if theme not in THEME_BY_NAME:
            raise ValueError(f"Unknown storyboard theme: {theme}")
        theme_object = THEME_BY_NAME[theme]
        language = normalize_lang(lang)

        cache_key = self.cache.make_key(
            file_unique_id=str(file_unique_id),
            filename=filename,
            count=count,
            cols=cols,
            width=width,
            theme=theme,
            lang=language,
            watermark=watermark,
            first_frame_only=first_frame_only,
        )

        if not _job_entered:
            await self._enter_job()
        try:
            # Lock before semaphore: duplicate requests wait without occupying
            # a worker slot, while unrelated media can continue processing.
            async with self._key_lock(cache_key):
                async with self._semaphore:
                    return await self._generate_locked(
                        file_unique_id=file_unique_id,
                        document=document,
                        file_size=file_size,
                        filename=filename,
                        cache_key=cache_key,
                        count=count,
                        cols=cols,
                        width=width,
                        timeout=render_timeout,
                        theme_object=theme_object,
                        language=language,
                        watermark=watermark,
                        force_refresh=force_refresh,
                        first_frame_only=first_frame_only,
                        progress_callback=progress_callback,
                    )
        finally:
            # Bookkeeping must finish even if the caller is cancelled.
            if not _job_entered:
                leave_task = asyncio.create_task(self._leave_job())
                try:
                    await asyncio.shield(leave_task)
                except asyncio.CancelledError:
                    await self._wait_task_after_cancellation(leave_task)
                    raise

    async def _generate_locked(
        self,
        *,
        file_unique_id: str,
        document: Any,
        file_size: int,
        filename: str,
        cache_key: str,
        count: int,
        cols: int,
        width: int,
        timeout: int,
        theme_object: Any,
        language: str,
        watermark: str,
        force_refresh: bool,
        first_frame_only: bool,
        progress_callback: Callable[[str, int, int], Any] | None,
    ) -> StoryboardResult:
        if not force_refresh:
            cached_path = await self._run_blocking(
                self.cache.get,
                cache_key,
            )
            if cached_path is not None:
                return StoryboardResult(
                    path=cached_path,
                    cache_key=cache_key,
                    cache_hit=True,
                    filename=filename,
                    file_size=cached_path.stat().st_size,
                    fetched_bytes=0,
                )

        initial_budget, hard_budget = self._calculate_budget(file_size)
        range_key: str | None = None
        reads_finished = False
        fetched_bytes = 0

        try:
            with tempfile.TemporaryDirectory(
                prefix="storyboard_"
            ) as temp_dir:
                output_path = Path(temp_dir) / "storyboard.png"

                # VThumb's register() takes the Telegram media object.
                range_key, file_url = self.range_server.register(
                    document,
                    file_size,
                    filename,
                    initial_budget,
                    hard_budget=hard_budget,
                    budget_growth=self.config.budget_growth_bytes,
                    file_unique_id=file_unique_id,
                )

                source = SourceInfo(
                    url=file_url,
                    filename=filename,
                    size=file_size,
                )

                loop = asyncio.get_running_loop()
                safe_progress_callback = self._make_progress_adapter(
                    progress_callback,
                    loop,
                )

                with _stage_timer("FFmpeg执行", file_unique_id=file_unique_id):
                    await self._run_renderer(
                        source,
                        output_path,
                        count=count,
                        cols=cols,
                        width=width,
                        timeout=timeout,
                        theme=theme_object,
                        progress_callback=safe_progress_callback,
                        lang=language,
                        watermark=watermark,
                        first_frame_only=first_frame_only,
                    )

                # FFmpeg may exit after one frame while a Range handler is still
                # awaiting a chunk. Stop it before measuring bytes or deleting cache.
                with _stage_timer("停止剩余读取", file_unique_id=file_unique_id):
                    read_stats = await self._finish_range_reads(range_key)
                    reads_finished = True
                logger.debug(f"[STORYBOARD] ⏱ 分块读取汇总 file_unique_id={file_unique_id} "
                      f"chunk_read_s={read_stats.elapsed:.3f} chunk_calls={read_stats.calls} "
                      f"cancelled_reads={read_stats.cancelled} chunk_kib={self.config.chunk_size // 1024} "
                      f"overlaps_ffmpeg=True")
                registration = self.range_server.registrations.get(range_key)
                measured_bytes = registration.fetched if registration is not None else 0
                logger.debug(f"[STORYBOARD] ⏱ 索引解析汇总 file_unique_id={file_unique_id} "
                      f"index_s={read_stats.index_s:.3f} index_chunk_s={read_stats.index_chunk_s:.3f} "
                      f"index_bytes={read_stats.index_bytes} index_calls={read_stats.index_calls} "
                      f"index_downloads={read_stats.index_downloads} "
                      f"index_download_s={read_stats.index_download_s:.3f} "
                      f"index_concurrency={self.config.index_concurrency}")
                logger.debug(f"[STORYBOARD] ⏱ 下载操作汇总 file_unique_id={file_unique_id} "
                      f"download_calls={read_stats.download_calls} download_bytes={read_stats.download_bytes} "
                      f"download_s={read_stats.download_s:.3f} stream_downloads={read_stats.stream_downloads} "
                      f"stream_download_s={read_stats.stream_download_s:.3f} "
                      f"telethon_retries_counted=False overlaps_ffmpeg=True")
                logger.debug(f"[STORYBOARD] ⏱ 下载阶段汇总 file_unique_id={file_unique_id} "
                      f"init_s={read_stats.iterator_init_s:.3f} "
                      f"sender_acquire_s={read_stats.sender_acquire_s:.3f} "
                      f"sender_acquire_calls={read_stats.sender_acquire_calls} "
                      f"data_request_s={read_stats.data_request_s:.3f} "
                      f"data_request_calls={read_stats.data_request_calls} "
                      f"close_s={read_stats.iterator_close_s:.3f} "
                      f"sender_acquire_may_overlap_init=True cumulative=True")
                logger.debug(f"[STORYBOARD] ⏱ 取帧读取汇总 file_unique_id={file_unique_id} "
                      f"stream_chunk_s={read_stats.stream_chunk_s:.3f} stream_calls={read_stats.stream_calls} "
                      f"stream_bytes={max(0, measured_bytes - read_stats.index_bytes)} "
                      f"includes_input_probe=True overlaps_ffmpeg=True")

                # VThumb records HTTP/MTProto errors on the registration.
                failure = self.range_server.failure(range_key)
                if failure is not None:
                    raise failure

                if not output_path.is_file() or output_path.stat().st_size <= 0:
                    raise RuntimeError("Storyboard output was not generated")

                registration = self.range_server.registrations.get(range_key)
                if registration is not None:
                    fetched_bytes = registration.fetched

                with _stage_timer("写入图片缓存", file_unique_id=file_unique_id):
                    cached_path = await self._run_blocking(
                        self.cache.put,
                        cache_key,
                        output_path,
                    )

                return StoryboardResult(
                    path=cached_path,
                    cache_key=cache_key,
                    cache_hit=False,
                    filename=filename,
                    file_size=cached_path.stat().st_size,
                    fetched_bytes=fetched_bytes,
                )

        except Exception as exc:
            if range_key is not None:
                failure = self.range_server.failure(range_key)
                if failure is not None and failure is not exc:
                    raise failure from exc
            raise

        finally:
            # _run_renderer() waits for the worker thread before reaching here.
            if range_key is not None:
                try:
                    if not reads_finished:
                        with _stage_timer("停止剩余读取", file_unique_id=file_unique_id):
                            await self._finish_range_reads(range_key)
                finally:
                    registration = self.range_server.registrations.get(range_key)
                    if registration is not None:
                        logger.info(
                            "Storyboard source read: cache_key=%s fetched_bytes=%s source_bytes=%s",
                            cache_key, registration.fetched, file_size,
                        )
                    self.range_server.unregister(range_key)

    async def get_cached_result(
        self, *, file_unique_id: str, count: int = 16, cols: int = 4,
        width: int = 1920, theme: str = "potplayer", lang: str = "zh", watermark: str = "",
        first_frame_only: bool = False,
    ) -> StoryboardResult | None:
        """Look up a final PNG without requesting a Telegram storage message."""
        key = self.cache.make_key(
            file_unique_id=file_unique_id, filename="", count=count, cols=cols,
            width=width, theme=theme, lang=normalize_lang(lang), watermark=watermark,
            first_frame_only=first_frame_only,
        )
        cached = await self._run_blocking(self.cache.get, key)
        if cached is None:
            return None
        return StoryboardResult(cached, key, True, "storyboard.png", cached.stat().st_size, 0)

    async def generate_from_storage(
        self,
        storage_chat_id: int,
        storage_message_id: int,
        *,
        file_unique_id: str,
        **kwargs: Any,
    ) -> StoryboardResult:
        """Load the original Telegram message using received_media storage IDs."""
        count, cols, width = (kwargs.get("count", 16), kwargs.get("cols", 4), kwargs.get("width", 1920))
        if (not file_unique_id or any(type(value) is not int or value <= 0 for value in (count, cols, width))
                or cols > count):
            raise ValueError("Invalid storyboard layout")
        theme = kwargs.get("theme", "potplayer")
        if theme not in THEME_BY_NAME:
            raise ValueError("Unknown storyboard theme")
        key = self.cache.make_key(
            file_unique_id=file_unique_id, filename="", count=count, cols=cols,
            width=width, theme=theme, lang=normalize_lang(kwargs.get("lang", "zh")),
            watermark=kwargs.get("watermark", ""),
            first_frame_only=kwargs.get("first_frame_only", False),
        )
        kwargs.pop("_job_entered", None)
        await self._enter_job()
        try:
            async with self._key_lock("storage:" + key):
                if not kwargs.get("force_refresh", False):
                    cached = await self._run_blocking(self.cache.get, key)
                    if cached is not None:
                        return StoryboardResult(cached, key, True, "storyboard.png", cached.stat().st_size, 0)
                for attempt in range(2):
                    with _stage_timer("读取存储消息", file_unique_id=file_unique_id):
                        message = await self.userbot.get_messages(storage_chat_id, ids=storage_message_id)
                    if message is None:
                        raise StorageMessageNotFoundError("Original Telegram storage message not found")
                    try:
                        return await self.generate(
                            message, file_unique_id=file_unique_id, _job_entered=True, **kwargs,
                        )
                    except FileReferenceExpiredError:
                        # generate() has already unregistered the old Range URL.
                        if attempt:
                            raise
        finally:
            leave_task = asyncio.create_task(self._leave_job())
            try:
                await asyncio.shield(leave_task)
            except asyncio.CancelledError:
                await self._wait_task_after_cancellation(leave_task)
                raise
