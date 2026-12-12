"""
使用 aiogram 的 Bot API 实现一个 Telegram Bot：

1) 接收用户发送的文件，获取 file_unique_id，
	先通过 build_file_token 生成 token，再用 telegram_to_unicode_cjk 转成 CJK 字符串。

2) 接收用户粘贴的 CJK 字符串，
	先用 unicode_cjk_to_telegram 还原 token，再用 parse_file_token 解析字段。
"""



from __future__ import annotations
import base64

import hashlib
import hmac

import json
import logging
import re
import asyncio
import errno
import os
import secrets
import sqlite3
import tempfile

from time import monotonic
from collections import OrderedDict
from dataclasses import dataclass
from functools import lru_cache
from io import BytesIO
from datetime import datetime, time, timedelta
from pathlib import Path
from typing import Any, Awaitable, Callable

from utils.bot_cache import BotCache

BOT_CACHE_MAX_SIZE = 5
BOT_CACHE_IDLE_SECONDS = 1800
SEND_BOT_CACHE = BotCache(BOT_CACHE_MAX_SIZE, BOT_CACHE_IDLE_SECONDS)



from PIL import Image, ImageDraw, ImageFont, ImageOps
from aiohttp import web
import imagehash
from aiogram import BaseMiddleware, Bot, Dispatcher, F, html
from aiogram.client.session.aiohttp import AiohttpSession
from aiogram.enums import ParseMode
from aiogram.exceptions import (
	TelegramAPIError,
	TelegramBadRequest,
	TelegramEntityTooLarge,
	TelegramServerError,
	TelegramForbiddenError,
	TelegramNetworkError,
	TelegramNotFound,
	TelegramRetryAfter,
)
from aiogram.client.default import DefaultBotProperties
from aiogram.filters import BaseFilter, Command, CommandObject
from aiogram.types import FSInputFile
from aiogram.types import User, BotCommand, BotCommandScopeAllPrivateChats, BufferedInputFile, CallbackQuery, ChatJoinRequest, ChatMemberUpdated, CopyTextButton, InlineKeyboardButton, InlineKeyboardMarkup, Message
from aiogram.types import (
	InputMediaAudio,
	InputMediaDocument,
	InputMediaPhoto,
	InputMediaVideo,
	InputProfilePhotoStatic,
)


from html import escape

from utils.chat_membership import BotKickedError, get_chat_member
from utils.control_panel import ControlPanel
from utils.utf_utils import UtfConverter
from utils.format_utils import FormatUtils

from utils.parse_utils import ParseUtils
from utils.emoji_utils import EmojiUtils
from utils.user_manager import AsyncUserManager, UserManager
from utils.blacklist_utils import BlacklistEntry
from utils.async_stores import (
	BlacklistStore, UserExpireStore, database_keepalive_worker,
)
from utils.airport_async_stores import (
	AirportDatabaseStores, BatchStore, BatchViewStore, ReceivedMediaStore,
	SharedInviteLinkStore, create_airport_stores,
)
from utils.time_utils import APP_TIMEZONE, app_fromtimestamp, app_now
from utils.user_utils import UserExpire
from utils.database_admin import DatabaseAdminCommands
from utils.postgres_backup import create_postgres_backup, get_backup_directory
from dotenv import load_dotenv

from tgfileid import TelegramFileId


receive_file_id = ""


def _bounded_env_int(name: str, default: int, minimum: int, maximum: int) -> int:
	try:
		value = int(os.getenv(name, str(default)) or default)
	except (TypeError, ValueError):
		value = default
	return min(maximum, max(minimum, value))

def _parse_chat_ids(value: str, setting_name: str) -> list[int]:
	chat_ids: list[int] = []
	seen_chat_ids: set[int] = set()
	for item in str(value or "").split(","):
		normalized_item = item.strip()
		if not normalized_item:
			continue
		try:
			chat_id = int(normalized_item)
		except ValueError as exc:
			raise RuntimeError(
				f"{setting_name} contains an invalid chat ID: {normalized_item}"
			) from exc
		if chat_id == 0 or chat_id in seen_chat_ids:
			continue
		seen_chat_ids.add(chat_id)
		chat_ids.append(chat_id)
	return chat_ids

load_dotenv(
	dotenv_path=Path(__file__).resolve().parent / ".env",
	override=True,
)

from config import (
	MAX_HP_CAPACITY_MINUTES,
	INACTIVE_EXPIRE_DAYS,
	MEDIA_UPLOAD_EXTEND_MINUTES,
	OTHERS_UPLOAD_EXTEND_MINUTES,
	PHOTO_UPLOAD_EXTEND_MINUTES,
	MEDIA_VIEW_CONSUMPTION_MINUTES,
	MESSAGE_REWARD_MINUTES,
	MEDIA_REWARD_EXTEND_MINUTES,
	VIDEO_UPLOAD_EXTEND_MINUTES,
)


from shared_config import SharedConfig
from airport_storyboard import AirportBotApiSender, StoryboardIntegration, register_storyboard_handler
from media_storyboard import StoryboardConfig
SharedConfig.load(True)



BACKUP_TOKEN = os.getenv("BACKUP_TOKEN", "") #用于同一个频道来做
BACKUP_BOT_TOKEN = os.getenv("BACKUP_BOT_TOKEN", "")
BACKUP_BOT_NAME = None  #用于接收



SWITCHBOT_TOKEN = SharedConfig.get("switch_bot_token", "")
X_MAN_BOT_ID = SharedConfig.get("x_man_bot_id", 0)
KEY_MAN_ID = SharedConfig.get("key_man_id", 0)

TERMINAL_ID = SharedConfig.get("id", "")



BOT_TOKEN = ""  # 在异步启动时按环境变量、数据库、共享配置的顺序解析。

RUNWAY_BOT_TOKEN = SharedConfig.get("runway_bot_token", "")


ADMIN_USER_IDS = ParseUtils.parse_user_ids(SharedConfig.get("whitelist_user_ids") or [])
# 主要用户始终保留访问权限，避免共享配置遗漏时意外将其排除。
ADMIN_USER_IDS.update(ParseUtils.parse_user_ids([KEY_MAN_ID]))


def _get_shared_chat_config(name: str) -> dict[str, Any]:
	chat_configs = SharedConfig.get("chat", {})
	if not isinstance(chat_configs, dict):
		raise RuntimeError("SharedConfig.chat must be an object")

	chat_config = chat_configs.get(name, {})
	if not isinstance(chat_config, dict):
		raise RuntimeError(f"SharedConfig.chat.{name} must be an object")
	return chat_config


#取件码及预览发送群组

async def _configure_terminal_channel(bot_name: str) -> None:
	global TERMINAL_CHANNEL_ID, TERMINAL_CHANNEL_THREAD_ID, AIRPORT_LOBBY_GROUP_ID
	terminal_chat_id = 0
	terminal_thread_id = 0
	lobby_chat_id = 0


	terminal_id = SharedConfig.get("id")
	terminal_channels_dict = SharedConfig.get("terminal_channels")
	if not isinstance(terminal_channels_dict, dict):
		terminal_channels_dict = {}
	for channel_config in terminal_channels_dict.values():
		if not isinstance(channel_config, dict):
			continue
		if channel_config.get("title") == terminal_id:
			terminal_chat_id = int(channel_config.get("chat_id", 0) or 0)
			terminal_thread_id = int(channel_config.get("thread_id", 0) or 0)
			print(f"找到航站频道配置: chat_id={terminal_chat_id}, thread_id={terminal_thread_id}", flush=True)
			break

	TERMINAL_CHANNEL_ID = int(os.getenv("TERMINAL_CHANNEL_ID", terminal_chat_id))
	TERMINAL_CHANNEL_THREAD_ID = int(os.getenv("TERMINAL_CHANNEL_THREAD_ID", terminal_thread_id))
	if TERMINAL_CHANNEL_ID:
		chat_lookup_bot = shadow_bot if shadow_bot is not None else bot
		try:
			terminal_chat = await _telegram_call_with_retry(
				"get terminal linked chat",
				lambda: chat_lookup_bot.get_chat(chat_id=TERMINAL_CHANNEL_ID),
			)
		except (TelegramBadRequest, TelegramForbiddenError) as exc:
			if chat_lookup_bot is bot:
				raise RuntimeError(
					f"无法读取航站频道 TERMINAL_CHANNEL_ID={TERMINAL_CHANNEL_ID}，"
					f"查询机器人=@{bot_name} (id={bot.id})。"
					"请确认频道 ID 正确，并将机器人加入该频道。"
				) from exc
			print(
				f"⚠️ shadow_bot (id={chat_lookup_bot.id}) 无法读取航站频道 "
				f"{TERMINAL_CHANNEL_ID}，改用主机器人 @{bot_name} (id={bot.id})。",
				flush=True,
			)
			try:
				terminal_chat = await _telegram_call_with_retry(
					"get terminal linked chat with main bot",
					lambda: bot.get_chat(chat_id=TERMINAL_CHANNEL_ID),
				)
			except (TelegramBadRequest, TelegramForbiddenError) as fallback_exc:
				raise RuntimeError(
					f"主机器人 @{bot_name} (id={bot.id}) 和 shadow_bot (id={chat_lookup_bot.id}) "
					f"均无法读取航站频道 TERMINAL_CHANNEL_ID={TERMINAL_CHANNEL_ID}。"
					"请检查 .env 的频道 ID 覆盖配置，以及机器人是否已加入该频道。"
				) from fallback_exc
		lobby_chat_id = int(terminal_chat.linked_chat_id or 0)
		print(f"航站频道 {TERMINAL_CHANNEL_ID} 关联的讨论群 chat_id={lobby_chat_id}", flush=True)
		if not lobby_chat_id:
			print(f"⚠️ [AIRPORT_LOBBY] 航站频道 {TERMINAL_CHANNEL_ID} 未关联讨论群，保留原大厅配置。", flush=True)


	AIRPORT_LOBBY_GROUP_ID = int(os.getenv("AIRPORT_LOBBY_GROUP_ID", lobby_chat_id))
	AIRPORT_LOBBY_GROUP_ID = int(AIRPORT_LOBBY_GROUP_ID or 0)



TERMINAL_CHANNEL_ID_2 = int(os.getenv("TERMINAL_CHANNEL_ID_2", 0))


zttower_duty_free_group = _get_shared_chat_config("zttower_duty_free_group")
AIRPORT_DUTY_FREE_GROUP_ID =  int(os.getenv("AIRPORT_DUTY_FREE_GROUP_ID", str(zttower_duty_free_group.get("chat_id", 0))))
AIRPORT_DUTY_FREE_GROUP_ID = int(AIRPORT_DUTY_FREE_GROUP_ID or 0)

# 开启后暂时关闭免税店入群申请及欢迎消息中的入口。
AIRPORT_DUTY_FREE_MAINTENANCE = (
	os.getenv("AIRPORT_DUTY_FREE_MAINTENANCE", "false").strip().lower()
	in {"1", "true", "yes", "on"}
)

AIRPORT_EXTRA_CODE_MAINTENANCE = False

zttower_airport_flight_board_channel = _get_shared_chat_config("zttower_airport_flight_board_channel")
AIRPORT_FLIGHT_BOARD_CHANNEL_ID = int(os.getenv("AIRPORT_FLIGHT_BOARD_CHANNEL_ID", str(zttower_airport_flight_board_channel.get("chat_id", 0))))
AIRPORT_FLIGHT_BOARD_CHANNEL_ID = int(AIRPORT_FLIGHT_BOARD_CHANNEL_ID or 0)
AIRPORT_FLIGHT_BOARD_CHANNEL_URL = str(zttower_airport_flight_board_channel.get("invite_link", ""))





#发言可以增加通行证时间的群组

APRON_CHANNEL_IDS = _parse_chat_ids(
	os.getenv("APRON_CHANNEL_ID", "0"),
	"APRON_CHANNEL_ID",
)

USED_FLASH_NONCES: dict[tuple[str, int], datetime] = {}

DAILY_MAINTENANCE_HOUR = _bounded_env_int("DAILY_MAINTENANCE_HOUR", 4, 0, 23)
DAILY_MAINTENANCE_MINUTE = _bounded_env_int("DAILY_MAINTENANCE_MINUTE", 0, 0, 59)
DEFAULT_COVER_FILE_ID: str | None = None
CHAT_RESTRICTED_ADMIN_NOTICE_COOLDOWN_SECONDS = 10 * 60
_last_chat_restricted_admin_notice_at: float | None = None

volume_mount_path = os.getenv("RAILWAY_VOLUME_MOUNT_PATH", "").strip()
default_user_expire_db_path = (
	Path(volume_mount_path) / "user_expire.sqlite3"
	if volume_mount_path
	else Path(__file__).resolve().parent / "data" / "user_expire.sqlite3"
)
user_expire_db_path = Path(
	os.getenv("USER_EXPIRE_DB_PATH", str(default_user_expire_db_path))
)
database_stores: AirportDatabaseStores | None = None
user_expire_cache: UserExpireStore
blacklist_store: BlacklistStore
batch_store: BatchStore
batch_view_store: BatchViewStore
received_media_store: ReceivedMediaStore
shared_invite_link_store: SharedInviteLinkStore

from utils.telegram_gate import telegram_call as _telegram_call_with_retry

from textwrap import dedent

from config import IGNORED_TEXT_SUBSTRINGS


TELEGRAM_PROXY_URL = os.getenv("TELEGRAM_PROXY_URL", "").strip()
telegram_session = AiohttpSession(
	**({"proxy": TELEGRAM_PROXY_URL} if TELEGRAM_PROXY_URL else {})
)
bot: Bot | None = None
dp = Dispatcher()

backup_bot = None

shadow_bot = None
shadow_bot_info = SharedConfig.get("shadow")

if shadow_bot_info:
	shadow_bot_token = shadow_bot_info.get('bot_token')
	shadow_bot = Bot(
		token=shadow_bot_token,
		session=telegram_session,
		default=DefaultBotProperties(link_preview_is_disabled=True),
	)


BACKUP_LOCK = asyncio.Lock()

database_admin_commands = DatabaseAdminCommands(
	bot=bot,
	backup_lock=BACKUP_LOCK,
	database_path=user_expire_db_path,
	key_man_id=KEY_MAN_ID,
	admin_user_ids=ADMIN_USER_IDS,
	telegram_call=_telegram_call_with_retry,
	app_now=app_now,
)
database_admin_commands.register(dp)
storyboard_integration = StoryboardIntegration()
register_storyboard_handler(
	dp, get_integration=lambda: storyboard_integration,
	admin_user_ids=ADMIN_USER_IDS, telegram_call=_telegram_call_with_retry,
)


def _cleanup_used_flash_nonces(now: datetime) -> None:
	expired_keys = [key for key, expires_at in USED_FLASH_NONCES.items() if now >= expires_at]
	for key in expired_keys:
		USED_FLASH_NONCES.pop(key, None)


class PrivateBotSenderLogMiddleware(BaseMiddleware):
	"""记录私聊中来自机器人账号的消息。"""

	async def __call__(self, handler: Callable, event: Message, data: dict[str, Any]) -> Any:
		from_user = getattr(event, "from_user", None)
		chat = getattr(event, "chat", None)
		if getattr(chat, "type", None) == "private" and getattr(from_user, "is_bot", False):
			print(
				"[Private Bot Message] "
				f"chat_id={getattr(chat, 'id', None)} "
				f"from_user_id={getattr(from_user, 'id', None)} "
				f"username={getattr(from_user, 'username', None)} "
				f"message_id={getattr(event, 'message_id', None)} "
				f"text={getattr(event, 'text', None) or getattr(event, 'caption', None)}",
				flush=True,
			)
			# 如果文字是 json 格式，则尝试解析。 范例: {"action": "captcha", "user_id": 8696673867, "second": 21600}
			try:
				json_data = json.loads(getattr(event, "text", None) or "")
				if json_data and json_data.get("action") == "captcha":
					print(
						"[Private Bot Message] "
						f"chat_id={getattr(chat, 'id', None)} "
						f"from_user_id={getattr(from_user, 'id', None)} "
						f"username={getattr(from_user, 'username', None)} "
						f"message_id={getattr(event, 'message_id', None)} "
					)
					# 为 user_id 增加或减少有效时间 second
					user_id = json_data.get("user_id")
					if user_id:
						

						user_expire = await user_expire_cache.extend_minutes(
							user_id,
							int(json_data.get("minutes", 0) or 0),
						)

						expire_text = FormatUtils.format_timestamp_utc8(user_expire.expire_timestamp)

						# 传送私聊消息给用户，告知其通行证有效时间已更新
						await bot.send_message(
							chat_id=user_id,
							text=dedent(
								f"""
								参加福利机活动
								您的通行证有效期已更新。
								有效期至: {expire_text}
								"""
							)
						)
						
			except json.JSONDecodeError:
				pass
			
		return await handler(event, data)


dp.message.outer_middleware(PrivateBotSenderLogMiddleware())

ENCODER_UI_STATE: dict[tuple[int, int], dict[str, Any]] = {}
ENCODER_CONTENT_INPUT_STATE: dict[
	tuple[int, int], tuple[int, int]
] = {}
UPLOAD_SESSIONS: dict[tuple[int, int], dict[str, Any]] = {}
USER_MEDIA_LOCKS: dict[tuple[int, int], asyncio.Lock] = {}
USER_MEDIA_PENDING: dict[tuple[int, int], int] = {}
PENDING_THUMBNAIL_TASKS: dict[int, asyncio.Task[None]] = {}
OVERFLOW_NOTICE_TIME: dict[tuple[int, int], float] = {}
TAKEOFF_COUNTER_LOCKS: dict[tuple[int, int], asyncio.Lock] = {}
TAKEOFF_COUNTS: dict[tuple[int, int], int] = {}
TAKEOFF_USER_LOCKS: dict[int, asyncio.Lock] = {}
MESSAGE_REWARD_LOCKS: dict[int, asyncio.Lock] = {}
ENCODED_SEND_TASKS: set[asyncio.Task] = set()
TAKEOFF_KICK_LOCKS: dict[int, asyncio.Lock] = {}
TAKEOFF_KICK_ACTION_STATE: dict[tuple[int, int, int], str] = {}
TAKEOFF_KICK_ORIGINAL_MARKUPS: dict[
	tuple[int, int, int], InlineKeyboardMarkup
] = {}
BATCH_LOCATION_LOCK = asyncio.Lock()
PENDING_BATCH_DISCUSSION_LOCATIONS: OrderedDict[
	tuple[int, int], tuple[int, int]
] = OrderedDict()
MAX_PENDING_BATCH_DISCUSSION_LOCATIONS = 500
AIRPORT_QUIZ_PROGRESS: dict[int, int] = {}
AIRPORT_QUIZ_RETRY_AT: dict[int, int] = {}
AIRPORT_QUIZ_PASSED_UNTIL: dict[int, int] = {}
AIRPORT_QUIZ_LOCKS: dict[int, asyncio.Lock] = {}
AIRPORT_INVITE_LINK_LOCK = asyncio.Lock()
INVITE_LINK_LOCKS: dict[str, asyncio.Lock] = {}
X_MAN_REQUEST_LOCK = asyncio.Lock()
X_MAN_PENDING_REPLY: asyncio.Future[str] | None = None
X_MAN_PENDING_REQUEST_MESSAGE_ID: int | None = None
X_MAN_PENDING_FILE_UNIQUE_ID: str | None = None
X_MAN_REPLY_TIMEOUT_SECONDS = 45
BACKUP_MAN_PENDING_REPLY: asyncio.Future[str] | None = None
BACKUP_MAN_PENDING_FILE_UNIQUE_ID: str | None = None
BACKUP_MAN_PENDING_USERBOT_ID: int | None = None
BACKUP_MAN_REPLY_TIMEOUT_SECONDS = 30
PAID_INVITE_LOCKS: dict[str, asyncio.Lock] = {}
USED_PAID_INVITES: dict[str, int] = {}
USED_INVITE_CONFIRMATIONS: dict[tuple[int, int], int] = {}
PENDING_AIRPORT_JOIN_INVITES: dict[int, tuple[str, int]] = {}

SHUTTLE_BOT_NAME = "shuttle681bot"

@dataclass(frozen=True, slots=True)
class MediaForwardTask:
	from_chat_id: int
	message_id: int
	file_id: str
	file_type: str
	file_unique_id: str
	thumb_bytes: bytes | None = None
	thumb_phash: str | None = None


MEDIA_QUEUE: asyncio.Queue[tuple[Message, dict[str, Any]]] = asyncio.Queue(maxsize=100)
MEDIA_FORWARD_QUEUE: asyncio.Queue[MediaForwardTask] = asyncio.Queue(maxsize=200)
active_userbot: Any = None
userbot_stock_forward_queue: Any = None
MEDIA_WORKER_COUNT = 3
MEDIA_FORWARD_INTERVAL_SECONDS = 2.0
MEDIA_FORWARD_MAX_ATTEMPTS = 3
MAX_BATCH_MEDIA = 10
MAX_USER_PENDING = 15
PREVIEW_DOWNLOAD_LIMIT = asyncio.Semaphore(4)
PREVIEW_CACHE_LIMIT = 500
PREVIEW_STYLE_ORIGINAL = "original-v1"
PREVIEW_STYLE_IMAGE_DOCUMENT = "image-document-v1"
PREVIEW_STYLE_VIDEO = "video-play-duration-v1"
PLAY_ICON_SIZES = (48, 64, 80, 96, 128)
PREVIEW_CACHE: OrderedDict[tuple[str, str], bytes] = OrderedDict()
bot_name = ""

PERM_FLASH_NONCE_RETENTION_DAYS = 30
AIRPORT_QUIZ_RETRY_SECONDS = 30 * 60
AIRPORT_QUIZ_PASS_SECONDS = 30 * 60
AIRPORT_REGISTRATION_MEMBER_LIMIT = 150	# 机场注册的成员上限
PAID_INVITE_COST_MINUTES = 24 * 60
PAID_INVITE_REWARD_MINUTES = 1 * 24 * 60
PAID_INVITE_LIFETIME_HOURS = 24
PAID_INVITE_USED_RETENTION_SECONDS = 48 * 60 * 60
INACTIVE_CANDIDATE_PAGE_SIZE = 20
LOW_UPLOAD_CLEANUP_LIMIT = 15
TAKEOFF_KICK_REASONS = {
	"mixed": "同批不同系列，单品需独立上传，不同系列(人物)的不要混在一批上传",
	"not_shota": "非资源，例如萝莉、男同、清水图等，机场不收。",
	"clean": "纯清水图，没有色色的，没办法打飞机",
	"off_topic": "文不对题，内容与主题无关",
}
PAID_INVITE_NAME_PATTERN = re.compile(
	r"^PI1\.([0-9a-z]{1,13})\.([0-9a-z]{5})\.([A-Za-z0-9_-]{8})$"
)
AIRPORT_INVITE_LINK_KEY = "airport-approved"
AIRPORT_INVITE_LINK_NAME = "airport-approved-url"


AIRPORT_QUIZ_QUESTIONS = (
	(
		"以下哪项符合机场的「三个禁止」？",
		(
			"可以营利，但不能外传",
			"禁止营利，允许私下转发",
			"不营利、不外传、不随意评判",
			"禁止外传，但可以批评他人",
			"只有小众资源禁止外传",
		),
		2,
	),
	(
		"以下哪项符合机场的「三个原则」？",
		(
			"成员只领取资源，无需参与",
			"塔台负责监督所有消息",
			"塔台是主人，成员必须服从",
			"通过付费获得更多权限",
			"真诚交流、积极分享、共同参与",
		),
		4,
	),
	(
		"以下哪项符合塔台的「三个任性」？",
		(
			"塔台不负责裁决纠纷或立即修复故障",
			"塔台必须处理所有成员争议",
			"机器人故障必须立即修复",
			"移除成员前必须公开理由",
			"塔台完全不处理违规内容",
		),
		0,
	),
	(
		"如何延长飞行通行证的有效期？",
		(
			"只领取资源，不参与交流",
			"付费购买有效期",
			"转发机场资源换取有效期",
			"有效发言或上传合规资源",
			"重复上传相同资源",
		),
		3,
	),
	(
		"上传媒体资源时，以下哪种做法符合机场的上传规定？",
		(
			"不同系列混批上传且数量不限",
			"重复上传无效或相同资源",
			"上传清水媒体换取资源",
			"可以上传萝莉或男同的内容",
			"不同系列不可以混在一起上传，每批最多十个",
		),
		4,
	),
	(
		"以下哪项符合机场的「小群理念」？",
		(
			"公开招募成员，越多人越好",
			"追求海量资源，鼓励大量水群",
			"只看资源数量，不在乎群组氛围",
			"保持小群规模，欢迎同好介绍朋友",
			"禁止成员介绍任何朋友加入",
		),
		3,
	),
)



JOIN_MODE = "invite"  # 可选值: "invite" 或 "request"

BACKUP_FORWARD_SEND_LOCK = asyncio.Lock()
ENCODED_FORWARD_SEND_LOCK = asyncio.Lock()
INACTIVE_CLEANUP_LOCK = asyncio.Lock()
GROUP_MEMBER_SYNC_LOCK = asyncio.Lock()
async def _telegram_call_with_retry(
	label: str,
	operation,
	max_attempts: int = 4,
	on_retry=None,
):
	async with ENCODED_FORWARD_SEND_LOCK:
		for attempt in range(max_attempts):
			try:
				return await operation()
			except TelegramRetryAfter as exc:
				if attempt + 1 >= max_attempts:
					raise

				delay = max(1, int(exc.retry_after)) + 1
				print(
					f"[TELEGRAM_RATE_LIMIT] {label}: "
					f"retry in {delay}s ({attempt + 1}/{max_attempts})",
					flush=True,
				)
				if on_retry is not None:
					try:
						await on_retry(attempt + 1, max_attempts, delay, exc)
					except Exception as callback_exc:
						print(f"[TELEGRAM_RETRY_STATUS] {label}: {callback_exc}", flush=True)
				await asyncio.sleep(delay)
			except TelegramNetworkError as exc:
				if attempt + 1 >= max_attempts:
					raise

				delay = min(2 ** (attempt + 1), 10)
				print(
					f"[TELEGRAM_NETWORK] {label}: {exc}; "
					f"retry in {delay}s ({attempt + 1}/{max_attempts})",
					flush=True,
				)
				if on_retry is not None:
					try:
						await on_retry(attempt + 1, max_attempts, delay, exc)
					except Exception as callback_exc:
						print(f"[TELEGRAM_RETRY_STATUS] {label}: {callback_exc}", flush=True)
				await asyncio.sleep(delay)



SELINE_IMAGE_PATHS = (Path(__file__).resolve().parent / "sepline.jpeg",)
TRADE_IMAGE_PATHS = (Path(__file__).resolve().parent / "trade.jpeg",)



@lru_cache(maxsize=1)
def _get_seline_image_bytes() -> bytes:
	for image_path in SELINE_IMAGE_PATHS:
		if image_path.is_file():
			return image_path.read_bytes()
	raise FileNotFoundError("Missing seline image: sepline.jpeg")


def _create_play_icon(size: int) -> Image.Image:
	icon = Image.new("RGBA", (size, size), (0, 0, 0, 0))
	draw = ImageDraw.Draw(icon)
	border_width = max(1, size // 32)
	draw.ellipse(
		(border_width, border_width, size - border_width - 1, size - border_width - 1),
		fill=(0, 0, 0, 120),
		outline=(255, 255, 255, 110),
		width=border_width,
	)
	center_x = size // 2 + size // 24
	center_y = size // 2
	half_height = size * 23 // 100
	half_width = size * 17 // 100
	draw.polygon(
		[
			(center_x - half_width, center_y - half_height),
			(center_x - half_width, center_y + half_height),
			(center_x + half_width, center_y),
		],
		fill=(255, 255, 255, 235),
	)
	return icon


PLAY_ICON_CACHE = {size: _create_play_icon(size) for size in PLAY_ICON_SIZES}


def _make_fallback_preview() -> bytes:
	image = Image.new("RGB", (320, 180), (245, 245, 245))
	output = BytesIO()
	image.save(output, format="JPEG", quality=80, subsampling=2, optimize=False, progressive=False)
	return output.getvalue()


FALLBACK_PREVIEW_BYTES = _make_fallback_preview()








FALLBACK_PREVIEW_BYTES = _make_fallback_preview()


def _extract_media_info(message: Message) -> tuple[str, str]:
	"""
	从消息中提取 (file_type, file_id)。
	若不是支持的媒体类型，抛出 ValueError。
	"""
	# Telegram also populates document for an animation.
	if message.animation:
		return "animation", message.animation.file_id
	if message.document:
		return "document", message.document.file_id
	if message.photo:
		# photo 为多个尺寸，取最大尺寸通常在最后一个
		return "photo", message.photo[-1].file_id
	if message.video:
		return "video", message.video.file_id
	if message.audio:
		return "audio", message.audio.file_id
	if message.voice:
		return "voice", message.voice.file_id
	if message.sticker:
		return "sticker", message.sticker.file_id

	raise ValueError("Unsupported media type")


def _extract_media_unique_id(message: Message) -> str:
	media = (
		message.animation or message.document
		or (message.photo[-1] if message.photo else None)
		or message.video
		or message.audio
		or message.voice
		or message.sticker
	)
	file_unique_id = str(getattr(media, "file_unique_id", "") or "").strip()
	if not file_unique_id:
		raise ValueError("媒体缺少 file_unique_id")
	return file_unique_id


def _extract_preview_info(message: Message, file_type: str, file_id: str) -> dict[str, str]:
	"""提取转发预览所需的缩略图标识，不把它写入取件码。"""
	preview = None

	if file_type == "photo" and message.photo:
		candidates = [
			photo for photo in message.photo
			if max(int(photo.width or 0), int(photo.height or 0)) > 100
		]
		preview = min(
			candidates or list(message.photo),
			key=lambda photo: max(int(photo.width or 0), int(photo.height or 0)),
		)
	elif file_type == "video":
		if message.video:
			cover = getattr(message.video, "cover", None)
			if isinstance(cover, list) and cover:
				preview = cover[0]
			elif cover:
				preview = cover
			if not preview:
				preview = message.video.thumbnail
		elif message.document:
			preview = message.document.thumbnail
	elif file_type == "animation" and message.animation:
		preview = message.animation.thumbnail
	elif file_type == "audio" and message.audio:
		preview = message.audio.thumbnail
	elif file_type == "sticker" and message.sticker:
		preview = message.sticker.thumbnail
	elif file_type == "document" and message.document:
		preview = message.document.thumbnail
		if preview is None and (message.document.mime_type or "").lower().startswith("image/"):
			# Images sent as files can use their original bytes like a photo.
			preview = message.document

	thumb_file_id = str(
		getattr(preview, "file_id", "")
		or (file_id if file_type == "photo" else "")
	)
	thumb_file_unique_id = str(
		getattr(preview, "file_unique_id", "") or ""
	)
	return {
		"preview_file_id": thumb_file_id,
		"preview_unique_id": thumb_file_unique_id or file_id,
		"thumb_file_id": thumb_file_id,
		"thumb_file_unique_id": thumb_file_unique_id,
	}


def _process_thumbnail(image_bytes: bytes) -> tuple[str, bytes]:
	'''
	修正 EXIF 旋转方向。
	转换为 RGB。
	计算图片的感知哈希 pHash。
	将最长边缩小到 480px。
	保存成质量 85 的 JPEG。
	'''
	with Image.open(BytesIO(image_bytes)) as source:
		image = ImageOps.exif_transpose(source).convert("RGB")
		thumb_phash = str(imagehash.phash(image))
		if max(image.size) > 480:
			image.thumbnail((480, 480), Image.Resampling.LANCZOS)

		output = BytesIO()
		image.save(output, format="JPEG", quality=85, optimize=True)
		return thumb_phash, output.getvalue()


async def _prepare_thumbnail(thumb_file_id: str) -> tuple[str, bytes | None]:
	if not thumb_file_id:
		return "", None
	try:
		async with PREVIEW_DOWNLOAD_LIMIT:
			buffer = BytesIO()
			await bot.download(thumb_file_id, destination=buffer)
		return await asyncio.to_thread(_process_thumbnail, buffer.getvalue())
	except Exception as exc:
		print(
			f"[THUMB_PHASH] 缩略图下载或 pHash 计算失败 "
			f"(file_id={thumb_file_id}): {exc}",
			flush=True,
		)
		'''
		查找 media_text_sender.py 是否有适当的函式，没有就新增
		当发生错误时，则让 backup_bot 将 file_id 发送给当前的机器人
		'''
		return "", None


def _extract_media_metadata(message: Message, file_type: str) -> dict[str, Any]:
	media = {
		"document": message.document,
		"photo": message.photo[-1] if message.photo else None,
		"video": message.video or message.document,
		"audio": message.audio,
		"voice": message.voice,
		"animation": message.animation,
		"sticker": message.sticker,
	}.get(file_type)

	return {
		"file_size": max(0, int(getattr(media, "file_size", 0) or 0)),
		"duration": max(0, int(getattr(media, "duration", 0) or 0)),
		"file_name": str(getattr(media, "file_name", "") or ""),
	}


def _short_media_type(file_type: str) -> str:
	return {
		"document": "📄",
		"photo": "🖼️",
		"video": "🎬",
		"audio": "🎵",
		"voice": "🎙️",
		"animation": "🎞️",
		"sticker": "🏷️",
	}.get(file_type, "📎")


def _format_file_size(size: int) -> str:
	value = max(0, int(size or 0))
	if value == 0:
		return "未知大小"

	units = ("B", "KB", "MB", "GB", "TB")
	amount = float(value)
	unit = units[0]
	for unit in units:
		if amount < 1024 or unit == units[-1]:
			break
		amount /= 1024

	if unit == "B":
		return f"{int(amount)} {unit}"
	return f"{amount:.1f} {unit}"


def _format_media_duration(seconds: int) -> str:
	total_seconds = max(0, int(seconds or 0))
	hours, remainder = divmod(total_seconds, 3600)
	minutes, seconds = divmod(remainder, 60)
	if hours == 0:
		return f"{minutes:02d}:{seconds:02d}"
	return f"{hours:02d}:{minutes:02d}:{seconds:02d}"


async def _build_display(data: dict[str, Any], encoded: str) -> str:
	valid_until = str(data.get("valid_until", ""))
	if valid_until == "99991231235959":
		valid_until_display = "永久有效"
	elif len(valid_until) == 14 and valid_until.isdigit():
		valid_until_display = FormatUtils.format_datetime_utc8(
			datetime.strptime(valid_until, "%Y%m%d%H%M%S").replace(tzinfo=APP_TIMEZONE)
		)
	else:
		valid_until_display = valid_until


	bot_name_lack = bot_name[:-1] if bot_name else ""
	start_char = "⟦["
	end_char = "]⟧"
	# 以json 的方式打印 data (dict)
	# print(json.dumps(data, ensure_ascii=False, indent=2))

	
	batch_id = data.get('batch_id', '')
	# board_code = f"{bot_name}_{batch_id}"
	board_code = f"ztTowerBot_{batch_id}"

	# print(f"data={data} board_code={board_code} valid_until_display={valid_until_display} bot_name={bot_name}")

	return_text=""


	batch_content = str(data.get("batch_content", "") or "").strip()
	if batch_content:
		return_text += f"{escape(batch_content)}\n\n"
	else:
		return_text += f"<code>{'ㅤ' * 25}</code>\n\n"

	tag_values = _ordered_tags(_normalize_tag_list(data.get("tag", data.get("selected_tags", []))))
	if tag_values:
		return_text += "🏷️ " + " ".join(f"#{tag}" for tag in tag_values) + "\n\n"

	if bool(data.get("anonymous", False)):
		user_url = "[匿名]"
	else:
		user_url = await FormatUtils.get_user_hyperlink(bot, {"id":data.get("user_id", 0)}, show_uid=False)

	# TODO
	# if batch_id:
	# 	return_text += f"🎫 <code>{board_code}</code>\n\n"

	return_text += f"<a href=\"https://b.oy/{encoded}\">👤</a> {user_url} | "


	if(data['no_forward']==True):
		return_text += f"🚫 | "

	if(data['flash_seconds']>0):
		return_text += f"⚡ {data['flash_seconds']} 秒 | "
	# if bool(data.get("if_spoiler", False)):
	# 	return_text += "🙈 防剧透模式: 是\n"

	if(data['valid_until']!="99991231235959"):
		return_text += f"⏳ {valid_until_display} | "


	media_items = list(data.get("items", []))
	media_count = len(media_items)
	if media_count > 1:
		video_count = sum(
			1 for item in media_items
			if str(item.get("file_type", "")) == "video"
		)
		photo_count = sum(
			1 for item in media_items
			if str(item.get("file_type", "")) == "photo"
		)
		other_count = media_count - video_count - photo_count
		media_composition = [
			label
			for count, label in (
				(video_count, f"🎬x{video_count} "),
				(photo_count, f"🖼x{photo_count} "),
				(other_count, f"📄x{other_count} "),
			)
			if count > 0
		]
		return_text += f"📦 {media_count}  (  {' '.join(media_composition)} )\n"

	for item in media_items:

		_file_type = str(item.get("file_type", ""))
		if _file_type not in {"document", "audio", "voice"}:
			continue

		parts = [
			_short_media_type(str(item.get("file_type", ""))),
			_format_file_size(int(item.get("file_size", 0) or 0)),
		]
		duration = int(item.get("duration", 0) or 0)
		if duration > 0:
			parts.append(_format_media_duration(duration))

		file_name = re.sub(r"\s+", " ", str(item.get("file_name", "") or "")).strip()
		if len(file_name) > 12:
			file_name = f"{file_name[:12]}..."
		parts.append(escape(file_name) if file_name else "未命名")
		return_text += f"{parts[0]} {' | '.join(parts[1:])}\n"



	# return_text += (
	# 	f"\n将取件码👇传给 🤖 <a href=\"https://b.oy/{encoded}\">🤖</a><code>{bot_name_lack}</code><code> t</code> (去空格) \n\n{start_char}<code>{encoded}</code>{end_char}"
	# )
	# if len(encoded) > 256:
	# 	return_text += "\n\nℹ️ 批量取件码较长，请长按上方密文复制。"

	return return_text

def _build_keyboard(encoded: str|None = None) -> InlineKeyboardMarkup:
	tower_bot_name = str(bot_name or "").strip().lstrip("@")
	# buttons = [
	# 	InlineKeyboardButton(text="🈲 立即停飞", callback_data="takeoff:ban"),
	# ]
	buttons = []
	if tower_bot_name:
		buttons.append(
			InlineKeyboardButton(
				text="❔常见问题",
				url=f"https://telegra.ph/zfly-10-27",
			)
		)


		

	buttons.append(
		InlineKeyboardButton(text="🎟 持码起飞", url=f"https://t.me/share/url?url={encoded}"),
	)

	# buttons.append(
	# 	InlineKeyboardButton(text="🛫 请求起飞", callback_data="takeoff:fly"),
	# )
	return InlineKeyboardMarkup(inline_keyboard=[buttons])


def _takeoff_count_from_keyboard(markup: InlineKeyboardMarkup) -> int:
	for row in markup.inline_keyboard:
		for button in row:
			if str(button.callback_data or "").startswith("takeoff:fly"):
				match = re.search(r"\(\s*(\d+)\s*\)\s*$", button.text)
				return int(match.group(1)) if match else 0
	return 0


async def _increment_takeoff_count(message: Message) -> int:
	markup = message.reply_markup
	if not markup:
		return 0

	key = (message.chat.id, message.message_id)
	lock = TAKEOFF_COUNTER_LOCKS.setdefault(key, asyncio.Lock())
	async with lock:
		current_count = TAKEOFF_COUNTS.get(key)
		if current_count is None:
			current_count = _takeoff_count_from_keyboard(markup)
		new_count = current_count + 1
		TAKEOFF_COUNTS[key] = new_count

		new_rows = []
		for row in markup.inline_keyboard:
			new_row = []
			for button in row:
				if str(button.callback_data or "").startswith("takeoff:fly"):
					button = button.model_copy(
						update={"text": f"🛫 请求起飞 ( {new_count} )"}
					)
				new_row.append(button)
			new_rows.append(new_row)

		await message.edit_reply_markup(
			reply_markup=InlineKeyboardMarkup(inline_keyboard=new_rows)
		)
		return new_count


def _resolve_valid_until(mode: str) -> str:
	if mode == "perm":
		return "99991231235959"
	if mode == "10m":
		return (app_now() + timedelta(minutes=10)).strftime("%Y%m%d%H%M%S")
	if mode == "30m":
		return (app_now() + timedelta(minutes=30)).strftime("%Y%m%d%H%M%S")
	if mode == "1h":
		return (app_now() + timedelta(hours=1)).strftime("%Y%m%d%H%M%S")
	raise ValueError(f"Unsupported valid mode: {mode}")


def _choice(label: str, selected: bool) -> str:
	return f"✅ {label}" if selected else f"{label}"


TAG_TYPE_GROUPS: dict[str, list[tuple[str, str]]] = {
	"group1": [
		("age", "年纪"),
		("face", "露脸"),
		("act", "动作"),
		("nudity", "裸露"),
		("par", "对象"),
		("fetish", "性癖"),
		("pro", "出品"),
	],
	"group2": [
		("feedback", "反应"),
		("att", "属性"),
		("eth", "种族"),
		("play", "玩法"),
		("position", "姿势"),
		("hardcore", "重口"),
	],
}

TAG_TYPE_VALUES: dict[str, list[str]] = {
	"age": ["少年_高中", "初毛", "高年级_小五", "低年级_小二", "婴儿","成人男同"],
	"face": ["有露脸", "没有露脸", "带了面罩"],
	"act": ["爆菊", "口交","撸管", "手交","内射", "射精", "口爆", "颜射","亲吻","舔蛋","舔肛"],
	"nudity": ["露出鸡鸡","打码", "诱惑但不露点", "没有裸体"],
	"par": ["正太与叔叔", "正太独秀", "正太和正太", "群交", "正太与萝莉", "正太与阿姨"],
	"fetish": ["打屁股","挠痒", "胖太", "恋足", "网路调教","BDSM", "人兽", "袜","制服"],
	"att": ["性玩具","尿尿","大便","睡觉偷摸","粗暴性爱","年下攻","大屌", "霸凌", "文化习俗", "操射", "医学", "无性裸露","户外拍摄"],
	"feedback": ["呻吟","享受", "没反应", "忙别的事", "喊痛或哭"],
	"pro": ["AI创作", "卡通动漫", "视频通话录屏", "监视器", "偷拍", "电影或影集"],
	"eth": ["黄种人", "棕种人", "黑人", "白人"],
	"play": ["公众场所", "戏弄嬉闹", "恶搞"],
	"position": ["翘屁股被操", "传教士体位", "童子坐莲","其他体位"],
	"hardcore": ["重口味", "残忍重口味", "猎奇"],
}

DEFAULT_TAG_CHOICES = [tag for values in TAG_TYPE_VALUES.values() for tag in values]




def _normalize_tag_list(value: Any) -> list[str]:
	if value is None:
		return []
	if isinstance(value, str):
		return [item.strip() for item in value.split(",") if item.strip()]
	if isinstance(value, (list, tuple, set)):
		result: list[str] = []
		seen: set[str] = set()
		for item in value:
			text = str(item or "").strip()
			if not text or text in seen:
				continue
			seen.add(text)
			result.append(text)
		return result
	return []


def _ordered_tags(tags: list[str]) -> list[str]:
	ordered: list[str] = []
	seen: set[str] = set()
	for tag in DEFAULT_TAG_CHOICES:
		if tag in tags and tag not in seen:
			ordered.append(tag)
			seen.add(tag)
	for tag in tags:
		if tag not in seen:
			ordered.append(tag)
			seen.add(tag)
	return ordered


def _build_tag_menu_text(state: dict[str, Any]) -> str:
	tag_draft = _ordered_tags(_normalize_tag_list(state.get("tag_draft", state.get("selected_tags", []))))
	if tag_draft:
		selected_text = " #".join(tag_draft)
		selected_text = f"#{selected_text}"
	else:
		selected_text = "未选择"
	return f"🏷️ 请选择标签\n\n已选：{selected_text}"


def _build_tag_menu_keyboard(state: dict[str, Any]) -> InlineKeyboardMarkup:
	tag_draft = set(_normalize_tag_list(state.get("tag_draft", state.get("selected_tags", []))))
	active_group = str(state.get("tag_group", "group1"))
	if active_group not in TAG_TYPE_GROUPS:
		active_group = "group1"

	rows: list[list[InlineKeyboardButton]] = []
	for group_name, entries in TAG_TYPE_GROUPS.items():
		if group_name == active_group:
			for type_code, type_cn in entries:
				selected_count = sum(1 for tag in TAG_TYPE_VALUES.get(type_code, []) if tag in tag_draft)
				rows.append([
					InlineKeyboardButton(
						text=f"🔵 {type_cn}({selected_count})",
						callback_data=f"enc:nothing",
						style="primary",
					)
				])
				for index in range(0, len(TAG_TYPE_VALUES.get(type_code, [])), 4):
					item_row: list[InlineKeyboardButton] = []
					for tag in TAG_TYPE_VALUES.get(type_code, [])[index:index + 4]:
						item_row.append(
							InlineKeyboardButton(
								text=f"✅ {tag}" if tag in tag_draft else tag,
								callback_data=f"enc:tag:toggle:{tag}",
							)
						)
					rows.append(item_row)
			continue

		hidden_row: list[InlineKeyboardButton] = []
		for type_code, type_cn in entries:
			selected_count = sum(1 for tag in TAG_TYPE_VALUES.get(type_code, []) if tag in tag_draft)
			hidden_row.append(
				InlineKeyboardButton(
					text=f"🔵 {type_cn}({selected_count})",
					style="primary",
					callback_data=f"enc:tag:group:{group_name}:{type_code}",
				)
			)
			if len(hidden_row) == 4:
				rows.append(hidden_row)
				hidden_row = []
		if hidden_row:
			rows.append(hidden_row)

	rows.append([
		InlineKeyboardButton(text="💾 保存并返回", callback_data="enc:tag:save"),
		InlineKeyboardButton(text="↩️ 取消并返回", callback_data="enc:tag:cancel"),
	])
	return InlineKeyboardMarkup(inline_keyboard=rows)


async def _build_controls_keyboard(state: dict[str, Any], encoded: str) -> InlineKeyboardMarkup:
	no_forward = bool(state.get("no_forward", False))
	
	flash_seconds = int(state.get("flash_seconds", 0))
	valid_mode = str(state.get("valid_mode", "perm"))
	long_flash_seconds = int(state.get("video_flash_seconds", 60))
	long_flash_label = f"{long_flash_seconds}秒" if bool(state.get("has_video", False)) else "60秒"
	anonymous = bool(state.get("anonymous", True))
	owner_user_id = int(state.get("owner_user_id", 0))

	now_timestamp = int(app_now().timestamp())
	user_expire = await user_expire_cache.get(int(owner_user_id))
	# if not user_expire or user_expire.expire_timestamp <= now_timestamp:
	if True:
		rows = [
			[
				InlineKeyboardButton(
					text="🕶️ 目前不显示上传者" if anonymous else "👤 目前显示上传者",
					callback_data=f"enc:an:{0 if anonymous else 1}",
				)
			]
		]
	else:
		
		rows = [
			[
				InlineKeyboardButton(
					text="🚫 目前限制转发" if no_forward else "🆗 目前可以转发",
					callback_data=f"enc:fw:{0 if no_forward else 1}",
				)
			],
			[
				InlineKeyboardButton(
					text="🙈 目前已启用防剧透模式" if state.get("if_spoiler", False) else "🐵 目前未启用防剧透模式",
					callback_data=f"enc:sp:{0 if state.get('if_spoiler', False) else 1}",
					)
			],
			[
				InlineKeyboardButton(
					text="🕶️ 目前不显示上传者" if anonymous else "👤 目前显示上传者",
					callback_data=f"enc:an:{0 if anonymous else 1}",
				)
			],

			[
				InlineKeyboardButton(
					text=_choice("不闪", flash_seconds == 0),
					callback_data="enc:fl:0",
				),
				InlineKeyboardButton(
					text=_choice("20秒", flash_seconds == 20),
					callback_data="enc:fl:20",
				),
				InlineKeyboardButton(
					text=_choice(long_flash_label, flash_seconds == long_flash_seconds),
					callback_data=f"enc:fl:{long_flash_seconds}",
				),
			],
			[
				InlineKeyboardButton(
					text=_choice("永久", valid_mode == "perm"),
					callback_data="enc:vu:perm",
				),
				InlineKeyboardButton(
					text=_choice("10分钟", valid_mode == "10m"),
					callback_data="enc:vu:10m",
				),
				InlineKeyboardButton(
					text=_choice("60分钟", valid_mode == "1h"),
					callback_data="enc:vu:1h",
				)
			],
		]

	rows.append([
		InlineKeyboardButton(
			text=(
				"✅ 内容介绍"
				if 5 <= len(str(state.get("batch_content", "") or "").strip()) <= 250
				else "⚠️ 内容介绍（必填）"
			),
			callback_data="enc:content:edit",
		)
	])
	rows.append([
		InlineKeyboardButton(
			text="🏷️ 标签",
			callback_data="enc:tag:menu",
		),
	])	
	# if len(encoded) <= 256:
	# 	rows.append([
	# 		InlineKeyboardButton(
	# 			text="📋 复制密文",
	# 			copy_text=CopyTextButton(text=encoded),
	# 		)
	# 	])
	# owner_user_id = int(state.get("owner_user_id", 0))
	# if owner_user_id in ENCODED_FORWARD_WHITELIST_USER_IDS:
	send_status = str(state.get("send_status", "idle"))
	revision = int(state.get("revision", 1))
	sent_revision = int(state.get("sent_revision", 0))
	if send_status == "sending":
		send_text = "⏳ 送出中"
	elif sent_revision == revision:
		send_text = "✅ 已送出"
	elif bool(state.get("send_confirm_pending", False)):
		send_text = "📤 确认送出"
	elif send_status == "failed":
		send_text = "⚠️ 送出失败，重试"
	else:
		send_text = "📤 送出"
	rows.append([
		InlineKeyboardButton(
			text=send_text,
			callback_data="enc:send:now",
		),
		InlineKeyboardButton(
			text="❌ 取消",
			callback_data="enc:cancel:now",
		),
	])
	return InlineKeyboardMarkup(inline_keyboard=rows)


def _build_token_and_encoded(state: dict[str, Any]) -> tuple[str, str, dict[str, Any]]:
	valid_until = _resolve_valid_until(str(state.get("valid_mode", "perm")))
	items = list(state.get("items", []))
	if not items:
		items = [{"file_id": str(state["file_id"]), "file_type": str(state["file_type"])}]
	token = UtfConverter.build_media_token(
		user_id=int(state["user_id"]),
		items=items,
		no_forward=bool(state.get("no_forward", False)),
		flash_seconds=int(state.get("flash_seconds", 0)),
		valid_until=valid_until,
		if_spoiler=bool(state.get("if_spoiler", False)),
		anonymous=bool(state.get("anonymous", True)),
	)
	encoded = UtfConverter.telegram_to_unicode_cjk(token)
	parsed = UtfConverter.parse_file_token(token)
	parsed["batch_content"] = str(state.get("batch_content", "") or "").strip()
	parsed["tag"] = ",".join(_ordered_tags(_normalize_tag_list(state.get("selected_tags", []))))
	return token, encoded, parsed


def _normalize_receiver_chat_id(
	receiver_id: int | str | None,
	*,
	default_chat_id: int | None = None,
) -> int | str:
	"""Normalize a Bot API chat target without guessing private-user IDs."""
	chat_id = default_chat_id if receiver_id is None else receiver_id
	if isinstance(chat_id, bool) or chat_id is None:
		raise ValueError("receiver_id is required")
	if isinstance(chat_id, int):
		if chat_id == 0:
			raise ValueError("receiver_id cannot be 0")
		return chat_id

	normalized = str(chat_id).strip()
	if not normalized:
		raise ValueError("receiver_id cannot be empty")
	if re.fullmatch(r"-?\d+", normalized):
		numeric_chat_id = int(normalized)
		if numeric_chat_id == 0:
			raise ValueError("receiver_id cannot be 0")
		return numeric_chat_id

	username = normalized.removeprefix("@").strip()
	if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]{4,31}", username):
		raise ValueError(
			"receiver_id must be a numeric chat_id or a valid public chat username"
		)
	return f"@{username}"



async def _send_media_with_bot(
	sending_bot, file_type, file_id, chat_id, no_forward, if_spoiler, *, caption: str | None = None,
) -> Message:
	file_type = TelegramFileId.sending_type(file_type, file_id)
	if file_type == "document":
		return await sending_bot.send_document(chat_id=chat_id, document=file_id, protect_content=no_forward, caption=caption)
	if file_type == "photo":
		async with ENCODED_FORWARD_SEND_LOCK:
			return await sending_bot.send_photo(
				chat_id=chat_id,
				photo=file_id,
				protect_content=no_forward,
				has_spoiler=if_spoiler,
				caption=caption,
			)
	if file_type == "video":
		async with ENCODED_FORWARD_SEND_LOCK:
			return await sending_bot.send_video(
				chat_id=chat_id,
				video=file_id,
				protect_content=no_forward,
				has_spoiler=if_spoiler,
				caption=caption,
			)
	if file_type == "audio":
		return await sending_bot.send_audio(chat_id=chat_id, audio=file_id, protect_content=no_forward, caption=caption)
	if file_type == "voice":
		return await sending_bot.send_voice(chat_id=chat_id, voice=file_id, protect_content=no_forward, caption=caption)
	if file_type == "animation":
		return await sending_bot.send_animation(
			chat_id=chat_id,
			animation=file_id,
			protect_content=no_forward,
			has_spoiler=if_spoiler,
			caption=caption,
		)
	if file_type == "sticker":
		return await sending_bot.send_sticker(chat_id=chat_id, sticker=file_id, protect_content=no_forward)

	raise ValueError(f"Unsupported file_type: {file_type}")


async def _ask_media_by_type(
	from_bot: Bot,
	receiver_id: int | str,
	data: dict[str, Any],
):
	result = False
	file_type = str(data["file_type"])
	file_id = str(data["file_id"])
	chat_id = _normalize_receiver_chat_id(receiver_id)
	# chat_id = 7485812665
	# file_id = "BAACAgUAAxkBAAINwmrlpgxDhMiacHKhRjYkpVcK4KLrAAKkAQACfieoVU45E5GMHULFPQQ"
	try:
		async with BACKUP_FORWARD_SEND_LOCK:

			file_unique_id = TelegramFileId.file_id_to_unique_id(file_id)
			x_man_reply = await _request_x_man(file_unique_id)
			return None

			# if file_type == "document":
			# 	result = await from_bot.send_document(chat_id=chat_id, document=file_id)
			# if file_type == "photo":

			# 	result = await from_bot.send_photo(
			# 		chat_id=chat_id,
			# 		photo=file_id
			# 	)
			# if file_type == "video":
			# 	result =  await from_bot.send_video(
			# 		chat_id=chat_id,
			# 		video=file_id
			# 	)
			# if file_type == "audio":
			# 	result = await from_bot.send_audio(chat_id=chat_id, audio=file_id)
			# if file_type == "voice":
			# 	result = await from_bot.send_voice(chat_id=chat_id, voice=file_id)
			# if file_type == "animation":
			# 	result = await from_bot.send_animation(
			# 		chat_id=chat_id,
			# 		animation=file_id,
			# 	)
			# if file_type == "sticker":
			# 	result =  await from_bot.send_sticker(chat_id=chat_id, sticker=file_id)
	except Exception as exc:

		# if "wrong file identifier" in str(exc):
		# 	print(f"❌ {exc} , 找 x_man",flush=True)
		# 	file_unique_id = TelegramFileId.file_id_to_unique_id(file_id)
		# 	x_man_reply = await _request_x_man(file_unique_id)
		# 	print(f"x_man_reply={x_man_reply}")
		# 	if x_man_reply == "na":
		# 		return False
		# 	else:
				
		# 		return True
				
		# else:
		# 	print(f"1326:{exc}",flush=True)
		print(f"1326:{exc}",flush=True)
		return False


	if result:
		# print(f"👉{result}")
		return True




def _album_kind(file_type: str) -> str | None:
	if file_type in {"photo", "video"}:
		return "visual"
	if file_type == "document":
		return "document"
	if file_type == "audio":
		return "audio"
	return None

def _build_input_media(item: dict[str, Any], if_spoiler: bool = False):
	file_id = str(item["file_id"])
	file_type = str(item["file_type"])

	if file_type == "photo":
		return InputMediaPhoto(media=file_id, has_spoiler=if_spoiler)
	if file_type == "video":
		return InputMediaVideo(media=file_id, has_spoiler=if_spoiler)
	if file_type == "document":
		return InputMediaDocument(media=file_id)
	if file_type == "audio":
		return InputMediaAudio(media=file_id)

	raise ValueError(f"Unsupported album type: {file_type}")


def _is_invalid_media_reference_error(exc: TelegramBadRequest) -> bool:
	error_text = " ".join(str(getattr(exc, "message", exc)).casefold().replace("_", " ").split())
	return any(marker in error_text for marker in (
		"media file invalid",
		"wrong file id",
		"invalid file id",
		"file id invalid",
		"file reference expired",
		"file reference invalid",
		"file is temporarily unavailable",
	))


async def _runway_messages(active_bot, timeout):
	"""Advance the shared cursor only through the updates this bot has consumed."""
	loop = asyncio.get_running_loop()
	deadline = loop.time() + timeout
	offset = getattr(active_bot, "_airport_update_offset", None)

	while True:
		remaining = deadline - loop.time()
		if remaining <= 0:
			raise TimeoutError
		poll_timeout = max(1, min(10, int(remaining)))
		updates = await asyncio.wait_for(
			active_bot.get_updates(
				offset=offset,
				timeout=poll_timeout,
				allowed_updates=["message"],
				request_timeout=poll_timeout + 5,
			),
			timeout=remaining,
		)
		for update in updates:
			offset = update.update_id + 1
			active_bot._airport_update_offset = offset
			if update.message is not None:
				yield update.message


async def _wait_for_x_man_reply_with_bot(
	active_bot: Bot,
	request_message_id: int,
	file_unique_id: str,
) -> str | None:
	"""Poll a dynamically selected bot until X_MAN replies to this request."""
	x_man_bot_id = int(SharedConfig.get("x_man_bot_id", 0) or 0)
	async for message in _runway_messages(active_bot, X_MAN_REPLY_TIMEOUT_SECONDS):
		if message is None or message.from_user is None:
			continue
		if int(message.from_user.id) != x_man_bot_id:
			continue
		replied_message = message.reply_to_message
		if replied_message is None or replied_message.message_id != request_message_id:
			continue
		replied_file_unique_id = str(
			replied_message.text or replied_message.caption or ""
		).strip()
		if replied_file_unique_id != file_unique_id:
			continue
		reply_file_id = _get_x_man_reply_file_id(message, file_unique_id)
		if reply_file_id is None:
			continue
		return reply_file_id if reply_file_id != "na" else None


async def _wait_for_userbot_media_with_bot(active_bot, file_unique_id, userbot_id, receipt_tag):
	async for message in _runway_messages(active_bot, BACKUP_MAN_REPLY_TIMEOUT_SECONDS):
		if not message.from_user or message.from_user.id != userbot_id or message.text != receipt_tag:
			continue
		media = message.reply_to_message
		if media and media.from_user and media.from_user.id == userbot_id:
			try:
				if _extract_media_unique_id(media) == file_unique_id:
					return _get_x_man_reply_file_id(media)
			except ValueError:
				continue


async def _request_x_man(
	file_unique_id: str,
	sending_bot: Bot | None = None,
) -> str | None:
	global X_MAN_PENDING_REPLY
	global X_MAN_PENDING_REQUEST_MESSAGE_ID, X_MAN_PENDING_FILE_UNIQUE_ID

	active_bot = sending_bot if sending_bot is not None else bot
	x_man_bot_id = int(SharedConfig.get("x_man_bot_id", 0) or 0)
	if x_man_bot_id <= 0:
		print("[X_MAN] x_man_bot_id is not configured", flush=True)
		return None

	async with X_MAN_REQUEST_LOCK:
		loop = asyncio.get_running_loop()
		pending_reply: asyncio.Future[str] = loop.create_future()
		X_MAN_PENDING_REPLY = pending_reply if active_bot is bot else None
		X_MAN_PENDING_FILE_UNIQUE_ID = file_unique_id
		try:
			request_message = await active_bot.send_message(x_man_bot_id, file_unique_id)
			X_MAN_PENDING_REQUEST_MESSAGE_ID = request_message.message_id
			try:
				if active_bot is bot:
					reply_file_id = await asyncio.wait_for(
						pending_reply,
						timeout=X_MAN_REPLY_TIMEOUT_SECONDS,
					)
				else:
					reply_file_id = await _wait_for_x_man_reply_with_bot(
						active_bot,
						request_message.message_id,
						file_unique_id,
					)
			except TimeoutError:
				print(
					f"[X_MAN] reply timed out for file_unique_id={file_unique_id}",
					flush=True,
				)
				return None
		except Exception as exc:
			print(f"[X_MAN] request failed: {exc}", flush=True)
			return None
		finally:
			if active_bot is not bot or X_MAN_PENDING_REPLY is pending_reply:
				X_MAN_PENDING_REPLY = None
				X_MAN_PENDING_REQUEST_MESSAGE_ID = None
				X_MAN_PENDING_FILE_UNIQUE_ID = None
		return reply_file_id if reply_file_id and reply_file_id != "na" else None


async def _forward_userbot_media(
	userbot, active_bot: Bot, file_unique_id: str, chat_id: int, message_id: int,
) -> str | None:
	global BACKUP_MAN_PENDING_REPLY
	global BACKUP_MAN_PENDING_FILE_UNIQUE_ID, BACKUP_MAN_PENDING_USERBOT_ID

	info = await active_bot.get_me()
	username = str(info.username or "").strip().lstrip("@")
	destination = f"@{username}" if username else int(info.id)
	userbot_id = int(userbot.user_id)
	pending_reply = None
	if active_bot is bot:
		pending_reply = asyncio.get_running_loop().create_future()
		BACKUP_MAN_PENDING_REPLY = pending_reply
		BACKUP_MAN_PENDING_FILE_UNIQUE_ID = file_unique_id
		BACKUP_MAN_PENDING_USERBOT_ID = userbot_id
	try:
		source_username = bot_name if int(chat_id) == bot.id else None
		receipt_tag = secrets.token_urlsafe(18) if pending_reply is None else None
		await userbot.forward_stored_message(
			chat_id, message_id, destination, source_username=source_username, receipt_tag=receipt_tag,
		)
		if pending_reply is None:
			file_id = await _wait_for_userbot_media_with_bot(active_bot, file_unique_id, userbot_id, receipt_tag)
		else:
			file_id = await asyncio.wait_for(pending_reply, timeout=BACKUP_MAN_REPLY_TIMEOUT_SECONDS)
		return file_id if file_id != "na" else None
	finally:
		if pending_reply is not None and BACKUP_MAN_PENDING_REPLY is pending_reply:
			BACKUP_MAN_PENDING_REPLY = None
			BACKUP_MAN_PENDING_FILE_UNIQUE_ID = None
			BACKUP_MAN_PENDING_USERBOT_ID = None


async def _request_stock_backup(userbot, job, report):
	"""Try the existing file reference with stock and confirm userbot receipt."""
	settings = _get_stock_bot_settings()
	token = settings.get("bot_token")
	if not isinstance(token, str) or not token.strip() or not job.get("file_id"):
		return None
	try:
		await report("📦 联系机库支援")
		async with SEND_BOT_CACHE.use(token.strip()) as stock_bot:
			uid = job["file_unique_id"]
			sticker_uid = uid if job["file_type"] == "sticker" else None
			async with userbot.observe_bot_upload(stock_bot.id, job["receipt_tag"], sticker_uid) as receipt:
				if not await received_media_store.begin_backup_send(job):
					return None
				message = await asyncio.wait_for(_send_media_with_bot(
					stock_bot, job["file_type"], job["file_id"], job["userbot_id"],
					False, False, caption=job["receipt_tag"],
				), timeout=30)
				if message is None or _extract_media_unique_id(message) != uid:
					return None
				try:
					return await asyncio.wait_for(asyncio.shield(receipt), BACKUP_MAN_REPLY_TIMEOUT_SECONDS)
				except TimeoutError:
					return await asyncio.wait_for(userbot.find_bot_upload(
						stock_bot.id, settings.get("bot_name"), job["receipt_tag"],
						sticker_uid, job.get("since") or job["first_attempt"],
					), timeout=10)
	except Exception as exc:
		print(f"[STOCK_BACKUP] request failed: {type(exc).__name__}", flush=True)
	return None


async def _upload_userbot_backup(userbot, job, report):
	"""Send one reserved upload and commit only a receipt from C."""
	uid = job["file_unique_id"]
	tag = job["receipt_tag"]
	sticker_uid = uid if job["file_type"] == "sticker" else None
	stock_location = None

	async def known_receipt():
		if receipt.done():
			return receipt.result()
		location = await received_media_store.get_backup_receipt(tag)
		return receipt.result() if receipt.done() else location

	async def reconcile():
		location = await known_receipt()
		if not location:
			try:
				location = await userbot.find_bot_upload(bot.id, bot_name, tag, sticker_uid, job["since"])
			except ValueError as exc:
				print(f"[USERBOT_BACKUP] cannot resolve previous upload: {exc}", flush=True)
		return location or await known_receipt()

	async def send(file_id):
		if await known_receipt() or not await received_media_store.begin_backup_send(job) or receipt.done():
			return
		message = await asyncio.wait_for(_send_media_with_bot(
			bot, job["file_type"], file_id, job["userbot_id"], False, False, caption=tag,
		), timeout=30)
		if message is None:
			raise TimeoutError("B did not receive an upload acknowledgement")
		if _extract_media_unique_id(message) != uid:
			raise ValueError("Uploaded media does not match the requested file_unique_id")

	async def send_from_b():
		nonlocal stock_location
		if job["file_id"]:
			try:
				await send(job["file_id"])
				return True
			except TelegramEntityTooLarge:
				pass
			except (TelegramNetworkError, TelegramServerError):
				raise
			except TelegramAPIError:
				pass
		if await known_receipt():
			return True
		await report("🗼 调度备用班机")
		stock_location = await _request_stock_backup(userbot, job, report)
		if stock_location or await known_receipt():
			return True
		await report("🛠 联系制造厂")
		replacement = await _request_x_man(uid, bot)
		if not replacement:
			return False
		await received_media_store.save_backup_file(tag, replacement)
		await send(replacement)
		return True

	async with userbot.observe_bot_upload(bot.id, tag, sticker_uid) as receipt:
		location = await reconcile() if job["first_attempt"] else await known_receipt()
		if not location and job.get("lookup_only"):
			return None
		if not location:
			try:
				if not await send_from_b():
					await received_media_store.release_rejected_backup(job)
					return None
			except (OSError, TelegramNetworkError, TelegramServerError):
				pass  # Telegram may already have accepted the upload.
			except TelegramAPIError:
				await received_media_store.release_rejected_backup(job)
				raise
			location = stock_location or await known_receipt()
			if not location:
				await report("📡 等待机库确认")
				try:
					location = await asyncio.wait_for(asyncio.shield(receipt), BACKUP_MAN_REPLY_TIMEOUT_SECONDS)
				except TimeoutError:
					location = await reconcile()
	if location:
		await received_media_store.complete_backup(job, *location)
	return location


async def _request_backup_man(
	item_data: dict, sending_bot: Bot | None = None, *,
	report_progress: Callable[[str], Awaitable[None]] | None = None,
	accept_file_id: Callable[[str], Awaitable[bool]] | None = None,
) -> str | None:
	async def report(stage):
		if report_progress is not None:
			await report_progress(stage)

	await report("🔎 调度停机坪班机")
	userbot = active_userbot
	if userbot is None or not userbot.user_id:
		return None
	file_id = str(item_data.get("file_id") or "")
	uid = str(item_data.get("file_unique_id") or "")
	if not uid:
		records = await received_media_store.get_by_file_id(file_id)
		uid = records[0]["file_unique_id"] if records else TelegramFileId.file_id_to_unique_id(file_id)
	active_bot = sending_bot if sending_bot is not None else bot
	locations = await received_media_store.get_backup_locations(uid, userbot.user_id)
	for chat_id, message_id in locations:
		await report("🔧 检查备用班机")
		try:
			candidate = await _forward_userbot_media(userbot, active_bot, uid, chat_id, message_id)
		except Exception as exc:
			print(f"[USERBOT_RECOVERY] copy {chat_id}/{message_id} unavailable: {exc}", flush=True)
			continue
		if candidate and (accept_file_id is None or await accept_file_id(candidate)):
			return candidate

	await report("🗼 申请塔台支援")
	job = await received_media_store.reserve_backup(
		bot.id, userbot.user_id, {**item_data, "file_unique_id": uid},
	)
	if job is None:
		return None
	delivery = item_data.get("_delivery")
	if delivery:
		item_data["_delivery_waiting"] = True
	location = await asyncio.wait_for(_upload_userbot_backup(userbot, job, report), timeout=180)
	if not location:
		return None
	await report("🛫 备用班机待起飞")
	candidate = await _forward_userbot_media(userbot, active_bot, uid, *location)
	if not candidate:
		return None
	if delivery and not await received_media_store.claim_delivery(delivery["id"]):
		return None
	accepted = accept_file_id is None or await accept_file_id(candidate)
	if delivery:
		await received_media_store.settle_delivery(delivery["id"], "sent" if accepted else "failed", "sending")
		if not accepted:
			item_data["_delivery_refunded"] = True
	return candidate if accepted else None


async def _resume_userbot_delivery(userbot, row):
	key = row["delivery_id"]
	status = row["status"]
	outcome = "failed"

	async def deliver(runway):
		nonlocal status, outcome
		candidate = await _forward_userbot_media(
			userbot, runway, row["file_unique_id"], row["chat_id"], row["message_id"],
		)
		if not candidate or not await received_media_store.claim_delivery(key):
			return
		status, outcome = "sending", "uncertain"
		try:
			message = await _send_media_with_bot(
				runway, row["file_type"], candidate, row["receiver_id"],
				bool(row["no_forward"]), bool(row["if_spoiler"]),
			)
		except (TelegramBadRequest, TelegramForbiddenError):
			outcome = "failed"
			return
		if message:
			outcome = "sent"
			if row["flash_seconds"]:
				asyncio.create_task(_delete_message_later(message, row["flash_seconds"]))

	try:
		if status == "sending":
			outcome = "uncertain"  # A previous worker may already have sent to E.
		elif row["chat_id"] is not None and row["deadline"] > int(app_now().timestamp()):
			if row["runway_id"] == bot.id:
				await deliver(bot)
			else:
				async with database_stores._database.transaction() as conn:
					user = await conn.fetchrow("SELECT bot_token FROM user_info WHERE user_id=$1", row["receiver_id"])
				token = str(user["bot_token"] or "").strip() if user else ""
				if token and token.partition(":")[0] == str(row["runway_id"]):
					async with SEND_BOT_CACHE.use(token) as runway:
						await deliver(runway)
	except Exception as exc:
		print(f"[USERBOT_DELIVERY] {key}: {exc}", flush=True)
	if await received_media_store.settle_delivery(key, outcome, status):
		text = {
			"sent": "✅ 等待恢复的资源已送达，使用原申请预留的飞行期限。",
			"failed": "⚠️ 资源未能送达(可能被电报完封了)，已退回本项飞行期限。",
			"uncertain": "⚠️ 跑道未能确认最终送达，已退回本项飞行期限。",
		}[outcome]
		await bot.send_message(row["receiver_id"], text)


async def _userbot_backup_worker(userbot):
	async def report(stage):
		print(f"[USERBOT_BACKUP] {stage}", flush=True)

	while True:
		job = None
		try:
			if userbot.user_id:
				async with BACKUP_FORWARD_SEND_LOCK:
					delivery = await received_media_store.next_delivery(bot.id, userbot.user_id)
					if delivery:
						await _resume_userbot_delivery(userbot, delivery)
					job = await received_media_store.reserve_backup(bot.id, userbot.user_id)
					if job:
						await asyncio.wait_for(_upload_userbot_backup(userbot, job, report), timeout=180)
		except Exception as exc:
			print(f"[USERBOT_BACKUP] pending upload: {exc}", flush=True)
		await asyncio.sleep(MEDIA_FORWARD_INTERVAL_SECONDS if job else 5)


class SendingBotUnavailableError(RuntimeError):
	"""The sending bot was confirmed deleted or restricted."""


async def _send_all_media(
	message: Message,
	data: dict[str, Any],
	receiver_id: int | str | None = None,
	bot_token: str | None = None,
) -> tuple[list[Message], list[dict[str, Any]], str]:
	async def send_with(active_bot: Bot) -> tuple[list[Message], list[dict[str, Any]], str]:
		sendingbot_username = ""
		if active_bot is bot:
			sendingbot_username = str(bot_name or "").strip().lstrip("@")
		if not sendingbot_username:
			active_bot_info = await active_bot.get_me()
			sendingbot_username = str(active_bot_info.username or "").strip().lstrip("@")
			userbot_client = getattr(active_userbot, "client", None)
			_sending_bot = None
			try:
				if sendingbot_username and userbot_client is not None and userbot_client.is_connected():
					async def lookup_sending_bot():
						if await userbot_client.is_user_authorized():
							return await userbot_client.get_entity(f"@{sendingbot_username}")
					_sending_bot = await asyncio.wait_for(lookup_sending_bot(), timeout=10)
			except Exception as exc:
				print(f"[TAKEOFF] bot status lookup failed: {type(exc).__name__}", flush=True)
			if _sending_bot is not None and (
				getattr(_sending_bot, "deleted", False) or getattr(_sending_bot, "restricted", False)
			):
				async with database_stores._database.transaction(write=True) as conn:
					await conn.execute("""
						UPDATE managed_bots SET bot_status = 'frozen', updated_at = $1
						WHERE bot_token = $2
					""", int(app_now().timestamp()), active_bot.token)

				try:
					bot_text = f"❗️ {sendingbot_username} 已经被冻结"
					await _telegram_call_with_retry(
						"send scheduled inactive cleanup status",
						lambda: ControlPanel(SharedConfig.get_all()).send(
							message_text=bot_text,
						),
					)
				except Exception as exc:
					print(f"[TAKEOFF] bot freeze notification failed: {exc}", flush=True)

				raise SendingBotUnavailableError(f"发送媒体的机器人不可用: @{sendingbot_username}")

		if not sendingbot_username:
			raise RuntimeError("发送媒体的机器人没有 username")

		try:
			sent_messages, skipped_items = await _send_all_media_with_bot(
				message,
				data,
				receiver_id,
				active_bot,
			)
			return sent_messages, skipped_items, sendingbot_username
		except Exception as exc:
			print(f"[TAKEOFF:1784] media delivery exception: {exc}", flush=True)
			raise

	token = str(bot_token or "").strip()
	if token and token != bot.token:
		async with SEND_BOT_CACHE.use(token) as sending_bot:
			return await send_with(sending_bot)
	return await send_with(bot)


async def _send_all_media_with_bot(
	message: Message,
	data: dict[str, Any],
	receiver_id: int | str | None,
	sending_bot: Bot,
) -> tuple[list[Message], list[dict[str, Any]]]:
	source_items = data.get("items") or [{
		"file_id": data.get("file_id") or "",
		"file_type": data["file_type"],
	}]
	items = [
		{**item, "file_type": TelegramFileId.sending_type(item["file_type"], item.get("file_id")), "_item_index": index}
		for index, item in enumerate(source_items, start=1)
	]

	no_forward = bool(data.get("no_forward", False))
	if_spoiler = bool(data.get("if_spoiler", False))
	sent_messages: list[Message] = []
	skipped_items: list[dict[str, Any]] = []
	pending_group: list[dict[str, Any]] = []
	pending_kind: str | None = None
	recovery_notice_sent = False
	recovery_notice: Message | None = None
	recovery_succeeded = 0
	recovery_failed = 0
	last_recovery_text = ""

	async def update_recovery_notice(stage: str, item_index: int | None = None) -> None:
		nonlocal last_recovery_text
		if recovery_notice is None:
			return
		current = f"第 {item_index}/{len(items)} 班：{stage}" if item_index else stage
		footer = "\n请勿重复申请" if item_index else ""
		icon = "⏳" if item_index else ("✅" if stage == "✅ 班机调度结束" and not recovery_failed else "⚠️")
		text = (
			f"{icon} 机场调度进度\n{current}\n"
			f"已恢复并送达：{recovery_succeeded} 班；暂未恢复：{recovery_failed} 班"
			f"{footer}"
		)
		if text == last_recovery_text:
			return
		try:
			await recovery_notice.edit_text(text)
			last_recovery_text = text
		except Exception as notice_exc:
			print(f"[MEDIA_SEND] recovery progress update failed: {notice_exc}", flush=True)

	async def send_item(item: dict[str, Any]) -> None:
		nonlocal recovery_notice_sent, recovery_notice, recovery_succeeded, recovery_failed
		item_data = {**data, **item}
		chat_id = _normalize_receiver_chat_id(
			receiver_id, default_chat_id=message.from_user.id if message.from_user else None,
		)

		async def deliver(file_id):
			try:
				sent = await _send_media_with_bot(
					sending_bot, str(item_data["file_type"]), file_id, chat_id,
					bool(item_data.get("no_forward", False)), bool(item_data.get("if_spoiler", False)),
				)
			except TelegramBadRequest as exc:
				print(f"2004:exc=>{exc}=>{file_id}",flush=True)
				if _is_invalid_media_reference_error(exc):
					return False
				raise
			if sent is None:
				raise RuntimeError("Telegram did not acknowledge media delivery")
			sent_messages.append(sent)
			return True

		if item_data.get("file_id") and await deliver(str(item_data["file_id"])):
			return
		if not recovery_notice_sent:
			recovery_notice_sent = True
			try:
				recovery_notice = await bot.send_message(
					chat_id=chat_id, text="🗼 塔台调度中",
				)
			except Exception as exc:
				print(f"[MEDIA_SEND] recovery notice failed: {exc}", flush=True)

		async def report_progress(stage):
			await update_recovery_notice(stage, int(item["_item_index"]))

		delivered = False
		try:
			if os.getenv("USERBOT_ENABLED", "false").strip().lower() in {"1", "true", "yes", "on"}:
				if data.get("_request_id"):
					item_data["_delivery"] = dict(
						id=f"{data['_request_id']}.{item['_item_index']}", receiver_id=chat_id,
						runway_id=sending_bot.id, deadline=data["_deadline"], minutes=MEDIA_VIEW_CONSUMPTION_MINUTES,
					)
				await report_progress("⏳ 等候塔台调度")
				async with BACKUP_FORWARD_SEND_LOCK:
					delivered = bool(await _request_backup_man(
						item_data, sending_bot, report_progress=report_progress, accept_file_id=deliver,
					))
			else:
				file_id = str(item_data.get("file_id") or "")
				uid = item_data.get("file_unique_id")
				if not uid:
					records = await received_media_store.get_by_file_id(file_id)
					uid = records[0]["file_unique_id"] if records else TelegramFileId.file_id_to_unique_id(file_id)
				await report_progress("⏳ 等候制造厂调度")
				async with BACKUP_FORWARD_SEND_LOCK:
					await report_progress("🛠 申请班机恢复")
					replacement = await _request_x_man(uid, sending_bot)
				if replacement:
					delivered = await deliver(replacement)
		except Exception as exc:
			print(f"[MEDIA_SEND] recovery failed for item {item['_item_index']}: {exc}", flush=True)
		if delivered:
			recovery_succeeded += 1
			await report_progress("✅ 班机已送达")
		elif item_data.get("_delivery_waiting"):
			skipped_items.append({**item, "_delivery_state": "refunded" if item_data.get("_delivery_refunded") else "waiting"})
			await report_progress("🎫 已退回飞行期限" if item_data.get("_delivery_refunded") else "📡 等待送达确认")
		else:
			skipped_items.append(item)
			recovery_failed += 1
			await report_progress("❌ 班机恢复失败")

	async def flush_group() -> None:
		nonlocal pending_group, pending_kind


		if not pending_group:
			return

		if len(pending_group) >= 2:
			media = [
				_build_input_media(item, if_spoiler=if_spoiler)
				for item in pending_group
			]

			try:
				async with ENCODED_FORWARD_SEND_LOCK:
					result = await sending_bot.send_media_group(
						chat_id=_normalize_receiver_chat_id(
							receiver_id,
							default_chat_id=(
								message.from_user.id if message.from_user else None
							),
						),
						media=media,
						protect_content=no_forward,
					)
			except TelegramBadRequest as exc:

				if "chat not found" in str(exc):
					sending_bot_info = await sending_bot.get_me()
					sending_bot_username = str(sending_bot_info.username or "")
					print(f"[MEDIA_SEND:1616] sending bot info: {sending_bot_username}", flush=True)
					raise RuntimeError(f"需要先启用跑道 @{sending_bot_username} (私信机器人)，启用后再重新传送起飞码给我")

				print(f"[MEDIA_SEND:1615] Sending Bot 傳送錯誤 : {exc}", flush=True)
				if not _is_invalid_media_reference_error(exc):
					raise
				print(
					"[MEDIA_SEND] album contains an invalid file_id; "
					"retrying items individually",
					flush=True,
				)
				for item in pending_group:
					await send_item(item)
			else:
				print(f"[MEDIA_SEND:1627] media group sent successfully: {result}", flush=True)
				sent_messages.extend(result)
				if len(result) < len(pending_group):
					skipped_items.extend(pending_group[len(result):])
		else:
			await send_item(pending_group[0])

		pending_group = []
		pending_kind = None

	delivery_finished = False
	try:
		for item in items:
			kind = _album_kind(str(item["file_type"])) if item.get("file_id") else None

			# 不支持相簿的类型
			if kind is None:
				await flush_group()
				await send_item(item)
				continue

			# 类型不兼容或者已经达到 10 个
			if pending_group and (
				kind != pending_kind
				or len(pending_group) >= 10
			):
				await flush_group()

			pending_kind = kind
			pending_group.append(item)

		await flush_group()
		delivery_finished = True
	except Exception as exc:
		if not sent_messages and not any(item.get("_delivery_state") for item in skipped_items):
			if "chat not found" in str(exc):
				info = await sending_bot.get_me()
				raise RuntimeError(f"需要先启用跑道 @{info.username} (私信机器人)，启用后再重新传送起飞码给我") from exc
			raise
		# Items are processed in order. Retain earlier acknowledgements on interruption.
		completed = len(sent_messages) + len(skipped_items)
		skipped_items.extend(items[completed:])
		print(f"[MEDIA_SEND] stopped after {len(sent_messages)} confirmed deliveries: {exc}", flush=True)
	finally:
		if recovery_notice_sent:
			await update_recovery_notice(
				"✅ 班机调度结束" if delivery_finished else "⚠️ 班机调度中断",
			)

	return sent_messages, skipped_items




async def _delete_message_later(sent_message: Message, delay_seconds: int) -> None:
	await asyncio.sleep(delay_seconds)
	try:
		await sent_message.delete()
	except Exception:
		# 可能因权限/消息状态无法删除，忽略即可
		pass


def _enqueue_media_forward(task: MediaForwardTask) -> None:
	if X_MAN_BOT_ID == 0 and not APRON_CHANNEL_IDS:
		return

	try:
		MEDIA_FORWARD_QUEUE.put_nowait(task)
		print(
			f"[MEDIA_FORWARD] queued file_unique_id={task.file_unique_id} "
			f"queue_size={MEDIA_FORWARD_QUEUE.qsize()}",
			flush=True,
		)
	except asyncio.QueueFull:
		print("[MEDIA_FORWARD] queue full, skipped", flush=True)


async def _forward_media_in_background(task: MediaForwardTask) -> None:
	seen_destination_ids: set[int] = set()

	remaining_apron_ids = list(APRON_CHANNEL_IDS)
	while remaining_apron_ids:
		selected_apron_id = secrets.choice(remaining_apron_ids)
		remaining_apron_ids.remove(selected_apron_id)
		seen_destination_ids.add(selected_apron_id)
		try:
			was_sent = await _send_media_forward_to_destination(
				task,
				"APRON_CHANNEL_ID",
				selected_apron_id,
			)
		finally:
			await asyncio.sleep(MEDIA_FORWARD_INTERVAL_SECONDS)
		if was_sent:
			break
		print(
			f"[MEDIA_FORWARD] apron {selected_apron_id} 发送失败，"
			"尝试下一个 apron",
			flush=True,
		)

	if X_MAN_BOT_ID == 0 or X_MAN_BOT_ID in seen_destination_ids:
		return
	try:
		# print("发送至 X-Man 机器人",flush=True)
		await _send_media_forward_to_destination(
			task,
			"X_MAN_BOT_ID",
			X_MAN_BOT_ID,
		)
	finally:
		await asyncio.sleep(MEDIA_FORWARD_INTERVAL_SECONDS)


	# print("准备发送至备用机器人",flush=True)
	# if BACKUP_BOT_NAME is None:
	# 	return
	# backup_bot_username = str(BACKUP_BOT_NAME).strip().lstrip("@")
	# # print(f"备用机器人名称: {backup_bot_username}",flush=True)
	# if not backup_bot_username:
	# 	return
	# try:
	# 	# print("发送至备用机器人")
	# 	await _send_media_forward_to_destination(
	# 		task,
	# 		"BACKUP_BOT_NAME",
	# 		f"@{backup_bot_username}",
	# 	)
	# finally:
	# 	await asyncio.sleep(MEDIA_FORWARD_INTERVAL_SECONDS)


async def _run_media_forward_operation(
	operation: Any,
	description: str,
	error_handler: Callable[[Exception], None] | None = None,
) -> Any | None:
	for attempt in range(1, MEDIA_FORWARD_MAX_ATTEMPTS + 1):
		try:
			result = await asyncio.wait_for(operation(), timeout=30)
		except TelegramRetryAfter as exc:
			wait_seconds = float(exc.retry_after) + 1.0
			print(
				f"[MEDIA_FORWARD] {description} 触发 Flood Control，"
				f"Telegram 要求等待 {wait_seconds:.1f} 秒 "
				f"({attempt}/{MEDIA_FORWARD_MAX_ATTEMPTS})",
				flush=True,
			)
			await asyncio.sleep(wait_seconds)
			if attempt >= MEDIA_FORWARD_MAX_ATTEMPTS:
				break
		except Exception as exc:
			print(f"[MEDIA_FORWARD] {description} 失败: {exc}", flush=True)
			if error_handler is not None:
				error_handler(exc)
			return None
		else:
			print(f"[MEDIA_FORWARD] {description} 成功", flush=True)
			return result

	print(
		f"[MEDIA_FORWARD] {description} 已达到最大重试次数",
		flush=True,
	)
	return None


def _is_invalid_apron_error(exc: Exception) -> bool:
	if isinstance(exc, (TelegramForbiddenError, TelegramNotFound)):
		return True
	if not isinstance(exc, TelegramBadRequest):
		return False
	error_text = str(exc).lower()
	return any(
		marker in error_text
		for marker in (
			"chat not found",
			"bot was kicked",
			"bot is not a member",
			"not enough rights",
			"chat_write_forbidden",
		)
	)


def _remove_invalid_apron_channel(chat_id: int, exc: Exception) -> None:
	if not _is_invalid_apron_error(exc):
		return
	try:
		APRON_CHANNEL_IDS.remove(chat_id)
	except ValueError:
		return
	print(
		f"[MEDIA_FORWARD] removed invalid apron {chat_id}: {exc}",
		flush=True,
	)


async def _send_file_id_with_backupbot(
	task: MediaForwardTask,
	*,
	file_id: str | None = None,
	file_type: str | None = None,
) -> Message | None:
	if not BACKUP_TOKEN or int(KEY_MAN_ID or 0) == 0:
		print(
			"[MEDIA_FORWARD] BACKUP_TOKEN or KEY_MAN_ID is not configured",
			flush=True,
		)
		return None

	media_file_id = file_id or task.file_id
	media_type = file_type or task.file_type
	backupbot = Bot(token=BACKUP_TOKEN)
	try:
		send_method = {
			"document": backupbot.send_document,
			"photo": backupbot.send_photo,
			"video": backupbot.send_video,
			"audio": backupbot.send_audio,
			"voice": backupbot.send_voice,
			"animation": backupbot.send_animation,
			"sticker": backupbot.send_sticker,
		}.get(media_type)
		if send_method is None:
			raise ValueError(f"Unsupported media type: {media_type}")
		media_argument = {
			"document": "document",
			"photo": "photo",
			"video": "video",
			"audio": "audio",
			"voice": "voice",
			"animation": "animation",
			"sticker": "sticker",
		}[media_type]
		return await send_method(
			chat_id=int(KEY_MAN_ID),
			**{media_argument: media_file_id},
		)
	except Exception as exc:
		print(f"[MEDIA_FORWARD] backupbot send failed: {exc}", flush=True)
		return None
	finally:
		await backupbot.session.close()


async def _send_forward_media_by_type(
	task: MediaForwardTask,
	destination_id: int | str,
) -> Message:
	chat_id = _normalize_receiver_chat_id(destination_id)
	send_method = {
		"document": bot.send_document,
		"photo": bot.send_photo,
		"video": bot.send_video,
		"audio": bot.send_audio,
		"voice": bot.send_voice,
		"animation": bot.send_animation,
		"sticker": bot.send_sticker,
	}.get(task.file_type)
	if send_method is None:
		raise ValueError(f"Unsupported media type: {task.file_type}")

	media_argument = {
		"document": "document",
		"photo": "photo",
		"video": "video",
		"audio": "audio",
		"voice": "voice",
		"animation": "animation",
		"sticker": "sticker",
	}[task.file_type]
	return await send_method(
		chat_id=chat_id,
		**{media_argument: task.file_id},
	)


async def _send_media_forward_to_destination(
	task: MediaForwardTask,
	destination_name: str,
	destination_id: int | str,
) -> bool:
	print(
		f"[MEDIA_FORWARD] 开始发送至 {destination_name}={destination_id}",
		flush=True,
	)
	sent_message = await _run_media_forward_operation(
		lambda: _send_forward_media_by_type(task, destination_id),
		f"原媒体发送至 {destination_name}",
		(
			lambda exc: _remove_invalid_apron_channel(destination_id, exc)
			if destination_name == "APRON_CHANNEL_ID"
			else None
		),
	)
	if sent_message is None:
		return False

	# print(f"sent_message={sent_message}", flush=True)

	if destination_name == "APRON_CHANNEL_ID":
		# print(task.file_id, flush=True)
		# print(f"sent_message={sent_message}", flush=True)
		delete_result = await _run_media_forward_operation(
			lambda: bot.delete_message(
				chat_id=destination_id,
				message_id=sent_message.message_id,
			),
			f"删除 apron {destination_id} 的临时媒体",
		)
		if delete_result is None:
			print(
				f"[MEDIA_FORWARD] 无法删除 apron {destination_id} "
				f"的临时媒体 message_id={sent_message.message_id}",
				flush=True,
			)
		# await _send_file_id_with_backupbot(task)

	if not task.thumb_bytes:
		return True

	# thumb_message = await _run_media_forward_operation(
	# 	lambda: bot.send_photo(
	# 		chat_id=destination_id,
	# 		photo=BufferedInputFile(
	# 			task.thumb_bytes or b"",
	# 			filename=f"{task.file_unique_id}.jpg",
	# 		),
	# 		caption=(
	# 			f"file_unique_id: <code>{escape(task.file_unique_id)}</code>\n"
	# 			f"thumb_phash: <code>{escape(task.thumb_phash or '')}</code>"
	# 		),
	# 		parse_mode="HTML"
	# 	),
	# 	f"缩略图发送至 {destination_name}",
	# )
	# if (
	# 	destination_name == "APRON_CHANNEL_ID"
	# 	and isinstance(thumb_message, Message)
	# 	and thumb_message.photo
	# ):
	# 	thumb_file_id = thumb_message.photo[-1].file_id
	# 	# print(thumb_file_id, flush=True)
	# 	await bot.delete_message(
	# 		chat_id=destination_id,
	# 		message_id=thumb_message.message_id,
	# 	)
	# 	await _send_file_id_with_backupbot(
	# 		task,
	# 		file_id=thumb_file_id,
	# 		file_type="photo",
	# 	)

	return True


async def _media_forward_worker() -> None:
	while True:
		task = await MEDIA_FORWARD_QUEUE.get()
		try:
			await _forward_media_in_background(task)
		except asyncio.CancelledError:
			raise
		except Exception as exc:
			print(
				f"[MEDIA_FORWARD] worker 处理任务失败 "
				f"(file_unique_id={task.file_unique_id}): {exc}",
				flush=True,
			)
		finally:
			MEDIA_FORWARD_QUEUE.task_done()


def _preview_cache_get(key: tuple[str, str]) -> bytes | None:
	content = PREVIEW_CACHE.get(key)
	if content is not None:
		PREVIEW_CACHE.move_to_end(key)
	return content


def _preview_cache_set(key: tuple[str, str], content: bytes) -> None:
	PREVIEW_CACHE[key] = content
	PREVIEW_CACHE.move_to_end(key)
	while len(PREVIEW_CACHE) > PREVIEW_CACHE_LIMIT:
		PREVIEW_CACHE.popitem(last=False)


def _get_play_icon(short_edge: int) -> Image.Image:
	wanted_size = max(48, min(128, short_edge // 4))
	size = min(PLAY_ICON_SIZES, key=lambda value: abs(value - wanted_size))
	return PLAY_ICON_CACHE[size]


def _format_preview_duration(seconds: int) -> str:
	total_seconds = max(0, int(seconds or 0))
	hours, remainder = divmod(total_seconds, 3600)
	minutes, seconds = divmod(remainder, 60)
	return f"{hours:02d}:{minutes:02d}:{seconds:02d}"


def _decorate_video_preview(image_bytes: bytes, duration: int) -> bytes:
	with Image.open(BytesIO(image_bytes)) as source:
		image = ImageOps.exif_transpose(source).convert("RGBA")
	if max(image.size) > 480:
		image.thumbnail((480, 480), Image.Resampling.BILINEAR)

	icon = _get_play_icon(min(image.size))
	position = ((image.width - icon.width) // 2, (image.height - icon.height) // 2)
	image.paste(icon, position, icon)

	if duration > 0:
		short_edge = min(image.size)
		font_size = max(11, min(16, short_edge // 28))
		font = ImageFont.load_default(size=font_size)
		duration_text = _format_preview_duration(duration)
		badge_layer = Image.new("RGBA", image.size, (0, 0, 0, 0))
		draw = ImageDraw.Draw(badge_layer)
		text_box = draw.textbbox((0, 0), duration_text, font=font)
		text_width = text_box[2] - text_box[0]
		text_height = text_box[3] - text_box[1]
		padding_x = max(4, font_size // 3)
		padding_y = 2
		margin = max(5, short_edge // 40)
		badge_width = text_width + padding_x * 2
		badge_height = text_height + padding_y * 2
		badge_left = image.width - margin - badge_width
		badge_top = image.height - margin - badge_height
		draw.rounded_rectangle(
			(
				badge_left,
				badge_top,
				badge_left + badge_width,
				badge_top + badge_height,
			),
			radius=max(2, badge_height // 4),
			fill=(0, 0, 0, 165),
		)
		draw.text(
			(
				badge_left + padding_x - text_box[0],
				badge_top + padding_y - text_box[1],
			),
			duration_text,
			font=font,
			fill=(255, 255, 255, 240),
		)
		image = Image.alpha_composite(image, badge_layer)

	output = BytesIO()
	image.convert("RGB").save(
		output,
		format="JPEG",
		quality=80,
		subsampling=2,
		optimize=False,
		progressive=False,
	)
	return output.getvalue()


'''
普通图片直接作为预览。
视频预览会在中央加播放按钮。
视频右下角会显示时长，例如 00:27:06。
下载或图片处理失败时，会使用一张 320×180 的浅灰色备用图。
处理结果会缓存在内存中，最多保存 500 张。
'''

def _process_preview_batch(
	jobs: list[tuple[tuple[str, str], bytes | None, bool, int]],
) -> dict[tuple[str, str], tuple[bytes, bool]]:
	processed: dict[tuple[str, str], tuple[bytes, bool]] = {}
	for cache_key, content, is_video, duration in jobs:
		if content is None:
			fallback = (
				_decorate_video_preview(FALLBACK_PREVIEW_BYTES, duration)
				if is_video
				else FALLBACK_PREVIEW_BYTES
			)
			processed[cache_key] = (fallback, False)
			continue

		if not is_video:
			if cache_key[1] == PREVIEW_STYLE_IMAGE_DOCUMENT:
				try:
					_, content = _process_thumbnail(content)
				except Exception as exc:
					print(f"[ENCODED_FORWARD] image document preview failed: {type(exc).__name__}", flush=True)
					processed[cache_key] = (FALLBACK_PREVIEW_BYTES, False)
					continue
			processed[cache_key] = (content, True)
			continue

		try:
			processed[cache_key] = (
				_decorate_video_preview(content, duration),
				True,
			)
		except Exception as exc:
			print(f"[ENCODED_FORWARD] video preview processing failed: {exc}", flush=True)
			processed[cache_key] = (
				_decorate_video_preview(FALLBACK_PREVIEW_BYTES, duration),
				False,
			)
	return processed





async def _download_preview(
	cache_key: tuple[str, str],
	item: dict[str, Any],
	*,
	recipient_chat_id: int | None = None,
) -> tuple[tuple[str, str], bytes | None]:
	try:
		async with PREVIEW_DOWNLOAD_LIMIT:
			buffer = BytesIO()
			await bot.download(item["file_id"], destination=buffer)
			return cache_key, buffer.getvalue()
	except Exception as exc:
		print(f"[ENCODED_FORWARD] preview download failed: {exc}", flush=True)
		# if (
		# 	 "wrong file_id" in str(exc).lower()
		# ):
		# 	# item_data = {"file_id":item["file_id"],"file_type":item["file_type"]}
		# 	sent2 = await _ask_media_by_type(
		# 		backup_bot,
		# 		bot_name,
		# 		item,
		# 	)
		# 	if sent2:
		# 		return await _download_preview(cache_key,item)

		# 	print(f"❌{file_id}")
			
		# 	result = await _send_preview_from_backup_bot(file_id, bot.id)
		# 	print(f"{result}")
		return cache_key, None


async def _prepare_batch_preview_payloads(
	items: list[dict[str, Any]],
	*,
	recipient_chat_id: int | None = None,
) -> list[tuple[bytes, str]]:
	preview_entries: list[tuple[tuple[str, str], str, bool]] = []
	download_requests: dict[tuple[str, str], str] = {}
	job_video_metadata: dict[tuple[str, str], tuple[bool, int]] = {}

	for index, item in enumerate(items):
		file_type = str(item.get("file_type", ""))
		preview_file_id = str(
			item.get("thumb_file_id", "")
			or item.get("preview_file_id", "")
		)
		if not preview_file_id:
			continue

		preview_unique_id = str(
			item.get("thumb_file_unique_id", "")
			or item.get("preview_unique_id", "")
			or item.get("file_unique_id", "")
			or item.get("file_id", index)
		)
		is_video = file_type == "video"
		duration = max(0, int(item.get("duration", 0) or 0)) if is_video else 0
		style = (
			f"{PREVIEW_STYLE_VIDEO}-d{duration}"
			if is_video
			else PREVIEW_STYLE_ORIGINAL
		)
		if file_type == "document" and preview_file_id == str(item.get("file_id", "")):
			style = PREVIEW_STYLE_IMAGE_DOCUMENT
		cache_key = (preview_unique_id, style)
		preview_entries.append((cache_key, f"preview_{index + 1}.jpg", file_type == "document"))
		job_video_metadata.setdefault(cache_key, (is_video, duration))
		if _preview_cache_get(cache_key) is None:
			download_requests.setdefault(cache_key, preview_file_id)

	downloaded = dict(await asyncio.gather(*[
		_download_preview(
			cache_key,
			{"file_id": file_id},
			recipient_chat_id=recipient_chat_id,
		)
		for cache_key, file_id in download_requests.items()
	])) if download_requests else {}
	jobs = [
		(cache_key, downloaded.get(cache_key), is_video, duration)
		for cache_key, (is_video, duration) in job_video_metadata.items()
		if _preview_cache_get(cache_key) is None
	]
	processed = await asyncio.to_thread(_process_preview_batch, jobs) if jobs else {}
	for cache_key, (content, cacheable) in processed.items():
		if cacheable:
			_preview_cache_set(cache_key, content)

	preview_payloads: list[tuple[bytes, str]] = []
	for cache_key, filename, is_document in preview_entries:
		content = _preview_cache_get(cache_key)
		if content is None and cache_key in processed:
			if is_document and not processed[cache_key][1]:
				continue
			content = processed[cache_key][0]
		if content is not None:
			preview_payloads.append((content, filename))
	return preview_payloads


async def _send_encoded_preview_message(
	batch_settings: dict[str, Any],
) -> Message:

	# print(f"batch_settings=>{batch_settings}")

	preview_payloads = list(batch_settings.get("preview_payloads", []))
	if not preview_payloads:
		raise ValueError("preview_payloads is required")

	display_text = str(batch_settings.get("display_text", ""))
	display_keyboard = batch_settings.get("display_keyboard")
	thread_id = batch_settings.get("thread_id")
	chat_id = int(batch_settings.get("chat_id", TERMINAL_CHANNEL_ID) or 0)
	if chat_id == 0:
		raise ValueError("chat_id is required")
	if_spoiler = bool(batch_settings.get("if_spoiler", False))
	batch_id = str(batch_settings.get("batch_id", "") or "").strip()
	user_id = int(batch_settings.get("user_id", 0) or 0)
	if not batch_id:
		raise ValueError("batch_id is required")
	if user_id <= 0:
		raise ValueError("user_id is required")
	caption = display_text if len(display_text) <= 1024 else None

	media = [
		InputMediaPhoto(
			media=BufferedInputFile(content, filename=filename),
			has_spoiler=if_spoiler,
		)
		for content, filename in preview_payloads
	]

	if len(media) == 1:
		content, filename = preview_payloads[0]
		photo_message = await _telegram_call_with_retry(
			"send preview photo",
			lambda: bot.send_photo(
				chat_id=chat_id,
				message_thread_id=thread_id,
				photo=BufferedInputFile(content, filename=filename),
				caption=caption,
				reply_markup=display_keyboard if caption else None,
				parse_mode="HTML" if caption else None,
				has_spoiler=if_spoiler,
			),
		)
		await batch_view_store.record(batch_id, user_id)
		if caption is not None:
			return photo_message
		return await _telegram_call_with_retry(
			"send encoded text",
			lambda: bot.send_message(
				chat_id=chat_id,
				message_thread_id=thread_id,
				text=display_text,
				reply_markup=display_keyboard,
				parse_mode="HTML",
			),
		)

	album = await _telegram_call_with_retry(
		"send preview album",
		lambda: bot.send_media_group(
			chat_id=chat_id,
			message_thread_id=thread_id,
			media=media,
		),
	)
	await batch_view_store.record(batch_id, user_id)
	return await _telegram_call_with_retry(
		"send encoded text",
		lambda: bot.send_message(
			chat_id=chat_id,
			message_thread_id=thread_id,
			text=display_text,
			reply_markup=display_keyboard,
			parse_mode="HTML",
			reply_to_message_id=album[-1].message_id,
		),
	)


async def _get_batch_preview_message_settings(
	batch_id: str,
) -> dict[str, Any]:
	normalized_batch_id = str(batch_id or "").strip()
	if not normalized_batch_id:
		raise ValueError("batch_id is required")

	# print(f"normalized_batch_id=>{normalized_batch_id}", flush=True)

	batch_record = await batch_store.get(normalized_batch_id)
	if not batch_record:
		raise ValueError("找不到此批次。")

	# print(f"batch_record=>{batch_record}", flush=True)

	items = await received_media_store.get_media_by_batch_id(normalized_batch_id)
	if not items:
		raise ValueError("找不到此批次的媒體。")

	# print(f"\n\n items=>{items}", flush=True)

	preview_payloads = await _prepare_batch_preview_payloads(items)
	if not preview_payloads:
		raise ValueError("此批次沒有可用的媒體縮圖。")

	# print(f"\n\n preview_payloads=>{preview_payloads}", flush=True)


	batch_content = str(batch_record.get("batch_content", "") or "").strip()
	token = UtfConverter.build_media_token(
		user_id=int(batch_record.get("uploader_user_id", 0) or 0),
		items=items,
		no_forward=bool(batch_record.get("no_forward", False)),
		flash_seconds=int(batch_record.get("flash_seconds", 0) or 0),
		valid_until=str(
			batch_record.get("valid_until", "99991231235959")
			or "99991231235959"
		),
		if_spoiler=bool(batch_record.get("if_spoiler", False)),
		anonymous=bool(batch_record.get("anonymous", True)),
	)
	encoded = UtfConverter.telegram_to_unicode_cjk(token)
	parsed = UtfConverter.parse_file_token(token)
	parsed["batch_content"] = batch_content
	parsed["tag"] = str(batch_record.get("tag", "") or "")

	return {
		"batch_id": normalized_batch_id,
		"thread_id": None,
		"preview_payloads": preview_payloads,
		"display_text": await _build_display(parsed, encoded),
		"display_keyboard": _build_keyboard(encoded=encoded),
		"if_spoiler": bool(batch_record.get("if_spoiler", False)),
	}


async def _forward_encoded_if_whitelisted(
	owner_user_id: int,
	batch_id: str,
	encoded: str,
	items: list[dict[str, Any]],
	batch_content: str = "",
	selected_tags: list[str] | None = None,
) -> dict:
	global DEFAULT_COVER_FILE_ID
	if TERMINAL_CHANNEL_ID == 0:
		return {"ok":False,"error_msg":"TERMINAL_CHANNEL_ID is 0"}

	batch_settings: dict[str, Any] = {}

	def success_result(published_message: Message, mode: str) -> dict[str, Any]:
		return {
			"ok": True,
			"mode": mode,
			"channel_chat_id": int(published_message.chat.id),
			"channel_message_id": int(published_message.message_id),
			"batch_settings": dict(batch_settings),
		}



	preview_show = True

	display_keyboard = None
	display_text = encoded
	try:
		token = UtfConverter.unicode_cjk_to_telegram(encoded)
		parsed = UtfConverter.parse_file_token(token)
		batch_settings = {
			"no_forward": bool(parsed.get("no_forward", False)),
			"if_spoiler": bool(parsed.get("if_spoiler", False)),
			"anonymous": bool(parsed.get("anonymous", True)),
			"flash_seconds": int(parsed.get("flash_seconds", 0) or 0),
			"valid_until": str(
				parsed.get("valid_until", "99991231235959")
				or "99991231235959"
			),
		}
		token_user_id = int(parsed.get("user_id", 0) or 0)
		if token_user_id and token_user_id != int(owner_user_id):
			print(
				f"[BATCH] uploader mismatch: owner={owner_user_id}, "
				f"token={token_user_id}",
				flush=True,
			)
		parsed["batch_content"] = str(batch_content or "").strip()
		parsed["tag"] = ",".join(_ordered_tags(_normalize_tag_list(selected_tags or [])))
		parsed['batch_id'] = batch_id

		parsed_items = list(parsed.get("items", []))
		if not parsed_items:
			raise ValueError("encoded 中没有媒体")
		display_text = await _build_display(parsed, encoded)
		display_keyboard = _build_keyboard(encoded=encoded)
		if_spoiler = bool(parsed.get("if_spoiler", False))

		flash_seconds = parsed.get("flash_seconds", 0)
		if flash_seconds >0:
			preview_show = False


		preview_payloads: list[tuple[bytes, str]] = []
		if preview_show:
			preview_entries: list[tuple[tuple[str, str], str, bool]] = []
			download_requests: dict[tuple[str, str], str] = {}
			job_video_metadata: dict[tuple[str, str], tuple[bool, int]] = {}
			source_items_by_file_id = {
				str(item.get("file_id", "")): item
				for item in items
				if item.get("file_id")
			}

			for index, parsed_item in enumerate(parsed_items):
				file_type = str(parsed_item.get("file_type", ""))
				preview_file_id = ""
				preview_unique_id = str(parsed_item.get("file_id", index))
				source_item = source_items_by_file_id.get(
					str(parsed_item.get("file_id", "")),
				)
				if source_item:
					preview_file_id = str(
						source_item.get("preview_file_id", "")
						or source_item.get("thumb_file_id", "")
					)
					preview_unique_id = str(
						source_item.get("preview_unique_id", "")
						or source_item.get("thumb_file_unique_id", "")
						or preview_unique_id
					)

				if file_type == "document" and not preview_file_id:
					continue

				is_video = file_type == "video"
				duration = (
					max(
						0,
						int(
							parsed_item.get("duration", 0)
							or (source_item or {}).get("duration", 0)
							or 0
						),
					)
					if is_video
					else 0
				)
				style = (
					f"{PREVIEW_STYLE_VIDEO}-d{duration}"
					if is_video
					else PREVIEW_STYLE_ORIGINAL
				)
				if file_type == "document" and preview_file_id == str((source_item or {}).get("file_id", "")):
					style = PREVIEW_STYLE_IMAGE_DOCUMENT
				cache_key = (preview_unique_id, style)
				preview_entries.append((cache_key, f"preview_{index + 1}.jpg", file_type == "document"))
				job_video_metadata.setdefault(cache_key, (is_video, duration))
				if _preview_cache_get(cache_key) is None and preview_file_id:
					download_requests.setdefault(cache_key, preview_file_id)

			downloaded = dict(await asyncio.gather(*[
				_download_preview(cache_key, {"file_id":file_id})
				for cache_key, file_id in download_requests.items()
			])) if download_requests else {}

			jobs = [
				(cache_key, downloaded.get(cache_key), is_video, duration)
				for cache_key, (is_video, duration) in job_video_metadata.items()
				if _preview_cache_get(cache_key) is None
			]

			processed = await asyncio.to_thread(_process_preview_batch, jobs) if jobs else {}
			for cache_key, (content, cacheable) in processed.items():
				if cacheable:
					_preview_cache_set(cache_key, content)

			for cache_key, filename, is_document in preview_entries:
				content = _preview_cache_get(cache_key)
				if content is None:
					if is_document and not processed[cache_key][1]:
						continue
					content = processed[cache_key][0]
				preview_payloads.append((content, filename))

		thread_id = TERMINAL_CHANNEL_THREAD_ID if TERMINAL_CHANNEL_THREAD_ID > 0 else None
		caption = display_text if len(display_text) <= 1024 else None

	except Exception as exc:
		print(f"2392:{exec}")
		return {"ok":False}
		

		
	try:


		terminal_id = SharedConfig.get("id")
		terminal_channels_dict = SharedConfig.get("terminal_channels")
		if not isinstance(terminal_channels_dict, dict):
			terminal_channels_dict = {}

		current_channel_error = None
		if preview_show and preview_payloads:
			published_message = None
			preview_batch_settings = {
				"batch_id": batch_id,
				"user_id": owner_user_id,
				"preview_payloads": preview_payloads,
				"display_text": display_text,
				"display_keyboard": display_keyboard,
				"chat_id": TERMINAL_CHANNEL_ID,
				"thread_id": thread_id,
				"if_spoiler": if_spoiler,
			}

			preview_batch_settings2 = preview_batch_settings.copy()

			for channel_config in terminal_channels_dict.values():
				if not isinstance(channel_config, dict):
					continue
				preview_batch_settings2["chat_id"] = channel_config.get("chat_id")
				# preview_batch_settings2["chat_id"] = TERMINAL_CHANNEL_ID

				# print(f"Sending preview to secondary channel: {preview_batch_settings2}", flush=True)
				try:
					if channel_config.get("title") == terminal_id:
						published_message = await _send_encoded_preview_message(preview_batch_settings2)
					else:
						await _send_encoded_金preview_message(preview_batch_settings2)
				except TelegramRetryAfter:
					raise
				except Exception as exc:
					if channel_config.get("title") == terminal_id:
						current_channel_error = exc
					print(f"Failed to send preview to channel {channel_config.get('chat_id')}: {exc}")

			if current_channel_error is not None:
				raise current_channel_error
			if published_message is None:
				raise RuntimeError("当前机场的预览消息未发送成功，请检查 terminal_channels 配置及频道权限")
			return success_result(published_message, "preview")
		elif preview_show:

			print(f"No preview payloads to show, sending text fallback", flush=True)


			fallback_message = None
			for channel_config in terminal_channels_dict.values():
				if not isinstance(channel_config, dict):
					continue
				chat_id = channel_config.get("chat_id")
				try:
					sent_message = await _telegram_call_with_retry(
						"send text fallback",
						lambda chat_id=chat_id: bot.send_message(
							chat_id=chat_id,
							message_thread_id=thread_id,
							text=display_text,
							parse_mode="HTML",
							reply_markup=display_keyboard,
						),
					)
					if channel_config.get("title") == terminal_id:
						fallback_message = sent_message
				except TelegramRetryAfter:
					raise
				except Exception as exc:
					if channel_config.get("title") == terminal_id:
						current_channel_error = exc
					print(f"Failed to send text fallback to channel {chat_id}: {exc}")

			if current_channel_error is not None:
				raise current_channel_error
			if fallback_message is None:
				raise RuntimeError("当前机场的文字消息未发送成功，请检查 terminal_channels 配置及频道权限")

			return success_result(fallback_message, "text_fallback")


		else:
			published_message = None
			for channel_config in terminal_channels_dict.values():
				if not isinstance(channel_config, dict):
					continue
				chat_id = channel_config.get("chat_id")
				try:
					photo = DEFAULT_COVER_FILE_ID
					if photo is None:
						photo = BufferedInputFile(_get_seline_image_bytes(), filename="seline.jpeg")
					sent_message = await _telegram_call_with_retry(
						"send default cover",
						lambda chat_id=chat_id, photo=photo: bot.send_photo(
							chat_id=chat_id,
							message_thread_id=thread_id,
							photo=photo,
							caption=caption,
							reply_markup=display_keyboard if caption else None,
							parse_mode="HTML" if caption else None,
						),
					)
					if sent_message.photo:
						DEFAULT_COVER_FILE_ID = sent_message.photo[-1].file_id
					if caption is None:
						sent_message = await _telegram_call_with_retry(
							"send encoded text",
							lambda chat_id=chat_id: bot.send_message(
								chat_id=chat_id,
								message_thread_id=thread_id,
								text=display_text,
								reply_markup=display_keyboard,
								parse_mode="HTML",
							),
						)
					if channel_config.get("title") == terminal_id:
						published_message = sent_message
				except TelegramRetryAfter:
					raise
				except Exception as exc:
					if channel_config.get("title") == terminal_id:
						current_channel_error = exc
					print(f"Failed to send default cover to channel {chat_id}: {exc}")
			if current_channel_error is not None:
				raise current_channel_error
			if published_message is None:
				raise RuntimeError("当前机场的默认封面未发送成功，请检查 terminal_channels 配置及频道权限")
			return success_result(published_message, "default_cover")
	except TelegramRetryAfter as exc:
		print(f"[ENCODED_FORWARD] rate limit retries exhausted: {exc}", flush=True)
		return {"ok": False, "reason": "rate_limited", "retry_after": exc.retry_after}
	except TelegramBadRequest as exc:
		if "CHAT_RESTRICTED" in str(exc):
			print(
				"[ENCODED_FORWARD] target chat forbids media",
				flush=True,
			)
			return {
				"ok": False,
				"reason": "chat_restricted",
				"failed_stage": "media",
			}
		raise
	except Exception as exc:
		print(f"[ENCODED_FORWARD] send failed: {exc}", flush=True)


		try:
			fallback_message = await _telegram_call_with_retry(
				"send encoded fallback text",
				lambda: bot.send_message(
					chat_id=TERMINAL_CHANNEL_ID,
					message_thread_id=TERMINAL_CHANNEL_THREAD_ID if TERMINAL_CHANNEL_THREAD_ID > 0 else None,
					text=display_text,
					reply_markup=display_keyboard,
					parse_mode="HTML",
				),
			)
			return success_result(fallback_message, "error_text_fallback")
		except Exception as fallback_exc:
			print(f"[ENCODED_FORWARD] text fallback failed: {fallback_exc}", flush=True)
		return {"ok":False}


async def _record_batch_channel_location(
	batch_id: str,
	channel_chat_id: int,
	channel_message_id: int,
	batch_content: str = "",
	tag: str = "",
	uploader_user_id: int = 0,
	batch_settings: dict[str, Any] | None = None,
) -> None:
	settings = dict(batch_settings or {})
	channel_key = (int(channel_chat_id), int(channel_message_id))
	async with BATCH_LOCATION_LOCK:
		await batch_store.upsert_channel_location(
			batch_id=batch_id,
			channel_chat_id=channel_key[0],
			channel_message_id=channel_key[1],
			batch_content=batch_content,
			tag=tag,
			uploader_user_id=int(uploader_user_id),
			no_forward=bool(settings.get("no_forward", False)),
			if_spoiler=bool(settings.get("if_spoiler", False)),
			anonymous=bool(settings.get("anonymous", True)),
			flash_seconds=int(settings.get("flash_seconds", 0) or 0),
			valid_until=str(
				settings.get("valid_until", "99991231235959")
				or "99991231235959"
			),
		)
		pending_discussion = PENDING_BATCH_DISCUSSION_LOCATIONS.pop(
			channel_key,
			None,
		)
		if pending_discussion:
			await batch_store.update_discussion_location(
				channel_key[0],
				channel_key[1],
				pending_discussion[0],
				pending_discussion[1],
			)


async def _notify_duty_free_new_batch(
	batch_id: str,
	batch_content: str,
	selected_tags: list[str] | None = None,
	*,
	uploader_user_id: int = 0,
) -> None:
	if shadow_bot is None:
		return
	normalized_batch_id = str(batch_id or "").strip()
	if AIRPORT_DUTY_FREE_GROUP_ID == 0:
		print(
			"[DUTY_FREE] AIRPORT_DUTY_FREE_GROUP_ID is 0, notification skipped",
			flush=True,
		)
		return
	if not normalized_batch_id:
		print("[DUTY_FREE] empty batch_id, notification skipped", flush=True)
		return

	tag_values = _ordered_tags(_normalize_tag_list(selected_tags or []))
	if tag_values:
		tag_text = f"\n🏷️ {' '.join(f'#{tag}' for tag in tag_values)}"
		tag_text = f"\n{tag_text}"
	else:
		tag_text = ""

	tower_bot_name = str(bot_name or "jczlp2bot").strip().lstrip("@")
	# new_flight_keyboard = InlineKeyboardMarkup(
	# 	inline_keyboard=[[
	# 		InlineKeyboardButton(
	# 			text="🛫 新航班",
	# 			url=(
	# 				f"https://t.me/{tower_bot_name}"
	# 				f"?start={normalized_batch_id}"
	# 			),
	# 		),

	# 	]],
	# )
	enc_code = f"{tower_bot_name}_{normalized_batch_id}"
	new_flight_keyboard = InlineKeyboardMarkup(
		inline_keyboard=[[
			InlineKeyboardButton(
				text="📋 复制",
				copy_text=CopyTextButton(text=enc_code),
			),
			InlineKeyboardButton(
				text="🛫 起飞",
				url=f"https://t.me/share/url?url={enc_code}",
			),
		]]
	)



	try:
		uploader_text = "未知上传者"
		if uploader_user_id:
			uploader_text = await FormatUtils.get_user_hyperlink(
				bot, {"id": uploader_user_id}, show_uid=False,
			)
		await _telegram_call_with_retry(
			"send new batch to airport duty free group",
			lambda: shadow_bot.send_message(
				chat_id=AIRPORT_DUTY_FREE_GROUP_ID,
				text=(
					f"{batch_content}{tag_text}\n\n"
					f"👤 上传者：{uploader_text}\n\n"
					f"<code>{tower_bot_name}_{escape(normalized_batch_id)}</code>"
				),
				parse_mode="HTML",
				reply_markup=new_flight_keyboard,
			),
		)
	except Exception as exc:
		print(
			f"[DUTY_FREE] new batch notification failed "
			f"(batch_id={normalized_batch_id}): {exc}",
			flush=True,
		)

	




async def _send_encoded_snapshot(
	state_key: tuple[int, int],
	revision: int,
	owner_user_id: int,
	batch_id: str,
	encoded: str,
	items: list[dict[str, Any]],
	batch_content: str,
	selected_tags: list[str] | None,
	is_first_send: bool,
) -> None:
	global _last_chat_restricted_admin_notice_at

	success = False
	accepted_count = 0
	forward_status: dict[str, Any] = {}
	try:
		forward_status = await _forward_encoded_if_whitelisted(
			owner_user_id,
			batch_id,
			encoded,
			items,
			batch_content,
			selected_tags=selected_tags,
		)
		success = bool(forward_status.get("ok", False))
	except Exception as exc:
		print(f"[ENCODED_FORWARD] background send failed: {exc}", flush=True)
		success = False
	if success:
		batch_saved = False
		try:
			await _record_batch_channel_location(
				batch_id=batch_id,
				channel_chat_id=int(forward_status["channel_chat_id"]),
				channel_message_id=int(forward_status["channel_message_id"]),
				batch_content=batch_content,
				tag=",".join(_ordered_tags(_normalize_tag_list(selected_tags or []))),
				uploader_user_id=owner_user_id,
				batch_settings=dict(forward_status.get("batch_settings", {})),
			)
			batch_saved = True
		except Exception as exc:
			print(f"[BATCH] channel location save failed: {exc}", flush=True)
		try:
			accepted_count = await received_media_store.accept_batch(
				[
					str(item.get("file_unique_id", ""))
					for item in items
				],
				batch_id,
			)
		except Exception as exc:
			print(f"[RECEIVED_MEDIA] accept failed: {exc}", flush=True)
		if accepted_count <= 0:
			print(
				f"[RECEIVED_MEDIA] no media accepted (batch_id={batch_id})",
				flush=True,
			)
		if batch_saved and accepted_count > 0 and is_first_send:
			await _notify_duty_free_new_batch(
				batch_id=batch_id,
				batch_content=batch_content,
				selected_tags=list(selected_tags or []),
				uploader_user_id=owner_user_id,
			)
	else:
		try:
			await received_media_store.release_pending_batch(batch_id)
		except Exception as exc:
			print(f"[RECEIVED_MEDIA] pending release failed: {exc}", flush=True)

		if (
			forward_status.get("ok") is False
			and forward_status.get("reason") == "chat_restricted"
		):
			now = monotonic()
			last_notice_at = _last_chat_restricted_admin_notice_at
			if (
				last_notice_at is None
				or now - last_notice_at >= CHAT_RESTRICTED_ADMIN_NOTICE_COOLDOWN_SECONDS
			):
				# 发送前先占用冷却窗口，避免多个后台任务同时重复告警。
				_last_chat_restricted_admin_notice_at = now
				try:
					await bot.send_message(
						chat_id=KEY_MAN_ID,
						text=(
							"⚠️ 群组已经失效，请尽快检查并重建。\n"
							f"群组 ID：{TERMINAL_CHANNEL_ID}"
						),
					)
				except Exception as exc:
					# 告警未送达时撤销冷却，让下一次失败可以重试通知。
					_last_chat_restricted_admin_notice_at = None
					print(
						f"[ENCODED_FORWARD] key man notification failed: {exc}",
						flush=True,
					)

			try:
				await bot.send_message(
					chat_id=owner_user_id,
					text="⚠️ 目前群组已经失效，需要等待重建，请稍后再试。",
				)
			except Exception as exc:
				print(
					f"[ENCODED_FORWARD] user notification failed: {exc}",
					flush=True,
				)
	state = ENCODER_UI_STATE.get(state_key)
	if not state:
		return

	current_revision = int(state.get("revision", 1))
	if success:
		# 先记录成功版本，奖励或通知异常时也不会让按钮卡在“送出中”。
		state["sent_revision"] = revision
		if is_first_send:
			try:
				now_timestamp = int(app_now().timestamp())
				previous_user_expire = await user_expire_cache.get(owner_user_id)
				previous_expire_timestamp = (
					previous_user_expire.expire_timestamp
					if previous_user_expire
					else 0
				)
				base_timestamp = max(now_timestamp, previous_expire_timestamp)
				requested_minutes = 0
				content_bonus_applied = False

				# if accepted_count <= 0:
				# 	return  # 实际代码中应继续更新 UI，而非直接退出函数

				if accepted_count > 0:
					for item in items:
						file_type = str(item.get("file_type", ""))
						if file_type == "photo":
							requested_minutes += PHOTO_UPLOAD_EXTEND_MINUTES
						elif file_type == "video":
							requested_minutes += VIDEO_UPLOAD_EXTEND_MINUTES
						else:
							requested_minutes += OTHERS_UPLOAD_EXTEND_MINUTES
					if len(str(batch_content or "").strip()) > 20:
						requested_minutes *= 2
						content_bonus_applied = True

				user_expire = await user_expire_cache.extend_minutes(
					owner_user_id,
					requested_minutes,
				)

				actual_added_minutes = max(
					0,
					(user_expire.expire_timestamp - base_timestamp) // 60,
				)
				remaining_minutes = max(
					0,
					(user_expire.expire_timestamp - now_timestamp) // 60,
				)
				actual_added_text = FormatUtils.minutes_to_day_hour(actual_added_minutes)[0]
				remaining_text, remaining_view_count = FormatUtils.minutes_to_day_hour(remaining_minutes)
				expire_text = FormatUtils.format_timestamp_utc8(user_expire.expire_timestamp)

				content_bonus_notice = (
					"✨ 内容介绍超过 20 字，本批奖励已翻倍。\n"
					if content_bonus_applied
					else ""
				)
				notify_text = (
					f"✅ 分享 {len(items)} 个资源成功，已为你延长 {actual_added_text} 的有效时间。\n"
					f"{content_bonus_notice}"
					f"🎫 飞行通行证到期时间为：{expire_text}。（相当于 {remaining_view_count} 个资源）\n\n"
					f"🎈 请注意，通行证有效时间上限为 {FormatUtils.minutes_to_day_hour(MAX_HP_CAPACITY_MINUTES)[0]}，超过上限的部分将不会延长。"
				)

				remembered_invite = PENDING_AIRPORT_JOIN_INVITES.get(owner_user_id)
				invite_keyboard = None
				if remembered_invite and remembered_invite[0]:
					invite_keyboard = InlineKeyboardMarkup(
						inline_keyboard=[[
							InlineKeyboardButton(
								text="进入飞机场",
								url=remembered_invite[0],
							),
						]],
					)

				await bot.send_message(
					chat_id=owner_user_id,
					text=notify_text,
					reply_markup=invite_keyboard,
				)

				print(
					f"[ENCODED_FORWARD] granted {actual_added_minutes}/{requested_minutes} "
					f"minutes to user {owner_user_id}",
					flush=True,
				)
			except Exception as exc:
				print(f"[ENCODED_FORWARD] membership reward failed: {exc}", flush=True)

	state["send_confirm_pending"] = False
	state["send_status"] = "idle" if success or current_revision != revision else "failed"

	current_encoded = str(state.get("encoded", ""))
	if not current_encoded:
		return
	try:
		await bot.edit_message_reply_markup(
			chat_id=state_key[0],
			message_id=state_key[1],
			reply_markup=await _build_controls_keyboard(state, current_encoded),
		)
	except Exception as exc:
		print(f"[ENCODED_FORWARD] status keyboard update failed: {exc}", flush=True)

	


async def _handle_send_encoded(
	callback: CallbackQuery,
	state_key: tuple[int, int],
	state: dict[str, Any],
) -> None:
	owner_user_id = int(state.get("owner_user_id", 0))
	is_first_send = int(state.get("sent_revision", 0)) == 0
	# if owner_user_id not in ENCODED_FORWARD_WHITELIST_USER_IDS:
	# 	await callback.answer("你没有送出权限", show_alert=True)
	# 	return

	revision = int(state.get("revision", 1))
	if str(state.get("send_status", "idle")) == "sending":
		await callback.answer("正在送出，请勿重复点击")
		return
	if int(state.get("sent_revision", 0)) == revision:
		await callback.answer("当前版本已经送出")
		return

	encoded_snapshot = str(state.get("encoded", ""))
	if not encoded_snapshot:
		await callback.answer("当前密文无效，请重新上传", show_alert=True)
		return
	await _wait_for_pending_thumbnails(list(state.get("items", [])))
	items_snapshot = [dict(item) for item in state.get("items", [])]
	batch_content_snapshot = str(state.get("batch_content", "") or "").strip()
	if not items_snapshot:
		await callback.answer("当前媒体列表为空", show_alert=True)
		return
	backup_enabled = os.getenv("USERBOT_ENABLED", "false").strip().lower() in {"1", "true", "yes", "on"}
	destination_id = getattr(active_userbot, "user_id", None)
	if backup_enabled and not destination_id:
		state["send_confirm_pending"] = True
		await callback.answer("停机坪尚未就绪，本批次尚未确认。请稍后再次确认送出。", show_alert=True)
		return
	batch_id = str(state.get("batch_id", "") or "").strip()
	if not batch_id:
		batch_id = secrets.token_urlsafe(12)
		state["batch_id"] = batch_id

	try:
		conflicts = await received_media_store.claim_batch(
			items_snapshot, owner_user_id, batch_id,
			backup_route=(bot.id, destination_id) if backup_enabled else None,
		)
	except Exception as exc:
		await callback.message.edit_reply_markup(
			reply_markup=await _build_controls_keyboard(state, encoded_snapshot),
		)
		await callback.answer(f"媒体确认失败：{exc}", show_alert=True)
		return
	if conflicts:
		await callback.message.edit_reply_markup(
			reply_markup=await _build_controls_keyboard(state, encoded_snapshot),
		)
		await callback.answer(
			"本批次包含已经送出或正在送出的媒体，请取消后重新上传。",
			show_alert=True,
		)
		return

	state["send_status"] = "sending"
	task = asyncio.create_task(
		_send_encoded_snapshot(
			state_key=state_key,
			revision=revision,
			owner_user_id=owner_user_id,
			batch_id=batch_id,
			encoded=encoded_snapshot,
			items=items_snapshot,
			batch_content=batch_content_snapshot,
			selected_tags=list(state.get("selected_tags", [])),
			is_first_send=is_first_send,
		)
	)
	ENCODED_SEND_TASKS.add(task)
	state["send_task"] = task

	def _clear_send_task(completed_task: asyncio.Task) -> None:
		ENCODED_SEND_TASKS.discard(completed_task)
		if state.get("send_task") is completed_task:
			state.pop("send_task", None)

	task.add_done_callback(_clear_send_task)
	try:
		await callback.answer("正在送出")
	except Exception as exc:
		print(f"[ENCODED_FORWARD] confirmation committed, callback reply failed: {exc}", flush=True)
	try:
		await callback.message.edit_reply_markup(
			reply_markup=await _build_controls_keyboard(state, encoded_snapshot),
		)
	except Exception as exc:
		print(f"[ENCODED_FORWARD] sending keyboard update failed: {exc}", flush=True)


async def _handle_cancel_encoded(
	callback: CallbackQuery,
	state_key: tuple[int, int],
	state: dict[str, Any],
) -> None:
	if str(state.get("send_status", "idle")) == "sending":
		await callback.answer("正在送出，暂时无法取消", show_alert=True)
		return

	was_sent = int(state.get("sent_revision", 0)) > 0

	ENCODER_UI_STATE.pop(state_key, None)
	ENCODER_CONTENT_INPUT_STATE.pop(
		(state_key[0], int(state.get("owner_user_id", 0))),
		None,
	)
	text = "✅ 配置已关闭，已经送出的资源不受影响。" if was_sent else "✅ 已取消，本批媒体未送出。"
	try:
		await callback.message.edit_text(text, reply_markup=None)
	except Exception as exc:
		print(f"[ENCODED_CANCEL] panel update failed: {exc}", flush=True)
		await callback.message.edit_reply_markup(reply_markup=None)
	await callback.answer("配置已关闭" if was_sent else "已取消")


def _upload_keyboard(*, processing: bool = False) -> InlineKeyboardMarkup:
	return InlineKeyboardMarkup(
		inline_keyboard=[
			[
				InlineKeyboardButton(
					text="⏳ 媒体处理中" if processing else "⚙️ 上传已完成，进入配置",
					callback_data="enc:nothing" if processing else "enc:upload:done",
				),
			],
			[
				InlineKeyboardButton(
					text="❌ 取消上传",
					callback_data="enc:upload:cancel",
				),
			],
		]
	)


async def _notify_media_limit(
	message: Message,
	text: str,
	show_cancel_upload: bool = False,
) -> None:
	"""Reply with an upload notice, optionally offering cancellation of this batch."""
	if not message.from_user:
		return
	key = (message.chat.id, message.from_user.id)
	now = asyncio.get_running_loop().time()
	if now - OVERFLOW_NOTICE_TIME.get(key, 0) < 5:
		return
	OVERFLOW_NOTICE_TIME[key] = now
	reply_markup = None
	if show_cancel_upload:
		reply_markup = InlineKeyboardMarkup(
			inline_keyboard=[
				[
					InlineKeyboardButton(
						text="❌ 取消上传",
						callback_data="enc:upload:cancel",
					),
				],
			]
		)
	notice = await message.reply(f"⚠️ {text}", reply_markup=reply_markup)
	if show_cancel_upload and (session := UPLOAD_SESSIONS.get(key)):
		session.setdefault("cancel_notice_message_ids", set()).add(notice.message_id)


async def _update_upload_panel(message: Message, session: dict[str, Any]) -> None:
	processed_count = len(session["items"])
	accepted_count = max(
		processed_count,
		int(session.get("accepted_count", processed_count)),
	)
	pending_count = max(0, accepted_count - processed_count)
	if pending_count:
		next_step_text = f"正在处理 {pending_count} 个媒体，请稍候。"
	elif accepted_count >= MAX_BATCH_MEDIA:
		next_step_text = "本批次已达上传上限，请点击“上传完成”进入编辑菜单。"
	else:
		next_step_text = "继续发送媒体，或点击“上传完成”进入编辑菜单。"
	text = (
		f"📥 已接收 {accepted_count} 个媒体 ( 不同系列请一定要分开传，每批次最多 {MAX_BATCH_MEDIA} 个 )\n\n"
		f"{next_step_text}"
	)
	panel_message_id = session.get("panel_message_id")
	if panel_message_id:
		await bot.edit_message_text(
			chat_id=message.chat.id,
			message_id=int(panel_message_id),
			text=text,
			reply_markup=_upload_keyboard(processing=pending_count > 0),
		)
		return

	panel = await message.reply(
		text,
		reply_markup=_upload_keyboard(processing=pending_count > 0),
	)
	session["panel_message_id"] = panel.message_id


async def _finish_upload(
	key: tuple[int, int],
	message: Message,
	session: dict[str, Any],
) -> None:
	items = list(session.get("items", []))
	if not items:
		raise ValueError("尚未收到媒体")

	video_durations = [
		int(item.get("duration", 0) or 0)
		for item in items
		if item.get("file_type") == "video"
	]
	default_tags = _ordered_tags(
		_normalize_tag_list(session.get("tag_dic", []))
	)

	state = {
		"owner_user_id": key[1],
		"user_id": key[1],
		"file_id": items[0]["file_id"],
		"file_type": items[0]["file_type"],
		"items": items,
		"no_forward": False,
		"anonymous": True,
		"if_spoiler": False,
		"flash_seconds": 0,
		"has_video": bool(video_durations),
		"video_flash_seconds": (max(video_durations) + 15) if video_durations else 60,
		"valid_mode": "perm",
		"revision": 1,
		"sent_revision": 0,
		"send_status": "idle",
		"send_confirm_pending": False,
		"batch_content": str(session.get("batch_content", "") or "").strip(),
		"editing_content": False,
		"selected_tags": default_tags,
		"tag_draft": list(default_tags),
	}
	token, encoded, parsed = _build_token_and_encoded(state)
	state["token"] = token
	state["encoded"] = encoded
	display_text = await _build_display(parsed, encoded)
	markup = await _build_controls_keyboard(state, encoded)
	panel_message_id = session.get("panel_message_id")

	if panel_message_id:
		await bot.edit_message_text(
			chat_id=key[0],
			message_id=int(panel_message_id),
			text=display_text,
			reply_markup=markup,
			parse_mode="HTML",
		)
	else:
		panel = await message.reply(display_text, reply_markup=markup, parse_mode="HTML")
		panel_message_id = panel.message_id

	ENCODER_UI_STATE[(key[0], int(panel_message_id))] = state
	if UPLOAD_SESSIONS.get(key) is session:
		UPLOAD_SESSIONS.pop(key, None)


async def _prepare_document_storyboard_preview(
	message: Message,
	item: dict[str, Any],
) -> tuple[str, bytes | None]:
	document = message.document
	if (item.get("file_type") != "document" or document is None
		or document.thumbnail is not None
		or (document.mime_type or "").lower().startswith("image/")):
		return "", None
	try:
		# enqueue_video filters video MIME types/extensions and checks service readiness.
		task = storyboard_integration.enqueue_video(
			message, bot=bot, telegram_call=_telegram_call_with_retry,
			file_unique_id=str(item["file_unique_id"]), first_frame_only=True,
			receipt_timeout=BACKUP_MAN_REPLY_TIMEOUT_SECONDS,
		)
		if task is None:
			return "", None
		preview = await asyncio.shield(task)
		if preview is None:
			return "", None
		preview_message = preview.message
		if preview_message is None:
			# Upload internally to obtain reusable photo IDs without replying to the user.
			userbot = storyboard_integration.userbot
			if userbot is None or not userbot.user_id:
				return "", None
			preview_message = await AirportBotApiSender(bot, _telegram_call_with_retry).send_storyboard_photo(
				bot_id=bot.id, chat_id=userbot.user_id, photo_path=preview.path,
				caption="storyboard:cover", as_jpeg=True,
			)
		if not preview_message.photo:
			return "", None
		photo = preview_message.photo[-1]
		# Reuse local output for pHash/forwarding, avoiding another Telegram download.
		thumb_phash, thumb_bytes = await asyncio.to_thread(
			lambda: _process_thumbnail(preview.path.read_bytes()),
		)
		item.update(
			thumb_file_id=photo.file_id, thumb_file_unique_id=photo.file_unique_id,
			preview_file_id=photo.file_id, preview_unique_id=photo.file_unique_id,
		)
		_preview_cache_set((photo.file_unique_id, PREVIEW_STYLE_ORIGINAL), thumb_bytes)
		return thumb_phash, thumb_bytes
	except Exception as exc:
		logging.getLogger(__name__).warning("Document storyboard preview failed: %s", type(exc).__name__)
		return "", None


async def _prepare_queued_media_thumbnail(
	item: dict[str, Any],
	forward_task: MediaForwardTask,
	thumb_file_id: str,
	*,
	message: Message | None = None,
) -> None:
	item_key = id(item)
	try:
		if not thumb_file_id and message is not None and item.get("file_type") == "document":
			thumb_phash, thumb_bytes = await _prepare_document_storyboard_preview(message, item)
		else:
			thumb_phash, thumb_bytes = await _prepare_thumbnail(thumb_file_id)
		item["thumb_phash"] = thumb_phash
		_enqueue_media_forward(MediaForwardTask(
			from_chat_id=forward_task.from_chat_id,
			message_id=forward_task.message_id,
			file_id=forward_task.file_id,
			file_type=forward_task.file_type,
			file_unique_id=forward_task.file_unique_id,
			thumb_bytes=thumb_bytes,
			thumb_phash=thumb_phash or None,
		))
	finally:
		current_task = PENDING_THUMBNAIL_TASKS.get(item_key)
		if current_task is asyncio.current_task():
			PENDING_THUMBNAIL_TASKS.pop(item_key, None)


async def _wait_for_pending_thumbnails(items: list[dict[str, Any]]) -> None:
	tasks = {
		task
		for item in items
		if (task := PENDING_THUMBNAIL_TASKS.get(id(item))) is not None
	}
	if tasks:
		await asyncio.gather(*tasks)


async def _process_queued_media(
	message: Message,
	expected_session: dict[str, Any],
) -> None:
	if not message.from_user:
		return
	key = (message.chat.id, message.from_user.id)
	lock = USER_MEDIA_LOCKS.setdefault(key, asyncio.Lock())

	async with lock:
		session = UPLOAD_SESSIONS.get(key)
		if session is not expected_session:
			return
		file_type, file_id = _extract_media_info(message)
		file_unique_id = _extract_media_unique_id(message)
		# 根据上传的媒体取得预览图的信息
		preview_info = _extract_preview_info(message, file_type, file_id)
		preview_info["thumb_phash"] = ""
		media_metadata = _extract_media_metadata(message, file_type)
		
		
		item = {
			"file_id": file_id,
			"file_unique_id": file_unique_id,
			"file_type": file_type,
			"source_chat_id": int(message.chat.id),
			"source_message_id": int(message.message_id),
			"has_protected_content": bool(message.has_protected_content),			
			**preview_info,
			**media_metadata,
		}
		session["items"].append(item)
		session["processed_count"] = int(session.get("processed_count", 0)) + 1

		await _update_upload_panel(message, session)

	forward_task = MediaForwardTask(
		from_chat_id=int(message.chat.id),
		message_id=int(message.message_id),
		file_id=file_id,
		file_type=file_type,
		file_unique_id=file_unique_id,
	)
	thumbnail_task = asyncio.create_task(_prepare_queued_media_thumbnail(
		item,
		forward_task,
		str(preview_info.get("thumb_file_id", "")),
		message=message,
	))
	PENDING_THUMBNAIL_TASKS[id(item)] = thumbnail_task


async def _media_worker(worker_id: int) -> None:
	while True:
		message, expected_session = await MEDIA_QUEUE.get()
		key = (
			(message.chat.id, message.from_user.id)
			if message.from_user
			else None
		)
		try:
			await _process_queued_media(message, expected_session)
		except asyncio.CancelledError:
			raise
		except Exception as exc:
			print(f"[MEDIA_WORKER {worker_id}] failed: {exc}", flush=True)
			if key:
				file_unique_id = ""
				try:
					file_unique_id = _extract_media_unique_id(message)
				except Exception:
					pass
				session = UPLOAD_SESSIONS.get(key)
				if session is not expected_session:
					session = None
				was_added = bool(session and any(
					str(item.get("file_unique_id", "")) == file_unique_id
					for item in session.get("items", [])
				))
				if file_unique_id and not was_added:
					if session:
						session.get("file_unique_ids", set()).discard(file_unique_id)
						session["accepted_count"] = max(
							int(session.get("processed_count", 0)),
							int(session.get("accepted_count", 0)) - 1,
						)
			await message.reply(f"❌ 处理媒体失败: {exc}")
		finally:
			if key:
				remaining = max(0, USER_MEDIA_PENDING.get(key, 1) - 1)
				if remaining:
					USER_MEDIA_PENDING[key] = remaining
				else:
					USER_MEDIA_PENDING.pop(key, None)
			MEDIA_QUEUE.task_done()


@dp.message(F.chat.type == "private", Command("me"))
async def cmd_me(message: Message) -> None:
	if not message.from_user:
		return

	now_timestamp = int(app_now().timestamp())
	user_expire = await user_expire_cache.get(int(message.from_user.id))
	if not user_expire or user_expire.expire_timestamp <= now_timestamp:
		await message.reply(
			"🎫 飞行通行证\n\n"
			"状态：目前没有有效的通行证\n"
			"你可以在指定群组发言或分享资源来增加有效时间。\n\n"
			"🎈 如果你发现你的通行证归零，那就是机器人重开机了，灯台是不备份数据的。"
		)
		return

	remaining_seconds = user_expire.expire_timestamp - now_timestamp
	remaining_minutes = remaining_seconds // 60
	available_view_count = remaining_minutes // MEDIA_VIEW_CONSUMPTION_MINUTES
	expire_text = FormatUtils.format_timestamp_utc8(user_expire.expire_timestamp)

	await message.reply(
		"🎫 飞行通行证\n\n"
		"状态：✅ 有效\n"
		f"剩余时间：{FormatUtils.format_duration(remaining_seconds)}\n"
		f"到期时间：{expire_text}\n"
		f"目前可请求：{available_view_count} 个资源"
	)


async def _build_hot_message() -> str:
	try:
		hot_batches = await batch_view_store.get_hot_batches(days=7, limit=30)
	except Exception as exc:  # pragma: no cover - defensive guard for legacy DBs
		print(f"_build_hot_message: failed to load hot batches: {exc}", flush=True)
		hot_batches = []
	if not hot_batches:
		return "🔥 近 7 天暂无热门资源。"

	lines = ["🔥 近 7 天热门资源 Top 30", ""]
	for index, (batch_id, batch_content, view_count) in enumerate(
		hot_batches,
		start=1,
	):
		content_text = str(batch_content or "")
		content = escape("".join(content_text.split())[:20] or "（无内容）")
		url = escape(
			f"https://t.me/{bot_name}?start={batch_id}",
			quote=True,
		)
		lines.append(
			f"🛫 {index}. <a href=\"{url}\">{content}</a> — {view_count} 次"
		)
	return "\n".join(lines)


@dp.message(F.chat.type == "private", Command("hotbar"))
async def cmd_hot(message: Message) -> None:
	await message.reply(await _build_hot_message(), parse_mode="HTML")


@dp.message(F.chat.type == "private", Command("donate"))
async def cmd_donate(message: Message) -> None:
	return
	text = (
		"<b>可用账号乐捐说明</b>\n\n"
		"由于「镇泰机场」的运行方式较为特殊，相关账号存在较高的限制、冻结或封禁风险，因此对于「Telegram 可用账号」有持续需求。\n\n"
		"为维持群组建设与正常运行，「镇泰机场」接受群友自愿捐赠「Telegram 可用账号」。\n\n"
		"账号一经捐赠并由群组接收后，<b>即不再退回</b>。请勿捐赠仍存有重要资料、联系人或其他个人用途的账号，并请在捐赠前确认能够接受账号可能遭到限制、封禁或永久失效的风险。\n\n"
		"捐赠后的账号仅会用于<b>新增及维护频道、群组、机器人与其他相关建设用途</b>，不会用于转售、出租、交易或任何其他营利行为。\n\n"
		"账号捐赠属于自愿且无偿的支持，<b>不代表因此取得管理权、决策权、特殊待遇或任何固定利益</b>，也不会因为曾经捐赠账号而取得干预群组建设与运营方向的权利。\n\n"
		"对于愿意协助群组建设的群友，群组通常会视实际情况给予适当感谢，例如<b>延长飞行通行证期限、提供入群资格</b>等；但感谢方式、内容与期限均不固定，也不构成捐赠的对价或任何形式的承诺。\n\n"
		"<b>捐账号是支持群组，不是购买权益；群组的感谢是心意，不是交易。</b>"
	)
	await message.reply(
		text,
		parse_mode="HTML",
		reply_markup=InlineKeyboardMarkup(
			inline_keyboard=[[
				InlineKeyboardButton(
					text="前往乐捐",
					url="https://t.me/ztTowerServiceBOT",
				),
			]],
		),
	)


@dp.message(F.chat.type == "private", Command("admin"))
async def cmd_admin(message: Message, command: CommandObject) -> None:
	if not UserManager._is_admin_message(message, ADMIN_USER_IDS):
		await message.reply("❌ 无效指令")
		return



	lines = [
		"🛠️ 管理员命令总览",
		"",
		"/me — 查看当前飞行通行证状态与剩余可请求数量",
		"/bonus [用户id] — 给指定用户发放飞行通证奖励",
		"/expire15 [用户id] — 直接设置指定用户 15 天通行证",
		"/ban [用户id|回复用户] [原因] — 封禁用户并从群组移除",
		"/unban [用户id] — 解除封禁",
		"/unbanleft — 解除所有因主动离开产生的黑名单并通知用户",
		"/baninfo [用户id] — 查看黑名单资料",
		"/banlist [页码] — 查看黑名单列表",
		"/inactive_candidate [页码] — 查看不活跃候选用户",
		"/inactive_cleanup — 清理长期不活跃用户",
		"/low_upload_cleanup — 移除上传批次少于 30 且通行证仍有效或过期不超过一天的用户",
		"/sync_group_members — 使用人型机器人将航站大厅成员同步到 user_expire",
		"/backup — 将 SQLite 数据库备份发送给指定管理员",
		"/clear_media — 备份数据库后清空 received_media 与 batch",
		"/restore — 回复 SQLite 备份文件以恢复数据库",
		"/reload — 执行共享配置重载",
		"/reload_config — 强制从远程重新载入共享配置",
		"/userinfo [用户id] — 查询用户时限及黑名单状态",
		"/invite — 建立单人邀请（需先满足飞机场成员资格与通行证条件）",
		"/rule — 查看机场规则与奖励机制",
		"/about / /airport_access_request — 进入机场入场说明与申请入口",
		"/start — 进入机场入口流程",
		"/check_group — 检查机器人各群组/频道的管理员权限",
		"/setup [link_key] [chat_id] — 设定 shared_invite_link 指定 link_key 的 chat_id（不存在则新增）",
		"/admin — 查看管理员命令说明",
		"/setup_tower — 设置塔台头像、显示名称与描述（仅限私聊）",
	]
	await message.reply("\n".join(lines))


@dp.message(F.chat.type == "private", Command("setup_tower"))
async def cmd_setup_tower(message: Message) -> None:
	if not UserManager._is_admin_message(message, ADMIN_USER_IDS):
		return
	if message.chat.type != "private":
		return
	avatar_path = Path(__file__).resolve().with_name("tower_avatar.jpg")
	if not avatar_path.is_file():
		await message.reply("❌ 找不到 tower_avatar.jpg，请将头像放在 main_airport.py 同一目录。")
		return
	description = "传入媒体增加飞行期限，传入飞行码(中文乱码)可获得起飞媒体"
	try:
		await bot.set_my_profile_photo(
			photo=InputProfilePhotoStatic(photo=FSInputFile(avatar_path)),
		)
		await bot.set_my_name(name="T塔台")
		await bot.set_my_description(description=description)
		await bot.set_my_short_description(short_description=description)
	except TelegramAPIError as exc:
		print(f"[SETUP_TOWER] profile update failed: {type(exc).__name__}", flush=True)
		await message.reply("❌ 塔台资料设置未全部完成，请稍后重新执行 /setup_tower。")
		return
	await message.reply("✅ 已更新塔台头像，显示名称设为「T塔台」，描述与简介已设置。")


@dp.message(F.chat.type == "private", Command("setup"))
async def cmd_setup_shared_invite_link(message: Message, command: CommandObject) -> None:
	if not UserManager._is_admin_message(message, ADMIN_USER_IDS):
		await message.reply("❌ 无效指令")
		return

	parts = (str(command.args or "").strip().split())
	if len(parts) != 2:
		await message.reply("用法：/setup [link_key] [chat_id]\n例如：/setup peach -1001234567890")
		return

	link_key, chat_id_text = parts
	try:
		chat_id = int(chat_id_text)
	except ValueError:
		await message.reply("❌ chat_id 必须为整数。")
		return

	try:
		record = await shared_invite_link_store.set_chat_id(link_key, chat_id)
	except Exception as exc:
		print(f"[SETUP_INVITE_LINK] failed: {exc}", flush=True)
		await message.reply("❌ 更新失败，请检查日志。")
		return

	await message.reply(
		f"✅ 已更新 shared_invite_link\n"
		f"link_key={record.link_key}\n"
		f"chat_id={record.chat_id}"
	)


@dp.message(F.chat.type == "private", Command("check_group"))
async def cmd_check_group(message: Message) -> None:
	if not UserManager._is_admin_message(message, ADMIN_USER_IDS):
		await message.reply("❌ 无效指令")
		return

	notice_text = await _check_bot_group_admin_permissions()
	await message.reply(notice_text or "✅ 群组管理员权限检查已完成，但没有发现异常。")


@dp.message(F.chat.type == "private", Command("check_group_admin_permissions"))
async def cmd_check_group_admin_permissions(message: Message) -> None:
	if not UserManager._is_admin_message(message, ADMIN_USER_IDS):
		await message.reply("❌ 无效指令")
		return

	notice_text = await _check_bot_group_admin_permissions()
	await message.reply(notice_text or "✅ 群组管理员权限检查已完成，但没有发现异常。")


@dp.message(F.chat.type == "private", Command("reload"))
@dp.message(F.chat.type == "private", Command("reload_config"))
async def cmd_reload_config(message: Message) -> None:
	if not UserManager._is_admin_message(message, ADMIN_USER_IDS):
		await message.reply("❌ 无效指令")
		return

	try:
		await asyncio.to_thread(SharedConfig.load, True)
	except Exception as exc:
		print(f"[SHARED_CONFIG] forced reload failed: {exc}", flush=True)
		await message.reply("❌ 共享配置重新载入失败，请查看运行日志。")
		return

	await reload_config()

	await message.reply("✅ 共享配置已强制重新载入。")


def _create_sqlite_backup(source_path: Path, destination_path: Path) -> None:
	source = sqlite3.connect(source_path)
	destination = sqlite3.connect(destination_path)
	try:
		with destination:
			source.backup(destination)
			check_result = destination.execute("PRAGMA quick_check").fetchone()
			if not check_result or str(check_result[0]).lower() != "ok":
				raise RuntimeError("SQLite backup integrity check failed")
	finally:
		destination.close()
		source.close()


def _clear_media_tables(database_path: Path) -> tuple[int, int]:
	connection = sqlite3.connect(database_path)
	connection.execute("PRAGMA busy_timeout=5000")
	try:
		connection.execute("BEGIN IMMEDIATE")
		received_media_count = int(
			connection.execute("SELECT COUNT(*) FROM received_media").fetchone()[0]
		)
		batch_count = int(
			connection.execute("SELECT COUNT(*) FROM batch").fetchone()[0]
		)
		connection.execute("DELETE FROM received_media")
		connection.execute("DELETE FROM batch")
		connection.commit()
		return received_media_count, batch_count
	except Exception:
		connection.rollback()
		raise
	finally:
		connection.close()


RESTORE_REQUIRED_SCHEMA = {
	"user_expire": {
		"user_id", "expire_timestamp", "update_timestamp", "group_message_timestamp",
	},
	"user_blacklist": {"user_id", "reason", "created_by", "created_at"},
	"received_media": {
		"file_unique_id", "file_id", "file_type", "first_user_id",
		"source_chat_id", "source_message_id", "status", "created_at",
		"accepted_at", "batch_id",
	},
	"batch": {
		"batch_id", "channel_chat_id", "channel_message_id",
		"discussion_chat_id", "discussion_message_id", "batch_content",
		"created_at", "updated_at",
	},
	"shared_invite_link": {
		"link_key", "chat_id", "invite_link", "name", "created_at", "validated_at",
	},
}


def _validate_restore_database(database_path: Path) -> dict[str, int]:
	connection = sqlite3.connect(f"file:{database_path}?mode=ro", uri=True)
	try:
		check_result = connection.execute("PRAGMA quick_check").fetchone()
		if not check_result or str(check_result[0]).lower() != "ok":
			raise ValueError("SQLite 完整性检查未通过")

		table_counts: dict[str, int] = {}
		for table_name, required_columns in RESTORE_REQUIRED_SCHEMA.items():
			table_exists = connection.execute(
				"SELECT 1 FROM sqlite_master WHERE type = 'table' AND name = ?",
				(table_name,),
			).fetchone()
			if not table_exists:
				raise ValueError(f"缺少必要数据表：{table_name}")

			columns = {
				str(row[1])
				for row in connection.execute(f'PRAGMA table_info("{table_name}")')
			}
			missing_columns = sorted(required_columns - columns)
			if missing_columns:
				raise ValueError(
					f"数据表 {table_name} 缺少字段：{', '.join(missing_columns)}"
				)
			table_counts[table_name] = int(
				connection.execute(f'SELECT COUNT(*) FROM "{table_name}"').fetchone()[0]
			)
		return table_counts
	finally:
		connection.close()


def _restore_sqlite_database(source_path: Path, destination_path: Path) -> None:
	source = sqlite3.connect(f"file:{source_path}?mode=ro", uri=True)
	destination = sqlite3.connect(destination_path)
	try:
		source.backup(destination)
		check_result = destination.execute("PRAGMA quick_check").fetchone()
		if not check_result or str(check_result[0]).lower() != "ok":
			raise RuntimeError("恢复后的 SQLite 完整性检查未通过")
	finally:
		destination.close()
		source.close()


@dp.message(F.chat.type == "private", Command("bonus"))
async def cmd_bonus(message: Message, command: CommandObject) -> None:
	if not UserManager._is_admin_message(message, ADMIN_USER_IDS):
		await message.reply("❌ 无效指令")
		return

	if not message.from_user:
		return

	args = str(command.args or "").strip()

	if not args:
		target_user_id = int(message.from_user.id)
	else:
		target_user_id = ParseUtils._parse_positive_user_id(args)
		if target_user_id is None:
			await message.reply("用法：/bonus [用户id]")
			return



	bonus_minutes = MAX_HP_CAPACITY_MINUTES
	now_timestamp = int(app_now().timestamp())
	previous_user_expire = await user_expire_cache.get(target_user_id)
	previous_expire_timestamp = (
		previous_user_expire.expire_timestamp
		if previous_user_expire
		else 0
	)
	base_timestamp = max(now_timestamp, previous_expire_timestamp)

	user_expire = await user_expire_cache.extend_minutes(
		target_user_id,
		bonus_minutes,
		group_message_timestamp=now_timestamp,
	)
	actual_added_minutes = max(
		0,
		(user_expire.expire_timestamp - base_timestamp) // 60,
	)
	actual_added_text = FormatUtils.minutes_to_day_hour(actual_added_minutes)[0]
	remaining_minutes = max(
		0,
		(user_expire.expire_timestamp - now_timestamp) // 60,
	)
	remaining_text, remaining_view_count = FormatUtils.minutes_to_day_hour(remaining_minutes)
	expire_text = FormatUtils.format_timestamp_utc8(user_expire.expire_timestamp)

	await message.reply(
		"✅ 已发放飞行时限奖励\n"
		f"目标用户：{target_user_id}\n"
		f"本次增加：{actual_added_text}\n"
		f"到期时间：{expire_text}\n"
		f"目前可请求：{remaining_view_count} 个资源（约 {remaining_text}）"
	)


@dp.message(F.chat.type == "private", Command("expire15"))
async def cmd_expire15(message: Message, command: CommandObject) -> None:
	if not UserManager._is_admin_message(message, ADMIN_USER_IDS):
		await message.reply("❌ 无效指令")
		return

	if not message.from_user:
		return

	args = str(command.args or "").strip()
	if not args:
		target_user_id = int(message.from_user.id)
	else:
		target_user_id = ParseUtils._parse_positive_user_id(args)
		if target_user_id is None:
			await message.reply("用法：/expire15 [用户id]")
			return

	expire_timestamp = int((app_now() + timedelta(days=15)).timestamp())
	user_expire = await user_expire_cache.update(target_user_id, expire_timestamp)

	await message.reply(
		"✅ 已设置特权飞行通行证\n"
		f"目标用户：{target_user_id}\n"
		"有效期限：15 天\n"
		f"到期时间：{FormatUtils.format_timestamp_utc8(user_expire.expire_timestamp)}"
	)





def _format_blacklist_entry(entry: BlacklistEntry) -> str:
	text = (
		f"用户 ID：{entry.user_id}\n"
		f"封禁原因：{entry.reason}\n"
		f"操作管理员：{entry.created_by}\n"
		f"封禁时间：{FormatUtils.format_timestamp_utc8(entry.created_at)}"
	)
	if entry.expires_at > 0:
		text += f"\n到期时间：{FormatUtils.format_timestamp_utc8(entry.expires_at)}"
	else:
		text += "\n到期时间：永久"
	return text





@dp.message(F.chat.type == "private", Command("userinfo"))
async def cmd_userinfo(message: Message, command: CommandObject) -> None:
	if not UserManager._is_admin_message(message, ADMIN_USER_IDS):
		await message.reply("❌ 无效指令")
		return

	target_user_id = ParseUtils._parse_positive_user_id(str(command.args or ""))
	if target_user_id is None:
		await message.reply("用法：/userinfo [用户id]")
		return

	now_timestamp = int(app_now().timestamp())
	user_expire = await user_expire_cache.get(target_user_id)
	lines = [
		"👤 用户资料",
		f"用户 ID：{target_user_id}",
		f"📤 上传批次数：{await batch_store.count_by_uploader(target_user_id)}",
		"",
		"🎫 飞行通行证",
	]

	if user_expire is None:
		lines.extend([
			"状态：无通行证记录",
			"剩余时限：0 分钟",
		])
	else:
		remaining_seconds = user_expire.expire_timestamp - now_timestamp
		if remaining_seconds > 0:
			remaining_minutes = remaining_seconds // 60
			available_view_count = remaining_minutes // MEDIA_VIEW_CONSUMPTION_MINUTES
			lines.extend([
				"状态：✅ 有效",
				f"剩余时限：{FormatUtils.format_duration(remaining_seconds)}",
				f"目前可请求：{available_view_count} 个资源",
			])
		else:
			lines.extend([
				"状态：⌛ 已过期",
				f"已过期：{FormatUtils.format_duration(abs(remaining_seconds))}",
			])
		lines.extend([
			f"到期时间：{FormatUtils.format_timestamp_utc8(user_expire.expire_timestamp)}",
			f"资料更新时间：{FormatUtils.format_timestamp_utc8(user_expire.update_timestamp)}",
			(
				f"最近有效发言：{FormatUtils.format_timestamp_utc8(user_expire.group_message_timestamp)}"
				if user_expire.group_message_timestamp > 0
				else "最近有效发言：无记录"
			),
		])

	blacklist_entry = await blacklist_store.get(target_user_id)
	lines.extend(["", "🚫 黑名单"])
	if blacklist_entry is None:
		lines.append("状态：✅ 不在黑名单中")
	else:
		lines.extend([
			"状态：⛔ 已列入黑名单",
			f"封禁原因：{blacklist_entry.reason}",
			f"操作管理员：{blacklist_entry.created_by}",
			f"封禁时间：{FormatUtils.format_timestamp_utc8(blacklist_entry.created_at)}",
			(
				f"到期时间：{FormatUtils.format_timestamp_utc8(blacklist_entry.expires_at)}"
				if blacklist_entry.expires_at > 0
				else "到期时间：永久"
			),
		])

	await message.reply("\n".join(lines))


async def _resolve_bot_token() -> str:
	'''
	BOT_TOKEN 的读取顺序
	1. 环境变量 BOT_TOKEN
	2. 数据库 SELECT bot_id,bot_username,bot_token FROM managed_bots
			WHERE bot_group_id = TERMINAL_ID AND bot_status = 'used'
			ORDER BY created_at ASC, bot_id ASC
			LIMIT 1
	3. SharedConfig.my_bot_token
	'''



	global database_stores
	token = os.getenv("BOT_TOKEN", "").strip()
	if token:
		return token

	if str(TERMINAL_ID).strip():
		try:
			terminal_id = int(TERMINAL_ID)
			if database_stores is None:
				database_stores = await create_airport_stores(
					backend=os.getenv("DATABASE_BACKEND", "sqlite"),
					sqlite_path=user_expire_db_path,
					database_url=os.getenv("DATABASE_URL", ""),
				)
			async with database_stores._database.transaction() as conn:
				row = await conn.fetchrow("""
					SELECT bot_id, bot_username, bot_token FROM managed_bots
					WHERE bot_group_id = $1 AND bot_status = 'used'
					ORDER BY created_at ASC, bot_id ASC
					LIMIT 1
				""", terminal_id)
			if row:
				token = str(row["bot_token"] or "").strip()
				if token:
					return token
		except Exception as exc:
			print(f"⚠️ [BOT_TOKEN] 数据库查询失败：{type(exc).__name__}，尝试共享配置。", flush=True)

	token = str(SharedConfig.get("my_bot_token", "") or "").strip()
	if not token:
		raise RuntimeError("未找到机器人 Token：请配置 BOT_TOKEN、managed_bots 或 SharedConfig.my_bot_token")
	return token


async def _initialize_database() -> None:
	global database_stores, user_expire_cache, blacklist_store
	global batch_store, batch_view_store, received_media_store, shared_invite_link_store
	global user_manager, _ban_user, _unban_user
	global _remove_inactive_user_from_chat, _delete_inactive_user_data

	# Each deployed bot supplies its own DATABASE_URL.
	if database_stores is None:
		database_stores = await create_airport_stores(
			backend=os.getenv("DATABASE_BACKEND", "sqlite"),
			sqlite_path=user_expire_db_path,
			database_url=os.getenv("DATABASE_URL", ""),
		)
	user_expire_cache = database_stores.users
	blacklist_store = database_stores.blacklist
	batch_store = database_stores.batches
	batch_view_store = database_stores.batch_views
	received_media_store = database_stores.received_media
	shared_invite_link_store = database_stores.shared_invite_links
	user_manager = AsyncUserManager(
		stores=database_stores,
		bot=bot,
		telegram_call=_telegram_call_with_retry,
		lobby_group_id=AIRPORT_LOBBY_GROUP_ID,
		terminal_channel_id=TERMINAL_CHANNEL_ID,
		duty_free_group_id=AIRPORT_DUTY_FREE_GROUP_ID,
		flight_board_channel_id=AIRPORT_FLIGHT_BOARD_CHANNEL_ID,
		user_state_stores=(
			PENDING_AIRPORT_JOIN_INVITES,
			AIRPORT_QUIZ_PROGRESS,
			AIRPORT_QUIZ_RETRY_AT,
			AIRPORT_QUIZ_PASSED_UNTIL,
		),
	)
	_ban_user = user_manager.ban_user
	_unban_user = user_manager.unban_user
	_remove_inactive_user_from_chat = user_manager.remove_inactive_user_from_chat
	_delete_inactive_user_data = user_manager.delete_inactive_user_data
	database_admin_commands.database_stores = database_stores
	print(f"💼 [DATABASE] backend={database_stores.backend}", flush=True)


_is_current_chat_member = UserManager.is_current_chat_member


@dp.message(Command("ban"))
async def cmd_ban(message: Message, command: CommandObject) -> None:
	if not UserManager._is_admin_message(message, ADMIN_USER_IDS):
		return

	args = str(command.args or "").strip()
	parts = args.split(maxsplit=1)
	explicit_user_id = ParseUtils._parse_positive_user_id(parts[0]) if parts else None

	if explicit_user_id is not None:
		target_user_id = explicit_user_id
		reason = parts[1].strip() if len(parts) > 1 else ""
	else:
		replied_user = (
			message.reply_to_message.from_user
			if message.reply_to_message
			else None
		)
		target_user_id = int(replied_user.id) if replied_user else 0
		reason = args

	if target_user_id <= 0 or not reason:
		await message.reply(
			"用法：/ban [用户id] [原因]\n"
			"或回复用户消息：/ban [原因]"
		)
		return
	if target_user_id in ADMIN_USER_IDS:
		await message.reply("❌ 不能封禁管理员")
		return
	if len(reason) > 200:
		await message.reply("❌ 封禁原因不能超过 200 个字符")
		return

	entry, group_ban_error = await _ban_user(
		target_user_id,
		reason,
		int(message.from_user.id),
	)

	reply_text = f"✅ 已加入黑名单\n{_format_blacklist_entry(entry)}"
	if group_ban_error:
		reply_text += f"\n\n⚠️ 群组移除失败：{group_ban_error}"
	else:
		reply_text += "\n\n✅ 已从群组移除并禁止重新加入"
	await message.reply(reply_text)


@dp.message(Command("unban"))
async def cmd_unban(message: Message, command: CommandObject) -> None:
	if not UserManager._is_admin_message(message, ADMIN_USER_IDS):
		return

	target_user_id = ParseUtils._parse_positive_user_id(str(command.args or ""))
	if target_user_id is None:
		await message.reply("用法：/unban [用户id]")
		return

	if not await blacklist_store.is_blocked(target_user_id):
		await message.reply(f"ℹ️ 用户不在黑名单中：{target_user_id}")
		return
	group_unban_error = await _unban_user(target_user_id)
	if group_unban_error:
		await message.reply(f"❌ 群组解除封禁失败：{group_unban_error}")
		

	await blacklist_store.unban(target_user_id)
	await message.reply(
		f"✅ 已从黑名单移除并解除群组封禁：{target_user_id}"
	)


@dp.message(Command("unbanleft"))
async def cmd_unban_voluntary_leavers(message: Message) -> None:
	if not UserManager._is_admin_message(message, ADMIN_USER_IDS):
		return

	entries = await blacklist_store.list_by_reason_prefix("主动离开")
	if not entries:
		await message.reply("ℹ️ 没有因主动离开而仍在黑名单中的用户")
		return

	status_message = await message.reply(
		f"⏳ 正在解除因主动离开产生的黑名单，共 {len(entries)} 人……"
	)
	unbanned_user_ids: list[int] = []
	failed_user_ids: list[int] = []
	notice_failed_user_ids: list[int] = []

	for entry in entries:
		user_id = entry.user_id
		group_unban_error = await _unban_user(user_id)
		if group_unban_error:
			failed_user_ids.append(user_id)
			continue

		await blacklist_store.unban(user_id)
		unbanned_user_ids.append(user_id)
		try:
			await bot.send_message(
				chat_id=user_id,
				text=(
					"✅ 已解除拉黑\n\n"
					"你因主动离开群组产生的黑名单记录已解除，"
					"现在可以重新申请加入。"
				),
			)
		except Exception as exc:
			notice_failed_user_ids.append(user_id)
			print(
				f"[UNBAN_LEFT] notice failed for user {user_id}: {exc}",
				flush=True,
			)

	lines = [
		"✅ 主动离开黑名单批量解除完成",
		"",
		f"成功解除：{len(unbanned_user_ids)} 人",
		f"解除失败：{len(failed_user_ids)} 人",
		f"私信失败：{len(notice_failed_user_ids)} 人",
	]
	if failed_user_ids:
		lines.append(
			"解除失败用户：" + ", ".join(map(str, failed_user_ids[:30]))
		)
	if notice_failed_user_ids:
		lines.append(
			"私信失败用户：" + ", ".join(map(str, notice_failed_user_ids[:30]))
		)
	await status_message.edit_text("\n".join(lines))


@dp.message(Command("baninfo"))
async def cmd_baninfo(message: Message, command: CommandObject) -> None:
	if not UserManager._is_admin_message(message, ADMIN_USER_IDS):
		return

	target_user_id = ParseUtils._parse_positive_user_id(str(command.args or ""))
	if target_user_id is None:
		await message.reply("用法：/baninfo [用户id]")
		return

	entry = await blacklist_store.get(target_user_id)
	if not entry:
		await message.reply(f"ℹ️ 用户不在黑名单中：{target_user_id}")
		return
	await message.reply(f"🚫 黑名单资料\n{_format_blacklist_entry(entry)}")


@dp.message(Command("banlist"))
async def cmd_banlist(message: Message, command: CommandObject) -> None:
	if not UserManager._is_admin_message(message, ADMIN_USER_IDS):
		return

	page_text = str(command.args or "").strip()
	page = ParseUtils._parse_positive_user_id(page_text) if page_text else 1
	if page is None:
		await message.reply("用法：/banlist [页码]")
		return

	page_size = 10
	entries, total = await blacklist_store.list_page(page, page_size)
	if total == 0:
		await message.reply("黑名单目前为空")
		return

	total_pages = (total + page_size - 1) // page_size
	if page > total_pages:
		await message.reply(f"❌ 页码超出范围，共 {total_pages} 页")
		return

	lines = [f"🚫 黑名单（第 {page}/{total_pages} 页，共 {total} 人）"]
	for entry in entries:
		expiry_text = (
			FormatUtils.format_timestamp_utc8(entry.expires_at)
			if entry.expires_at > 0
			else "永久"
		)
		lines.append(
			f"{entry.user_id}｜{entry.reason}｜"
			f"{FormatUtils.format_timestamp_utc8(entry.created_at)}｜到期：{expiry_text}"
		)
	await message.reply("\n".join(lines))


def _inactive_cutoff_timestamp(now_timestamp: int | None = None) -> int:
	now_timestamp = now_timestamp or int(app_now().timestamp())
	return now_timestamp - INACTIVE_EXPIRE_DAYS * 24 * 60 * 60


async def _is_inactive_candidate(user_id: int, now_timestamp: int) -> bool:
	user_id = int(user_id)
	if user_id in ADMIN_USER_IDS or await blacklist_store.is_blocked(user_id):
		return False
	bot_user_id = int(getattr(bot, "id", 0) or 0)
	if bot_user_id and user_id == bot_user_id:
		return False
	userbot_user_id = int(
		getattr(active_userbot, "user_id", 0)
		or getattr(active_userbot, "account_user_id", 0)
		or 0
	)
	if userbot_user_id and user_id == userbot_user_id:
		return False
	user_expire = await user_expire_cache.get(user_id)
	return bool(
		user_expire
		and user_expire.expire_timestamp <= _inactive_cutoff_timestamp(now_timestamp)
	)


async def _get_inactive_candidates(
	now_timestamp: int, *, progress_message=None,
) -> list[tuple[int, UserExpire]]:
	last_progress_at = None

	async def report(text: str, *, force: bool = False) -> None:
		nonlocal last_progress_at
		now = asyncio.get_running_loop().time()
		if not force and last_progress_at is not None and now - last_progress_at < 2.0:
			return
		last_progress_at = now
		if progress_message is None:
			print(f"[INACTIVE_CANDIDATES] {text}", flush=True)
			return
		try:
			await progress_message.edit_text(text)
		except Exception as exc:
			print(f"[INACTIVE_CANDIDATES] progress update failed: {exc}", flush=True)

	await report("⏳ 正在读取用户资料，筛选不活跃用户…", force=True)
	try:
		users = await user_expire_cache.list_users()
		total = len(users)
		candidates = []
		await report(f"🔎 正在筛选不活跃用户\n进度：0/{total}\n已找到候选：0 人", force=True)
		for processed, (user_id, user_expire) in enumerate(users.items(), start=1):
			if await _is_inactive_candidate(user_id, now_timestamp):
				candidates.append((user_id, user_expire))
			await report(
				f"🔎 正在筛选不活跃用户\n进度：{processed}/{total}（{processed * 100 // total}%）\n"
				f"已找到候选：{len(candidates)} 人"
			)
	except Exception:
		await report("❌ 不活跃用户筛选失败，请稍后重试或检查服务日志。", force=True)
		raise
	await report(f"✅ 筛选完成\n已检查：{total}/{total}\n候选：{len(candidates)} 人", force=True)
	return sorted(
		candidates,
		key=lambda item: (item[1].expire_timestamp, item[0]),
	)


async def _get_low_upload_candidates(
	now_timestamp: int,
) -> list[tuple[int, UserExpire, int]]:
	expiry_cutoff = now_timestamp - 24 * 60 * 60
	bot_user_id = int(getattr(bot, "id", 0) or 0)
	candidates = []
	for user_id, user_expire in (await user_expire_cache.list_users()).items():
		if user_expire.expire_timestamp < expiry_cutoff:
			continue
		if user_id in ADMIN_USER_IDS or user_id == bot_user_id:
			continue
		if await blacklist_store.is_blocked(user_id):
			continue
		upload_count = await batch_store.count_by_uploader(user_id)
		if upload_count < LOW_UPLOAD_CLEANUP_LIMIT:
			candidates.append((user_id, user_expire, upload_count))
	return sorted(
		candidates,
		key=lambda item: (item[1].expire_timestamp, item[0]),
	)


def _chat_member_status_text(status: Any) -> str:
	status_name = str(getattr(status, "status", "unknown"))
	return {
		"creator": "群主",
		"administrator": "管理员",
		"member": "成员",
		"restricted": "受限成员" if getattr(status, "is_member", False) else "不在群内",
		"left": "不在群内",
		"kicked": "已封禁",
	}.get(status_name, status_name)


async def _lookup_inactive_chat_status(chat_id: int, user_id: int) -> str:
	if chat_id == 0:
		return "未配置"
	try:
		status = await _telegram_call_with_retry(
			f"lookup inactive member {user_id} in {chat_id}",
			lambda: bot.get_chat_member(chat_id=chat_id, user_id=user_id),
		)
		return _chat_member_status_text(status)
	except Exception as exc:
		error_text = str(exc).replace("\n", " ")
		return f"查询失败({error_text[:50]})"


@dp.message(Command("inactive_candidate"))
async def cmd_inactive_candidate(message: Message, command: CommandObject) -> None:
	if not UserManager._is_admin_message(message, ADMIN_USER_IDS):
		return

	page_text = str(command.args or "").strip()
	page = ParseUtils._parse_positive_user_id(page_text) if page_text else 1
	if page is None:
		await message.reply("用法：/inactive_candidate [页码]")
		return

	print(f"开始执行不活跃候选名单查询",flush=True)
	now_timestamp = int(app_now().timestamp())
	progress_message = await message.reply("⏳ 已开始查询不活跃候选名单…")
	candidates = await _get_inactive_candidates(now_timestamp, progress_message=progress_message)
	if not candidates:
		await progress_message.edit_text(
			f"目前没有通行证过期超过 {INACTIVE_EXPIRE_DAYS} 天的用户"
		)
		return

	total = len(candidates)
	total_pages = (total + INACTIVE_CANDIDATE_PAGE_SIZE - 1) // INACTIVE_CANDIDATE_PAGE_SIZE
	if page > total_pages:
		await progress_message.edit_text(f"❌ 页码超出范围，共 {total_pages} 页")
		return

	start = (page - 1) * INACTIVE_CANDIDATE_PAGE_SIZE
	page_candidates = candidates[start:start + INACTIVE_CANDIDATE_PAGE_SIZE]
	await progress_message.edit_text(f"⏳ 筛选完成，共 {total} 位候选；正在查询本页 {len(page_candidates)} 位用户的群成员状态…")
	lines = [
		f"🧹 不活跃候选名单（第 {page}/{total_pages} 页，共 {total} 人）",
		f"条件：通行证过期超过 {INACTIVE_EXPIRE_DAYS} 天",
	]
	for user_id, user_expire in page_candidates:
		airport_status = await _lookup_inactive_chat_status(
			TERMINAL_CHANNEL_ID,
			user_id,
		)
		lobby_status = await _lookup_inactive_chat_status(
			AIRPORT_LOBBY_GROUP_ID,
			user_id,
		)
		expired_days = max(
			0,
			(now_timestamp - user_expire.expire_timestamp) // (24 * 60 * 60),
		)
		lines.append(
			f"\n{user_id}｜过期 {expired_days} 天｜"
			f"{FormatUtils.format_timestamp_utc8(user_expire.expire_timestamp)}\n"
			f"飞机场：{airport_status}｜大厅：{lobby_status}"
		)
	await progress_message.edit_text("\n".join(lines))


@dp.message(Command("inactive_cleanup"))
async def cmd_inactive_cleanup(message: Message) -> None:
	if not UserManager._is_admin_message(message, ADMIN_USER_IDS):
		return
	await _execute_inactive_cleanup(message)


@dp.message(Command("sync_group_members"))
async def cmd_sync_group_members(message: Message) -> None:
	if not UserManager._is_admin_message(message, ADMIN_USER_IDS):
		return

	if AIRPORT_LOBBY_GROUP_ID == 0:
		await message.reply("❌ 航站大厅尚未配置，无法同步成员")
		return
	if active_userbot is None or not getattr(active_userbot, "user_id", None):
		await message.reply("❌ 人型机器人尚未连接，无法读取群成员")
		return
	if GROUP_MEMBER_SYNC_LOCK.locked():
		await message.reply("⏳ 群成员同步正在执行，请稍后再试")
		return

	async with GROUP_MEMBER_SYNC_LOCK:
		status_message = await message.reply("⏳ 正在确认人型机器人状态并读取航站大厅成员……")
		try:
			joined_lobby = await _ensure_userbot_in_lobby(active_userbot)
			member_ids = await active_userbot.get_group_member_ids(
				AIRPORT_LOBBY_GROUP_ID,
			)
			created, updated = await user_expire_cache.sync_members(
				member_ids,
				int(app_now().timestamp()),
			)
		except asyncio.CancelledError:
			raise
		except Exception as exc:
			print(
				f"[GROUP_MEMBER_SYNC] chat_id={AIRPORT_LOBBY_GROUP_ID} failed: {exc}",
				flush=True,
			)
			await status_message.edit_text(
				f"❌ 群成员同步失败：{type(exc).__name__}: {exc}"
			)
			return

		await status_message.edit_text(
			"✅ 航站大厅成员同步完成\n\n"
			f"人型机器人：{'已通过临时邀请加入大厅' if joined_lobby else '原本已在大厅'}\n"
			f"读取有效成员：{len(member_ids)} 人\n"
			f"新增记录：{created} 人\n"
			f"更新记录：{updated} 人\n\n"
			"新增记录的 expire_timestamp 与 update_timestamp 已设为当前时间；"
			"既有记录保留 expire_timestamp，仅刷新 update_timestamp。"
		)


async def _ensure_userbot_in_lobby(userbot) -> bool:
	"""Ensure the user account is in the lobby; return whether it joined now."""
	userbot_id = int(getattr(userbot, "user_id", 0) or 0)
	if userbot_id <= 0:
		raise RuntimeError("人型机器人尚未连接")

	member = await bot.get_chat_member(
		chat_id=AIRPORT_LOBBY_GROUP_ID,
		user_id=userbot_id,
	)
	if _is_current_chat_member(member):
		return False

	invite = await bot.create_chat_invite_link(
		chat_id=AIRPORT_LOBBY_GROUP_ID,
		name=f"userbot-sync-{userbot_id}",
		expire_date=app_now() + timedelta(minutes=10),
		member_limit=1,
		creates_join_request=False,
	)
	invite_link = str(invite.invite_link)
	try:
		await userbot.join_chat(invite_link)
	finally:
		try:
			await bot.revoke_chat_invite_link(
				chat_id=AIRPORT_LOBBY_GROUP_ID,
				invite_link=invite_link,
			)
		except Exception as exc:
			print(
				f"[GROUP_MEMBER_SYNC] temporary invite revoke failed: {exc}",
				flush=True,
			)
	return True


@dp.message(Command("low_upload_cleanup"))
async def cmd_low_upload_cleanup(message: Message) -> None:
	if not UserManager._is_admin_message(message, ADMIN_USER_IDS):
		return
	await _execute_low_upload_cleanup(message)


async def _execute_low_upload_cleanup(message: Message) -> bool:
	if INACTIVE_CLEANUP_LOCK.locked():
		await message.reply("⏳ 用户清理正在执行，本次任务不重复执行")
		return False
	if TERMINAL_CHANNEL_ID == 0 or AIRPORT_LOBBY_GROUP_ID == 0:
		await message.reply("❌ 飞机场或航站大厅尚未配置，无法执行清理")
		return False

	async with INACTIVE_CLEANUP_LOCK:
		now_timestamp = int(app_now().timestamp())
		print(f"[LOW_UPLOAD_CLEANUP] start at {now_timestamp}")
		candidates = await _get_low_upload_candidates(now_timestamp)
		if not candidates:
			await message.reply(
				f"目前没有通行证仍有效或过期不超过一天、且上传批次数少于 "
				f"{LOW_UPLOAD_CLEANUP_LIMIT} 的用户"
			)
			return True

		results = []
		for user_id, _, upload_count in candidates:
			check_timestamp = int(app_now().timestamp())
			user_expire = await user_expire_cache.get(user_id)
			if (
				user_id in ADMIN_USER_IDS
				or user_id == int(getattr(bot, "id", 0) or 0)
				or await blacklist_store.is_blocked(user_id)
				or user_expire is None
				or user_expire.expire_timestamp < check_timestamp - 24 * 60 * 60
			):
				results.append((user_id, upload_count, "跳过（资格已变化）"))
				continue

			upload_count = await batch_store.count_by_uploader(user_id)
			if upload_count >= LOW_UPLOAD_CLEANUP_LIMIT:
				print(f"[LOW_UPLOAD_CLEANUP] user {user_id} upload_count={upload_count} >= LOW_UPLOAD_CLEANUP_LIMIT")
				results.append((user_id, upload_count, "跳过（上传次数已达标）"))
				continue

			chat_results = []
			chat_checks = [
				(TERMINAL_CHANNEL_ID, "飞机场"),
				(AIRPORT_LOBBY_GROUP_ID, "航站大厅"),
			]
			if AIRPORT_DUTY_FREE_GROUP_ID != 0:
				chat_checks.append((AIRPORT_DUTY_FREE_GROUP_ID, "免税店"))

			for chat_id, chat_name in chat_checks:
				ok, result, participant_error = await _remove_inactive_user_from_chat(
					chat_id,
					user_id,
					chat_name,
				)
				chat_results.append((ok or participant_error, result))

			if not all(ok for ok, _ in chat_results):
				results.append((
					user_id,
					upload_count,
					"失败（" + "；".join(result for _, result in chat_results) + "）",
				))
				continue

			try:
				await _delete_inactive_user_data(user_id)
			except Exception as exc:
				results.append((user_id, upload_count, f"失败（资料删除：{exc}）"))
				continue

			results.append((user_id, upload_count, "已移除"))
			print(
				f"[LOW_UPLOAD_CLEANUP] removed user {user_id} "
				f"(batch_count={upload_count})",
				flush=True,
			)

		report_lines = [
			"🧹 低上传用户清理完成",
			"条件：通行证仍有效或过期不超过一天，上传批次数少于 "
			f"{LOW_UPLOAD_CLEANUP_LIMIT}",
			f"候选：{len(candidates)} 人",
			f"已移除：{sum(status == '已移除' for _, _, status in results)} 人",
			f"跳过/失败：{sum(status != '已移除' for _, _, status in results)} 人",
			"名单（用户 ID｜上传批次数｜结果）：",
		]
		report_lines.extend(
			f"{user_id}｜{upload_count}｜{status}"
			for user_id, upload_count, status in results
		)

		chunks = []
		current_lines = []
		current_length = 0
		for line in report_lines:
			line_length = len(line) + 1
			if current_lines and current_length + line_length > 3500:
				chunks.append("\n".join(current_lines))
				current_lines = []
				current_length = 0
			current_lines.append(line)
			current_length += line_length
		if current_lines:
			chunks.append("\n".join(current_lines))
		for chunk in chunks:
			await message.reply(chunk)
		return True


async def _execute_inactive_cleanup(message: Message | None = None) -> bool:
	async def notify(text: str):
		if message is not None:
			return await message.reply(text)
		try:
			return await _telegram_call_with_retry(
				"send scheduled inactive cleanup status",
				lambda: ControlPanel(SharedConfig.get_all()).send(
					message_text=text,
				),
			)
		except Exception as exc:
			print(f"[INACTIVE_CLEANUP] scheduled status failed: {exc}", flush=True)
			return None

	if INACTIVE_CLEANUP_LOCK.locked():
		await notify("⏳ 不活跃用户清理正在执行，本次任务不重复执行")
		return False
	if TERMINAL_CHANNEL_ID == 0 or AIRPORT_LOBBY_GROUP_ID == 0:
		await notify("❌ 飞机场或航站大厅尚未配置，无法执行清理")
		return False

	async with INACTIVE_CLEANUP_LOCK:
		now_timestamp = int(app_now().timestamp())
		scan_progress = await notify("⏳ 不活跃用户清理已开始，正在筛选候选名单…")
		candidates = await _get_inactive_candidates(now_timestamp, progress_message=scan_progress)
		if not candidates:
			await notify(
				f"目前没有通行证过期超过 {INACTIVE_EXPIRE_DAYS} 天的用户"
			)
			return True

		removed_user_ids: list[int] = []
		skipped_user_ids: list[int] = []
		failed_results: list[str] = []
		broadcast_failed_results: list[str] = []
		participant_record_deleted_user_ids: list[int] = []
		progress_message = await notify(
			f"🧹 不活跃用户清理进行中\n\n"
			f"进度：0/{len(candidates)}（0%）\n"
			"阶段：准备开始"
		)
		last_progress_at = 0.0

		async def update_progress(
			processed: int,
			current_user_id: int | None,
			stage: str,
			*,
			force: bool = False,
		) -> None:
			nonlocal last_progress_at
			now = asyncio.get_running_loop().time()
			if not force and now - last_progress_at < 2.0:
				return
			last_progress_at = now
			percentage = processed * 100 // len(candidates)
			lines = [
				"🧹 不活跃用户清理进行中",
				"",
				f"进度：{processed}/{len(candidates)}（{percentage}%）",
				f"成功：{len(removed_user_ids)}｜跳过：{len(skipped_user_ids)}｜失败：{len(failed_results)}",
			]
			if current_user_id is not None:
				lines.append(f"当前用户：{current_user_id}")
			lines.append(f"阶段：{stage}")
			progress_text = "\n".join(lines)
			if progress_message is None:
				print(f"[INACTIVE_CLEANUP] {progress_text}", flush=True)
				return
			try:
				await progress_message.edit_text(progress_text)
			except Exception as exc:
				print(f"[INACTIVE_CLEANUP] progress update failed: {exc}", flush=True)

		for candidate_index, (user_id, _) in enumerate(candidates, start=1):
			await update_progress(
				candidate_index - 1,
				user_id,
				"重新确认清理资格",
				force=candidate_index == 1,
			)
			check_timestamp = int(app_now().timestamp())
			if not await _is_inactive_candidate(user_id, check_timestamp):
				skipped_user_ids.append(user_id)
				await update_progress(
					candidate_index,
					user_id,
					"资格已变化，跳过",
					force=candidate_index == len(candidates),
				)
				continue

			user_expire = await user_expire_cache.get(user_id)
			expired_days = max(
				0,
				(check_timestamp - user_expire.expire_timestamp) // (24 * 60 * 60),
			) if user_expire else INACTIVE_EXPIRE_DAYS

			if not await _is_inactive_candidate(user_id, int(app_now().timestamp())):
				skipped_user_ids.append(user_id)
				await update_progress(
					candidate_index,
					user_id,
					"资格已变化，跳过",
					force=candidate_index == len(candidates),
				)
				continue

			await update_progress(candidate_index - 1, user_id, "检查飞机场成员状态")
			airport_ok, airport_result, airport_participant_error = (
				await _remove_inactive_user_from_chat(
					TERMINAL_CHANNEL_ID,
					user_id,
					"飞机场",
				)
			)
			airport_ok = airport_ok or airport_participant_error

			await update_progress(candidate_index - 1, user_id, "检查航站大厅成员状态")
			lobby_ok, lobby_result, lobby_participant_error = (
				await _remove_inactive_user_from_chat(
					AIRPORT_LOBBY_GROUP_ID,
					user_id,
					"航站大厅",
				)
			)
			lobby_ok = lobby_ok or lobby_participant_error

			duty_free_ok = True
			duty_free_participant_error = False
			duty_free_result = "免税店未配置"
			if AIRPORT_DUTY_FREE_GROUP_ID != 0:
				await update_progress(candidate_index - 1, user_id, "检查免税店成员状态")
				duty_free_ok, duty_free_result, duty_free_participant_error = (
					await _remove_inactive_user_from_chat(
						AIRPORT_DUTY_FREE_GROUP_ID,
						user_id,
						"免税店",
					)
				)
				duty_free_ok = duty_free_ok or duty_free_participant_error

			if not airport_ok or not lobby_ok or not duty_free_ok:
				failed_results.append(
					f"{user_id}：{airport_result}；{lobby_result}；{duty_free_result}"
				)
				await update_progress(
					candidate_index,
					user_id,
					"群组处理失败",
					force=candidate_index == len(candidates),
				)
				continue

			actually_removed = any(
				result.endswith("已移出")
				for result in (airport_result, lobby_result, duty_free_result)
			)
			if not actually_removed:
				skipped_user_ids.append(user_id)
				await update_progress(
					candidate_index,
					user_id,
					"未实际移出任何群组或频道，保留用户资料",
					force=candidate_index == len(candidates),
				)
				continue

			if actually_removed:
				await update_progress(candidate_index - 1, user_id, "通知被清理用户")
				try:
					await _telegram_call_with_retry(
						f"notify inactive member {user_id}",
						lambda: bot.send_message(
							chat_id=user_id,
							text=(
								"🛫 机场成员清理通知\n\n"
								f"你的飞行通行证已经过期 {expired_days} 天，"
								f"超过机场设定的 {INACTIVE_EXPIRE_DAYS} 天不活跃期限。"
								"系统已将你移出原先所在的「镇泰飞机场」「航站大厅」或「免税店」，"
								"并清除相关通行证数据。\n\n"
								"这不是黑名单封禁，之后仍可按照届时的入场规则重新申请加入。"
								"https://t.me/jczl2pbot"
							),
							# text=(
							# 	"🛫 机场通知\n\n"
							# 	"受外部环境影响，机场暂时关闭。如您偏爱本机场风格，欢迎前往服务站留言。\n\n"
							# 	"这不是黑名单封禁，塔台恢复开放后，将向入选旅客发出邀约。"
							# 	"静候重逢，平安启航。"
							# 	"https://t.me/+ek6YrGU0Rsg4YmZl"
							# ),
						),
					)
				except Exception as exc:
					print(
						f"[INACTIVE_CLEANUP] notice failed for user {user_id}: {exc}",
						flush=True,
					)

			if actually_removed:
				await update_progress(candidate_index - 1, user_id, "发送航站大厅清理广播")

				# TODO ： 不在群裡發送廣播，只有私聊通知
				# try:
				# 	await _telegram_call_with_retry(
				# 		f"broadcast inactive cleanup for {user_id}",
				# 		lambda: bot.send_message(
				# 			chat_id=AIRPORT_LOBBY_GROUP_ID,
				# 			text=(
				# 				"🧹 长期不活跃成员清理\n\n"
				# 				f'<a href="tg://user?id={user_id}">旅客 {user_id}</a> '
				# 				f"的飞行通行证已过期 {expired_days} 天，"
				# 				"现已从「镇泰飞机场」「航站大厅」与「免税店」移出。\n\n"
				# 				"本次属于不活跃成员整理，不是黑名单封禁，"
				# 				"之后仍可按照届时的入场规则重新申请加入。"
				# 				"https://t.me/jczlp2bot"
				# 			),
				# 			parse_mode="HTML",
				# 		),
				# 	)
				# except Exception as exc:
				# 	broadcast_failed_results.append(f"{user_id}：{exc}")
				# 	print(
				# 		f"[INACTIVE_CLEANUP] lobby broadcast failed for "
				# 		f"user {user_id}: {exc}",
				# 		flush=True,
				# 	)

			await update_progress(candidate_index - 1, user_id, "删除用户资料")
			try:
				await _delete_inactive_user_data(user_id)
			except Exception as exc:
				failed_results.append(f"{user_id}：数据库删除失败：{exc}")
				await update_progress(
					candidate_index,
					user_id,
					"数据库删除失败",
					force=candidate_index == len(candidates),
				)
				continue

			if airport_participant_error or lobby_participant_error or duty_free_participant_error:
				participant_record_deleted_user_ids.append(user_id)
			removed_user_ids.append(user_id)
			print(
				f"[INACTIVE_CLEANUP] removed user {user_id}: "
				f"{airport_result}; {lobby_result}; {duty_free_result}; database deleted",
				flush=True,
			)
			await update_progress(
				candidate_index,
				user_id,
				"处理完成",
				force=candidate_index == len(candidates),
			)

		await update_progress(
			len(candidates),
			None,
			"全部处理完成，正在发送汇总",
			force=True,
		)

		summary_lines = [
			"✅ 不活跃用户清理完成",
			f"候选：{len(candidates)} 人",
			f"成功：{len(removed_user_ids)} 人",
			f"跳过：{len(skipped_user_ids)} 人",
			f"失败：{len(failed_results)} 人",
			f"大厅广播失败：{len(broadcast_failed_results)} 人",
			f"含 PARTICIPANT_ID 且完成全部群组检查后删除资料：{len(participant_record_deleted_user_ids)} 人",
		]
		if removed_user_ids:
			summary_lines.append(
				"成功用户：" + ", ".join(map(str, removed_user_ids[:50]))
			)
		if skipped_user_ids:
			summary_lines.append(
				"跳过用户：" + ", ".join(map(str, skipped_user_ids[:50]))
			)
		if failed_results:
			summary_lines.append("失败详情：\n" + "\n".join(failed_results[:20]))
		if broadcast_failed_results:
			summary_lines.append(
				"广播失败详情：\n" + "\n".join(broadcast_failed_results[:20])
			)
		await notify("\n".join(summary_lines))
		return True


async def _send_daily_maintenance_notice(text: str) -> None:
	if KEY_MAN_ID <= 0:
		print(f"ℹ️[DAILY_MAINTENANCE] {text}", flush=True)
		return
	try:
		await _telegram_call_with_retry(
			"send daily maintenance notice",
			lambda: bot.send_message(
				chat_id=KEY_MAN_ID,
				text=text,
			),
		)
	except Exception as exc:
		print(f"❌[DAILY_MAINTENANCE] notice failed: {exc}", flush=True)


async def _run_scheduled_backup() -> bool:
	if database_stores is None:
		await _send_daily_maintenance_notice("⚠️ 数据库尚未初始化，自动备份已暂停。")
		return False
	postgres = database_stores.backend == "postgresql"
	if postgres and str(os.getenv("POSTGRES_BACKUP_ENABLED", "false")).strip().lower() not in {"1", "true", "yes", "on"}:
		await _send_daily_maintenance_notice(
			"⚠️ PostgreSQL 自动备份尚未启用，不影响定时清理。"
			"请先完成备份恢复演练，再开启 POSTGRES_BACKUP_ENABLED。"
		)
		return False
	try:
		recipient_id = int(KEY_MAN_ID or 0)
	except (TypeError, ValueError):
		recipient_id = 0
	if not 0 < recipient_id < 2**63:
		await _send_daily_maintenance_notice(
			"⚠️ 请设置有效的 KEY_MAN_ID 以接收备份。"
			"本次自动备份已取消，定时清理仍会执行。"
		)
		return False

	async with BACKUP_LOCK:
		timestamp = app_now().strftime("%Y%m%d-%H%M%S")
		backup_type = "PostgreSQL" if postgres else "SQLite"
		extension = "dump" if postgres else "sqlite3"
		backup_filename = f"encbot-daily-backup-{timestamp}-{secrets.token_hex(6)}.{extension}"
		local_backup_ready = False
		try:
			backup_dir = get_backup_directory()
			backup_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
			backup_path = backup_dir / backup_filename
			digest_text = ""
			if postgres:
				report = await create_postgres_backup(
					os.getenv("DATABASE_URL", ""), backup_path,
				)
				digest_text = f"\nSHA-256：{report['sha256']}"
			else:
				# Publish a checked 0600 snapshot, keeping incomplete files private.
				fd, stage_name = tempfile.mkstemp(prefix=".airport-sqlite-", suffix=".partial", dir=backup_dir)
				os.close(fd)
				stage_path = Path(stage_name)
				try:
					await asyncio.to_thread(_create_sqlite_backup, user_expire_db_path, stage_path)
					os.link(stage_path, backup_path)
				finally:
					stage_path.unlink(missing_ok=True)
			local_backup_ready = True
			backup_size_text = _format_file_size(backup_path.stat().st_size)
			print(f"[DAILY_MAINTENANCE] local backup ready: {backup_path}", flush=True)
			await _telegram_call_with_retry(
				f"send daily {backup_type} backup",
				lambda: bot.send_document(
					chat_id=recipient_id,
					document=FSInputFile(backup_path, filename=backup_filename),
					caption=(
						f"🗓️ 每日自动 {backup_type} 数据库备份\n"
						f"{timestamp} (UTC+8)\n"
						f"文件大小：{backup_size_text}{digest_text}"
					),
				),
			)
		except Exception as exc:
			# PostgreSQL tool/connection details must not leak into Telegram/logs.
			detail = type(exc).__name__ if postgres else str(exc)
			print(f"[DAILY_MAINTENANCE] backup failed: {detail}", flush=True)
			local_status = "本地备份已保留。" if local_backup_ready else "本地备份尚未完成。"
			await _send_daily_maintenance_notice(
				"❌ 每日自动备份失败\n"
				f"原因：{detail}\n"
				f"{local_status}\n"
				"定时清理仍会执行。"
			)
			return False

	print(f"[DAILY_MAINTENANCE] backup sent and retained locally: {backup_filename}", flush=True)
	return True


def _next_daily_maintenance_time(now: datetime) -> datetime:
	next_run = now.replace(
		hour=DAILY_MAINTENANCE_HOUR,
		minute=DAILY_MAINTENANCE_MINUTE,
		second=0,
		microsecond=0,
	)
	if next_run <= now:
		next_run += timedelta(days=1)
	return next_run


async def _daily_maintenance_worker() -> None:
	while True:
		now = app_now()
		next_run = _next_daily_maintenance_time(now)
		delay_seconds = max(1.0, (next_run - now).total_seconds())
		print(
			f"ℹ️ [DAILY_MAINTENANCE] next run at {next_run.isoformat()}",
			flush=True,
		)
		await asyncio.sleep(delay_seconds)

		try:
			await _send_daily_maintenance_notice(
				"🕓 每日维护任务开始\n"
				"执行顺序：尝试数据库备份 → 不活跃用户清理（不受备份结果影响）"
			)
			try:
				await _run_scheduled_backup()
			except asyncio.CancelledError:
				raise
			except Exception as exc:
				print(f"[DAILY_MAINTENANCE] backup unexpected failure: {type(exc).__name__}", flush=True)
				await _send_daily_maintenance_notice(
					f"❌ 每日备份发生未预期错误：{type(exc).__name__}，定时清理仍会执行。"
				)
			await _execute_inactive_cleanup()
		except asyncio.CancelledError:
			raise
		except Exception as exc:
			print(f"[DAILY_MAINTENANCE] unexpected failure: {exc}", flush=True)
			await _send_daily_maintenance_notice(
				f"❌ 每日维护发生未预期错误：{exc}"
			)


def _next_daily_hot_time(now: datetime) -> datetime:
	next_run = now.replace(hour=19, minute=0, second=0, microsecond=0)
	if next_run <= now:
		next_run += timedelta(days=1)
	return next_run


async def _daily_hot_worker() -> None:
	if shadow_bot is None:
		return
	# 不啟用每日熱門列表功能
	return

	while True:
		now = app_now()
		next_run = _next_daily_hot_time(now)
		delay_seconds = max(1.0, (next_run - now).total_seconds())
		print(
			f"ℹ️ [DAILY_HOT] next run at {next_run.isoformat()}",
			flush=True,
		)
		await asyncio.sleep(delay_seconds)

		if AIRPORT_DUTY_FREE_GROUP_ID == 0:
			print(
				"[DAILY_HOT] AIRPORT_DUTY_FREE_GROUP_ID is 0, post skipped",
				flush=True,
			)
			continue

		try:
			hot_message = await _build_hot_message()
			await _telegram_call_with_retry(
				"send daily hot list to airport duty free group",
				lambda: shadow_bot.send_message(
					chat_id=AIRPORT_DUTY_FREE_GROUP_ID,
					text=hot_message,
					parse_mode="HTML",
					disable_web_page_preview=True,
				),
			)
			print("✅ [DAILY_HOT] hot list posted", flush=True)
		except asyncio.CancelledError:
			raise
		except Exception as exc:
			print(f"[DAILY_HOT] post failed: {exc}", flush=True)


def _base36_encode(value: int) -> str:
	digits = "0123456789abcdefghijklmnopqrstuvwxyz"
	value = int(value)
	if value < 0:
		raise ValueError("Base36 value cannot be negative")
	if value == 0:
		return "0"
	encoded = ""
	while value:
		value, remainder = divmod(value, 36)
		encoded = digits[remainder] + encoded
	return encoded


def _paid_invite_signature(payload: str) -> str:
	secret = str(os.getenv("INVITE_SIGNING_SECRET", "") or BOT_TOKEN or "")
	digest = hmac.new(
		secret.encode("utf-8"),
		payload.encode("ascii"),
		hashlib.sha256,
	).digest()
	return base64.urlsafe_b64encode(digest).decode("ascii").rstrip("=")[:8]


def _build_paid_invite_name(inviter_user_id: int) -> str:
	encoded_user_id = _base36_encode(inviter_user_id)
	if len(encoded_user_id) > 13:
		raise ValueError("Telegram user ID is too large for paid invite name")
	nonce = _base36_encode(secrets.randbelow(36 ** 5)).zfill(5)
	payload = f"PI1.{encoded_user_id}.{nonce}"
	name = f"{payload}.{_paid_invite_signature(payload)}"
	if len(name) > 32:
		raise ValueError("Paid invite name exceeds Telegram's 32-character limit")
	return name


def _parse_paid_invite_name(name: str | None) -> int | None:
	match = PAID_INVITE_NAME_PATTERN.fullmatch(str(name or ""))
	if not match:
		return None
	encoded_user_id, nonce, supplied_signature = match.groups()
	payload = f"PI1.{encoded_user_id}.{nonce}"
	expected_signature = _paid_invite_signature(payload)
	if not hmac.compare_digest(supplied_signature, expected_signature):
		return None
	try:
		user_id = int(encoded_user_id, 36)
	except ValueError:
		return None
	return user_id if user_id > 0 else None


def _prune_used_paid_invites(now_timestamp: int | None = None) -> None:
	now_timestamp = now_timestamp or int(app_now().timestamp())
	cutoff = now_timestamp - PAID_INVITE_USED_RETENTION_SECONDS
	for invite_link, used_at in list(USED_PAID_INVITES.items()):
		if used_at < cutoff:
			USED_PAID_INVITES.pop(invite_link, None)
			lock = PAID_INVITE_LOCKS.get(invite_link)
			if lock is not None and not lock.locked():
				PAID_INVITE_LOCKS.pop(invite_link, None)
	for confirmation_key, used_at in list(USED_INVITE_CONFIRMATIONS.items()):
		if used_at < cutoff:
			USED_INVITE_CONFIRMATIONS.pop(confirmation_key, None)
	for user_id, (_, expire_timestamp) in list(PENDING_AIRPORT_JOIN_INVITES.items()):
		if expire_timestamp > 0 and expire_timestamp <= now_timestamp:
			PENDING_AIRPORT_JOIN_INVITES.pop(user_id, None)


async def _is_airport_member(user_id: int) -> bool:
	for chat_id in (AIRPORT_LOBBY_GROUP_ID, TERMINAL_CHANNEL_ID):
		if chat_id == 0:
			continue
		try:
			status = await bot.get_chat_member(chat_id=chat_id, user_id=user_id)
		except Exception as exc:
			print(
				f"[PAID_INVITE] member lookup failed for user {user_id} "
				f"in chat {chat_id}: {exc}",
				flush=True,
			)
			continue
		if _is_current_chat_member(status):
			return True
	return False


def _paid_invite_confirmation_keyboard() -> InlineKeyboardMarkup:
	return InlineKeyboardMarkup(
		inline_keyboard=[[
			InlineKeyboardButton(
				text="✅ 确认扣除 1 天并建立",
				callback_data="paid_invite:confirm",
			),
			InlineKeyboardButton(
				text="❌ 取消",
				callback_data="paid_invite:cancel",
			),
		]],
	)


@dp.message(F.chat.type == "private", Command("invite"))
async def cmd_invite(message: Message) -> None:
	if not message.from_user:
		return
	user_id = int(message.from_user.id)
	if await blacklist_store.is_blocked(user_id):
		# await message.reply("❌ 你目前无法建立邀请连结。")
		return
	if AIRPORT_LOBBY_GROUP_ID == 0:
		await message.reply("❌ 航站大厅尚未配置，请联系塔台。")
		return
	if not await _is_airport_member(user_id):
		await message.reply("❌ 只有航站大厅或机场的现有成员可以建立邀请。")
		return
	user_expire = await user_expire_cache.get(user_id)
	now_timestamp = int(app_now().timestamp())
	if (
		not user_expire
		or user_expire.expire_timestamp - now_timestamp
		< PAID_INVITE_COST_MINUTES * 60
	):
		await message.reply(
			"❌ 飞行通行证余额不足。\n\n"
			f"你目前的飞行通行证剩余时间为：{FormatUtils.format_duration(0 if not user_expire else max(0, user_expire.expire_timestamp - now_timestamp))}\n"
			"建立邀请需要消耗完整的 1 天有效期。您可以透过在指定「机场大厅」群组发言或分享资源给塔台机器人来增加有效时间。"
		)
		return
	await message.reply(
		"🎟️ 建立单人邀请\n\n"
		"建立邀请将消耗 1 天飞行通行证。\n\n"
		"🔹 邀请连结有效 24 小时，仅限一位符合资格的申请者通过。\n"
		"🔹 申请者仍须拥有超过 2 天的通行证 (透过分享资源)，并完成飞官考试。\n"
		"🔹 连结建立后，过期、无人使用或申请遭拒均不退还通行证期限。\n"
		"🎁 申请者进入机场后，邀请人可得 1 天通行证期限。",
		reply_markup=_paid_invite_confirmation_keyboard(),
	)


@dp.callback_query(F.data == "paid_invite:cancel")
async def on_paid_invite_cancel(callback: CallbackQuery) -> None:
	if not callback.message:
		await callback.answer("无效的邀请确认", show_alert=True, cache_time=0)
		return
	key = (int(callback.from_user.id), int(callback.message.message_id))
	_prune_used_paid_invites()
	if key in USED_INVITE_CONFIRMATIONS:
		await callback.answer("此操作已经处理", cache_time=0)
		return
	USED_INVITE_CONFIRMATIONS[key] = int(app_now().timestamp())
	await callback.message.edit_text("已取消建立邀请。")
	await callback.answer("已取消", cache_time=0)


@dp.callback_query(F.data == "paid_invite:confirm")
async def on_paid_invite_confirm(callback: CallbackQuery) -> None:
	if not callback.message or callback.message.chat.type != "private":
		await callback.answer("邀请只能在机器人私聊中建立", show_alert=True, cache_time=0)
		return
	user_id = int(callback.from_user.id)
	confirmation_key = (user_id, int(callback.message.message_id))
	_prune_used_paid_invites()
	if confirmation_key in USED_INVITE_CONFIRMATIONS:
		await callback.answer("此操作已经处理", cache_time=0)
		return
	USED_INVITE_CONFIRMATIONS[confirmation_key] = int(app_now().timestamp())
	await callback.answer("正在建立邀请……", cache_time=0)
	try:
		await callback.message.edit_reply_markup(reply_markup=None)
	except Exception:
		pass

	if AIRPORT_LOBBY_GROUP_ID == 0:
		await callback.message.edit_text("❌ 航站大厅尚未配置，请联系塔台。")
		return
	if await blacklist_store.is_blocked(user_id):
		await callback.message.edit_text("❌ 你目前无法建立邀请连结。")
		return
	if not await _is_airport_member(user_id):
		await callback.message.edit_text(
			"❌ 只有航站大厅或机场的现有成员可以建立邀请。"
		)
		return

	user_lock = TAKEOFF_USER_LOCKS.setdefault(user_id, asyncio.Lock())
	async with user_lock:
		user_expire = await user_expire_cache.get(user_id)
		now_timestamp = int(app_now().timestamp())
		if (
			not user_expire
			or user_expire.expire_timestamp - now_timestamp
			< PAID_INVITE_COST_MINUTES * 60
		):
			await callback.message.edit_text(
				"❌ 飞行通行证余额不足。\n"
				"建立邀请需要消耗完整的 1 天有效期。"
			)
			return

		invite = None
		consumed = False
		try:
			invite = await bot.create_chat_invite_link(
				chat_id=AIRPORT_LOBBY_GROUP_ID,
				name=_build_paid_invite_name(user_id),
				expire_date=app_now() + timedelta(
					hours=PAID_INVITE_LIFETIME_HOURS
				),
				creates_join_request=True,
			)
			updated_user = await user_expire_cache.consume_minutes(
				user_id,
				PAID_INVITE_COST_MINUTES,
			)
			if updated_user is None:
				raise RuntimeError("飞行通行证余额不足")
			consumed = True
			remaining_seconds = max(
				0,
				updated_user.expire_timestamp - int(app_now().timestamp()),
			)
			await callback.message.edit_text(
				"✅ 单人审核邀请已建立\n\n"
				"已扣除 1 天飞行通行证。\n"
				"连结将在 24 小时后失效，并会在一位符合资格的申请者"
				"通过审核后撤销。\n"
				"申请者仍须拥有超过 2 天通行证并完成机场考试。\n\n"
				f"目前剩余时间：{FormatUtils.format_duration(remaining_seconds)}",
				reply_markup=InlineKeyboardMarkup(
					inline_keyboard=[[
						InlineKeyboardButton(
							text="点击复制邀请连结 📋",
							copy_text=CopyTextButton(text=invite.invite_link),
						)
					]],
				),
			)
		except Exception as exc:
			if invite is not None:
				try:
					await bot.revoke_chat_invite_link(
						chat_id=AIRPORT_LOBBY_GROUP_ID,
						invite_link=invite.invite_link,
					)
				except Exception as revoke_exc:
					USED_PAID_INVITES[invite.invite_link] = int(
						app_now().timestamp()
					)
					print(
						f"[PAID_INVITE] rollback revoke failed for user "
						f"{user_id}: {revoke_exc}",
						flush=True,
					)
			if consumed:
				try:
					await user_expire_cache.refund_minutes(
						user_id,
						PAID_INVITE_COST_MINUTES,
					)
				except Exception as refund_exc:
					print(
						f"[PAID_INVITE] refund failed for user {user_id}: "
						f"{refund_exc}",
						flush=True,
					)
			print(f"[PAID_INVITE] creation failed for user {user_id}: {exc}", flush=True)
			try:
				await callback.message.edit_text(
					"❌ 暂时无法建立邀请；若已扣除期限，系统已尝试自动退还。"
				)
			except Exception:
				pass


def _airport_access_text() -> str:
	return dedent("""
		现实世界已经足够喧嚣，我们都需要一个安静的角落，卸下疲惫与伪装，做回最真实的自己。

		这里没有KPI，没有社交面具，只有放松的闲聊与纯粹的光影陪伴。为了守护这份难得的清净，我们定下了这些小小的约定。如果你愿意遵守，欢迎入座：

		<blockquote>三个禁止</blockquote>
		1️⃣ 禁谈营利：这里不是名利场，不谈钱，不欢迎任何需要付费的灰色资源。
		2️⃣ 严禁外传：群内资源仅限内部参考与放松，请勿转发。我们只在自己的小圈子里分享快乐。
		3️⃣ 禁止评判：大家都是来放松的，不是来被说教的。遇到不喜欢的言论或资源，轻轻划过就好。若涉及小众内容，请体贴地使用防剧透模式。

		<blockquote>三个原则</blockquote>
		1️⃣ 没有主人：认同理念的都是主人，小圈圈里大家都是主人。但会有一个“塔台”来维护系统正常跟清理违规内容。
		2️⃣ 顺其自然：默认没有人时刻盯着。违规的内容“塔台”看到了就删，没看到便随风而去，一切随缘。
		3️⃣ 分享与参与：想进群，请先分享资源作为敲门砖；想看别人的资源，请多发言或继续分享。用真诚换真诚，用资源换资源。

		<blockquote>三个任性</blockquote>
		1️⃣ 不想管：谁偷了谁的原创，谁又骗了谁，“塔台”没时间去当判官。只关注当下的放松，不纠结过去的恩怨。
		2️⃣ 不打工：请不要把责任无限上纲，“塔台”不是帮你打工的人。机器人卡了、坏了，或是群炸了，没有责任马上修好。
		3️⃣ 不解释：群风自由，没有群规限制，但一旦违反核心价值观，塔台踢了就踢了，不解释了。

		如果你能接受这些约定，那么，欢迎加入<u>镇泰飞机场</u>。

	""").strip()


AIRPORT_ACCESS_REQUEST_TTL_SECONDS = 30 * 60


def _airport_access_request_callback_data(now_timestamp: int | None = None) -> str:
	stamp = int(now_timestamp if now_timestamp is not None else app_now().timestamp())
	return f"airport:access:request:{stamp}"


def _airport_access_keyboard() -> InlineKeyboardMarkup:
	return InlineKeyboardMarkup(
		inline_keyboard=[[
			InlineKeyboardButton(
				text="✈️ 申请进入机场",
				callback_data=_airport_access_request_callback_data(),
			)
		]],
	)


async def _airport_registration_error() -> str | None:
	if AIRPORT_LOBBY_GROUP_ID == 0:
		return "❌ 航站大厅尚未配置，请联系塔台。"

	try:
		member_count = await bot.get_chat_member_count(
			chat_id=AIRPORT_LOBBY_GROUP_ID,
		)
	except Exception as exc:
		print(
			f"[AIRPORT_REGISTRATION] failed to get lobby member count: {exc}",
			flush=True,
		)
		return "❌ 暂时无法确认航站大厅人数，目前无法受理注册，请稍后再试。"

	if member_count >= AIRPORT_REGISTRATION_MEMBER_LIMIT:
		

		message = (
			"<blockquote>📢 航站广播</blockquote>\n"
			"亲爱的旅客您好，很抱歉通知您：\n"
			"\n"
			"目前「镇泰飞机场」和「航站大厅」旅客人数已达运行容量上限，为确保航站秩序与飞行服务品质，现已暂停开放自助入场通道。"
			"如需进入「镇泰飞机场」，请取得现有旅客提供的专属邀请连结，并通过审核后方可入场。\n"
			"\n"
			"<blockquote>✈️ 关于镇泰飞机场</blockquote>\n"
			"「镇泰飞机场」为低门槛资源媒体交流航站，每日皆有众多旅客提供资源，为旅客提供便捷的起飞体验。\n"
			"\n"
			"由于电报封锁力度，为避免旅客数量过载影响航站稳定运行，当大厅人数达到安全容量后，塔台将关闭自动入场服务，改由邀请审核机制维持航站正常运作。\n"
			"\n"
			"<blockquote>🎫 申请入场方式</blockquote>\n"
			"若您希望进入「镇泰飞机场」搭乘航班，请联系已在航站内的旅客，请对方通过塔台机器人：「建立单人审核邀请」功能生成专属登机邀请连结。持该邀请连结完成入场审核后，即可获准进入「镇泰飞机场」。\n"
			"\n"
			"<blockquote>📡 寻求入场邀请连结</blockquote>\n"
			"有想法想进来的，四个途径：\n"
			f"1.将你喜欢的视频资源发送给「<a href='https://t.me/{SHUTTLE_BOT_NAME}'>摆渡车机器人</a>」，获取对应密文后，再到你平时活跃的群中，将密文分享给群友。当你分享的资源累计有 100 人查看 后，即可通过<a href='https://t.me/{SHUTTLE_BOT_NAME}'>摆渡车机器人</a>的私信指令，获取 入群邀请链接。\n"
			"2.要么找已经在机场群内的熟人，机场群里成员可以生成邀请链接直接入群；\n"
			"3.要么去找你平时待的社群管理对接，机场这边也已经拜托各个合作管理帮忙筛选引荐合适的伙伴。\n"
			"4.最后您可以前往熟悉的群组，向其他群友询问：是否能协助提供「<code>飞机场入场邀请连结</code>」「<code>求镇泰飞机场邀请连结</code>」。\n"
			"\n"
			"\n"
			"感谢您的理解与配合，祝您旅途愉快，顺利起飞 ✈️\n"
		)
		return message
	return None


def _airport_quiz_text(question_index: int) -> str:
	question, _, _ = AIRPORT_QUIZ_QUESTIONS[question_index]
	return (
		f"📝 机场入场考试（{question_index + 1}/{len(AIRPORT_QUIZ_QUESTIONS)}）\n\n"
		f"{question}\n\n"
		"请选择一个答案。"
	)


def _airport_quiz_keyboard(question_index: int) -> InlineKeyboardMarkup:
	_, options, _ = AIRPORT_QUIZ_QUESTIONS[question_index]
	return InlineKeyboardMarkup(
		inline_keyboard=[
			[
				InlineKeyboardButton(
					text=option,
					callback_data=f"airport:quiz:{question_index}:{option_index}",
				)
			]
			for option_index, option in enumerate(options)
		],
	)


async def _get_or_create_airport_invite_link() -> str:
	return await _get_or_create_chat_invite_link(
		chat_id=TERMINAL_CHANNEL_ID,
		link_key=AIRPORT_INVITE_LINK_KEY,
		link_name=AIRPORT_INVITE_LINK_NAME,
		creates_join_request=True,
	)


def _build_default_invite_link_key(chat_id: int, creates_join_request: bool) -> str:
	mode = "request" if creates_join_request else "join"
	return f"chat:{int(chat_id)}:{mode}"


def _build_default_invite_link_name(chat_id: int, creates_join_request: bool) -> str:
	mode = "request" if creates_join_request else "join"
	return f"invite-{abs(int(chat_id))}-{mode}"


async def _get_or_create_chat_invite_link(
	chat_id: int,
	*,
	link_key: str | None = None,
	link_name: str | None = None,
	creates_join_request: bool = True,
) -> str:
	chat_id = int(chat_id)
	if chat_id == 0:
		raise RuntimeError("群组尚未配置")

	resolved_link_key = str(link_key or "").strip() or _build_default_invite_link_key(
		chat_id,
		creates_join_request,
	)
	resolved_link_name = str(link_name or "").strip() or _build_default_invite_link_name(
		chat_id,
		creates_join_request,
	)

	link_lock = INVITE_LINK_LOCKS.setdefault(resolved_link_key, asyncio.Lock())
	async with link_lock:
		stored_link = await shared_invite_link_store.get(resolved_link_key)
		if stored_link and stored_link.chat_id != chat_id:
			await shared_invite_link_store.delete(resolved_link_key)
			stored_link = None

		if stored_link:
			try:
				validated_link = await bot.edit_chat_invite_link(
					chat_id=chat_id,
					invite_link=stored_link.invite_link,
					name=resolved_link_name,
					creates_join_request=creates_join_request,
				)
			except TelegramBadRequest as exc:
				print(
					f"[INVITE_LINK] stored link is invalid, replacing it: {exc}",
					flush=True,
				)
				await shared_invite_link_store.delete(resolved_link_key)
			except Exception as exc:
				print(
					f"[INVITE_LINK] validation unavailable, using stored link: {exc}",
					flush=True,
				)
				return stored_link.invite_link
			else:
				if not bool(validated_link.is_revoked):
					await shared_invite_link_store.save(
						resolved_link_key,
						chat_id,
						str(validated_link.invite_link),
						resolved_link_name,
						created_at=stored_link.created_at,
					)
					return str(validated_link.invite_link)
				await shared_invite_link_store.delete(resolved_link_key)

		invite = await bot.create_chat_invite_link(
			chat_id=chat_id,
			name=resolved_link_name,
			creates_join_request=creates_join_request,
		)
		invite_link = str(invite.invite_link)
		try:
			await shared_invite_link_store.save(
				resolved_link_key,
				chat_id,
				invite_link,
				resolved_link_name,
			)
		except Exception:
			try:
				await bot.revoke_chat_invite_link(
					chat_id=chat_id,
					invite_link=invite_link,
				)
			except Exception as revoke_exc:
				print(
					f"[INVITE_LINK] rollback revoke failed: {revoke_exc}",
					flush=True,
				)
			raise
		return invite_link


async def _send_airport_join_request_invite(user_id: int, request_plant_channel: int = 0) -> None:
	if AIRPORT_LOBBY_GROUP_ID == 0 or TERMINAL_CHANNEL_ID == 0:
		raise RuntimeError("航站大厅尚未配置")

	status = await bot.get_chat_member(chat_id=AIRPORT_LOBBY_GROUP_ID, user_id=user_id)
	airport_invitation = ""
	create_chat_id = 0
	chat_title = ""
	is_current_member = False

	if request_plant_channel <= 0:
		is_current_member = (
			status.status in ("member", "administrator", "creator")
			or (
				status.status == "restricted"
				and status.is_member is True
			)
		)

	if request_plant_channel ==1 or is_current_member:
		create_chat_id = TERMINAL_CHANNEL_ID
		chat_title = "🛫 镇泰飞机场 "

		airport_invitation = (
			"亲爱的旅客，欢迎抵达「镇泰飞机场」航站大厅。\n\n"
			"进入航站楼后，请先向候机区的其他旅客发言问好。"
			"大厅内的航班信息板将显示目前开放登机、可以起飞的航班。\n\n"
			"移动端旅客可点击「镇泰飞机场」字样查看航班；"
			"桌面端旅客可点击旁边的小箭头，选择您准备搭乘的航班并前往对应登机口。\n\n"
			"办理登机前，请先加入「镇泰机场」频道，以完成登机资格验证，"
			"确保您能够顺利登机起飞。\n\n"
			"祝您候机愉快，航程顺利。"
		)


	else:
		create_chat_id = AIRPORT_LOBBY_GROUP_ID
		airport_invitation = (
			"亲爱的旅客，诚邀您进入「镇泰飞机场航站大厅」。\n\n"
			"航站大厅是所有旅客起飞前必须加入的候机区域，"
			"您可以在这里查看航班动态、办理登机手续，并与其他旅客交流。\n\n"
			"在大厅内参与交流，还可延长飞行通行证有效期限。"
		)
		chat_title = "🏢 航站大厅 "

	invite_link = ""
	invite_expire_timestamp = 0
	is_shared_airport_invite = create_chat_id == TERMINAL_CHANNEL_ID
	if is_shared_airport_invite:
		invite_link = await _get_or_create_airport_invite_link()
	elif create_chat_id == AIRPORT_LOBBY_GROUP_ID:
		remembered_invite = PENDING_AIRPORT_JOIN_INVITES.get(user_id)
		if remembered_invite is not None:
			remembered_link, remembered_expire_timestamp = remembered_invite
			now_timestamp = int(app_now().timestamp())
			if (
				(remembered_expire_timestamp <= 0 or remembered_expire_timestamp > now_timestamp)
				and remembered_link not in USED_PAID_INVITES
			):
				invite_link = remembered_link
				invite_expire_timestamp = remembered_expire_timestamp
			else:
				PENDING_AIRPORT_JOIN_INVITES.pop(user_id, None)

	if not invite_link:
		invite_expire_date = app_now() + timedelta(minutes=5)
		invite = await bot.create_chat_invite_link(
			chat_id=create_chat_id,
			name=f"airport-access-{user_id}",
			expire_date=invite_expire_date,
			creates_join_request=True,
		)
		invite_link = str(invite.invite_link)
		invite_expire_timestamp = int(invite_expire_date.timestamp())

	remaining_invite_seconds = max(
		0,
		invite_expire_timestamp - int(app_now().timestamp()),
	) if invite_expire_timestamp > 0 else 0
	invite_deadline_text = (
		f"连结将在 {(app_fromtimestamp(invite_expire_timestamp)).strftime('%Y-%m-%d %H:%M:%S')} 到期，请在 {FormatUtils.format_duration(remaining_invite_seconds)} 内送出入场审核申请。"
		if remaining_invite_seconds > 0
		else "请使用此连结送出入场审核申请。"
	)

	invite_description = (
		"机场审核邀请连结"
		if is_shared_airport_invite
		else "你的专属邀请连结"
	)
	await bot.send_message(
		chat_id=user_id,
		text=f"✅ {airport_invitation}\n\n{invite_description}已准备完成，{invite_deadline_text}",
		reply_markup=InlineKeyboardMarkup(
			inline_keyboard=[[

				InlineKeyboardButton(
					text=f"{chat_title}🔗",
					url=invite_link,
				)
			]]
		),
	)


@dp.message(F.chat.type == "private", Command("rule"))
async def cmd_rule(message: Message) -> None:
	photo_upload_extend_text = FormatUtils.minutes_to_day_hour(PHOTO_UPLOAD_EXTEND_MINUTES)[0]
	video_upload_extend_text = FormatUtils.minutes_to_day_hour(VIDEO_UPLOAD_EXTEND_MINUTES)[0]
	others_upload_extend_text = FormatUtils.minutes_to_day_hour(OTHERS_UPLOAD_EXTEND_MINUTES)[0]
	view_cost_text = FormatUtils.minutes_to_day_hour(MEDIA_VIEW_CONSUMPTION_MINUTES)[0]
	message_extend_text = FormatUtils.minutes_to_day_hour(MESSAGE_REWARD_MINUTES)[0]
	max_duration_text = FormatUtils.minutes_to_day_hour(MAX_HP_CAPACITY_MINUTES)[0]

	await message.reply(
		"📋 镇泰塔台当前规则\n\n"
		"<i>飞行通行证期限是镇泰飞机场查看媒体的有效时间，通行证有效时间可以通过分享媒体、群组发言来延长；请求媒体会消耗通行证有效时间。</i>\n\n"
		"1️⃣ 分享媒体奖励\n"
		f"每成功分享一张图片，增加 {photo_upload_extend_text}。\n"
		f"每成功分享一个视频，增加 {video_upload_extend_text}。\n"
		f"每成功分享一个其他媒体，增加 {others_upload_extend_text}。\n\n"
		"2️⃣ 请求媒体消耗(飞机场)\n"
		f"每请求一个媒体，消耗 {view_cost_text}。\n\n"
		"3️⃣ 群组(航站大厅)发言奖励\n"
		f"符合条件的一次群组发言，增加 {message_extend_text}，一分钟只采计一次。\n\n"
		"4️⃣ 通行证期限上限\n"
		f"飞行通行证最多保留 {max_duration_text}，可重覆扩展效期；效期超过上限就不会继续累加，低于效期即可再扩展。\n",
		parse_mode="HTML",
	)


@dp.message(F.chat.type == "private", Command("about"))
@dp.message(F.chat.type == "private", Command("airport_access_request"))
async def cmd_airport_access_request(message: Message) -> None:

	if AIRPORT_LOBBY_GROUP_ID == 0:
		await message.reply("❌ 航站大厅尚未配置，请联系塔台。")
		return

	user_id = int(message.from_user.id)
	try:
		in_lobby = await _is_member_of_chat(AIRPORT_LOBBY_GROUP_ID, user_id)
	except BotKickedError as exc:
		await message.reply(str(exc))
		return
	except TelegramAPIError as exc:
		print(f"❌ [AIRPORT_ACCESS] lobby membership check failed (chat={AIRPORT_LOBBY_GROUP_ID}): {exc}", flush=True)
		await message.reply("暂时无法核实航站大厅成员身份，请稍后重试。")
		return
	if not in_lobby:
		try:
			member_count = await bot.get_chat_member_count(
				chat_id=AIRPORT_LOBBY_GROUP_ID,
			)
			print(
				f"[AIRPORT_REGISTRATION] current lobby member count: {member_count}",
				flush=True,
			)
		except Exception as exc:
			print(
				f"[AIRPORT_REGISTRATION] failed to print lobby member count: {exc}",
				flush=True,
			)
			await message.reply(
				"❌ 暂时无法确认航站大厅人数，目前无法受理注册，请稍后再试。"
			)
			return

		if member_count >= AIRPORT_REGISTRATION_MEMBER_LIMIT:
			registration_error = await _airport_registration_error()
			if registration_error:
				flight_board_url = ""


				if AIRPORT_FLIGHT_BOARD_CHANNEL_ID != 0:
					try:
						flight_board_url = AIRPORT_FLIGHT_BOARD_CHANNEL_URL
						if flight_board_url is None:
							flight_board_url = await _get_or_create_chat_invite_link(
								chat_id=AIRPORT_FLIGHT_BOARD_CHANNEL_ID,
								link_key="airport-flight-board-approved",
								link_name="airport-flight-board-approved-url",
								creates_join_request=False,
							)
					except Exception as exc:
						print(
							f"[AIRPORT_INVITE] flight board invite creation failed: {exc}",
							flush=True,
						)
				await message.reply(
					registration_error,
					parse_mode="HTML",
					reply_markup=InlineKeyboardMarkup(
						inline_keyboard=[[
							InlineKeyboardButton(
								text="✈️ 航班表频道",
								url=flight_board_url,
							),
						]],
					),
				)
				return

	await message.reply(
		_airport_access_text(),
		parse_mode="HTML",
		reply_markup=_airport_access_keyboard(),
	)


@dp.message(F.chat.type == "private", Command("start"))
async def cmd_start(message: Message, command: CommandObject) -> None:
	args = str(command.args or "").strip()

	if args and not args == "request":
		try:
			await message.delete()
		except Exception as exc:
			print(f"[START] failed to delete parameterized command: {exc}", flush=True)


		if "fly_" in args:
			return

		else:
			

			try:
				preview_settings = await _get_batch_preview_message_settings(args)
				preview_settings["chat_id"] = int(message.chat.id)
				preview_settings["user_id"] = int(message.from_user.id)
				await _send_encoded_preview_message(preview_settings)
			except ValueError as exc:
				await bot.send_message(
					chat_id=message.chat.id,
					text=escape(str(exc)),
					parse_mode="HTML",
				)
			except Exception as exc:
				print(
					f"[START] batch preview delivery failed (batch_id={args}): {exc}",
					flush=True,
				)
				await bot.send_message(
					chat_id=message.chat.id,
					text="批次縮圖傳送失敗，請稍後再試。",
				)
			return
	else:
		await cmd_airport_access_request(message)


@dp.callback_query(F.data.startswith("airport:access:request"))
async def on_airport_access_request(callback: CallbackQuery) -> None:
	data = str(callback.data or "")
	parts = data.split(":")
	if len(parts) != 4 or parts[:3] != ["airport", "access", "request"]:
		await callback.answer(
			"此入场申请已失效，请重新打开机场入口。",
			show_alert=True,
			cache_time=0,
		)
		return

	try:
		issued_at = int(parts[3])
	except ValueError:
		await callback.answer(
			"此入场申请已失效，请重新打开机场入口。",
			show_alert=True,
			cache_time=0,
		)
		return

	now_timestamp = int(app_now().timestamp())
	if now_timestamp - issued_at > AIRPORT_ACCESS_REQUEST_TTL_SECONDS:
		await callback.answer(
			"此入场申请已超过 30 分钟有效期，请重新打开机场入口。",
			show_alert=True,
			cache_time=0,
		)
		return

	user_id = int(callback.from_user.id)
	user_expire = await user_expire_cache.get(user_id)
	remaining_seconds = max(
		0,
		(user_expire.expire_timestamp if user_expire else 0) - now_timestamp,
	)

	if remaining_seconds <= 2 * 24 * 60 * 60:
		# text = (
		# 	"❌ 入场审核未通过\n"
		# 	"\n"
		# 	"飞行通行证的剩余有效期必须超过 2 天，才能通过入场审核。\n"
		# 	"这并不是要求等待 2 天，而是要求申请时的剩余有效期必须大于 2 天。\n"
		# 	"\n"
		# 	"请先将媒体视频资源上传至「给我，镇泰塔台」，以增加通行证有效期。\n"
		# 	"有效期达到要求后，即可立即重新提交申请，无需等待。\n"
		# 	"\n"
		# 	"⚠️ 上传规则（请务必遵守）\n"
		# 	"1. 不同系列（不同人物）的媒体资源必须分批上传。\n"
		# 	"2. 严禁将不同系列（不同人物）的资源混合在同一批次上传。\n"
		# 	"3. 违反上述规则者，将直接列入黑名单。\n"
		# )

		text = (
			"❌ 入场审核未通过\n"
			"\n"
			"飞行通行证剩余有效期须超过 2 天（不是等待 2 天）；达标后可立即重新申请。\n"
			"\n"
			"请先将媒体视频上传给我 (T塔台)以延长有效期。\n"
			"\n"
			"⚠️ 上传规则：不同系列/人物须分批上传，严禁混批；违规将列入黑名单。"
		)

		await callback.answer(
			text,
			show_alert=True,
			cache_time=5,
		)
		return

	if AIRPORT_LOBBY_GROUP_ID == 0:
		await callback.answer("机场群组尚未配置，请联系塔台", show_alert=True, cache_time=0)
		return

	lock = AIRPORT_QUIZ_LOCKS.setdefault(user_id, asyncio.Lock())
	async with lock:
		now_timestamp = int(app_now().timestamp())
		retry_at = AIRPORT_QUIZ_RETRY_AT.get(user_id, 0)
		if retry_at > now_timestamp:
			await callback.answer(
				f"答题锁定中，请在 {FormatUtils.format_duration(retry_at - now_timestamp)} 后重新申请。",
				show_alert=True,
				cache_time=0,
			)
			return
		AIRPORT_QUIZ_RETRY_AT.pop(user_id, None)

		if AIRPORT_QUIZ_PASSED_UNTIL.get(user_id, 0) > now_timestamp:
			try:
				await _send_airport_join_request_invite(user_id)
			except Exception as exc:
				print(f"[AIRPORT_ACCESS] invite creation failed: {exc}", flush=True)
				await callback.answer(
					"考试已通过，但暂时无法建立机场邀请，请稍后重试。",
					show_alert=True,
					cache_time=0,
				)
				return
			await callback.answer("审核邀请已重新发送", cache_time=0)
			return

		if user_id in AIRPORT_QUIZ_PROGRESS:
			await callback.answer("考试正在进行，请完成目前的题目。", show_alert=True, cache_time=0)
			return

		AIRPORT_QUIZ_PROGRESS[user_id] = 0
		try:
			await bot.send_message(
				chat_id=user_id,
				text=_airport_quiz_text(0),
				reply_markup=_airport_quiz_keyboard(0),
			)
		except Exception as exc:
			AIRPORT_QUIZ_PROGRESS.pop(user_id, None)
			print(f"[AIRPORT_ACCESS] quiz delivery failed: {exc}", flush=True)
			await callback.answer(
				"暂时无法发送考试题目，请稍后重试。",
				show_alert=True,
				cache_time=0,
			)
			return

	await callback.answer(
		f"机场入场考试已发送，请完成 {len(AIRPORT_QUIZ_QUESTIONS)} 道单选题。",
		cache_time=0,
	)


@dp.callback_query(F.data.startswith("airport:quiz:"))
async def on_airport_quiz_answer(callback: CallbackQuery) -> None:
	if not callback.message or callback.message.chat.type != "private":
		await callback.answer("考试仅能在机器人私信中进行", show_alert=True, cache_time=0)
		return

	user_id = int(callback.from_user.id)
	try:
		_, _, question_text, option_text = str(callback.data).split(":", 3)
		question_index = int(question_text)
		option_index = int(option_text)
	except (TypeError, ValueError):
		await callback.answer("无效的考试选项", show_alert=True, cache_time=0)
		return

	lock = AIRPORT_QUIZ_LOCKS.setdefault(user_id, asyncio.Lock())
	async with lock:
		current_question = AIRPORT_QUIZ_PROGRESS.get(user_id)
		if current_question is None:
			await callback.answer("本次考试已结束，请重新申请。", show_alert=True, cache_time=0)
			return
		if question_index != current_question or not 0 <= question_index < len(AIRPORT_QUIZ_QUESTIONS):
			await callback.answer("题目已经更新，请回答目前显示的题目。", show_alert=True, cache_time=0)
			return

		_, options, correct_option = AIRPORT_QUIZ_QUESTIONS[question_index]
		if not 0 <= option_index < len(options):
			await callback.answer("无效的考试选项", show_alert=True, cache_time=0)
			return

		if option_index != correct_option:
			AIRPORT_QUIZ_PROGRESS.pop(user_id, None)
			AIRPORT_QUIZ_PASSED_UNTIL.pop(user_id, None)
			AIRPORT_QUIZ_RETRY_AT[user_id] = (
				int(app_now().timestamp()) + AIRPORT_QUIZ_RETRY_SECONDS
			)
			await callback.message.edit_text(
				"❌ 回答错误，本次考试未通过。\n\n"
				"请重新阅读机场核心精神，30 分钟后再申请答题。"
			)
			await callback.answer("回答错误，30 分钟后才能重新申请。", show_alert=True, cache_time=0)
			return

		next_question = question_index + 1
		if next_question < len(AIRPORT_QUIZ_QUESTIONS):
			AIRPORT_QUIZ_PROGRESS[user_id] = next_question
			await callback.message.edit_text(
				_airport_quiz_text(next_question),
				reply_markup=_airport_quiz_keyboard(next_question),
			)
			await callback.answer("回答正确，进入下一题。", cache_time=0)
			return

		AIRPORT_QUIZ_PROGRESS.pop(user_id, None)
		AIRPORT_QUIZ_PASSED_UNTIL[user_id] = (
			int(app_now().timestamp()) + AIRPORT_QUIZ_PASS_SECONDS
		)
		await callback.message.edit_text(
			f"✅ {len(AIRPORT_QUIZ_QUESTIONS)} 道题目全部答对，"
			"机场核心精神考试通过。"
		)
		await callback.answer("考试通过，正在建立审核邀请。", cache_time=0)
		try:
			await _send_airport_join_request_invite(user_id)
		except Exception as exc:
			print(f"[AIRPORT_ACCESS] invite creation failed after quiz: {exc}", flush=True)
			await bot.send_message(
				chat_id=user_id,
				text="考试已经通过，但暂时无法建立邀请；请稍后再次点击申请进入机场。",
				reply_markup=_airport_access_keyboard(),
			)


@dataclass(slots=True)
class AirportJoinContext:
	request: ChatJoinRequest
	user_id: int
	chat_id: int
	is_paid_invite: bool = False
	invite_link: str = ""
	invite_expire_timestamp: int = 0
	inviter_user_id: int = 0


@dataclass(frozen=True, slots=True)
class JoinRejection:
	code: str
	reason: str


def _build_join_context(join_request: ChatJoinRequest) -> AirportJoinContext:
	chat_id = int(join_request.chat.id)
	invite = join_request.invite_link
	invite_expire_date = getattr(invite, "expire_date", None) if invite else None
	invite_expire_timestamp = (
		int(invite_expire_date.timestamp()) if invite_expire_date else 0
	)
	inviter_user_id = (
		_parse_paid_invite_name(invite.name)
		if invite is not None and chat_id == AIRPORT_LOBBY_GROUP_ID
		else None
	)
	return AirportJoinContext(
		request=join_request,
		user_id=int(join_request.from_user.id),
		chat_id=chat_id,
		is_paid_invite=inviter_user_id is not None,
		invite_link=str(invite.invite_link) if invite is not None else "",
		invite_expire_timestamp=invite_expire_timestamp,
		inviter_user_id=inviter_user_id or 0,
	)


async def _is_member_of_chat(chat_id: int, user_id: int) -> bool:
	status = await get_chat_member(bot, chat_id, user_id)
	return _is_current_chat_member(status)




async def _get_join_rejection_reason(
	context: AirportJoinContext,
) -> JoinRejection | None:
	if await blacklist_store.is_blocked(context.user_id):
		return JoinRejection("blacklisted", "你目前无法申请进入机场。")

	now_timestamp = int(app_now().timestamp())
	user_expire = await user_expire_cache.get(context.user_id)
	remaining_seconds = max(
		0,
		(user_expire.expire_timestamp if user_expire else 0) - now_timestamp,
	)
	if remaining_seconds <= 2 * 24 * 60 * 60:
		text = (
			"❌ 入场审核未通过：\n飞行通行证有效时间需要超过 2 天。\n"
			"请先上传 10 个媒体资源 ( 给镇泰塔台机器人 )，再重新申请。\n"
			"\n"
			"‼️ 不同系列放在同批上传，将被拉黑，请分批上传。\n"
		)


		return JoinRejection("insufficient_time", text)

	if AIRPORT_QUIZ_PASSED_UNTIL.get(context.user_id, 0) <= now_timestamp:
		return JoinRejection(
			"quiz_required",
			(
				f"尚未完成 {len(AIRPORT_QUIZ_QUESTIONS)} 道机场核心精神单选题，"
				"请从申请按钮重新开始考试。"
			),
		)

	if context.chat_id == TERMINAL_CHANNEL_ID or context.chat_id == AIRPORT_DUTY_FREE_GROUP_ID:
		if not await _is_member_of_chat(
			AIRPORT_LOBBY_GROUP_ID,
			context.user_id,
		):
			return JoinRejection(
				"lobby_required",
				"请先加入航站大厅群组，再申请加入飞机场群组。",
			)

	return None


async def _reject_join_request(
	context: AirportJoinContext,
	reason: str,
	*,
	include_access_help: bool = True,
) -> None:
	try:
		await bot.send_message(
			chat_id=context.request.user_chat_id,
			text=f"{_airport_access_text()}",
			parse_mode="HTML" if include_access_help else None
		)


		text = f"❌ 入场审核未通过：{reason}"
		if context.is_paid_invite and include_access_help:
			after_30min = app_now() + timedelta(minutes=30)
			text += f"\n\n本邀请不会免除机场资格要求，本次申请不会占用此邀请连结。\n\n请在 {after_30min.strftime('%Y-%m-%d %H:%M:%S')} 之前完成申请，否则连结可能失效。"
		# if include_access_help:
		# 	text += f"\n\n{_airport_access_text()}"



		await bot.send_message(
			chat_id=context.request.user_chat_id,
			text=text,
			parse_mode="HTML" if include_access_help else None,
			reply_markup=_airport_access_keyboard() if include_access_help else None,
		)
	except Exception as exc:
		print(f"[AIRPORT_ACCESS] rejection notice failed: {exc}", flush=True)

	try:
		await bot.decline_chat_join_request(
			chat_id=context.chat_id,
			user_id=context.user_id,
		)
	except Exception as exc:
		print(f"[AIRPORT_ACCESS] join rejection failed: {exc}", flush=True)


async def _notify_join_retry(context: AirportJoinContext, text: str = "Telegram 暂时无法完成入场审核，请稍后使用原连结重试。") -> None:
	try:
		await bot.send_message(
			chat_id=context.request.user_chat_id,
			text=text,
		)
	except Exception as exc:
		print(f"[AIRPORT_ACCESS] retry notice failed: {exc}", flush=True)


def _remember_failed_join_invite(context: AirportJoinContext) -> None:
	if context.chat_id != AIRPORT_LOBBY_GROUP_ID or not context.invite_link:
		return
	now_timestamp = int(app_now().timestamp())
	if (
		context.invite_expire_timestamp > 0
		and context.invite_expire_timestamp <= now_timestamp
	):
		return
	PENDING_AIRPORT_JOIN_INVITES[context.user_id] = (
		context.invite_link,
		context.invite_expire_timestamp,
	)


async def _approve_join_request(context: AirportJoinContext) -> bool:
	try:
		await bot.approve_chat_join_request(
			chat_id=context.chat_id,
			user_id=context.user_id,
		)
		return True
	except Exception as exc:
		print(
			f"[AIRPORT_ACCESS] approval failed for user {context.user_id}, "
			f"chat {context.chat_id}: {exc}",
			flush=True,
		)
		return False


async def _consume_paid_invite(context: AirportJoinContext) -> None:
	USED_PAID_INVITES[context.invite_link] = int(app_now().timestamp())
	try:
		await bot.revoke_chat_invite_link(
			chat_id=context.chat_id,
			invite_link=context.invite_link,
		)
	except Exception as exc:
		print(
			f"[PAID_INVITE] revoke failed after approval for link "
			f"{context.invite_link}, applicant {context.user_id}, "
			f"inviter {context.inviter_user_id}: {exc}",
			flush=True,
		)


async def _reward_paid_invite_creator(context: AirportJoinContext) -> None:
	if not context.is_paid_invite:
		return
	if context.user_id == context.inviter_user_id:
		return

	inviter_lock = TAKEOFF_USER_LOCKS.setdefault(
		context.inviter_user_id,
		asyncio.Lock(),
	)
	async with inviter_lock:
		now_timestamp = int(app_now().timestamp())
		previous_user = await user_expire_cache.get(context.inviter_user_id)
		previous_expire_timestamp = (
			previous_user.expire_timestamp if previous_user else 0
		)
		base_timestamp = max(now_timestamp, previous_expire_timestamp)
		updated_user = await user_expire_cache.extend_minutes(
			context.inviter_user_id,
			PAID_INVITE_REWARD_MINUTES,
		)
		actual_added_seconds = max(
			0,
			updated_user.expire_timestamp - base_timestamp,
		)
		remaining_seconds = max(
			0,
			updated_user.expire_timestamp - int(app_now().timestamp()),
		)

	print(
		f"[PAID_INVITE] rewarded inviter {context.inviter_user_id} "
		f"{actual_added_seconds} seconds for applicant {context.user_id}",
		flush=True,
	)
	invited_user_name = str(context.request.from_user.full_name or context.inviter_user_id)
	inviter_user_id = (context.inviter_user_id)


	try:
		if actual_added_seconds > 0:
			text = (
				"🎉 推荐成功\n\n"
				f"你 ({inviter_user_id}) 建立的单人邀请已有一位旅客通过审核。\n"
				f"受邀旅客：{invited_user_name}。\n"
				f"飞行通行证奖励：。\n"
				f"本次实际增加：{FormatUtils.format_duration(actual_added_seconds)}。\n"
				f"当前剩余时间：{FormatUtils.format_duration(remaining_seconds)}。"
			)
		else:
			text = (
				"🎉 推荐成功\n\n"
				f"你 ({inviter_user_id}) 建立的单人邀请已有一位旅客通过审核。\n"
				f"受邀旅客：{invited_user_name}。\n"
				"由于飞行通行证已达到上限，本次未再增加期限。"
			)
		await bot.send_message(chat_id=context.inviter_user_id, text=text)
		if KEY_MAN_ID is not None:
			await bot.send_message(chat_id=KEY_MAN_ID, text=text)
	except Exception as exc:
		print(
			f"[PAID_INVITE] reward notice failed for inviter "
			f"{context.inviter_user_id}: {exc}",
			flush=True,
		)


async def _send_airport_welcome(user_id: int) -> None:
	welcome_notice = (
		"亲爱的旅客，欢迎加入「镇泰飞机场」。\n\n"
		"接下来，您可以通过以下设施开启旅程：\n\n"
		"🗼 使用「镇泰塔台」机器人提交与分享资源；\n"
		"🏢 前往「航站大厅」与其他旅客交流发言；\n"
		"🛫 进入「镇泰飞机场」频道搭乘航班，"
		"选择您想要搭乘并起飞的班机。\n\n"
		"各项设施已准备就绪，祝您航程愉快。"
	)
	await bot.send_message(chat_id=user_id, text=f"✅ {welcome_notice}")


async def _after_join_approved(context: AirportJoinContext) -> None:
	if context.is_paid_invite:
		await _consume_paid_invite(context)
		try:
			await _reward_paid_invite_creator(context)
		except Exception as exc:
			print(
				f"[PAID_INVITE] creator reward failed for inviter "
				f"{context.inviter_user_id}: {exc}",
				flush=True,
			)

	if context.chat_id == AIRPORT_LOBBY_GROUP_ID:
		PENDING_AIRPORT_JOIN_INVITES.pop(context.user_id, None)
		# TODO: 不再提供機場群連結
		# try:
		# 	await _send_airport_join_request_invite(
		# 		context.user_id,
		# 		request_plant_channel=1,
		# 	)
		# except Exception as exc:
		# 	print(
		# 		f"[AIRPORT_ACCESS] next-stage invite failed for user "
		# 		f"{context.user_id}: {exc}",
		# 		flush=True,
		# 	)
		# 	try:
		# 		await bot.send_message(
		# 			chat_id=context.request.user_chat_id,
		# 			text=(
		# 				"✅ 已通过审核并加入航站大厅。\n"
		# 				"暂时无法建立机场频道邀请，请稍后重新申请进入机场。"
		# 			),
		# 		)
		# 	except Exception:
		# 		pass
		# return

	if context.chat_id == TERMINAL_CHANNEL_ID:
		AIRPORT_QUIZ_PASSED_UNTIL.pop(context.user_id, None)
		try:
			await _send_airport_welcome(context.user_id)
		except Exception as exc:
			print(
				f"[AIRPORT_ACCESS] welcome notice failed for user "
				f"{context.user_id}: {exc}",
				flush=True,
			)


async def _process_join_request(context: AirportJoinContext) -> None:
	if (
		context.is_paid_invite
		and context.invite_link in USED_PAID_INVITES
	):
		remembered_invite = PENDING_AIRPORT_JOIN_INVITES.get(context.user_id)
		if remembered_invite and remembered_invite[0] == context.invite_link:
			PENDING_AIRPORT_JOIN_INVITES.pop(context.user_id, None)
		await _reject_join_request(
			context,
			"此单人邀请已经由其他申请者使用，请向邀请人索取新的连结。",
			include_access_help=False,
		)
		return

	try:
		rejection = await _get_join_rejection_reason(context)
	except BotKickedError as exc:
		await _notify_join_retry(context, str(exc))
		return
	except Exception as exc:
		print(
			f"[AIRPORT_ACCESS] eligibility check failed for user "
			f"{context.user_id}: {exc}",
			flush=True,
		)
		await _notify_join_retry(context)
		return

	if rejection:
		if rejection.code in {"insufficient_time", "quiz_required"}:
			_remember_failed_join_invite(context)
		await _reject_join_request(context, rejection.reason)
		return

	if not await _approve_join_request(context):
		await _notify_join_retry(context)
		return

	await _after_join_approved(context)

@dp.chat_join_request(F.chat.id.func(lambda chat_id: chat_id in {AIRPORT_LOBBY_GROUP_ID, TERMINAL_CHANNEL_ID, AIRPORT_DUTY_FREE_GROUP_ID}))
async def on_airport_join_request(join_request: ChatJoinRequest) -> None:
	if (
		AIRPORT_DUTY_FREE_MAINTENANCE
		and AIRPORT_DUTY_FREE_GROUP_ID != 0
		and int(join_request.chat.id) == AIRPORT_DUTY_FREE_GROUP_ID
	):
		try:
			await bot.decline_chat_join_request(
				chat_id=join_request.chat.id,
				user_id=join_request.from_user.id,
			)
		except Exception as exc:
			print(f"[DUTY_FREE] join rejection failed: {exc}", flush=True)
		return
	context = _build_join_context(join_request)
	if context.is_paid_invite:
		_prune_used_paid_invites()
		lock = PAID_INVITE_LOCKS.setdefault(context.invite_link, asyncio.Lock())
		async with lock:
			await _process_join_request(context)
		return

	await _process_join_request(context)


async def _send_lobby_welcome(user: User) -> None:
	display_name = escape(str(user.full_name or "新旅客"))
	mention = f'<a href="tg://user?id={int(user.id)}">{display_name}</a>'
	welcome_text = (
		f"🎉 欢迎抵达航站大厅，{mention}！\n\n"
		"🏢 航站大厅(本群)：与其他旅客交流，发言可延长飞行通行证。\n"
		# "🛫 飞机场：查看航班并获取资源。\n"
		# "🛍️ 免税店：不会直接展示预览图，也可与其他旅客交流，发言也可延长飞行通行证。"
		# f"{'(整修中)' if AIRPORT_DUTY_FREE_MAINTENANCE else ''}\n"
		"🗼 塔台：提交、分享资源与邀请他人。\n\n"
		"🛫 将「🎟 起飞码」传送给塔台，即可起飞\n"

		"请先和其他旅客进行有内容的交流。问候语、刷屏或为了取得时数而发送的无意义内容不会获得奖励。\n\n"
		"祝你候机愉快，航程顺利。"
	)

	airport_url = await _get_or_create_airport_invite_link()

	tower_url = (
		f"https://t.me/{bot_name}"
		if bot_name
		else "https://t.me/jczlp2bot"
	)
	# first_row = [InlineKeyboardButton(text="🛫 飞机场", url=airport_url)]
	first_row = []
	if not AIRPORT_DUTY_FREE_MAINTENANCE:
		duty_free_url = tower_url
		if AIRPORT_DUTY_FREE_GROUP_ID != 0:
			try:
				duty_free_url = await _get_or_create_chat_invite_link(
					chat_id=AIRPORT_DUTY_FREE_GROUP_ID,
					link_key="airport-duty-free-approved",
					link_name="airport-duty-free-approved-url",
					creates_join_request=True,
				)
			except Exception as exc:
				print(
					f"[AIRPORT_INVITE] duty free invite creation failed: {exc}",
					flush=True,
				)
		first_row.append(InlineKeyboardButton(text="🛍️ 免税店", url=duty_free_url))
	welcome_keyboard = InlineKeyboardMarkup(
		inline_keyboard=[
			first_row,
			[
				InlineKeyboardButton(text="🗼 塔台", url=tower_url),
				InlineKeyboardButton(text="🪧 指路牌", url="https://t.me/jczlp2bot"),
			],
		],
	)

	# todo: 暂时只给文字信息
	if TRADE_IMAGE_PATHS[0].is_file() and False:
		await bot.send_photo(
			chat_id=AIRPORT_LOBBY_GROUP_ID,
			photo=FSInputFile(TRADE_IMAGE_PATHS[0]),
			caption=welcome_text,
			parse_mode="HTML",
			reply_markup=welcome_keyboard,
		)
	else:
		await bot.send_message(
			chat_id=AIRPORT_LOBBY_GROUP_ID,
			text=welcome_text,
			parse_mode="HTML",
			reply_markup=welcome_keyboard,
		)


@dp.chat_member(F.chat.id.func(lambda chat_id: chat_id == AIRPORT_LOBBY_GROUP_ID))
async def on_airport_member_updated(update: ChatMemberUpdated) -> None:
	target_user = update.new_chat_member.user
	target_user_id = int(target_user.id)
	actor_user_id = int(update.from_user.id)

	if target_user.is_bot:
		return

	was_member = _is_current_chat_member(update.old_chat_member)
	is_member = _is_current_chat_member(update.new_chat_member)
	is_new_lobby_member = (
		int(update.chat.id) == AIRPORT_LOBBY_GROUP_ID
		and not was_member
		and is_member
	)
	if is_new_lobby_member:
		blacklist_entry = (
			await blacklist_store.get(target_user_id)
			if target_user_id not in ADMIN_USER_IDS
			else None
		)
		if blacklist_entry is not None:
			try:
				await _ban_user(
					user_id=target_user_id,
					reason="黑名单用户异常重新加入航站大厅",
					created_by=int(bot.id),
					expires_at=blacklist_entry.expires_at,
				)
			except Exception as exc:
				print(
					f"[LOBBY_WELCOME] failed to remove blacklisted user "
					f"{target_user_id}: {exc}",
					flush=True,
				)
			return

		# TODO: 不發送歡迎信息
		# try:
		# 	await _send_lobby_welcome(target_user)
		# except Exception as exc:
		# 	print(
		# 		f"[LOBBY_WELCOME] notice failed for user {target_user_id}: {exc}",
		# 		flush=True,
		# 	)
		return

	if target_user_id in ADMIN_USER_IDS:
		return
	if await blacklist_store.is_blocked(target_user_id):
		return
	if not was_member:
		return
	if update.new_chat_member.status != "left":
		return
	if actor_user_id != target_user_id:
		return

	chat_name = "航站大厅"
	expires_at = int(app_now().timestamp()) + 24 * 60 * 60
	reason = f"主动离开{chat_name}，系统自动加入黑名单一天"
	PENDING_AIRPORT_JOIN_INVITES.pop(target_user_id, None)
	
	# try:
	# 	_, group_ban_error = await _ban_user(
	# 		user_id=target_user_id,
	# 		reason=reason,
	# 		created_by=int(bot.id),
	# 		expires_at=expires_at,
	# 	)
	# except Exception as exc:
	# 	print(
	# 		f"[AUTO_BLACKLIST] failed for user {target_user_id}, "
	# 		f"chat {update.chat.id}: {exc}",
	# 		flush=True,
	# 	)
	# 	return

	# print(
	# 	f"[AUTO_BLACKLIST] user {target_user_id} voluntarily left "
	# 	f"{chat_name} ({update.chat.id}); ban error: {group_ban_error or 'none'}",
	# 	flush=True,
	# )
	# try:
	# 	await bot.send_message(
	# 		chat_id=target_user_id,
	# 		text=(
	# 			"🚫 已列入黑名单一天\n\n"
	# 			f"系统检测到你主动离开{chat_name}。\n"
	# 			"24 小时后将自动恢复申请资格。"
	# 		),
	# 	)
	# except Exception as exc:
	# 	print(
	# 		f"[AUTO_BLACKLIST] notice failed for user {target_user_id}: {exc}",
	# 		flush=True,
	# 	)


def _extract_automatic_forward_source(message: Message) -> tuple[int, int] | None:
	if not bool(message.is_automatic_forward):
		return None

	origin = message.forward_origin
	origin_chat = getattr(origin, "chat", None)
	origin_message_id = getattr(origin, "message_id", None)
	if origin_chat is not None and origin_message_id is not None:
		return int(origin_chat.id), int(origin_message_id)

	if message.forward_from_chat and message.forward_from_message_id:
		return (
			int(message.forward_from_chat.id),
			int(message.forward_from_message_id),
		)
	return None


@dp.message(
	F.chat.id.func(lambda chat_id: chat_id == AIRPORT_LOBBY_GROUP_ID),
	F.is_automatic_forward == True,
)
async def on_lobby_channel_auto_forward(message: Message) -> None:
	source_location = _extract_automatic_forward_source(message)
	if not source_location:
		return
	if source_location[0] != TERMINAL_CHANNEL_ID:
		return

	discussion_location = (int(message.chat.id), int(message.message_id))
	async with BATCH_LOCATION_LOCK:
		updated = await batch_store.update_discussion_location(
			source_location[0],
			source_location[1],
			discussion_location[0],
			discussion_location[1],
		)
		if not updated:
			PENDING_BATCH_DISCUSSION_LOCATIONS[source_location] = (
				discussion_location
			)
			PENDING_BATCH_DISCUSSION_LOCATIONS.move_to_end(source_location)
			while (
				len(PENDING_BATCH_DISCUSSION_LOCATIONS)
				> MAX_PENDING_BATCH_DISCUSSION_LOCATIONS
			):
				PENDING_BATCH_DISCUSSION_LOCATIONS.popitem(last=False)
			return

	print(
		f"[BATCH] discussion location updated "
		f"channel={source_location[0]}/{source_location[1]} "
		f"discussion={discussion_location[0]}/{discussion_location[1]}",
		flush=True,
	)


@dp.message(F.chat.id.func(lambda chat_id: chat_id in {AIRPORT_LOBBY_GROUP_ID, TERMINAL_CHANNEL_ID, AIRPORT_DUTY_FREE_GROUP_ID}), F.text)
async def on_reward_group_message(message: Message) -> None:
	if not message.from_user or message.from_user.is_bot:
		return
	text = (message.text or "").strip()
	if len(text) < 2 or text.startswith("/"):
		return

	if any(ignored_text in text for ignored_text in IGNORED_TEXT_SUBSTRINGS):
		return


	user_id = int(message.from_user.id)
	async with MESSAGE_REWARD_LOCKS.setdefault(user_id, asyncio.Lock()):
		now_timestamp = int(app_now().timestamp())
		previous_user_expire = await user_expire_cache.get(user_id)
		if (
			previous_user_expire
			and now_timestamp - previous_user_expire.group_message_timestamp < 60
		):
			# print(f"[MESSAGE_REWARD] user {user_id} message too frequent, skip reward -{now_timestamp - previous_user_expire.group_message_timestamp}", flush=True)
			return

		base_timestamp = max(
			now_timestamp,
			previous_user_expire.expire_timestamp if previous_user_expire else 0,
		)
		user_expire = await user_expire_cache.extend_minutes(
			user_id,
			MESSAGE_REWARD_MINUTES,
			group_message_timestamp=now_timestamp,
		)
		actual_added_minutes = max(
			0,
			(user_expire.expire_timestamp - base_timestamp) // 60,
		)
		print(
			f"[MESSAGE_REWARD] user {user_id} granted "
			f"{actual_added_minutes}/{MESSAGE_REWARD_MINUTES} minutes",
			flush=True,
		)


@dp.channel_post(
	F.chat.id.in_(APRON_CHANNEL_IDS),
	F.document | F.photo | F.video | F.audio | F.voice | F.animation | F.sticker,
)
async def on_apron_channel_media(message: Message) -> None:
	"""
	Print the reusable Telegram file_id of media posted to the apron channel.
	消息会在 _send_media_forward_to_destination 删除
	"""
	try:
		print(
			f"[APRON_MEDIA] received media in apron channel {message.chat.id}",
			flush=True,
		)
		_, file_id = _extract_media_info(message)
		#todo 因为在 apron ,所以 file_id 可以共用
	except ValueError as exc:
		print(f"[APRON_MEDIA] failed to extract media info: {exc}", flush=True)
		return
	print(file_id, flush=True)


class XManReplyFilter(BaseFilter):
	async def __call__(self, message: Message) -> bool:
		if not message.from_user:
			return False
		x_man_bot_id = int(SharedConfig.get("x_man_bot_id", 0) or 0)
		return x_man_bot_id > 0 and int(message.from_user.id) == x_man_bot_id


def _get_x_man_reply_file_id(message: Message, expected_uid: str | None = None) -> str | None:
	try:
		_, file_id = _extract_media_info(message)
	except ValueError:
		return "na"
	if expected_uid:
		try:
			if _extract_media_unique_id(message) != expected_uid:
				return None
		except ValueError:
			return None
	return file_id


@dp.message(F.chat.type == "private", XManReplyFilter())
async def on_x_man_reply(message: Message) -> None:
	pending_reply = X_MAN_PENDING_REPLY
	pending_file_unique_id = X_MAN_PENDING_FILE_UNIQUE_ID
	if (
		pending_reply is None
		or pending_reply.done()
		or not pending_file_unique_id
	):
		print("[X_MAN] received an unexpected reply", flush=True)
		return

	replied_message = message.reply_to_message
	if replied_message is None:
		print("[X_MAN] response is not a reply to a request", flush=True)
		return

	if (
		X_MAN_PENDING_REQUEST_MESSAGE_ID is not None
		and replied_message.message_id != X_MAN_PENDING_REQUEST_MESSAGE_ID
	):
		print("[X_MAN] reply does not match the pending request", flush=True)
		return

	replied_file_unique_id = str(
		replied_message.text or replied_message.caption or ""
	).strip()
	if replied_file_unique_id != pending_file_unique_id:
		print(
			f"[X_MAN] reply file_unique_id mismatch: "
			f"expected={pending_file_unique_id} actual={replied_file_unique_id}",
			flush=True,
		)
		return

	reply_id = _get_x_man_reply_file_id(message, pending_file_unique_id)
	if reply_id is not None:
		pending_reply.set_result(reply_id)


class UserbotRecoveryMediaFilter(BaseFilter):
	async def __call__(self, message: Message) -> bool:
		pending_reply = BACKUP_MAN_PENDING_REPLY
		if (
			pending_reply is None
			or pending_reply.done()
			or message.from_user is None
			or BACKUP_MAN_PENDING_USERBOT_ID is None
			or int(message.from_user.id) != BACKUP_MAN_PENDING_USERBOT_ID
		):
			return False
		try:
			return _extract_media_unique_id(message) == BACKUP_MAN_PENDING_FILE_UNIQUE_ID
		except ValueError:
			return False


@dp.message(
	F.chat.type == "private",
	F.document | F.photo | F.video | F.audio | F.voice | F.animation | F.sticker,
	UserbotRecoveryMediaFilter(),
)
async def on_userbot_recovery_media(message: Message) -> None:
	pending_reply = BACKUP_MAN_PENDING_REPLY
	if pending_reply is None or pending_reply.done():
		return
	pending_reply.set_result(_get_x_man_reply_file_id(message))



def parse_bj_tag_for_file(tag_str):
	tag_cn_list = []
	if tag_str:
	   # 将 tag_str 按空白符号分割
		tag_list = tag_str.split()
		for tag in tag_list:
			# 移除 tag 前的 #
			tag = tag.lstrip('#')

			tag_mapping = {
				"白种人": "白人",
				"黑种人": "黑人",
				"露脸": "有露脸",
				"遮挡": "带了面罩",
				"未露脸": "没有露脸",
				"无毛": "高年级_小五",
				"中毛": "少年_高中",
				"黑森林": "少年_高中",
				"幼儿": "低年级_小二",
				"小学": "低年级_小二",
				"初中": "初毛",
				"高中": "少年_高中",
				"合法": "少年_高中",
				"清水": "没有裸体",
				"写真": "正太主题汇整",
				"动画": "卡通动漫",
				"母子": "正太与阿姨",
				"肛交": "爆菊",
				"口交": "口交",
				"足交": "恋足",
				"自撸": "撸管",
				"射精": "射精",
				"展示": "正太独秀",
				"摸": "手交",
				"偷拍": "偷拍",
				"胖太": "胖太",
				"TK挠痒": "瘙痒",
				"SP打屁股": "打屁股",
				"恋物": "恋物",
				"猎奇重口": "猎奇",
				"医学类": "医学",
				"霸凌": "霸凌",
				"监视": "监视器",
				"直播录屏": "直播",
				"冰淇淋": "冰淇淋",
				"奶黄包": "奶黄包",
				"眼镜哥": "眼镜哥系列",
				"西边的风":"西边的风",
				"日本全方位":"日本全方位",
				"小孩不笨":"小孩不笨",  #
				"网调大神":"网调大神",  #
				"猫系列":"猫系列",
				"雨花石":"雨花石系列",
				"早点睡觉caodidi":"Caodidi系列",
				"BB嵬":"BB嵬",
				"we出品":"WE系列",
				"堂山天草":"堂山",
				"么么哒视频":"么么哒视频", #
				"么么哒举牌原创":"么么哒举牌原创", #
				"小6童模":"小六摄影",
				"ledi二维码":"二维码系列"
			}

			# 替换标签
			tag = tag_mapping.get(tag, tag)  # 如果 tag 不在映射中，就保留原值
			tag_cn_list.append(tag)

	return tag_cn_list


def _extract_caption(message: Message) -> dict:
	"""打印并返回 caption 开头至首个 💽 或 📹 之前的内容。"""
	print(f"{message}",flush=True)
	tag_string = ""
	for text, entities in (
		(message.text or "", message.entities or []),
		(message.caption or "", message.caption_entities or []),
	):
		# Telegram 的 entity 偏移和长度以 UTF-16 编码单元计算。
		encoded_text = text.encode("utf-16-le")
		for entity in entities:
			if getattr(entity.type, "value", entity.type) == "hashtag":
				tag = encoded_text[
					entity.offset * 2:(entity.offset + entity.length) * 2
				].decode("utf-16-le")
				tag_string += f" {tag}"


	caption = message.caption or ""
	if not caption:
		return {}

	tag_dic = []
	if tag_string:
		tag_dic = parse_bj_tag_for_file(tag_string)

	positions = [position for marker in ("🖼️","💽", "📹","📦") if (position := caption.find(marker)) >= 0]
	content = caption[:min(positions, default=len(caption))]
	content = EmojiUtils.strip_leading_emoji_brackets(content)

	return {"content": content, "tag_dic": tag_dic}


@dp.message(
	F.chat.type == "private",
	F.document | F.photo | F.video | F.audio | F.voice | F.animation | F.sticker,
)
async def on_media(message: Message) -> None:
	if not message.from_user:
		return
	if await blacklist_store.is_blocked(int(message.from_user.id)):
		return

	key = (message.chat.id, message.from_user.id)
	try:
		file_type, file_id = _extract_media_info(message)
		media_info = _extract_caption(message)

		global receive_file_id
		receive_file_id = file_id
		print(f"file_type={file_type}, file_id={file_id}", flush=True)

		file_unique_id = _extract_media_unique_id(message)
	except ValueError as exc:
		await message.reply(f"❌ 无法识别媒体: {exc}")
		return

	# storyboard_integration.enqueue_video(
	# 	message, bot=bot, telegram_call=_telegram_call_with_retry, first_frame_only=True,
	# 	file_unique_id=file_unique_id, receipt_timeout=BACKUP_MAN_REPLY_TIMEOUT_SECONDS,
	# )

	if await received_media_store.is_accepted(file_unique_id):
		batch_ids = await received_media_store.get_batch_ids([file_unique_id])
		batch_id = batch_ids.get(file_unique_id)
		if batch_id:
			notice = f"此媒体已经收过，已收录于批次 {batch_id}，本批未计入"
		else:
			notice = "此媒体已经收过，但找不到原批次编号，本批未计入"
		await _notify_media_limit(message, notice)
		return

	lock = USER_MEDIA_LOCKS.setdefault(key, asyncio.Lock())
	async with lock:
		if USER_MEDIA_PENDING.get(key, 0) >= MAX_USER_PENDING:
			await _notify_media_limit(message, "发送速度过快，请稍后再试")
			return

		# 必须在锁内重新读取；多个相册项目会并发进入此处理器。
		session = UPLOAD_SESSIONS.get(key)
		if session and int(session["accepted_count"]) >= MAX_BATCH_MEDIA:
			await _notify_media_limit(
				message,
				"每批最多上传 10 个媒体，多余媒体未加入",
				show_cancel_upload=True,
			)
			return

		if not session:
			session = {
				"items": [],
				"file_unique_ids": set(),
				"accepted_count": 0,
				"processed_count": 0,
				"tag_dic": [],
				"panel_message_id": None,
				"cancel_notice_message_ids": set(),
			}
			UPLOAD_SESSIONS[key] = session

		file_unique_ids = session.setdefault(
			"file_unique_ids",
			{
				str(item.get("file_unique_id", ""))
				for item in session.get("items", [])
			},
		)

		if file_unique_id in file_unique_ids:
			await _notify_media_limit(message, "此媒体已在当前批次中，本批未重复加入")
			return
		file_unique_ids.add(file_unique_id)

		try:
			MEDIA_QUEUE.put_nowait((message, session))
		except asyncio.QueueFull:
			file_unique_ids.discard(file_unique_id)
			if int(session["accepted_count"]) == 0:
				UPLOAD_SESSIONS.pop(key, None)
			await _notify_media_limit(message, "系统正在处理较多媒体，请稍后再试")
			return

		caption_content = str(media_info.get("content", "") or "").strip()
		if caption_content and not session.get("batch_content"):
			session["batch_content"] = caption_content
		media_tags = _normalize_tag_list(media_info.get("tag_dic", []))
		if media_tags:
			session["tag_dic"] = _ordered_tags(
				_normalize_tag_list(session.get("tag_dic", [])) + media_tags
			)
		session["accepted_count"] = int(session["accepted_count"]) + 1
		USER_MEDIA_PENDING[key] = USER_MEDIA_PENDING.get(key, 0) + 1
		try:
			# 入队后立即给用户反馈；后续媒体只更新同一个面板。
			await _update_upload_panel(message, session)
		except Exception as exc:
			print(f"[UPLOAD_PANEL] immediate update failed: {exc}", flush=True)


def _build_takeoff_admin_keyboard(
	uploader_id: int,
	source_chat_id: int,
	source_message_id: int,
) -> list[list[InlineKeyboardButton]]:
	return [
		[
			InlineKeyboardButton(
				text="🚫 删除消息并拉黑上传者",
				callback_data=(
					f"ta:b:{uploader_id}:{source_chat_id}:{source_message_id}"
				),
			),
		],
		[
			InlineKeyboardButton(
				text="🗑 删除消息",
				callback_data=f"ta:d:{source_chat_id}:{source_message_id}",
			),
		],
		[
			InlineKeyboardButton(
				text="🦶 踢出用户",
				callback_data=(
					f"ta:k:{uploader_id}:{source_chat_id}:{source_message_id}"
				),
			),
		],
	]


def _build_takeoff_kick_reason_keyboard(
	uploader_id: int,
	source_chat_id: int,
	source_message_id: int,
) -> InlineKeyboardMarkup:
	rows = [
		[
			InlineKeyboardButton(
				text=reason,
				callback_data=(
					f"ta:kr:{code}:{uploader_id}:"
					f"{source_chat_id}:{source_message_id}"
				),
			)
		]
		for code, reason in TAKEOFF_KICK_REASONS.items()
	]
	rows.append([
		InlineKeyboardButton(
			text="❌ 取消",
			callback_data=(
				f"ta:kr:cancel:{uploader_id}:"
				f"{source_chat_id}:{source_message_id}"
			),
		)
	])
	return InlineKeyboardMarkup(inline_keyboard=rows)


def _takeoff_kick_processing_keyboard() -> InlineKeyboardMarkup:
	return InlineKeyboardMarkup(inline_keyboard=[[
		InlineKeyboardButton(
			text="⏳ 正在移除用户",
			callback_data="ta:kp:wait",
		),
	]])


@dp.callback_query(F.data == "ta:kp:wait")
async def on_takeoff_kick_processing(callback: CallbackQuery) -> None:
	await callback.answer("正在处理，请勿重复操作")


@dp.callback_query(F.data.startswith("ta:k:"))
async def on_takeoff_admin_kick_menu(callback: CallbackQuery) -> None:
	if int(callback.from_user.id) not in ADMIN_USER_IDS:
		await callback.answer("❌ 你没有权限执行此操作", show_alert=True)
		return
	if not callback.message:
		await callback.answer("无法获取消息", show_alert=True)
		return

	parts = str(callback.data or "").removeprefix("ta:k:").split(":")
	if len(parts) != 3:
		await callback.answer("踢出用户参数无效", show_alert=True)
		return
	uploader_id = ParseUtils._parse_positive_user_id(parts[0])
	source_chat_text = parts[1]
	source_message_id = ParseUtils._parse_positive_user_id(parts[2])
	if (
		uploader_id is None
		or not source_chat_text.lstrip("-").isdigit()
		or int(source_chat_text) == 0
		or source_message_id is None
	):
		await callback.answer("踢出用户参数无效", show_alert=True)
		return
	if uploader_id in ADMIN_USER_IDS:
		await callback.answer("❌ 不能踢出管理员", show_alert=True)
		return
	if await blacklist_store.is_blocked(uploader_id):
		await callback.answer("该用户已在黑名单中，不能执行普通踢出", show_alert=True)
		return
	action_key = (
		int(callback.message.chat.id),
		int(callback.message.message_id),
		uploader_id,
	)
	lock = TAKEOFF_KICK_LOCKS.setdefault(uploader_id, asyncio.Lock())
	if lock.locked() or TAKEOFF_KICK_ACTION_STATE.get(action_key) in {
		"processing",
		"completed",
	}:
		await callback.answer("该用户正在处理或已经处理完成", show_alert=True)
		return
	if callback.message.reply_markup:
		TAKEOFF_KICK_ORIGINAL_MARKUPS[action_key] = callback.message.reply_markup

	await callback.message.edit_reply_markup(
		reply_markup=_build_takeoff_kick_reason_keyboard(
			uploader_id,
			int(source_chat_text),
			source_message_id,
		)
	)
	await callback.answer("请选择移除理由")


@dp.callback_query(F.data.startswith("ta:kr:"))
async def on_takeoff_admin_kick_reason(callback: CallbackQuery) -> None:
	if int(callback.from_user.id) not in ADMIN_USER_IDS:
		await callback.answer("❌ 你没有权限执行此操作", show_alert=True)
		return
	if not callback.message:
		await callback.answer("无法获取消息", show_alert=True)
		return

	parts = str(callback.data or "").removeprefix("ta:kr:").split(":")
	if len(parts) != 4:
		await callback.answer("移除理由参数无效", show_alert=True)
		return
	reason_code = parts[0]
	uploader_id = ParseUtils._parse_positive_user_id(parts[1])
	source_chat_text = parts[2]
	source_message_id = ParseUtils._parse_positive_user_id(parts[3])
	if (
		uploader_id is None
		or not source_chat_text.lstrip("-").isdigit()
		or int(source_chat_text) == 0
		or source_message_id is None
	):
		await callback.answer("移除理由参数无效", show_alert=True)
		return
	source_chat_id = int(source_chat_text)
	action_key = (
		int(callback.message.chat.id),
		int(callback.message.message_id),
		uploader_id,
	)
	lock = TAKEOFF_KICK_LOCKS.setdefault(uploader_id, asyncio.Lock())

	if reason_code == "cancel":
		if lock.locked() or TAKEOFF_KICK_ACTION_STATE.get(action_key) in {
			"processing",
			"completed",
		}:
			await callback.answer("该用户正在处理或已经处理完成", show_alert=True)
			return
		original_markup = TAKEOFF_KICK_ORIGINAL_MARKUPS.pop(action_key, None)
		if original_markup is None:
			original_markup = InlineKeyboardMarkup(
				inline_keyboard=_build_takeoff_admin_keyboard(
					uploader_id,
					source_chat_id,
					source_message_id,
				)
			)
		await callback.message.edit_reply_markup(reply_markup=original_markup)
		await callback.answer("已取消")
		return

	reason = TAKEOFF_KICK_REASONS.get(reason_code)
	if not reason:
		await callback.answer("未知的移除理由", show_alert=True)
		return
	if uploader_id in ADMIN_USER_IDS:
		await callback.answer("❌ 不能踢出管理员", show_alert=True)
		return
	if await blacklist_store.is_blocked(uploader_id):
		await callback.answer("该用户已在黑名单中，不能执行普通踢出", show_alert=True)
		return
	if TERMINAL_CHANNEL_ID == 0 or AIRPORT_LOBBY_GROUP_ID == 0:
		await callback.answer("飞机场或航站大厅尚未配置", show_alert=True)
		return

	if lock.locked() or TAKEOFF_KICK_ACTION_STATE.get(action_key) in {
		"processing",
		"completed",
	}:
		await callback.answer("该用户正在处理或已经处理完成", show_alert=True)
		return

	async with lock:
		if TAKEOFF_KICK_ACTION_STATE.get(action_key) in {"processing", "completed"}:
			await callback.answer("该用户正在处理或已经处理完成", show_alert=True)
			return
		await callback.message.edit_reply_markup(
			reply_markup=_takeoff_kick_processing_keyboard()
		)
		TAKEOFF_KICK_ACTION_STATE[action_key] = "processing"
		try:
			await callback.answer("正在执行移除")
		except Exception as exc:
			print(f"[TAKEOFF_KICK] callback answer failed: {exc}", flush=True)

		notice_errors: list[str] = []
		try:
			await _telegram_call_with_retry(
				f"notify kicked uploader {uploader_id}",
				lambda: bot.send_message(
					chat_id=uploader_id,
					text=(
						"🦶 机场移除通知\n\n"
						"你将被移出「镇泰飞机场」与「航站大厅」。\n"
						f"移除理由：{reason}\n\n"
						"本次不是黑名单封禁，之后仍可按照届时的规则重新申请。"
					),
				),
			)
		except Exception as exc:
			notice_errors.append(f"私聊通知失败：{exc}")
			print(
				f"[TAKEOFF_KICK] user notice failed for {uploader_id}: {exc}",
				flush=True,
			)

		try:
			await _telegram_call_with_retry(
				f"broadcast kicked uploader {uploader_id}",
				lambda: bot.send_message(
					chat_id=AIRPORT_LOBBY_GROUP_ID,
					text=(
						"🦶 成员移除公告\n\n"
						f'<a href="tg://user?id={uploader_id}">旅客 {uploader_id}</a> '
						"将被移出机场。\n"
						f"理由：{reason}"
					),
					parse_mode="HTML",
				),
			)
		except Exception as exc:
			notice_errors.append(f"大厅公告失败：{exc}")
			print(
				f"[TAKEOFF_KICK] lobby broadcast failed for {uploader_id}: {exc}",
				flush=True,
			)

		airport_ok, airport_result, airport_participant_error = (
			await _remove_inactive_user_from_chat(
				TERMINAL_CHANNEL_ID,
				uploader_id,
				"飞机场",
			)
		)
		lobby_ok, lobby_result, lobby_participant_error = (
			await _remove_inactive_user_from_chat(
				AIRPORT_LOBBY_GROUP_ID,
				uploader_id,
				"航站大厅",
			)
		)
		airport_ok = airport_ok or airport_participant_error
		lobby_ok = lobby_ok or lobby_participant_error

		if not airport_ok or not lobby_ok:
			TAKEOFF_KICK_ACTION_STATE.pop(action_key, None)
			await callback.message.edit_reply_markup(
				reply_markup=_build_takeoff_kick_reason_keyboard(
					uploader_id,
					source_chat_id,
					source_message_id,
				)
			)
			result_lines = [
				"❌ 用户移除未全部完成，通行证数据已保留。",
				airport_result,
				lobby_result,
			]
			result_lines.extend(notice_errors)
			await callback.message.reply("\n".join(result_lines))
			return

		try:
			await _delete_inactive_user_data(uploader_id)
		except Exception as exc:
			TAKEOFF_KICK_ACTION_STATE.pop(action_key, None)
			await callback.message.edit_reply_markup(
				reply_markup=_build_takeoff_kick_reason_keyboard(
					uploader_id,
					source_chat_id,
					source_message_id,
				)
			)
			await callback.message.reply(f"❌ 用户已移出，但通行证数据删除失败：{exc}")
			return

		TAKEOFF_KICK_ACTION_STATE[action_key] = "completed"
		TAKEOFF_KICK_ORIGINAL_MARKUPS.pop(action_key, None)
		await callback.message.edit_reply_markup(reply_markup=None)
		print(
			f"[TAKEOFF_KICK] removed user {uploader_id}, reason={reason}; "
			f"{airport_result}; {lobby_result}; pass data deleted",
			flush=True,
		)
		result_lines = [
			"✅ 用户移除完成",
			f"用户：{uploader_id}",
			f"理由：{reason}",
			airport_result,
			lobby_result,
			"通行证数据已删除。",
		]
		result_lines.extend(notice_errors)
		await callback.message.reply("\n".join(result_lines))


@dp.callback_query(F.data.startswith("ta:b:"))
async def on_takeoff_admin_blacklist(callback: CallbackQuery) -> None:
	if int(callback.from_user.id) not in ADMIN_USER_IDS:
		await callback.answer("❌ 你没有权限执行此操作", show_alert=True)
		return
	if not callback.message:
		await callback.answer("无法获取消息", show_alert=True)
		return

	payload = str(callback.data or "").removeprefix("ta:b:")
	parts = payload.split(":")
	if len(parts) != 3:
		await callback.answer("消息位置参数无效", show_alert=True)
		return
	target_user_id = ParseUtils._parse_positive_user_id(parts[0])
	source_chat_text = parts[1]
	source_message_id = ParseUtils._parse_positive_user_id(parts[2])
	if (
		target_user_id is None
		or not source_chat_text.lstrip("-").isdigit()
		or int(source_chat_text) == 0
		or source_message_id is None
	):
		await callback.answer("上传者或消息位置参数无效", show_alert=True)
		return
	source_chat_id = int(source_chat_text)
	if target_user_id in ADMIN_USER_IDS:
		await callback.answer("❌ 不能封禁管理员", show_alert=True)
		return

	_, group_ban_error = await _ban_user(
		target_user_id,
		"管理员取件审核后拉黑",
		int(callback.from_user.id),
	)
	delete_error = ""
	try:
		await bot.delete_message(
			chat_id=source_chat_id,
			message_id=source_message_id,
		)
	except Exception as exc:
		delete_error = str(exc)
		print(
			f"[TAKEOFF_ADMIN] source message delete failed for "
			f"{source_chat_id}/{source_message_id}: {exc}",
			flush=True,
		)

	if not group_ban_error and not delete_error:
		try:
			await callback.message.edit_reply_markup(reply_markup=None)
		except Exception as exc:
			print(f"[TAKEOFF_ADMIN] keyboard cleanup failed: {exc}", flush=True)
		await callback.answer("已删除群消息并拉黑上传者", show_alert=True)
	elif group_ban_error and delete_error:
		await callback.answer(
			"已写入黑名单，但删除群消息和移出群组均失败，请查看日志",
			show_alert=True,
		)
	elif group_ban_error:
		await callback.answer(
			"已删除群消息并写入黑名单，但移出群组失败，请查看日志",
			show_alert=True,
		)
	else:
		await callback.answer(
			"已拉黑并移出上传者，但删除群消息失败，请查看日志",
			show_alert=True,
		)


@dp.callback_query(F.data.startswith("ta:d:"))
async def on_takeoff_admin_delete(callback: CallbackQuery) -> None:
	if int(callback.from_user.id) not in ADMIN_USER_IDS:
		await callback.answer("❌ 你没有权限执行此操作", show_alert=True)
		return
	if not callback.message:
		await callback.answer("无法获取消息", show_alert=True)
		return

	payload = str(callback.data or "").removeprefix("ta:d:")
	parts = payload.split(":")
	if len(parts) != 2:
		await callback.answer("消息位置参数无效", show_alert=True)
		return
	source_chat_text = parts[0]
	source_message_id = ParseUtils._parse_positive_user_id(parts[1])
	if (
		not source_chat_text.lstrip("-").isdigit()
		or int(source_chat_text) == 0
		or source_message_id is None
	):
		await callback.answer("消息位置参数无效", show_alert=True)
		return
	source_chat_id = int(source_chat_text)

	try:
		await bot.delete_message(
			chat_id=source_chat_id,
			message_id=source_message_id,
		)
	except Exception as exc:
		print(
			f"[TAKEOFF_ADMIN] source message delete failed for "
			f"{source_chat_id}/{source_message_id}: {exc}",
			flush=True,
		)
		await callback.answer("删除群消息失败，请查看日志", show_alert=True)
		return
	try:
		await callback.message.edit_reply_markup(reply_markup=None)
	except Exception as exc:
		print(f"[TAKEOFF_ADMIN] keyboard cleanup failed: {exc}", flush=True)
	await callback.answer("群消息已删除")


@dp.callback_query(F.data.startswith("takeoff:ban"))
async def on_takeoff_ban(callback: CallbackQuery) -> None:
	if not callback.message:
		await callback.answer("无法获取消息", show_alert=True)
		return

	entities = [
		*(getattr(callback.message, "entities", None) or []),
		*(getattr(callback.message, "caption_entities", None) or []),
	]

	for entity in entities:
		entity_type = getattr(entity.type, "value", entity.type)
		entity_url = str(entity.url or "")
		if entity_type != "text_link" or not entity_url.startswith("https://b.oy/"):
			continue

		try:
			parse_text = entity_url.removeprefix("https://b.oy/")
			token = UtfConverter.unicode_cjk_to_telegram(parse_text)
			parsed = UtfConverter.parse_file_token(token)
			owner_user_id = int(parsed["user_id"])
			requester_user_id = int(callback.from_user.id)
		except Exception as exc:
			await callback.answer(f"解析 Owner 失败: {exc}", show_alert=True)
			return

		if requester_user_id != owner_user_id:
			await callback.answer("❌ 你不是机长，无法停飞此班机", show_alert=True)
			return

		try:
			await callback.message.delete()
		except Exception as delete_exc:
			print(f"[TAKEOFF_BAN] delete failed: {delete_exc}", flush=True)
			try:
				await callback.message.edit_reply_markup(
					reply_markup=InlineKeyboardMarkup(
						inline_keyboard=[[
							InlineKeyboardButton(
								text="已停飞",
								callback_data="takeoff:grounded",
							)
						]]
					)
				)
			except Exception as edit_exc:
				await callback.answer(f"停飞失败: {edit_exc}", show_alert=True)
				return

		await callback.answer("机长已停飞此班机", show_alert=True)
		return

	print(f"消息中找不到有效的取件码链接=>{callback.message}")
	await callback.answer("消息中找不到有效的取件码链接", show_alert=True)


@dp.callback_query(F.data == "takeoff:grounded")
async def on_takeoff_grounded(callback: CallbackQuery) -> None:
	await callback.answer("机长已停飞此班机", show_alert=True)


def _extract_takeoff_code(message: Message) -> str | None:
	entities = [
		*(getattr(message, "entities", None) or []),
		*(getattr(message, "caption_entities", None) or []),
	]
	for entity in entities:
		entity_type = getattr(entity.type, "value", entity.type)
		entity_url = str(getattr(entity, "url", "") or "")
		if entity_type == "text_link" and entity_url.startswith("https://b.oy/"):
			parse_text = entity_url.removeprefix("https://b.oy/")
			if parse_text:
				return parse_text
	return None


def _ceil_div(value: int, divisor: int) -> int:
	if value <= 0:
		return 0
	return (value + divisor - 1) // divisor


async def _get_first_takeoff_batch_id(send_result: dict[str, Any]) -> str | None:
	try:
		file_unique_ids: list[str] = []
		for sent_message in send_result.get("sent_media_messages", []):
			try:
				file_unique_ids.append(_extract_media_unique_id(sent_message))
			except ValueError as exc:
				print(
					f"[TAKEOFF] output media has no file_unique_id: {exc}",
					flush=True,
				)

		batch_ids_by_file = await received_media_store.get_batch_ids(file_unique_ids)
		first_batch_id = next(
			(
				batch_id
				for file_unique_id in file_unique_ids
				if (batch_id := batch_ids_by_file.get(file_unique_id))
			),
			None,
		)
		missing_count = sum(
			1
			for file_unique_id in file_unique_ids
			if not batch_ids_by_file.get(file_unique_id)
		)
		print(
			f"[TAKEOFF] delivered batch_id={first_batch_id or 'None'} "
			f"media_count={len(file_unique_ids)} missing_batch_count={missing_count}",
			flush=True,
		)
		return first_batch_id
	except Exception as exc:
		print(f"[TAKEOFF] batch_id lookup failed: {exc}", flush=True)
		return None


@dp.callback_query(F.data.startswith("takeoff:batch:"))
async def on_takeoff_batch_id(callback: CallbackQuery) -> None:
	batch_id = str(callback.data or "").removeprefix("takeoff:batch:").strip()
	if not batch_id:
		await callback.answer("此飞行申请已失效", show_alert=True, cache_time=0)
		return

	# tower_bot = f"{bot_name}" if bot_name else "jczlp2bot"
	tower_bot = "jczlp2bot"
	text = f"""
🎫 <code>{tower_bot}_{batch_id}</code>

<i>请发送至塔台 <code>@{tower_bot}</code>，即可起飞 ✈️</i>。
"""
	try:
		await bot.send_message(
			chat_id=callback.from_user.id,
			text=text.strip(),
			parse_mode="HTML",
		)
	except Exception as exc:
		print(f"[TAKEOFF] batch_id message failed: {exc}", flush=True)
		await callback.answer("起飞许可编号发送失败，请稍后重试", show_alert=True)
		return
	await callback.answer(cache_time=0)


@dp.callback_query(F.data.startswith("takeoff:fly"))
async def on_takeoff(callback: CallbackQuery) -> None:
	if not callback.message:
		await callback.answer("无法获取消息", show_alert=True)
		return

	parse_text = _extract_takeoff_code(callback.message)
	if not parse_text:
		
		await callback.answer("消息中找不到有效的取件码链接", show_alert=True)
		return

	reader_user_id = int(callback.from_user.id)
	result = await on_takeoff_fly(reader_user_id, parse_text, message=callback.message)
	await callback.answer(**result["answer"])


async def on_takeoff_fly(
	reader_user_id: int,
	parse_text: str,
	*,
	message: Message,
) -> dict[str, Any]:
	"""处理起飞申请，返回 ok 与 answer，由调用方根据结果回应用户。"""
	is_admin  = False
	if reader_user_id in ADMIN_USER_IDS:
		is_admin = True

	try:
		token = UtfConverter.unicode_cjk_to_telegram(parse_text)
		parsed = UtfConverter.parse_file_token(token)
		parsed_items = list(parsed.get("items", []))
		requested_qty = len(parsed_items) if parsed_items else 1
		uploader_id = int(parsed.get("user_id", 0) or 0)
		valid_until_dt = datetime.strptime(
			str(parsed["valid_until"]),
			"%Y%m%d%H%M%S",
		).replace(tzinfo=APP_TIMEZONE)
	except Exception as exc:
		print(f"[TAKEOFF] token parse failed: {exc}", flush=True)
		return {
			"ok": False,
			"answer": {"text": "❌ 无法解析此航班", "show_alert": True, "cache_time": 0},
		}

	now = app_now()
	if now > valid_until_dt and not is_admin:
		# overdue_text = FormatUtils.format_duration(int((now - valid_until_dt).total_seconds()))
		return {
			"ok": False,
			"answer": {
				"text": "❌ 此航班已过期 ( 超过有效时间 )",
				"show_alert": True,
				"cache_time": 100000,
			},
		}

	requested_minutes = requested_qty * MEDIA_VIEW_CONSUMPTION_MINUTES
	user_lock = TAKEOFF_USER_LOCKS.setdefault(reader_user_id, asyncio.Lock())

	async with user_lock:
		now_timestamp = int(app_now().timestamp())
		user_expire = await user_expire_cache.get(reader_user_id)
		send_result = None
		# print(f"now_timestamp=>{now_timestamp}")
		# print(f"user_expire=>{user_expire}")
		if (
			not user_expire
			or now_timestamp - user_expire.group_message_timestamp > 24 * 60 * 60
		):

			return {
				"ok": False,
				"answer": {
					"text": (
						"📢 航站广播\n\n"
						"👉您需要在「航站大厅」发言，才能继续使用航站服务。\n\n"
						"为确保航站持续开放，避免因缺少互动而触发电报官方限制，请各位旅客先前往「航站大厅」参与发言交流，让航站保持良好运行。\n\n"
						"👍 你可以:\n"
						"回覆对已搭乘班机资源的体验与点评\n"
						"回应其他旅客的发言\n\n"
						"👎 不建议: (可能会被踢)\n"
						"发问候语\n"
						"述说需要发言\n"
						"硬要发言(问已知的问题或不知所云)\n"
					),
					"show_alert": True,
				},
			}

		available_minutes = max(
			0,
			((user_expire.expire_timestamp if user_expire else 0) - now_timestamp) // 60,
		)

		if available_minutes < requested_minutes:
			missing_minutes = requested_minutes - available_minutes
			word_qty = _ceil_div(missing_minutes, MESSAGE_REWARD_MINUTES)
			upload_qty = _ceil_div(missing_minutes, MEDIA_UPLOAD_EXTEND_MINUTES)
			required_until_text = FormatUtils.format_timestamp_utc8(now_timestamp + requested_minutes * 60)
			return {
				"ok": False,
				"answer": {
					"text": (
						f"飞行通行证期限需要超过 {required_until_text}。\n"
						f"你还差 {FormatUtils.minutes_to_day_hour(missing_minutes)[0]}，"
						f"你可以选择在大厅发言 {word_qty} 句 ( 1 分钟只计 1 句 )，或再分享到塔台 {upload_qty} 个资源。"
					),
					"show_alert": True,
					"cache_time": 0,
				},
			}

		if await user_expire_cache.consume_minutes(reader_user_id, requested_minutes) is None:
			return {
				"ok": False,
				"answer": {"text": "飞行通行证余额不足，请重新尝试", "show_alert": True, "cache_time": 0},
			}

		try:
			send_result = await extract_encode(
				parse_text,
				message,
				reader_user_id,
			)

		except Exception as exc:
			await user_expire_cache.refund_minutes(reader_user_id, requested_minutes)
			print(f"[TAKEOFF:7289] media delivery exception: {send_result} {exc}", flush=True)
			if "启用跑道" in str(exc):
				print(f"[TAKEOFF:7291] media delivery failed: {exc}", flush=True)
				return {
					"ok": False,
					"answer": {"text": f"❌ {str(exc)}", "show_alert": True, "cache_time": 0},
				}
			elif "Unauthorized" in str(exc):
				print(f"[TAKEOFF:7297] media delivery failed: {exc}", flush=True)

				answer_text = (
					"❌ 跑道已炸毁（电报官方封禁）\n\n请重新设置。😭\n\n"
					"https://t.me/jczlp2bot?start=newbot"
				)

				return {
					"ok": False,
					"answer": {"text": answer_text, "show_alert": True, "cache_time": 0},
				}
			print(f"[TAKEOFF:7302] media delivery failed: {exc}", flush=True)
			return {
				"ok": False,
				"answer": {"text": "❌ 媒体发送失败，请稍后重试", "show_alert": True, "cache_time": 0},
			}

		if not send_result.get("ok", False):
			await user_expire_cache.refund_minutes(reader_user_id, requested_minutes)
			reason = send_result.get("reason", "unknown")
			if reason == "expired":
				overdue_text = FormatUtils.format_duration(int(send_result.get("overdue_seconds", 0)))
				answer_text = f"❌ 此 token 已过期\n已过期: {overdue_text}"
			elif reason == "flash_used":
				answer_text = "❌ 此闪读密文仅可读取一次"
			elif reason == "no_available_tower":
				answer_text = (
					"❌ 跑道已炸毁（电报官方封禁）\n\n请重新设置。😭\n\n"
					"https://t.me/jczlp2bot?start=newbot"
				)
			else:
				answer_text = "❌ 无法解析此 token"
			return {
				"ok": False,
				"answer": {"text": answer_text, "show_alert": True, "cache_time": 0},
			}

		sendingbot_username = str(
			send_result.get("sendingbot_username") or bot_name or ""
		).strip().lstrip("@")

		delivered_qty = min(requested_qty, len(send_result["sent_media_messages"]))
		pending_qty = send_result.get("pending_count", 0)
		refunded_qty = send_result.get("refunded_count", 0)
		skipped_qty = requested_qty - delivered_qty - pending_qty - refunded_qty
		delivered_minutes = delivered_qty * MEDIA_VIEW_CONSUMPTION_MINUTES
		if skipped_qty:
			await user_expire_cache.refund_minutes(reader_user_id, skipped_qty * MEDIA_VIEW_CONSUMPTION_MINUTES)
		if not delivered_qty:
			if pending_qty:
				return {"ok": True, "answer": {"text": f"已保留 {pending_qty} 项申请，回执到达后将自动送出。", "show_alert": True}}
			return {"ok": False, "answer": {"text": "❌ 媒体未送达，已退回时间", "show_alert": True}}

		try:
			batch_id = await _get_first_takeoff_batch_id(send_result)
			requested_human_time = FormatUtils.minutes_to_day_hour(delivered_minutes)[0]


			new_user_expire = await user_expire_cache.get(reader_user_id)

			expire_text = FormatUtils.format_timestamp_utc8(new_user_expire.expire_timestamp)

			remaining_minutes = max(
				0,
				(new_user_expire.expire_timestamp - now_timestamp) // 60,
			)

			remaining_text, remaining_view_count = FormatUtils.minutes_to_day_hour(remaining_minutes)

			notify_text = (
				f"🛫 获准起飞，请到 @{sendingbot_username} 跑道开始起飞\n\n"
				f"✅ 获取 {delivered_qty} 个资源成功，本次消耗 {requested_human_time} 的有效时间。\n"
				f"🎫 当前飞行通行证到期时间为：{expire_text}。（ 相当于 {remaining_view_count} 个资源 ） \n\n"
				f"🎈 每获取一个媒体需要消耗  {MEDIA_VIEW_CONSUMPTION_MINUTES} 分钟的飞行通行证有效期。"
			)
			if pending_qty:
				notify_text += f"\n⏳ {pending_qty} 个资源等待回执，已保留本次申请。"
			if skipped_qty or refunded_qty:
				notify_text += (
					f"\n⚠️ 已跳过 {skipped_qty + refunded_qty} 个失效或暂时不可用的资源，"
					"未扣除对应时间。"
				)

			notify_keyboard_rows: list[list[InlineKeyboardButton]] = []
			can_request_takeoff_clearance = (
				bool(batch_id)
				and (
					is_admin
					or (
						str(parsed.get("valid_until", "")) == "99991231235959"
						and not bool(parsed.get("no_forward", False))
						and int(parsed.get("flash_seconds", 0) or 0) == 0
					)
				)
			)
			if can_request_takeoff_clearance:
				notify_keyboard_rows.append([
					InlineKeyboardButton(
						text="🎫 密文分享",
						callback_data=f"takeoff:batch:{batch_id}",
					),
				])

			if is_admin:
				source_chat_id = int(message.chat.id) or 0
				source_message_id = int(message.message_id) or 0
				uploader_text = await FormatUtils.get_user_hyperlink(
					bot,
					{"id": uploader_id},
					show_uid=True,
				)
				notify_text += f"\n👤 上传者：{uploader_text}"
				notify_keyboard_rows.extend(
					_build_takeoff_admin_keyboard(
						uploader_id,
						source_chat_id,
						source_message_id,
					)
				)
		except Exception as exc:
			print(f"[TAKEOFF]7484: admin keyboard build failed: {exc}", flush=True)


		try:


			notify_markup = (
				InlineKeyboardMarkup(inline_keyboard=notify_keyboard_rows)
				if notify_keyboard_rows
				else None
			)

			await bot.send_message(
				chat_id=reader_user_id,
				text=notify_text,
				parse_mode="HTML",
				disable_web_page_preview=True,
				reply_markup=notify_markup,
			)


		except Exception as exc:
			print(f"[TAKEOFF] delivery confirmed, notification failed: {exc}", flush=True)


	chat_id = message.chat.id
	message_id = message.message_id
	try:
		takeoff_count = await _increment_takeoff_count(message)
		print(f"{chat_id}/{message_id} takeoff count updated: {takeoff_count}", flush=True)
	except Exception as exc:
		print(f"[TAKEOFF] counter update failed: {exc}", flush=True)
		takeoff_count = 0

	reward_actual_minutes: int | None = None
	reward_expire_timestamp: int | None = None
	if takeoff_count in (10, 20):
		if uploader_id > 0:
			try:
				reward_minutes = requested_qty * MEDIA_REWARD_EXTEND_MINUTES
				reward_now_timestamp = int(app_now().timestamp())
				previous_uploader_expire = await user_expire_cache.get(uploader_id)
				reward_base_timestamp = max(
					reward_now_timestamp,
					previous_uploader_expire.expire_timestamp
					if previous_uploader_expire
					else 0,
				)
				updated_uploader = await user_expire_cache.extend_minutes(
					uploader_id,
					reward_minutes,
				)
				reward_actual_minutes = max(
					0,
					(updated_uploader.expire_timestamp - reward_base_timestamp) // 60,
				)
				reward_expire_timestamp = updated_uploader.expire_timestamp
			except Exception as exc:
				print(
					f"[TAKEOFF] milestone reward failed for uploader "
					f"{uploader_id}: {exc}",
					flush=True,
				)
		else:
			print(
				f"[TAKEOFF] milestone reward skipped: invalid uploader "
				f"for {chat_id}/{message_id}",
				flush=True,
			)

		if reward_actual_minutes is not None and reward_expire_timestamp is not None:
			try:
				await bot.send_message(
					chat_id=uploader_id,
					text=(
						f"🎉 你的航班 ZT-{message_id} 已达到 "
						f"{takeoff_count} 次成功起飞。\n"
						f"航班媒体数：{requested_qty}\n"
						f"理论奖励：{FormatUtils.minutes_to_day_hour(requested_qty * MEDIA_REWARD_EXTEND_MINUTES)[0]}\n"
						f"实际增加：{FormatUtils.minutes_to_day_hour(reward_actual_minutes)[0]}\n"
						f"到期时间：{FormatUtils.format_timestamp_utc8(reward_expire_timestamp)}"
					),
				)
			except Exception as exc:
				print(
					f"[TAKEOFF] milestone notice failed for uploader "
					f"{uploader_id}: {exc}",
					flush=True,
				)

	if takeoff_count in (5, 10, 20):
		message_url = f"https://t.me/c/{str(chat_id).lstrip('-100')}/{message_id}"
		text = (
			f"📢 <b>航站广播：</b>目前已有 <code><b>{takeoff_count}</b></code> "
			f"位旅客搭乘 <b><a href=\"{message_url}\">ZT-{message_id}</a></b> 航班。\n"
			f"尚未登机的旅客，请尽速前往 "
			f"<b><a href=\"{message_url}\">登机口</a></b> 办理登机手续。"
		)
		try:
			if reward_actual_minutes is not None:
				text += (
					f"\n\n🎉 已奖励上传者 {FormatUtils.minutes_to_day_hour(requested_qty * MEDIA_REWARD_EXTEND_MINUTES)[0]} 的飞行通行证期限。"
				)

			discussion_location = await batch_store.get_discussion_location(
				int(chat_id),
				int(message_id),
			)
			reply_parameters: dict[str, int] = {}
			if (
				discussion_location
				and discussion_location[0] == AIRPORT_LOBBY_GROUP_ID
				and discussion_location[1] is not None
			):
				reply_parameters["reply_to_message_id"] = discussion_location[1]

			await bot.send_message(
				chat_id=AIRPORT_LOBBY_GROUP_ID,
				text=text.strip(),
				parse_mode="HTML",
				**reply_parameters,
			)
		except Exception as exc:
			print(f"[TAKEOFF] lobby broadcast failed: {exc}", flush=True)

	return {
		"ok": True,
		"answer": {
			"url": f"https://t.me/{bot_name}?start=fly_{chat_id}_{message_id}",
			"cache_time": 0,
		},
	}


@dp.callback_query(F.data.startswith("enc:"))
async def on_encode_controls(callback: CallbackQuery) -> None:
	if not callback.message:
		await callback.answer("无法获取消息", show_alert=True)
		return
	if callback.message.chat.type != "private":
		await callback.answer("仅支持私信", show_alert=True)
		return
	if callback.data == "enc:nothing":
		await callback.answer()
		return
	if callback.data == "enc:upload:done":
		key = (callback.message.chat.id, callback.from_user.id)
		lock = USER_MEDIA_LOCKS.setdefault(key, asyncio.Lock())
		async with lock:
			session = UPLOAD_SESSIONS.get(key)
			if not session or session.get("panel_message_id") != callback.message.message_id:
				await callback.answer("此上传批次已结束", show_alert=True)
				return
			unprocessed = int(session["accepted_count"]) - int(session["processed_count"])
			if unprocessed > 0:
				await callback.answer(f"还有 {unprocessed} 个媒体正在处理中，请稍后", show_alert=True)
				return
			try:
				await _finish_upload(key, callback.message, session)
			except Exception as exc:
				await callback.answer(f"完成上传失败: {exc}", show_alert=True)
				return
		await callback.answer("已进入编辑菜单")
		return
	if callback.data == "enc:upload:cancel":
		key = (callback.message.chat.id, callback.from_user.id)
		lock = USER_MEDIA_LOCKS.setdefault(key, asyncio.Lock())
		async with lock:
			session = UPLOAD_SESSIONS.get(key)
			cancel_notice_message_ids = session.get("cancel_notice_message_ids", set()) if session else set()
			if not session or (
				session.get("panel_message_id") != callback.message.message_id
				and callback.message.message_id not in cancel_notice_message_ids
			):
				await callback.answer("此上传批次已结束", show_alert=True)
				return
			UPLOAD_SESSIONS.pop(key, None)
		try:
			await callback.message.edit_text(
				"✅ 已取消上传，本批媒体不会送出。",
				reply_markup=None,
			)
		except Exception as exc:
			print(f"[UPLOAD_CANCEL] panel update failed: {exc}", flush=True)
			await callback.message.edit_reply_markup(reply_markup=None)
		await callback.answer("已取消上传")
		return

	state_key = (callback.message.chat.id, callback.message.message_id)
	state = ENCODER_UI_STATE.get(state_key)
	if not state:
		await callback.answer("此按钮已失效，请重新发送媒体", show_alert=True)
		return

	if (callback.from_user and callback.from_user.id) != int(state.get("owner_user_id", 0)):
		await callback.answer("只能由原发送者操作", show_alert=True)
		return




	try:
		_, group, value = str(callback.data).split(":", 2)

		if (
			str(state.get("send_status", "idle")) == "sending"
			and group != "cancel"
		):
			await callback.answer(
				"资源正在送出，暂时不能修改设定",
				show_alert=True,
			)
			return


		if int(state.get("sent_revision", 0)) > 0 and group != "cancel":
			await callback.answer(
				"此批资源已经送出，设定已锁定，不能修改或再次送出",
				show_alert=True,
			)
			return

		if group == "tag":
			if value == "menu":
				state.setdefault("tag_group", "group1")
				state["tag_draft"] = list(_normalize_tag_list(state.get("selected_tags", [])))
				await callback.message.edit_text(
					_build_tag_menu_text(state),
					reply_markup=_build_tag_menu_keyboard(state),
					parse_mode="HTML",
				)
				await callback.answer()
				return
			if value.startswith("group:"):
				parts = value.split(":")
				clicked_group = state.get("tag_group", "group1")
				if len(parts) >= 3 and parts[1] in TAG_TYPE_GROUPS:
					clicked_group = parts[1]
				elif len(parts) >= 2 and parts[1] in TAG_TYPE_GROUPS:
					clicked_group = parts[1]
				else:
					for group_name, entries in TAG_TYPE_GROUPS.items():
						for type_code, _ in entries:
							if type_code == parts[-1]:
								clicked_group = group_name
								break
						if clicked_group == group_name:
							break
					clicked_group = clicked_group if clicked_group in TAG_TYPE_GROUPS else state.get("tag_group", "group1")

				state["tag_group"] = clicked_group
				state["tag_draft"] = list(_normalize_tag_list(state.get("tag_draft", state.get("selected_tags", []))))
				await callback.message.edit_text(
					_build_tag_menu_text(state),
					reply_markup=_build_tag_menu_keyboard(state),
					parse_mode="HTML",
				)
				await callback.answer()
				return
			if value == "save":
				state["selected_tags"] = _ordered_tags(_normalize_tag_list(state.get("tag_draft", [])))
				state["tag_draft"] = list(state["selected_tags"])
				token, encoded, parsed = _build_token_and_encoded(state)
				state["token"] = token
				state["encoded"] = encoded
				await callback.message.edit_text(
					await _build_display(parsed, encoded),
					reply_markup=await _build_controls_keyboard(state, encoded),
					parse_mode="HTML",
				)
				await callback.answer("✅ 标签已保存")
				return
			if value == "cancel":
				state["tag_draft"] = list(_normalize_tag_list(state.get("selected_tags", [])))
				state["tag_group"] = state.get("tag_group", "group1")
				token, encoded, parsed = _build_token_and_encoded(state)
				state["token"] = token
				state["encoded"] = encoded
				await callback.message.edit_text(
					await _build_display(parsed, encoded),
					reply_markup=await _build_controls_keyboard(state, encoded),
					parse_mode="HTML",
				)
				await callback.answer("↩️ 已取消标签修改")
				return
			if value.startswith("toggle:"):
				tag = value.split(":", 1)[1]
				tag_draft = _normalize_tag_list(state.get("tag_draft", state.get("selected_tags", [])))
				selected = set(tag_draft)
				if tag in selected:
					selected.remove(tag)
				else:
					selected.add(tag)
				state["tag_draft"] = _ordered_tags(list(selected))
				await callback.message.edit_text(
					_build_tag_menu_text(state),
					reply_markup=_build_tag_menu_keyboard(state),
					parse_mode="HTML",
				)
				await callback.answer()
				return
			await callback.answer("标签操作异常", show_alert=True)
			return

		if group == "content":
			content_input_key = (
				int(callback.message.chat.id),
				int(callback.from_user.id),
			)
			if value == "edit":
				_batch_content = state['batch_content'] or ""
				orignal_text = ""
				button_set = []

				if _batch_content:
					orignal_text = f"当前内容: \n<a href=\"https://t.me/{bot_name}?text={_batch_content}\">{escape(_batch_content)}</a>\n\n" 
					button_set.append([
						InlineKeyboardButton(
							text="📋 复制",
							copy_text=CopyTextButton(text=f"{escape(_batch_content)}"),
						)
					])

				orignal_text +="📌 请输入内容介绍（5–250 字），完成后送出："

				button_set.append([
					InlineKeyboardButton(
						text="返回",
						callback_data="enc:content:back",
					)
				])


				await callback.message.edit_text(
					orignal_text,
					parse_mode="HTML",
					reply_markup=InlineKeyboardMarkup(inline_keyboard=button_set),
				)
				state["editing_content"] = True
				ENCODER_CONTENT_INPUT_STATE[content_input_key] = state_key
				await callback.answer()
				return
			if value != "back":
				raise ValueError("invalid content action")
			state["editing_content"] = False
			ENCODER_CONTENT_INPUT_STATE.pop(content_input_key, None)
			state["send_confirm_pending"] = False
			token, encoded, parsed = _build_token_and_encoded(state)
			state["token"] = token
			state["encoded"] = encoded
			await callback.message.edit_text(
				await _build_display(parsed, encoded),
				reply_markup=await _build_controls_keyboard(state, encoded),
				parse_mode="HTML",
			)
			await callback.answer("已返回编辑菜单")
			return

		if group == "send":
			pending_reason_text = ""
			batch_content = str(state.get("batch_content", "") or "").strip()
			if not 5 <= len(batch_content) <= 250:
				state["send_confirm_pending"] = False
				pending_reason_text += "\n❌ 内容介绍为必填，长度必须为 5–250 字。介绍超过 20 字，额外加奖励"
				# await callback.answer(
				# 	"❌ 内容介绍为必填，长度必须为 5–250 字。介绍超过 20 字，额外加奖励",
				# 	show_alert=True,
				# )
				# return
			# 标签一定要选择,至少选3个标签
			selected_tags = state.get("selected_tags", [])

			is_admin = callback.from_user.id in ADMIN_USER_IDS

			
				
			if len(selected_tags) < 3 and not is_admin:
				state["send_confirm_pending"] = False
				pending_reason_text += "\n❌ 必须选择至少三个标签。"

			

			if pending_reason_text:
				state["send_confirm_pending"] = False
				await callback.answer(
					pending_reason_text,
					show_alert=True,
				)
				return
				

			if not bool(state.get("send_confirm_pending", False)):
				state["send_confirm_pending"] = True
				try:
					await callback.message.edit_reply_markup(
						reply_markup=await _build_controls_keyboard(
							state,
							str(state.get("encoded", "")),
						)
					)
				except Exception:
					state["send_confirm_pending"] = False
					raise

				confirm_text = (
					"⚠️ 飞机场不是垃圾场，请确认以下设定:\n"
					f"🔹 不收清水\n"
					f"🔹 不收非资源\n"
					f"🔹 本次上传皆同一系列(同一人物)\n"
					f"🔹 单品不可混传\n"
					f"🔹 小众资源才用防剧透\n"
					"\n"
					"若正确，再「📤 确认送出」\n\n"
					"‼️ 已有多人混传而被踢"
				)
				await callback.answer(
					confirm_text,
					show_alert=True,
				)
				return
			state["send_confirm_pending"] = False
			await _handle_send_encoded(callback, state_key, state)
			return
		if group == "cancel":
			await _handle_cancel_encoded(callback, state_key, state)
			return
		if group == "fw":
			state["no_forward"] = value == "1"
		elif group == "an":
			state["anonymous"] = value == "1"
		elif group == "sp":
			state["if_spoiler"] = value == "1"
		elif group == "fl":
			state["flash_seconds"] = int(value)
		elif group == "vu":
			if value not in {"perm", "10m", "30m", "1h"}:
				raise ValueError("invalid valid mode")
			state["valid_mode"] = value
		else:
			raise ValueError("unknown control group")
		state["send_confirm_pending"] = False

		long_flash_seconds = int(state.get("video_flash_seconds", 60))
		force_no_forward = (
			int(state.get("flash_seconds", 0)) in {20, long_flash_seconds}
			or str(state.get("valid_mode", "perm")) in {"10m", "30m"}
		)
		if force_no_forward:
			state["no_forward"] = True

		token, encoded, parsed = _build_token_and_encoded(state)
		state["revision"] = int(state.get("revision", 1)) + 1
		state["token"] = token
		state["encoded"] = encoded
		if str(state.get("send_status", "idle")) != "sending":
			state["send_status"] = "idle"
		markup = await _build_controls_keyboard(state, encoded)
		await callback.message.edit_text(await _build_display(parsed, encoded), reply_markup=markup, parse_mode="HTML")
		await callback.answer("已更新密文")
	except Exception as exc:
		await callback.answer(f"更新失败: {exc}", show_alert=True)

# 挑选 sending_bot
async def _select_tower_bot_token(user_id: int) -> tuple[str, str]:
	async with database_stores._database.transaction() as conn:
		user = await conn.fetchrow("SELECT group_id FROM users WHERE user_id = $1", user_id)
	group_id = user["group_id"] if user else None
	if group_id is None or group_id == 0:
		# 上传计数会使用同一个数据库，须在前面的事务结束后查询。
		upload_count = await batch_store.count_by_uploader(user_id)
		group_id = 36 if upload_count >= 50 else 26
		now_timestamp = int(app_now().timestamp())
		async with database_stores._database.transaction(write=True) as conn:
			user = await conn.fetchrow("""
				INSERT INTO users (user_id, group_id, created_at, updated_at)
				VALUES ($1, $2, $3, $3)
				ON CONFLICT (user_id) DO UPDATE SET
					group_id = CASE WHEN users.group_id IS NULL OR users.group_id = 0
						THEN EXCLUDED.group_id ELSE users.group_id END,
					updated_at = EXCLUDED.updated_at
				RETURNING group_id
			""", user_id, group_id, now_timestamp)
			group_id = user["group_id"]

	print(f"group_id={group_id} id={user_id % 10}",flush=True)
	async with database_stores._database.transaction() as conn:
		if group_id == 35:
			selected_bot = await conn.fetchrow("""
				SELECT bot_token, bot_username FROM managed_bots
				WHERE bot_category = 'vip_runway' AND bot_status = 'used'
				ORDER BY created_at ASC, bot_id ASC LIMIT 1
			""")
			
		elif group_id in (26, 36):
			selected_bot = await conn.fetchrow("""
				SELECT bot_token, bot_username FROM managed_bots
				WHERE bot_group_id = $1 AND bot_category = 'runway' AND bot_status = 'used'
				ORDER BY created_at ASC, bot_id ASC LIMIT 1
			""", user_id % 10)
		else:
			return "", ""
	user_bot_username = str(selected_bot["bot_username"] or "").strip() if selected_bot else ""
	user_bot_token = str(selected_bot["bot_token"] or "").strip() if selected_bot else ""

	return user_bot_token, user_bot_username


async def extract_encode(
	parse_text: str,
	message: Message,
	receiver_id: int | str | None = None,
) -> dict[str, Any]:
	token = UtfConverter.unicode_cjk_to_telegram(parse_text)
	data = UtfConverter.parse_file_token(token)
	marked_flash_key: tuple[str, int] | None = None

	reader_user_id = (
		int(receiver_id)
		if receiver_id is not None and str(receiver_id).lstrip("-").isdigit()
		else int(message.from_user.id) if message.from_user else 0
	)
	is_admin = reader_user_id in ADMIN_USER_IDS
	delivery_data = dict(data)
	if is_admin:
		# 管理员豁免只影响本次输出，不修改 token 中的原始设定。
		delivery_data["no_forward"] = False
		delivery_data["flash_seconds"] = 0

	valid_until_dt = datetime.strptime(
		str(data["valid_until"]),
		"%Y%m%d%H%M%S",
	).replace(tzinfo=APP_TIMEZONE)
	now = app_now()
	_cleanup_used_flash_nonces(now)

	if now > valid_until_dt and not is_admin:
		overdue_seconds = int((now - valid_until_dt).total_seconds())
		overdue_text = FormatUtils.format_duration(overdue_seconds)
		await message.reply(
			"❌ 此 token 已过期\n"
			f"过期时间: {FormatUtils.format_datetime_utc8(valid_until_dt)}\n"
			f"已过期: {overdue_text}"
		)

		return {"ok": False, "reason": "expired", "overdue_seconds": overdue_seconds}

	flash_seconds = int(delivery_data.get("flash_seconds", 0))
	nonce_key = str(data.get("nonce", ""))
	if flash_seconds > 0:
		if reader_user_id <= 0:
			raise ValueError("无法确认闪读用户")

		flash_key = (nonce_key, reader_user_id)
		expires_at = USED_FLASH_NONCES.get(flash_key)
		if expires_at and now < expires_at:
			# await message.reply("❌ 此闪读密文仅可读取一次")
			return {"ok": False, "reason": "flash_used"}
		if str(data.get("valid_until", "")) == "99991231235959":
			expires_at = now + timedelta(days=PERM_FLASH_NONCE_RETENTION_DAYS)
		else:
			expires_at = valid_until_dt
		USED_FLASH_NONCES[flash_key] = expires_at
		marked_flash_key = flash_key

	user_bot_token = ""
	# print(f"extract_encode: token={token}, data={data}, receiver_id={receiver_id}, flash_seconds={flash_seconds}, marked_flash_key={marked_flash_key}", flush=True)
	try:
		user_bot_token,user_bot_username = await _select_tower_bot_token(reader_user_id)



		if not user_bot_token:
			if marked_flash_key:
				USED_FLASH_NONCES.pop(marked_flash_key, None)
			
			return {"ok": False, "reason": "no_available_tower"}

		delivery_data["_request_id"] = secrets.token_urlsafe(18)
		delivery_data["_deadline"] = 253402214400 if is_admin else int(valid_until_dt.timestamp())
		

		sent_media_messages, skipped_items, sendingbot_username = await _send_all_media(
			message,
			delivery_data,
			receiver_id=receiver_id,
			bot_token=user_bot_token,
		)
		pending_count = sum(item.get("_delivery_state") == "waiting" for item in skipped_items)
		refunded_count = sum(item.get("_delivery_state") == "refunded" for item in skipped_items)
		if not sent_media_messages and not (pending_count or refunded_count):
			raise ValueError("没有收到任何媒体发送成功的回执")
	except Exception as exc:
		print(f"[TAKEOFF:7947] media delivery failed: {exc}", flush=True)
		if marked_flash_key:
			USED_FLASH_NONCES.pop(marked_flash_key, None)

		if isinstance(exc, SendingBotUnavailableError):
			return {"ok": False, "reason": "no_available_tower"}

		exec_lower = str(exc).lower()

		if user_bot_token:
			if "unauthorized" in exec_lower:
				async with database_stores._database.transaction(write=True) as conn:
					await conn.execute("""
						UPDATE managed_bots SET bot_status = 'ban', updated_at = $1
						WHERE bot_token = $2
					""", int(app_now().timestamp()), user_bot_token)

				try:
					bot_text = f"❗️ {user_bot_username} 已经被封禁"
					await _telegram_call_with_retry(
						"send scheduled inactive cleanup status",
						lambda: ControlPanel(SharedConfig.get_all()).send(
							message_text=bot_text,
						),
					)
				except Exception as exc:
					print(f"[TAKEOFF] bot ban notification failed: {exc}", flush=True)
						

				return {"ok": False, "reason": "no_available_tower"}
			elif any(error.lower() in exec_lower for error in ["user_is_blocked","Forbidden: bot was blocked by the user"]):
				subbot = None
				try:
					userbot_client = getattr(active_userbot, "client", None)
					if userbot_client is not None and userbot_client.is_connected() and user_bot_username:
						async def lookup_subbot():
							if await userbot_client.is_user_authorized():
								return await userbot_client.get_entity(user_bot_username)
						subbot = await asyncio.wait_for(lookup_subbot(), timeout=10)
				except Exception as lookup_exc:
					# 查询失败不代表机器人被冻结，也不能覆盖原始发送异常。
					print(f"[TAKEOFF] bot status lookup failed: {type(lookup_exc).__name__}", flush=True)

				if subbot is not None and (
					getattr(subbot, "deleted", False) or getattr(subbot, "restricted", False)
				):
					async with database_stores._database.transaction(write=True) as conn:
						await conn.execute("""
							UPDATE managed_bots SET bot_status = 'frozen', updated_at = $1
							WHERE bot_token = $2
						""", int(app_now().timestamp()), user_bot_token)


					try:
						bot_text = f"❗️ {user_bot_username} 已经被冻结"
						await _telegram_call_with_retry(
							"send scheduled inactive cleanup status",
							lambda: ControlPanel(SharedConfig.get_all()).send(
								message_text=bot_text,
							),
						)
					except Exception as exc:
						print(f"[TAKEOFF] bot freeze notification failed: {exc}", flush=True)


					return {"ok": False, "reason": "no_available_tower"}
		raise

	if flash_seconds > 0:
		for sent_media_message in sent_media_messages:
			asyncio.create_task(_delete_message_later(sent_media_message, flash_seconds))

	return {
		"ok": True,
		"sent_media_messages": sent_media_messages,
		"skipped_items": skipped_items,
		"skipped_count": len(skipped_items) - pending_count,
		"pending_count": pending_count,
		"refunded_count": refunded_count,
		"sendingbot_username": sendingbot_username,
		"marked_flash_key": marked_flash_key,
	}

	'''
	await message.reply(
		"✅ 解码成功\n\n"
		f"token:\n{token}\n\n"
		"解析字段:\n"
		f"nonce: {data['nonce']}\n"
		f"user_id: {data['user_id']}\n"
		f"file_id: {data['file_id']}\n"
		f"file_type: {data['file_type']}\n"
		f"no_forward: {data['no_forward']}\n"
		f"flash_seconds: {data['flash_seconds']}\n"
		f"valid_until: {data['valid_until']}"
	)
	'''

def _extract_takeoff_batch_id(text: str) -> str | None:
	normalized_text = str(text or "").strip()
	if not normalized_text:
		return None
	first_line = normalized_text.splitlines()[0]
	match = re.fullmatch(
		r"(?:jczlp\d*|(?:afu|zttower|zttatai)\d+)bot_([A-Za-z0-9_-]{16})",
		first_line.strip(),
		flags=re.IGNORECASE,
	)
	return match.group(1) if match else None


#
@dp.message(F.chat.type == "private", F.text)
async def on_text(message: Message) -> None:
	"""处理私聊文本：保存编辑中的内容介绍、发送批次预览，或解析并编码文本。"""
	text = (message.text or "").strip()

	if message.from_user:
		content_input_key = (int(message.chat.id), int(message.from_user.id))
		state_key = ENCODER_CONTENT_INPUT_STATE.get(content_input_key)
		if state_key:
			state = ENCODER_UI_STATE.get(state_key)
			if not state or not bool(state.get("editing_content", False)):
				ENCODER_CONTENT_INPUT_STATE.pop(content_input_key, None)
			else:
				if not 5 <= len(text) <= 250:
					await message.reply("❌ 内容介绍为必填，长度必须为 5–250 字。")
					return

				state["batch_content"] = text
				state["editing_content"] = False
				state["send_confirm_pending"] = False
				ENCODER_CONTENT_INPUT_STATE.pop(content_input_key, None)
				token, encoded, parsed = _build_token_and_encoded(state)
				state["token"] = token
				state["encoded"] = encoded
				try:
					await bot.edit_message_text(
						chat_id=state_key[0],
						message_id=state_key[1],
						text=await _build_display(parsed, encoded),
						reply_markup=await _build_controls_keyboard(state, encoded),
						parse_mode="HTML",
					)
				except Exception as exc:
					state["editing_content"] = True
					ENCODER_CONTENT_INPUT_STATE[content_input_key] = state_key
					await message.reply(f"❌ 内容介绍保存失败，请重试：{exc}")
					return
				try:
					await message.delete()
				except Exception as exc:
					print(f"[ENCODED_CONTENT] input message delete failed: {exc}", flush=True)
				return

	if not text:
		return



	if not AIRPORT_EXTRA_CODE_MAINTENANCE or (UserManager._is_admin_message(message, ADMIN_USER_IDS)):
		batch_id = _extract_takeoff_batch_id(text)
		if batch_id:
			# print(f"batch_id={batch_id}", flush=True)
			try:
				preview_settings = await _get_batch_preview_message_settings(batch_id)
				preview_settings["chat_id"] = int(message.chat.id)
				preview_settings["user_id"] = int(message.from_user.id)
				await _send_encoded_preview_message(preview_settings)
			except ValueError as exc:
				await message.reply(str(exc))
			except Exception as exc:
				print(f"[TAKEOFF] batch preview delivery failed: {exc}", flush=True)
				await message.reply("批次縮圖傳送失敗，請稍後再試。")
			return

		if len(text) < 15:
			return

		


		try:
			print(f"[ENCODED_TEXT] text={text}", flush=True)


			# 如果文字信息(entity)包含 url ,且 url 是以 https://b.oy/ 开头，把去除开头的 url 作为 parse_text 



			parse_text = _extract_takeoff_code(message)
			if not parse_text:
				parse_text = text
				START = "⟦["
				END = "]⟧"
				pattern = re.escape(START) + r"(.*?)" + re.escape(END)
				matches = re.findall(pattern, text, flags=re.S)
				for item in matches:
					parse_text = item.strip()
					break
			reader_user_id = int(message.from_user.id)




			result = await on_takeoff_fly(reader_user_id, parse_text, message=message)
			if not result["ok"]:
				await message.reply(result["answer"]["text"], parse_mode=None)
			# 成功时已发送媒体和扣时通知，私聊无需执行 callback 的跳转。
			return

		except Exception as exc:
			await message.reply(f"❌ 解码或解析失败: {exc}")
	else:
		await message.reply("功能维护中")

async def say_hello_to_x_man(bot_name):

	if SWITCHBOT_TOKEN:
		switchbot = Bot(
			token=SWITCHBOT_TOKEN,
			default=DefaultBotProperties(parse_mode=ParseMode.HTML)
		)
		try:
			await switchbot.send_message(X_MAN_BOT_ID, f"|_kick_|@{bot_name}")
			print("✅ Sent hello to X-Man bot", flush=True)
		except Exception as exc:
			print(f"❌ Failed to send hello to X-Man bot: {exc}", flush=True)
		finally:

			await switchbot.session.close()
	else:
		print("❌ No SWITCHBOT_TOKEN found, skipping hello to X-Man bot.", flush=True)

async def reload_config():

	# 从 table shared_invite_link 取得 key = peach	
	record = await shared_invite_link_store.get("peach")



def _report_backup_bot_exit(task: asyncio.Task) -> None:
	if task.cancelled():
		return
	exception = task.exception()
	if exception is not None:
		print(
			f"[BACKUP_BOT_ERROR] {type(exception).__name__}: {exception}",
			flush=True,
		)


async def _check_bot_group_admin_permissions() -> str:
	groups = (
		("AIRPORT_LOBBY_GROUP_ID", AIRPORT_LOBBY_GROUP_ID),
		("TERMINAL_CHANNEL_ID", TERMINAL_CHANNEL_ID),
		*(
			(f"APRON_CHANNEL_ID[{index}]", chat_id)
			for index, chat_id in enumerate(APRON_CHANNEL_IDS, start=1)
		),
	)
	return await ControlPanel(SharedConfig.get_all()).check_bot_group_admin_permissions(
		bot=bot,
		bot_name=bot_name,
		groups=groups,
		telegram_call=_telegram_call_with_retry,
		ensure_admin=active_userbot.ensure_bot_admin if active_userbot and active_userbot.user_id else None,
		shadow_bot=shadow_bot,
		resolve_bot_id=active_userbot.resolve_bot_id if active_userbot and active_userbot.user_id else None,
		load_tower_usernames=database_stores.list_active_tower_usernames,
	)


async def _update_lobby_description() -> None:
	if AIRPORT_LOBBY_GROUP_ID == 0:
		print("[AIRPORT_LOBBY] 群组未配置，无法更新群组介绍", flush=True)
		return
	try:
		description = f'''
欢迎来到航站大厅！

📡 如果塔台炸了，会公布在指路牌： @jczlp2bot

🛫 将「🎟 起飞码」传送给塔台，即可起飞

		'''
		await _telegram_call_with_retry(
			"update airport lobby description",
			lambda: bot.set_chat_description(
				chat_id=AIRPORT_LOBBY_GROUP_ID,
				description=description,
				
			),
		)
	except Exception as exc:
		print(f"[AIRPORT_LOBBY] 更新群组介绍失败: {exc}", flush=True)


async def _prepare_airport_groups() -> None:
	await _check_bot_group_admin_permissions()
	await _update_lobby_description()
	if (
		os.getenv("STORYBOARD_ENABLED", "true").strip().lower() in {"1", "true", "yes", "on"}
		and active_userbot is not None and active_userbot.user_id
	):
		await storyboard_integration.start(
			userbot=active_userbot, stores=database_stores,
			config=StoryboardConfig(
				cache_dir=user_expire_db_path.parent / "cache" / "storyboard",
				range_port=int(os.getenv("STORYBOARD_RANGE_PORT", "8090")),
				chunk_size=int(os.getenv("STORYBOARD_CHUNK_KIB", "256")) * 1024,
				index_concurrency=int(os.getenv("STORYBOARD_INDEX_CONCURRENCY", "3")),
				max_concurrent_jobs=1,
			),
		)


def _get_stock_bot_settings() -> dict[str, Any]:
	try:
		stock_settings = SharedConfig.get_setting_dict("bot", "stock")
	except (KeyError, ValueError):
		return {}
	stock_bot = next(iter(stock_settings.values()), None)
	return stock_bot if isinstance(stock_bot, dict) else {}


def _get_stock_forward_destination() -> str:
	stock_bot = _get_stock_bot_settings()
	bot_name = stock_bot.get("bot_name")
	if not isinstance(bot_name, str):
		return ""
	username = bot_name.strip().lstrip("@").strip()
	return f"@{username}" if username else ""


async def _on_userbot_message(event) -> None:
	"""Persist late C receipts even after the request handler has timed out."""
	# Temporary automatic-storyboard copies are handled by observe_bot_upload.
	# Keep them out of stock forwarding and received_media backup bookkeeping.
	if (
		event.is_private and event.sender_id == bot.id
		and str(getattr(event.message, "raw_text", "") or "").startswith("storyboard:")
	):
		return
	if userbot_stock_forward_queue is not None:
		userbot_stock_forward_queue.enqueue(event)
	if not event.is_private or event.chat_id is None or event.message.media is None:
		return
	userbot_id = getattr(active_userbot, "user_id", None)
	if not userbot_id:
		return
	identity = active_userbot.get_media_identity(event)
	if identity is None:
		return
	caption = str(event.message.raw_text or "").strip()
	is_backup_sender = event.sender_id == bot.id and event.chat_id == bot.id
	if not is_backup_sender:
		stock_token = _get_stock_bot_settings().get("bot_token")
		stock_id = stock_token.strip().partition(":")[0] if isinstance(stock_token, str) else ""
		is_backup_sender = stock_id.isdigit() and event.sender_id == int(stock_id) and event.chat_id == int(stock_id)
	if is_backup_sender:
		sticker_uid = TelegramFileId.document_unique_id(identity[1]) if event.message.sticker else ""
		job = await received_media_store.find_backup_receipt(bot.id, userbot_id, caption, sticker_uid)
		if job:
			await received_media_store.complete_backup(job, event.chat_id, event.id)
			return

	# Keep matching pre-upgrade/manual copies by their actual media identity.
	records = await received_media_store.get_by_media_identity(*identity)
	if not records and caption and event.sender_id == bot.id:
		records = await received_media_store.get_by_file_unique_id(caption)
	for record in records:
		await received_media_store.complete_backup(
			{"file_unique_id": record["file_unique_id"], "userbot_id": userbot_id, "receipt_tag": None},
			event.chat_id, event.id,
		)


async def _start_health_server() -> tuple[web.AppRunner, str]:
	"""启动用于 Render 端口探测的轻量 HTTP 服务。"""
	host = os.getenv("HOST", "0.0.0.0").strip() or "0.0.0.0"
	configured_port = os.getenv("PORT", "").strip()
	initial_port = int(configured_port or 10000)
	candidate_ports = (
		(initial_port,)
		if configured_port
		else tuple(range(initial_port, initial_port + 10))
	)

	app = web.Application()

	async def health(_request: web.Request) -> web.Response:
		return web.json_response({"ok": True, "service": "tgone-userbot"})

	app.router.add_get("/", health)
	app.router.add_get("/health", health)

	runner = web.AppRunner(app)
	await runner.setup()
	last_error: OSError | None = None
	for port in candidate_ports:
		site = web.TCPSite(runner, host=host, port=port)
		try:
			await site.start()
		except OSError as exc:
			last_error = exc
			if exc.errno != errno.EADDRINUSE or configured_port:
				await runner.cleanup()
				raise
			print(f"⚠️ 健康检查端口 {port} 已被占用，尝试下一个端口。", flush=True)
			continue
		return runner, f"http://{host}:{port}"

	await runner.cleanup()
	raise RuntimeError("找不到可用的健康检查端口（已尝试 10000–10009）") from last_error

async def main() -> None:
	global bot_name, bot, BOT_TOKEN
	global active_userbot
	global userbot_stock_forward_queue
	workers: list[asyncio.Task] = []
	forward_worker = maintenance_worker = hot_worker = None
	video_bot_task = backup_bot_task = None
	userbot_task = userbot_backup_task = None
	userbot_stock_forward_task = None
	database_keepalive_task = None
	cache_cleanup_task = asyncio.create_task(SEND_BOT_CACHE.cleanup_worker())

	health_runner: web.AppRunner | None = None
	try:
		health_runner, bind_address = await _start_health_server()
		print(f"HTTP 健康检查服务已启动：{bind_address}", flush=True)
		try:
			BOT_TOKEN = await _resolve_bot_token()
			bot = Bot(
				token=BOT_TOKEN, session=telegram_session,
				default=DefaultBotProperties(link_preview_is_disabled=True),
			)
			database_admin_commands.bot = bot
			me = await _telegram_call_with_retry("main bot get_me", bot.get_me)
			bot_name = str(getattr(me, "username", "") or "").strip().lstrip("@")
			if not bot_name:
				raise RuntimeError("Telegram get_me 未返回机器人用户名，停止启动")

			await _configure_terminal_channel(bot_name)
			print(f"🤖 Bot started as @{bot_name}", flush=True)
		except Exception as exc:
			print(f"❌ Failed to initialize bot name or airport chat configuration: {exc}", flush=True)
			return

		await _initialize_database()
		if database_stores.backend == "postgresql":
			database_keepalive_task = asyncio.create_task(
				database_keepalive_worker(database_stores),
				name="database_keepalive",
			)

		# 如果人型机器人有使用
		if os.getenv("USERBOT_ENABLED", "false").strip().lower() in {"1", "true", "yes", "on"}:
			from telethon_userbot import TelethonUserbot
			from utils.userbot_media_forward import PrivateMediaForwardQueue
			userbot = TelethonUserbot.from_env(_on_userbot_message)
			active_userbot = userbot

			stock_destination = _get_stock_forward_destination()
			if stock_destination:
				userbot_stock_forward_queue = PrivateMediaForwardQueue(
					userbot.client, destination=stock_destination,
				)
				userbot_stock_forward_task = asyncio.create_task(
					userbot_stock_forward_queue.run(), name="userbot_stock_forward",
				)

			async def run_userbot() -> None:
				try:
					await userbot.run_until_shutdown(
						notify_bot=f"@{bot_name}", on_ready=_prepare_airport_groups,
						on_disconnect=storyboard_integration.stop,
					)
				except Exception:
					if userbot.account_user_id is None:
						await _prepare_airport_groups()
					raise

			userbot_task = asyncio.create_task(run_userbot(), name="telethon_userbot")
			def report_userbot_result(task):
				if not task.cancelled() and task.exception() is not None:
					print(f"[USERBOT_ERROR] {task.exception()}", flush=True)
			userbot_task.add_done_callback(report_userbot_result)
			userbot_backup_task = asyncio.create_task(_userbot_backup_worker(userbot), name="userbot_backup")

		await say_hello_to_x_man(bot_name)





		workers = [asyncio.create_task(_media_worker(index)) for index in range(MEDIA_WORKER_COUNT)]
		forward_worker = asyncio.create_task(_media_forward_worker())
		maintenance_worker = asyncio.create_task(_daily_maintenance_worker())
		
		hot_worker = asyncio.create_task(_daily_hot_worker())


		# 如果 video bot 启用
		video_bot_enabled = str(
			os.getenv("VIDEO_BOT_ENABLED", "false") or "false"
		).strip().lower() in {"1", "true", "yes", "on"}
		
		if video_bot_enabled:
			from video_bot import start_video_bot

			def update_shuttle_bot_name(username: str) -> None:
				global SHUTTLE_BOT_NAME
				SHUTTLE_BOT_NAME = username

			video_bot_task = asyncio.create_task(
				start_video_bot(
					AIRPORT_LOBBY_GROUP_ID,
					PAID_INVITE_LIFETIME_HOURS,
					on_ready=update_shuttle_bot_name,
				)
			)
			def report_video_bot_result(task: asyncio.Task[None]) -> None:
				if task.cancelled():
					return
				exception = task.exception()
				if exception is not None:
					print(f"❌[VIDEO_BOT] stopped with error: {exception}", flush=True)

			video_bot_task.add_done_callback(report_video_bot_result)

		# 如果 备份机器人 启用
		if BACKUP_BOT_TOKEN:
			from backup_bot import start_backup_bot
			async def update_backup_bot_name(username: str, _backup_bot: Bot) -> None:
				global BACKUP_BOT_NAME, backup_bot
				BACKUP_BOT_NAME = username
				backup_bot = _backup_bot

				await say_hello_to_x_man(username)

			backup_bot_task = asyncio.create_task(
				start_backup_bot(
					on_ready=update_backup_bot_name,
					x_man_bot_id=X_MAN_BOT_ID,
				),
				name="backup_bot",
			)
			backup_bot_task.add_done_callback(_report_backup_bot_exit)


		await bot.set_my_commands(
			[
				# BotCommand(command="start", description="开始"),
				# BotCommand(command="about", description="关于我"),
				BotCommand(command="me", description="查询飞行通行证"),
				# BotCommand(command="hotbar", description="查看七天热门资源"),
				# BotCommand(command="donate", description="可用账号乐捐说明"),
				# BotCommand(command="bonus", description="塔台发放 10 天时限"),
				BotCommand(command="rule", description="查看飞行通行证规则"),
				BotCommand(command="airport_access_request", description="请求进入机场或大厅"),
				BotCommand(command="invite", description="建立单人审核邀请"),
			],
			scope=BotCommandScopeAllPrivateChats(),
		)

		if userbot_task is None:
			await _prepare_airport_groups()

		await reload_config()
		await dp.start_polling(bot)
	finally:
		# Drain storyboard handlers/FFmpeg while the existing Userbot is connected.
		await storyboard_integration.stop()
		tasks = [*workers, *ENCODED_SEND_TASKS, *PENDING_THUMBNAIL_TASKS.values(), *(
			task for task in (
				forward_worker, maintenance_worker, hot_worker,
				video_bot_task, backup_bot_task, userbot_task, userbot_backup_task,
				userbot_stock_forward_task,
				database_keepalive_task, cache_cleanup_task,
			) if task is not None
		)]
		for task in tasks:
			task.cancel()
		await asyncio.gather(*tasks, return_exceptions=True)
		userbot_stock_forward_queue = None
		try:
			if database_stores is not None:
				await database_stores.close()
		finally:
			try:
				await SEND_BOT_CACHE.close()
			finally:
				try:
					await telegram_session.close()
				finally:
					if health_runner is not None:
						await health_runner.cleanup()


if __name__ == "__main__":
	asyncio.run(main())
	
