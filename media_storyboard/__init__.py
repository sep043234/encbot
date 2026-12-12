"""
Telegram Media Storyboard package.

The package adapts VThumb's MTProto range reader and contact-sheet
renderer to an existing Telethon Userbot.
"""

from .cache import StoryboardCache
from .service import (
    StoryboardConfig,
    StoryboardResult,
    StoryboardService,
)

__all__ = [
    "StoryboardCache",
    "StoryboardConfig",
    "StoryboardResult",
    "StoryboardService",
]
