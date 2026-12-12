"""
Persistent cache for completed storyboard PNG files.

This cache stores only generated contact sheets. Telegram source chunks
remain managed by VThumb's MTProtoRangeServer.

The cache is thread-safe within one Python process. If multiple processes
share the same cache directory, add an inter-process file lock or use a
shared cache service.
"""

from __future__ import annotations

import hashlib
import json
import logging
import os
import re
import shutil
import threading
import uuid

from pathlib import Path

logger = logging.getLogger(__name__)

_PNG_SIGNATURE = b"\x89PNG\r\n\x1a\n"


class StoryboardCache:
    """Filesystem-backed LRU cache for rendered storyboard PNGs."""

    # Increment this whenever rendering semantics change.
    VERSION = 3

    def __init__(
        self,
        root: str | Path = "storage/storyboard",
        max_bytes: int | None = 5 * 1024 * 1024 * 1024,
    ) -> None:
        self.root = Path(root)
        if max_bytes is not None and max_bytes < 0:
            raise ValueError("max_bytes must be non-negative or None")

        # None or 0 means unlimited, preserving the previous API.
        self.max_bytes = max_bytes or None
        self.root.mkdir(parents=True, exist_ok=True)
        self._lock = threading.RLock()

    def make_key(
        self,
        *,
        file_unique_id: str,
        filename: str,
        count: int,
        cols: int,
        width: int,
        theme: str,
        lang: str,
        watermark: str = "",
        first_frame_only: bool = False,
    ) -> str:
        """Create a deterministic key from all output-affecting settings."""
        payload = {
            "version": self.VERSION,
            "file_unique_id": str(file_unique_id),
            # Storage requests must find the PNG before fetching Telegram metadata.
            # file_unique_id identifies the source independently of its display name.
            "count": int(count),
            "cols": int(cols),
            "width": int(width),
            "theme": theme,
            "lang": lang,
            "watermark": watermark,
        }
        if first_frame_only:
            payload.update(first_frame_only=True, count=1, cols=1,
                           width=min(int(width), 480), first_frame_renderer=2)
        raw = json.dumps(
            payload,
            sort_keys=True,
            ensure_ascii=False,
            separators=(",", ":"),
        ).encode("utf-8")
        return hashlib.sha256(raw).hexdigest()

    def _path(self, key: str) -> Path:
        if not re.fullmatch(r"[a-f0-9]{64}", key):
            raise ValueError("Invalid storyboard cache key")
        return self.root / key[:2] / f"{key}.png"

    @staticmethod
    def _is_valid_png(path: Path) -> bool:
        try:
            with path.open("rb") as stream:
                return stream.read(len(_PNG_SIGNATURE)) == _PNG_SIGNATURE
        except OSError:
            return False

    def get(self, key: str) -> Path | None:
        """Return a valid cached PNG, or None on a cache miss."""
        path = self._path(key)

        with self._lock:
            try:
                stat = path.stat()
                if not path.is_file() or stat.st_size <= len(_PNG_SIGNATURE):
                    return None

                if not self._is_valid_png(path):
                    logger.warning("Removing invalid storyboard PNG: %s", path)
                    path.unlink(missing_ok=True)
                    return None

                # Touch access time for LRU eviction.
                os.utime(path, None)
                return path

            except FileNotFoundError:
                return None
            except OSError:
                logger.warning(
                    "Storyboard cache read failed: %s",
                    key,
                    exc_info=True,
                )
                return None

    def put(self, key: str, source: str | Path) -> Path:
        """Atomically copy a valid PNG into the persistent cache."""
        source = Path(source)
        if not source.is_file():
            raise FileNotFoundError(source)

        source_size = source.stat().st_size
        if source_size <= len(_PNG_SIGNATURE):
            raise ValueError("Empty or invalid storyboard PNG")

        if not self._is_valid_png(source):
            raise ValueError("Storyboard output is not a PNG file")

        target = self._path(key)
        target.parent.mkdir(parents=True, exist_ok=True)
        temp = target.with_name(
            f".{target.name}.{uuid.uuid4().hex}.tmp"
        )

        with self._lock:
            try:
                # Copy to a sibling temp file, then atomically replace target.
                with source.open("rb") as src, temp.open("wb") as dst:
                    shutil.copyfileobj(src, dst, length=1024 * 1024)
                    dst.flush()
                    os.fsync(dst.fileno())

                os.replace(temp, target)
                os.utime(target, None)

                removed = self._prune_locked(protect=target)
                if removed:
                    logger.info(
                        "Pruned %d bytes from storyboard cache",
                        removed,
                    )

                logger.info(
                    "Storyboard cached: %s (%d bytes)",
                    target,
                    target.stat().st_size,
                )
                return target

            finally:
                temp.unlink(missing_ok=True)

    def delete(self, key: str) -> bool:
        """Delete one cached storyboard."""
        path = self._path(key)
        with self._lock:
            try:
                path.unlink()
                self._remove_empty_parent(path.parent)
                return True
            except FileNotFoundError:
                return False

    def _remove_empty_parent(self, directory: Path) -> None:
        try:
            directory.rmdir()
        except OSError:
            pass

    def _prune_locked(self, protect: Path | None = None) -> int:
        """Evict least-recently-used PNGs until under the configured limit.

        A single newly written file larger than max_bytes is retained rather
        than returning a path that disappears before the caller can use it.
        In that edge case the configured limit is a soft limit.
        """
        if self.max_bytes is None:
            return 0

        entries: list[tuple[int, int, Path]] = []
        total_bytes = 0

        for path in self.root.rglob("*.png"):
            try:
                stat = path.stat()
                if not path.is_file():
                    continue
                total_bytes += stat.st_size
                entries.append((stat.st_atime_ns, stat.st_size, path))
            except OSError:
                continue

        if total_bytes <= self.max_bytes:
            return 0

        entries.sort(key=lambda item: item[0])
        removed = 0

        for _, size, path in entries:
            if total_bytes <= self.max_bytes:
                break
            if protect is not None and path == protect:
                continue

            try:
                path.unlink()
                total_bytes -= size
                removed += size
                self._remove_empty_parent(path.parent)
                logger.info("Removed old storyboard cache: %s", path)
            except OSError:
                logger.warning(
                    "Could not remove storyboard cache: %s",
                    path,
                    exc_info=True,
                )

        return removed

    def prune(self) -> int:
        """Enforce the configured cache size limit; return bytes removed."""
        with self._lock:
            return self._prune_locked()

    def total_size(self) -> int:
        """Return total bytes occupied by cached PNG files."""
        total = 0
        with self._lock:
            for path in self.root.rglob("*.png"):
                try:
                    if path.is_file():
                        total += path.stat().st_size
                except OSError:
                    continue
        return total
