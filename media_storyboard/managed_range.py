"""Request lifecycle and timing adapter for the unmodified upstream Range server."""

from __future__ import annotations

import asyncio
import logging
from dataclasses import dataclass
from contextvars import ContextVar
from time import perf_counter

from aiohttp import web
from telethon.requestiter import RequestIter

from .mtproto_range import MTProtoRangeServer

logger = logging.getLogger(__name__)

_read_phase = ContextVar('storyboard_read_phase', default='stream')
_source_key = ContextVar('storyboard_source_key', default=None)


@dataclass
class RangeReadStats:
    calls: int = 0
    cancelled: int = 0
    elapsed: float = 0.0
    index_s: float = 0.0
    index_bytes: int = 0
    index_calls: int = 0
    index_chunk_s: float = 0.0
    stream_calls: int = 0
    stream_chunk_s: float = 0.0
    download_calls: int = 0
    download_s: float = 0.0
    download_bytes: int = 0
    index_downloads: int = 0
    stream_downloads: int = 0
    index_download_s: float = 0.0
    stream_download_s: float = 0.0
    iterator_init_s: float = 0.0
    sender_acquire_s: float = 0.0
    sender_acquire_calls: int = 0
    data_request_s: float = 0.0
    data_request_calls: int = 0
    iterator_close_s: float = 0.0


@dataclass
class _DownloadTiming:
    available: bool = False
    init_s: float = 0.0
    sender_acquire_s: float = 0.0
    sender_acquire_calls: int = 0
    data_request_s: float = 0.0
    data_request_calls: int = 0
    close_s: float = 0.0
    target_dc: int | None = None


class _TimedTelegramClient:
    """A per-download view; never patch the shared Telegram client's methods."""

    def __init__(self, client, timing):
        self._client, self._timing = client, timing

    def __getattr__(self, name):
        return getattr(self._client, name)

    def __call__(self, *args, **kwargs):
        return self._client(*args, **kwargs)

    async def _borrow_exported_sender(self, dc_id):
        started = perf_counter()
        self._timing.sender_acquire_calls += 1
        self._timing.target_dc = dc_id
        try:
            return await self._client._borrow_exported_sender(dc_id)
        finally:
            self._timing.sender_acquire_s += perf_counter() - started

    async def _call(self, *args, **kwargs):
        started = perf_counter()
        self._timing.data_request_calls += 1
        try:
            return await self._client._call(*args, **kwargs)
        finally:
            # Includes waits/retries inside Telethon._call; this is not wire time.
            self._timing.data_request_s += perf_counter() - started

    async def _get_cdn_client(self, *args, **kwargs):
        client = await self._client._get_cdn_client(*args, **kwargs)
        return _TimedTelegramClient(client, self._timing)


class _DownloadClient:
    """Instrument only downloads; delegate to the application's existing client."""

    def __init__(self, client, server):
        self._client, self._server = client, server

    def __getattr__(self, name):
        return getattr(self._client, name)

    def iter_download(self, *args, **kwargs):
        return _DownloadIterator(self._client.iter_download(*args, **kwargs),
                                 self._server, kwargs)


class _DownloadIterator:
    """Count chunk download operations, not Telethon's individual retry RPCs."""
    def __init__(self, iterator, server, options):
        self._timing = _DownloadTiming()
        # Telethon initializes the download lazily in __anext__. Only instrument
        # this iterator instance, preserving its normal initialization/retries.
        if isinstance(iterator, RequestIter):
            original_init = iterator._init
            self._timing.target_dc = iterator.kwargs.get('dc_id') or iterator.client.session.dc_id
            iterator.client = _TimedTelegramClient(iterator.client, self._timing)

            async def timed_init(*args, **kwargs):
                started = perf_counter()
                try:
                    return await original_init(*args, **kwargs)
                finally:
                    self._timing.init_s += perf_counter() - started

            iterator._init = timed_init
            self._timing.available = True
        self._iterator = iterator.__aiter__()
        self._server, self._options = server, options

    def __aiter__(self):
        return self

    async def __anext__(self):
        key, phase = _source_key.get(), _read_phase.get()
        stats = self._server._read_stats.setdefault(key, RangeReadStats())
        stats.download_calls += 1
        if phase == 'index':
            stats.index_downloads += 1
        else:
            stats.stream_downloads += 1
        started, received, outcome = perf_counter(), 0, '失败'
        try:
            item = await self._iterator.__anext__()
            received = len(item)
            stats.download_bytes += received
            outcome = '成功'
            return item
        except asyncio.CancelledError:
            outcome = '取消'
            raise
        finally:
            try:
                # Range reads use limit=1; release exported senders immediately.
                close = getattr(self._iterator, 'aclose', None) or getattr(self._iterator, 'close', None)
                # Cancellation can interrupt Telethon before _init assigns a sender.
                if close is not None and (not isinstance(self._iterator, RequestIter)
                                          or hasattr(self._iterator, '_sender')):
                    close_started = perf_counter()
                    try:
                        await close()
                    finally:
                        self._timing.close_s += perf_counter() - close_started
            finally:
                elapsed = perf_counter() - started
                stats.download_s += elapsed
                timing = self._timing
                stats.iterator_init_s += timing.init_s
                stats.sender_acquire_s += timing.sender_acquire_s
                stats.sender_acquire_calls += timing.sender_acquire_calls
                stats.data_request_s += timing.data_request_s
                stats.data_request_calls += timing.data_request_calls
                stats.iterator_close_s += timing.close_s
                if phase == 'index':
                    stats.index_download_s += elapsed
                else:
                    stats.stream_download_s += elapsed
                uid = self._server._source_ids.get(key, key)
                logger.debug(f"[STORYBOARD] ⬇ 分块下载 file_unique_id={uid} phase={phase} "
                      f"offset={self._options['offset']} requested_bytes={self._options['request_size']} "
                      f"received_bytes={received} elapsed_s={elapsed:.3f} outcome={outcome} "
                      f"timing_detail={timing.available} init_s={timing.init_s:.3f} "
                      f"sender_acquire_s={timing.sender_acquire_s:.3f} "
                      f"sender_acquire_calls={timing.sender_acquire_calls} target_dc={timing.target_dc} "
                      f"data_request_s={timing.data_request_s:.3f} "
                      f"data_request_calls={timing.data_request_calls} close_s={timing.close_s:.3f}")


class ManagedMTProtoRangeServer(MTProtoRangeServer):
    """Drain HTTP readers before deleting their registration and chunk cache."""

    def __init__(self, *args, index_concurrency=3, **kwargs):
        if type(index_concurrency) is not int or not 1 <= index_concurrency <= 3:
            raise ValueError('index_concurrency must be between 1 and 3')
        super().__init__(*args, **kwargs)
        self.client = _DownloadClient(self.client, self)
        self.index_concurrency = index_concurrency
        self._readers: dict[str, set[asyncio.Task]] = {}
        self._closing_sources: set[str] = set()
        self._read_stats: dict[str, RangeReadStats] = {}
        self._source_ids: dict[str, str] = {}

    def register(self, *args, file_unique_id=None, **kwargs):
        key, url = super().register(*args, **kwargs)
        self._source_ids[key] = file_unique_id or key
        return key, url

    async def _handle(self, request):
        key = request.match_info['key']
        if key in self._closing_sources:
            raise web.HTTPGone()
        task = asyncio.current_task()
        readers = self._readers.setdefault(key, set())
        readers.add(task)
        try:
            return await super()._handle(request)
        finally:
            readers.discard(task)
            if not readers:
                self._readers.pop(key, None)

    async def _plan_layout(self, key, registration):
        stats = self._read_stats.setdefault(key, RangeReadStats())
        token = _read_phase.set('index')
        started, fetched_before = perf_counter(), registration.fetched
        try:
            return await super()._plan_layout(key, registration)
        finally:
            stats.index_s += perf_counter() - started
            # Upstream holds the source layout lock until planning completes;
            # HTTP body reads cannot start before this initial index scan ends.
            stats.index_bytes += registration.fetched - fetched_before
            _read_phase.reset(token)

    async def _get_chunk(self, key, registration, chunk_index):
        stats = self._read_stats.setdefault(key, RangeReadStats())
        stats.calls += 1
        is_index = _read_phase.get() == 'index'
        if is_index:
            stats.index_calls += 1
        else:
            stats.stream_calls += 1
        started = perf_counter()
        token = _source_key.set(key)
        try:
            return await super()._get_chunk(key, registration, chunk_index)
        except asyncio.CancelledError:
            stats.cancelled += 1
            raise
        finally:
            _source_key.reset(token)
            # Cumulative chunk-read wall time includes cache/lock/download waits.
            # It overlaps FFmpeg wall time and can overlap other HTTP readers.
            elapsed = perf_counter() - started
            stats.elapsed += elapsed
            if is_index:
                stats.index_chunk_s += elapsed
            else:
                stats.stream_chunk_s += elapsed

    async def _read_span(self, key, registration, offset, length):
        if _read_phase.get() != 'index' or length <= 0 or self.index_concurrency == 1:
            return await super()._read_span(key, registration, offset, length)
        end = min(registration.size, offset + length)
        indices = range(offset // self.chunk_size, (end + self.chunk_size - 1) // self.chunk_size)
        pieces = []
        for start in range(0, len(indices), self.index_concurrency):
            batch = indices[start:start + self.index_concurrency]
            # Preflight the entire batch: upstream only checks completed bytes,
            # so concurrent readers must not independently spend the same budget.
            missing_bytes = sum(
                min(self.chunk_size, registration.size - index * self.chunk_size)
                for index in batch
                if (key, index) not in self.cache and not (
                    registration.cache_dir is not None
                    and (registration.cache_dir / f'{index}.chunk').is_file()
                )
            )
            async with self.budget_lock:
                self._ensure_budget(registration, missing_bytes)
            # Wait for every child, including on error/cancellation, before the
            # HTTP handler can finish and source cache cleanup can run.
            results = await asyncio.gather(
                *(self._get_chunk(key, registration, index) for index in batch),
                return_exceptions=True,
            )
            for index, chunk in zip(batch, results):
                if isinstance(chunk, BaseException):
                    raise chunk
                left = max(offset - index * self.chunk_size, 0)
                right = min(end - index * self.chunk_size, len(chunk))
                if right <= left:
                    return b''.join(pieces)
                pieces.append(chunk[left:right])
                if len(chunk) < min(self.chunk_size, end - index * self.chunk_size):
                    return b''.join(pieces)
        return b''.join(pieces)

    async def finish_reads(self, key: str) -> RangeReadStats:
        self._closing_sources.add(key)
        readers = tuple(self._readers.get(key, ()))
        for task in readers:
            task.cancel()
        if readers:
            await asyncio.gather(*readers, return_exceptions=True)
        return self._read_stats.get(key, RangeReadStats())

    def unregister(self, key: str) -> None:
        if self._readers.get(key):
            raise RuntimeError('finish_reads() must complete before unregister()')
        super().unregister(key)
        self._closing_sources.discard(key)
        self._read_stats.pop(key, None)
        self._source_ids.pop(key, None)

    async def stop(self) -> None:
        for key in list(self.registrations):
            await self.finish_reads(key)
        await super().stop()
