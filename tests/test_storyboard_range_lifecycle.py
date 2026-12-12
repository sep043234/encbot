"""Reproduce cleanup while an HTTP reader is still downloading a chunk."""

import asyncio
import struct
from types import SimpleNamespace
import unittest
from unittest.mock import AsyncMock, patch

from aiohttp import web

from media_storyboard.managed_range import ManagedMTProtoRangeServer, _read_phase
from media_storyboard.mtproto_range import FetchBudgetExceeded


class RangeLifecycleTests(unittest.IsolatedAsyncioTestCase):
    async def test_index_and_stream_accounting_for_three_chunk_sizes(self):
        # A front-index MP4 layout; no real Telegram connection or decoder needed.
        body_size = 2 * 1024 * 1024
        data = (struct.pack('>I4s', 8, b'ftyp') + struct.pack('>I4s', 8, b'moov')
                + struct.pack('>I4s', body_size + 8, b'mdat') + b'x' * body_size)
        for chunk_kib in (128, 256, 512):
            with self.subTest(chunk_kib=chunk_kib):
                chunk_size = chunk_kib * 1024
                downloads = []

                async def iter_download(media, **kwargs):
                    self.assertEqual(kwargs['request_size'], chunk_size)
                    self.assertEqual(kwargs['offset'] % chunk_size, 0)
                    downloads.append(kwargs['offset'])
                    await asyncio.sleep(0)
                    offset = kwargs['offset']
                    yield data[offset:offset + kwargs['chunk_size']]

                server = ManagedMTProtoRangeServer(SimpleNamespace(iter_download=iter_download),
                                                   chunk_size=chunk_size)
                key, _ = server.register(object(), len(data), 'video.mp4', len(data))
                registration = server.registrations[key]
                try:
                    self.assertIsNone(await server._ensure_layout(key, registration))
                    self.assertTrue(registration.layout_checked)
                    # Index headers share the first downloaded chunk.
                    self.assertEqual(downloads, [0])
                    await server._get_chunk(key, registration, 1)
                    stats = await server.finish_reads(key)
                    self.assertEqual(stats.index_bytes, chunk_size)
                    self.assertEqual(registration.fetched - stats.index_bytes, chunk_size)
                    self.assertGreaterEqual(stats.index_calls, 3)
                    self.assertEqual(stats.stream_calls, 1)
                    self.assertEqual(stats.download_calls, 2)
                    self.assertEqual(stats.index_downloads, 1)
                    self.assertEqual(stats.stream_downloads, 1)
                    self.assertEqual(stats.download_bytes, 2 * chunk_size)
                    self.assertAlmostEqual(stats.download_s,
                                           stats.index_download_s + stats.stream_download_s)
                    self.assertEqual(stats.calls, stats.index_calls + stats.stream_calls)
                    self.assertGreater(stats.index_s, 0)
                    self.assertAlmostEqual(stats.elapsed, stats.index_chunk_s + stats.stream_chunk_s)
                finally:
                    await server.finish_reads(key)
                    server.unregister(key)

    async def test_known_index_range_is_parallel_ordered_and_reuses_cached_chunks(self):
        chunk_size = 4096
        data = b''.join(bytes([index]) * chunk_size for index in range(6))
        entered, release = asyncio.Event(), asyncio.Event()
        active, peak = 0, 0

        async def download(media, **kwargs):
            nonlocal active, peak
            active += 1
            peak = max(peak, active)
            if active == 3:
                entered.set()
            try:
                await release.wait()
                offset = kwargs['offset']
                yield data[offset:offset + chunk_size]
            finally:
                active -= 1

        server = ManagedMTProtoRangeServer(SimpleNamespace(iter_download=download), chunk_size=chunk_size)
        key, _ = server.register(object(), len(data), 'video.mp4', len(data))
        registration = server.registrations[key]
        token = _read_phase.set('index')
        task = asyncio.create_task(server._read_span(key, registration, 1024, chunk_size * 4 + 50))
        _read_phase.reset(token)
        try:
            await asyncio.wait_for(entered.wait(), 2)
            self.assertEqual(peak, 3)
            self.assertFalse(task.done())
            release.set()
            self.assertEqual(await asyncio.wait_for(task, 2), data[1024:1024 + chunk_size * 4 + 50])
            stats = server._read_stats[key]
            self.assertEqual(stats.download_calls, 5)
            token = _read_phase.set('index')
            try:
                second = await server._read_span(key, registration, 1024, chunk_size * 4 + 50)
            finally:
                _read_phase.reset(token)
            self.assertEqual(second, data[1024:1024 + chunk_size * 4 + 50])
            self.assertEqual(stats.download_calls, 5)
            self.assertEqual(stats.calls, 10)
            self.assertEqual(stats.index_downloads, 5)
        finally:
            release.set()
            await asyncio.gather(task, return_exceptions=True)
            await server.finish_reads(key)
            server.unregister(key)

    async def test_parallel_index_batch_cannot_exceed_hard_budget(self):
        client = SimpleNamespace(iter_download=AsyncMock())
        server = ManagedMTProtoRangeServer(client, chunk_size=4096)
        key, _ = server.register(object(), 6 * 4096, 'video.mp4', 2 * 4096, hard_budget=2 * 4096)
        token = _read_phase.set('index')
        try:
            with self.assertRaises(FetchBudgetExceeded):
                await server._read_span(key, server.registrations[key], 0, 3 * 4096)
            client.iter_download.assert_not_called()
            self.assertEqual(server.registrations[key].fetched, 0)
        finally:
            _read_phase.reset(token)
            server.unregister(key)

    async def test_cancelling_http_handler_drains_parallel_index_children(self):
        entered, cancelling, release = asyncio.Event(), asyncio.Event(), asyncio.Event()
        started, cancelled = 0, 0

        async def download(media, **kwargs):
            nonlocal started, cancelled
            started += 1
            if started == 3:
                entered.set()
            try:
                await asyncio.Event().wait()
                yield b'never'
            finally:
                cancelled += 1
                if cancelled == 3:
                    cancelling.set()
                await release.wait()
                self.assertTrue(cache_dir.exists())

        server = ManagedMTProtoRangeServer(SimpleNamespace(iter_download=download), chunk_size=4096)
        key, _ = server.register(object(), 3 * 4096, 'video.mp4', 3 * 4096)
        cache_dir = server.registrations[key].cache_dir

        async def layout(source_key, registration):
            token = _read_phase.set('index')
            try:
                await server._read_span(source_key, registration, 0, registration.size)
            finally:
                _read_phase.reset(token)

        server._ensure_layout = layout
        request = SimpleNamespace(match_info={'key': key}, headers={}, method='GET')
        reader = asyncio.create_task(server._handle(request))
        drain = None
        try:
            await asyncio.wait_for(entered.wait(), 2)
            drain = asyncio.create_task(server.finish_reads(key))
            await asyncio.wait_for(cancelling.wait(), 2)
            self.assertFalse(drain.done())
            self.assertTrue(cache_dir.exists())
            release.set()
            stats = await asyncio.wait_for(drain, 2)
            self.assertTrue(reader.cancelled())
            self.assertEqual(stats.cancelled, 3)
            self.assertEqual(stats.download_calls, 3)
            self.assertFalse(server.cache)
        finally:
            release.set()
            if not reader.done():
                reader.cancel()
            await asyncio.gather(*(t for t in (reader, drain) if t is not None), return_exceptions=True)
            server.unregister(key)
        self.assertFalse(cache_dir.exists())

    async def test_drain_waits_for_cancelled_download_before_deleting_cache(self):
        entered, cancelling, release = asyncio.Event(), asyncio.Event(), asyncio.Event()
        cache_exists_during_cleanup = []

        async def iter_download(*args, **kwargs):
            entered.set()
            try:
                await asyncio.Event().wait()
                yield b'data'
            finally:
                cancelling.set()
                await release.wait()
                cache_exists_during_cleanup.append(cache_dir.exists())

        server = ManagedMTProtoRangeServer(SimpleNamespace(iter_download=iter_download))
        key, _ = server.register(object(), 4, 'video.mp4', 4)
        cache_dir = server.registrations[key].cache_dir
        self.addCleanup(server.unregister, key)
        server._ensure_layout = AsyncMock(return_value=None)
        request = SimpleNamespace(match_info={'key': key}, headers={'Range': 'bytes=0-3'}, method='GET')
        response = SimpleNamespace(prepare=AsyncMock(), write=AsyncMock(), write_eof=AsyncMock())
        reader = None
        drain = None
        try:
            with patch('media_storyboard.mtproto_range.web.StreamResponse', return_value=response):
                reader = asyncio.create_task(server._handle(request))
                await asyncio.wait_for(entered.wait(), 2)
                drain = asyncio.create_task(server.finish_reads(key))
                await asyncio.wait_for(cancelling.wait(), 2)
                self.assertFalse(drain.done())
                self.assertTrue(cache_dir.exists())
                with self.assertRaises(RuntimeError):
                    server.unregister(key)
                with self.assertRaises(web.HTTPGone):
                    await server._handle(request)
                release.set()
                stats = await asyncio.wait_for(drain, 2)
            self.assertTrue(reader.cancelled())
            self.assertEqual(cache_exists_during_cleanup, [True])
            self.assertEqual(stats.calls, 1)
            self.assertEqual(stats.cancelled, 1)
            self.assertGreater(stats.elapsed, 0)
            self.assertEqual(server.registrations[key].fetched, 0)
            self.assertFalse(server.cache)
            self.assertFalse(server._readers)
            server.unregister(key)
            self.assertFalse(cache_dir.exists())
            self.assertFalse(server._read_stats)
        finally:
            release.set()
            for task in (reader, drain):
                if task is not None and not task.done():
                    task.cancel()
            await asyncio.gather(*(task for task in (reader, drain) if task is not None),
                                 return_exceptions=True)
