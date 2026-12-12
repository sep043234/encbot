"""Exercise the installed Telethon download iterator without any network calls."""

import asyncio
from collections import defaultdict
import logging
from types import SimpleNamespace
import unittest
from unittest.mock import AsyncMock

from telethon.client.downloads import _DirectDownloadIter
from telethon.errors import FileMigrateError
from telethon.tl.types import InputDocumentFileLocation

from media_storyboard.managed_range import ManagedMTProtoRangeServer


class DownloadTimingTests(unittest.IsolatedAsyncioTestCase):
    def setup_download(self, target_dc):
        data = b'x' * 4096
        client = SimpleNamespace(
            session=SimpleNamespace(dc_id=1), _sender=object(),
            _borrow_exported_sender=AsyncMock(return_value=object()),
            _return_exported_sender=AsyncMock(),
            _call=AsyncMock(return_value=SimpleNamespace(bytes=data)),
            _log=defaultdict(lambda: logging.getLogger('test-download')),
        )

        def iter_download(media, **kwargs):
            return _DirectDownloadIter(
                client, limit=kwargs['limit'],
                file=InputDocumentFileLocation(id=123, access_hash=456, file_reference=b'ref', thumb_size=''),
                dc_id=target_dc, offset=kwargs['offset'], stride=kwargs['request_size'],
                chunk_size=kwargs['chunk_size'], request_size=kwargs['request_size'],
                file_size=kwargs['file_size'], msg_data=None,
            )

        client.iter_download = iter_download
        server = ManagedMTProtoRangeServer(client, chunk_size=4096)
        key, _ = server.register(object(), len(data), 'test.mp4', len(data), file_unique_id='uid')
        self.addCleanup(server.unregister, key)
        return client, server, key

    async def test_exported_sender_and_data_requests_are_timed_without_mutating_client(self):
        client, server, key = self.setup_download(target_dc=2)
        original_borrow, original_call = client._borrow_exported_sender, client._call
        result = await server._get_chunk(key, server.registrations[key], 0)
        self.assertEqual(result, b'x' * 4096)
        stats = server._read_stats[key]
        self.assertEqual(stats.sender_acquire_calls, 1)
        self.assertEqual(stats.data_request_calls, 1)
        self.assertGreater(stats.sender_acquire_s, 0)
        self.assertGreater(stats.data_request_s, 0)
        self.assertGreaterEqual(stats.iterator_init_s, stats.sender_acquire_s)
        self.assertGreater(stats.iterator_close_s, 0)
        client._borrow_exported_sender.assert_awaited_once_with(2)
        client._return_exported_sender.assert_awaited_once()
        self.assertIs(client._borrow_exported_sender, original_borrow)
        self.assertIs(client._call, original_call)
        # Cached reads do not add sender or data request calls.
        await server._get_chunk(key, server.registrations[key], 0)
        self.assertEqual(stats.data_request_calls, 1)

    async def test_same_dc_reuses_existing_sender(self):
        client, server, key = self.setup_download(target_dc=1)
        await server._get_chunk(key, server.registrations[key], 0)
        stats = server._read_stats[key]
        self.assertEqual(stats.sender_acquire_calls, 0)
        self.assertEqual(stats.sender_acquire_s, 0)
        self.assertEqual(stats.data_request_calls, 1)
        client._borrow_exported_sender.assert_not_awaited()
        client._return_exported_sender.assert_not_awaited()
        self.assertIs(client._call.await_args.args[0], client._sender)

    async def test_file_migration_keeps_retry_behavior_and_counts_both_calls(self):
        client, server, key = self.setup_download(target_dc=1)
        client._call.side_effect = [FileMigrateError(request=None, capture=2),
                                    SimpleNamespace(bytes=b'x' * 4096)]
        await server._get_chunk(key, server.registrations[key], 0)
        stats = server._read_stats[key]
        self.assertEqual(stats.sender_acquire_calls, 1)
        self.assertEqual(stats.data_request_calls, 2)
        client._borrow_exported_sender.assert_awaited_once_with(2)
        client._return_exported_sender.assert_awaited_once()

    async def test_cancellation_during_sender_acquisition_preserves_cancelled_error(self):
        client, server, key = self.setup_download(target_dc=2)
        entered = asyncio.Event()

        async def borrow(dc_id):
            entered.set()
            await asyncio.Event().wait()

        client._borrow_exported_sender.side_effect = borrow
        task = asyncio.create_task(server._get_chunk(key, server.registrations[key], 0))
        try:
            await asyncio.wait_for(entered.wait(), 2)
        finally:
            task.cancel()
        with self.assertRaises(asyncio.CancelledError):
            await task
        stats = server._read_stats[key]
        self.assertEqual(stats.sender_acquire_calls, 1)
        self.assertEqual(stats.data_request_calls, 0)
        self.assertEqual(server.registrations[key].fetched, 0)
        self.assertGreater(stats.sender_acquire_s, 0)

    async def test_cancellation_during_data_request_releases_exported_sender(self):
        client, server, key = self.setup_download(target_dc=2)
        entered = asyncio.Event()

        async def request(*args, **kwargs):
            entered.set()
            await asyncio.Event().wait()

        client._call.side_effect = request
        task = asyncio.create_task(server._get_chunk(key, server.registrations[key], 0))
        try:
            await asyncio.wait_for(entered.wait(), 2)
        finally:
            task.cancel()
        with self.assertRaises(asyncio.CancelledError):
            await task
        stats = server._read_stats[key]
        self.assertEqual(stats.sender_acquire_calls, 1)
        self.assertEqual(stats.data_request_calls, 1)
        self.assertGreater(stats.data_request_s, 0)
        self.assertEqual(server.registrations[key].fetched, 0)
        client._return_exported_sender.assert_awaited_once()
