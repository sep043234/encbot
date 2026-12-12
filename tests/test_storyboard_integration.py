import asyncio
import ast
from datetime import datetime, timezone
from pathlib import Path
import tempfile
import threading
from contextlib import asynccontextmanager
from types import SimpleNamespace
import unittest
from unittest.mock import AsyncMock, Mock, patch

from PIL import Image
from telethon.errors import FileReferenceExpiredError
from telethon.tl.types import Document

from media_storyboard import StoryboardConfig, StoryboardService
from media_storyboard.managed_range import RangeReadStats
from media_storyboard.mtproto_range import FetchBudgetExceeded
from airport_storyboard import (
    AirportBotApiSender, AirportReceivedMediaRepository, MediaNotFoundError,
    MediaNotReadyError, UnsupportedMediaError, StoryboardIntegration,
    create_and_send_storyboard, register_storyboard_handler, validate_record,
)
from telethon_userbot import TelethonUserbot
from utils.airport_async_stores import create_airport_stores


def video_message():
    return SimpleNamespace(
        document=Document(id=1, access_hash=2, file_reference=b'ref',
                          date=datetime.now(timezone.utc), mime_type='video/mp4', size=4096,
                          dc_id=2, attributes=[]),
        file=SimpleNamespace(size=4096, name='../../video.mp4', mime_type='video/mp4'),
        video=True,
    )


class StoryboardTests(unittest.IsolatedAsyncioTestCase):
    async def asyncSetUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        self.stores = await create_airport_stores(backend='sqlite', sqlite_path=self.root / 'test.sqlite3')
        self.addAsyncCleanup(self.stores.close)
        async with self.stores._database.transaction(write=True) as conn:
            await conn.execute('''INSERT INTO received_media
                (file_unique_id, file_type, first_user_id, source_chat_id, source_message_id,
                 status, created_at, media_type, storage_chat_id, storage_message_id, storage_userbot_id)
                VALUES ('uid', 'video', 1, 1, 1, 'accepted', 1, 'document', -100, 5, 10)''')
        self.repository = AirportReceivedMediaRepository(self.stores, 10)
        self.client = SimpleNamespace(get_messages=AsyncMock(return_value=video_message()))
        self.service = StoryboardService(self.client, StoryboardConfig(
            cache_dir=self.root / 'cache', max_concurrent_jobs=1,
        ))
        self.ranges = SimpleNamespace(
            start=AsyncMock(), stop=AsyncMock(), registrations={},
            finish_reads=AsyncMock(return_value=RangeReadStats()),
            failure=Mock(return_value=None), unregister=Mock(),
        )
        def register(*args, **kwargs):
            key = str(len(self.ranges.registrations))
            self.ranges.registrations[key] = SimpleNamespace(fetched=512)
            return key, 'http://127.0.0.1/test'
        self.ranges.register = Mock(side_effect=register)
        self.ranges.unregister.side_effect = lambda key: self.ranges.registrations.pop(key)
        self.service.range_server = self.ranges
        async def render(source, path, **kwargs):
            Image.new('RGB', (16, 16), 'blue').save(path, 'PNG')
        self.renderer = AsyncMock(side_effect=render)
        self.service._run_renderer = self.renderer
        self.addAsyncCleanup(self.service.stop)
        self.sender = SimpleNamespace(send_storyboard_photo=AsyncMock())

    async def generate(self, uid='uid'):
        return await self.service.generate_from_storage(-100, 5, file_unique_id=uid, count=4, cols=2, width=640)

    async def send(self):
        return await create_and_send_storyboard(
            file_unique_id='uid', target_chat_id=7, sending_bot_id=99,
            received_media_repository=self.repository, storyboard_service=self.service,
            bot_api_sender=self.sender, count=4, cols=2, width=640,
        )

    async def test_read_only_repository_and_send_cache_miss_then_hit(self):
        async with self.stores._database.transaction() as conn:
            before = await conn.fetchrow('SELECT * FROM received_media')
            tables = await conn.fetch("SELECT name, sql FROM sqlite_master ORDER BY name")
        first = await self.send()
        second = await self.send()
        self.assertFalse(first.cache_hit)
        self.assertTrue(second.cache_hit)
        self.assertEqual(second.fetched_bytes, 0)
        self.client.get_messages.assert_awaited_once_with(-100, ids=5)
        self.renderer.assert_awaited_once()
        self.assertEqual(self.sender.send_storyboard_photo.await_count, 2)
        with Image.open(first.path) as image:
            self.assertEqual(image.format, 'PNG')
        async with self.stores._database.transaction() as conn:
            self.assertEqual(before, await conn.fetchrow('SELECT * FROM received_media'))
            self.assertEqual(tables, await conn.fetch("SELECT name, sql FROM sqlite_master ORDER BY name"))

    async def test_delivery_failure_retains_cache_without_second_telegram_read(self):
        self.sender.send_storyboard_photo.side_effect = RuntimeError('send failed')
        with self.assertRaises(RuntimeError):
            await self.send()
        self.sender.send_storyboard_photo.side_effect = None
        result = await self.send()
        self.assertTrue(result.cache_hit)
        self.client.get_messages.assert_awaited_once()

    async def test_missing_pending_photo_and_bad_storage_are_rejected_before_telegram(self):
        self.assertIsNone(await self.repository.get_by_file_unique_id('missing'))
        for changes, error in [({'status': 'pending'}, MediaNotReadyError),
                               ({'media_type': 'photo'}, UnsupportedMediaError),
                               ({'file_type': 'audio'}, UnsupportedMediaError),
                               ({'storage_chat_id': 0}, MediaNotReadyError),
                               ({'storage_message_id': -1}, MediaNotReadyError),
                               ({'storage_message_id': None}, MediaNotReadyError),
                               ({'file_unique_id': 'other'}, MediaNotReadyError)]:
            record = dict(await self.repository.get_by_file_unique_id('uid'))
            record.update(changes)
            with self.assertRaises(error):
                validate_record(record, expected_file_unique_id='uid')
        self.client.get_messages.assert_not_awaited()
        with self.assertRaises(MediaNotFoundError):
            await create_and_send_storyboard(
                file_unique_id='missing', target_chat_id=7, sending_bot_id=99,
                received_media_repository=self.repository, storyboard_service=self.service,
                bot_api_sender=self.sender,
            )

    async def test_another_userbots_message_pointer_is_not_used(self):
        repository = AirportReceivedMediaRepository(self.stores, 20)
        record = await repository.get_by_file_unique_id('uid')
        with self.assertRaises(MediaNotReadyError):
            validate_record(record, expected_file_unique_id='uid')

    async def test_missing_message_and_real_non_video_document_are_rejected(self):
        self.client.get_messages.return_value = None
        with self.assertRaises(RuntimeError):
            await self.generate()
        message = video_message()
        message.video = None
        message.file.name = 'audio.mp3'
        message.file.mime_type = message.document.mime_type = 'audio/mpeg'
        self.client.get_messages.return_value = message
        with self.assertRaises(ValueError):
            await self.generate()
        self.ranges.register.assert_not_called()

    async def test_identical_requests_render_and_fetch_once(self):
        results = await asyncio.gather(*(self.generate() for _ in range(6)))
        self.assertEqual(sum(not result.cache_hit for result in results), 1)
        self.renderer.assert_awaited_once()
        self.client.get_messages.assert_awaited_once()
        self.assertEqual(self.service._key_locks, {})

    async def test_distinct_media_respect_global_render_limit(self):
        active = maximum = 0
        async def render(source, path, **kwargs):
            nonlocal active, maximum
            active += 1
            maximum = max(maximum, active)
            await asyncio.sleep(0.01)
            Image.new('RGB', (16, 16)).save(path, 'PNG')
            active -= 1
        self.renderer.side_effect = render
        await asyncio.gather(self.generate('a'), self.generate('b'))
        self.assertEqual(maximum, 1)

    async def test_expired_reference_refreshes_once_after_unregister(self):
        calls = 0
        async def render(source, path, **kwargs):
            nonlocal calls
            calls += 1
            if calls == 1:
                raise FileReferenceExpiredError(request=None)
            self.assertEqual(self.ranges.unregister.call_count, 1)
            Image.new('RGB', (16, 16)).save(path, 'PNG')
        self.renderer.side_effect = render
        await self.generate()
        self.assertEqual(self.client.get_messages.await_count, 2)
        self.assertEqual(self.ranges.unregister.call_count, 2)
        self.assertFalse(self.ranges.registrations)

    async def test_expired_reference_does_not_retry_indefinitely(self):
        self.renderer.side_effect = FileReferenceExpiredError(request=None)
        with self.assertRaises(FileReferenceExpiredError):
            await self.generate()
        self.assertEqual(self.client.get_messages.await_count, 2)
        self.assertEqual(self.ranges.unregister.call_count, 2)

    async def test_budget_failure_preserves_type_and_cleans_registration(self):
        error = FetchBudgetExceeded(100, 50, 1000)
        self.renderer.side_effect = RuntimeError('ffmpeg failed')
        self.ranges.failure.return_value = error
        with self.assertRaises(FetchBudgetExceeded):
            await self.generate()
        self.ranges.unregister.assert_called_once()

    async def test_cancellation_waits_for_renderer_thread_before_cleanup(self):
        started, release = threading.Event(), threading.Event()
        def render(source, path, **kwargs):
            started.set()
            release.wait(5)
            self.assertTrue(self.ranges.registrations)
            Image.new('RGB', (16, 16)).save(path, 'PNG')
        self.service._run_renderer = StoryboardService._run_renderer.__get__(self.service)
        with patch('media_storyboard.service.create_contact_sheet', side_effect=render):
            task = asyncio.create_task(self.generate())
            await asyncio.wait_for(asyncio.to_thread(started.wait), 2)
            task.cancel()
            await asyncio.sleep(0)
            self.ranges.unregister.assert_not_called()
            self.assertFalse(task.done())
            release.set()
            with self.assertRaises(asyncio.CancelledError):
                await task
        self.ranges.unregister.assert_called_once()
        self.assertEqual(self.service._active_jobs, 0)

    async def test_cancellation_waits_for_range_readers_before_cleanup(self):
        entered, release = asyncio.Event(), asyncio.Event()

        async def finish(key):
            entered.set()
            await release.wait()
            self.assertIn(key, self.ranges.registrations)
            return RangeReadStats()

        self.ranges.finish_reads.side_effect = finish
        task = asyncio.create_task(self.generate())
        try:
            await asyncio.wait_for(entered.wait(), 2)
            task.cancel()
            await asyncio.sleep(0)
            self.ranges.unregister.assert_not_called()
            self.assertFalse(task.done())
        finally:
            release.set()
        with self.assertRaises(asyncio.CancelledError):
            await task
        self.ranges.unregister.assert_called_once()
        self.assertEqual(self.service._active_jobs, 0)

    async def test_bot_sender_uses_current_bot_and_existing_call_wrapper(self):
        async def call(label, operation):
            return await operation()
        bot = SimpleNamespace(id=99, send_photo=AsyncMock())
        result = await self.generate()
        sender = AirportBotApiSender(bot, call)
        await sender.send_storyboard_photo(bot_id=99, chat_id=7, photo_path=result.path, caption='test')
        self.assertEqual(bot.send_photo.await_args.kwargs['chat_id'], 7)
        with self.assertRaises(ValueError):
            await sender.send_storyboard_photo(bot_id=88, chat_id=7, photo_path=result.path, caption='test')

    async def test_first_frame_sender_uploads_jpeg_and_preserves_png_cache(self):
        async def call(label, operation):
            return await operation()

        bot = SimpleNamespace(id=99, send_photo=AsyncMock())
        result = await self.generate()
        before = result.path.read_bytes()
        sender = AirportBotApiSender(bot, call)
        await sender.send_storyboard_photo(bot_id=99, chat_id=7, photo_path=result.path,
                                           caption='first frame', as_jpeg=True)
        photo = bot.send_photo.await_args.kwargs['photo']
        self.assertEqual(photo.filename, 'storyboard.jpg')
        from io import BytesIO
        with Image.open(BytesIO(photo.data)) as image:
            self.assertEqual(image.format, 'JPEG')
            self.assertEqual(image.size, (16, 16))
        self.assertEqual(result.path.read_bytes(), before)

    async def test_runtime_waits_for_send_before_stopping_service(self):
        runtime = StoryboardIntegration()
        runtime.service = self.service
        runtime.repository = self.repository
        runtime.accepting = True
        bot = SimpleNamespace(id=99, send_photo=AsyncMock())
        entered, release = asyncio.Event(), asyncio.Event()
        async def send(**kwargs):
            entered.set()
            await release.wait()
        bot.send_photo.side_effect = send
        async def call(label, operation):
            return await operation()
        request = asyncio.create_task(runtime.send(file_unique_id='uid', bot=bot, telegram_call=call, chat_id=7))
        await asyncio.wait_for(entered.wait(), 2)
        shutdown = asyncio.create_task(runtime.stop())
        await asyncio.sleep(0)
        self.assertFalse(runtime.accepting)
        self.assertFalse(shutdown.done())
        release.set()
        await asyncio.gather(request, shutdown)
        self.ranges.stop.assert_awaited_once()

    async def test_registered_handler_denies_non_admin_before_query(self):
        dispatcher = SimpleNamespace(message=SimpleNamespace(register=Mock()))
        runtime = Mock()
        handler = register_storyboard_handler(dispatcher, get_integration=lambda: runtime,
                                               admin_user_ids={1}, telegram_call=AsyncMock())
        dispatcher.message.register.assert_called_once()
        message = SimpleNamespace(from_user=SimpleNamespace(id=2), reply=AsyncMock())
        await handler(message, SimpleNamespace(id=99), SimpleNamespace(args='uid'))
        self.assertEqual(message.reply.await_args.args[0], '❌ 无效指令')
        runtime.send.assert_not_called()

    async def test_userbot_stops_storyboard_before_disconnect(self):
        events = []
        userbot = TelethonUserbot.__new__(TelethonUserbot)
        userbot.phone = ''
        userbot.client = SimpleNamespace(
            start=AsyncMock(), get_me=AsyncMock(return_value=SimpleNamespace(id=10, bot=False, username='test')),
            run_until_disconnected=AsyncMock(), disconnect=AsyncMock(side_effect=lambda: events.append('disconnect')),
        )
        async def stop():
            events.append('stop')
        await userbot.run(on_disconnect=stop)
        self.assertEqual(events, ['stop', 'disconnect'])

    async def test_runtime_starts_one_service_with_existing_authorized_client(self):
        runtime = StoryboardIntegration()
        client = SimpleNamespace(is_connected=Mock(return_value=True), is_user_authorized=AsyncMock(return_value=True))
        userbot = SimpleNamespace(client=client, user_id=10)
        service = SimpleNamespace(start=AsyncMock(), stop=AsyncMock())
        with patch('airport_storyboard.StoryboardService', return_value=service) as factory:
            config = self.service.config
            await runtime.start(userbot=userbot, stores=self.stores, config=config)
            await runtime.start(userbot=userbot, stores=self.stores, config=config)
        factory.assert_called_once_with(userbot=client, config=config)
        service.start.assert_awaited_once()
        await runtime.stop()
        service.stop.assert_awaited_once()

    async def test_handler_hides_exception_details(self):
        dispatcher = SimpleNamespace(message=SimpleNamespace(register=Mock()))
        runtime = SimpleNamespace(accepting=True, send=AsyncMock(side_effect=RuntimeError('/private/session SECRET_TOKEN')))
        handler = register_storyboard_handler(dispatcher, get_integration=lambda: runtime,
                                               admin_user_ids={1}, telegram_call=AsyncMock())
        progress = SimpleNamespace(edit_text=AsyncMock())
        message = SimpleNamespace(from_user=SimpleNamespace(id=1), chat=SimpleNamespace(id=7),
                                  reply=AsyncMock(return_value=progress))
        await handler(message, SimpleNamespace(id=99), SimpleNamespace(args='uid 8'))
        self.assertNotIn('SECRET_TOKEN', progress.edit_text.await_args.args[0])
        self.assertNotIn('/private', progress.edit_text.await_args.args[0])
        self.assertFalse(runtime.send.await_args.kwargs['force_refresh'])
        self.assertEqual(runtime.send.await_args.kwargs['count'], 8)

    async def test_userbot_disconnects_even_if_shutdown_callback_fails(self):
        userbot = TelethonUserbot.__new__(TelethonUserbot)
        userbot.phone = ''
        userbot.client = SimpleNamespace(
            start=AsyncMock(), get_me=AsyncMock(return_value=SimpleNamespace(id=10, bot=False, username='test')),
            run_until_disconnected=AsyncMock(), disconnect=AsyncMock(),
        )
        with self.assertRaises(RuntimeError):
            await userbot.run(on_disconnect=AsyncMock(side_effect=RuntimeError('shutdown failed')))
        userbot.client.disconnect.assert_awaited_once()

    def automatic_setup(self):
        runtime = StoryboardIntegration()
        runtime.service = self.service
        runtime.accepting = True
        receipts = []
        @asynccontextmanager
        async def observe(bot_id, caption, sticker_uid):
            future = asyncio.get_running_loop().create_future()
            receipts.append(future)
            try:
                yield future
            finally:
                future.cancel()
        runtime.userbot = SimpleNamespace(user_id=10, observe_bot_upload=observe)
        async def copy(**kwargs):
            self.assertEqual(kwargs['chat_id'], 10)
            self.assertTrue(kwargs['caption'].startswith('storyboard:'))
            receipts[-1].set_result((-200, 17))
        bot = SimpleNamespace(id=99, send_video=AsyncMock(side_effect=copy),
                              send_document=AsyncMock(side_effect=copy), send_photo=AsyncMock())
        message = SimpleNamespace(video=SimpleNamespace(file_id='video-id'), document=None,
                                  animation=None, chat=SimpleNamespace(id=7), reply=AsyncMock())
        async def call(label, operation):
            return await operation()
        return runtime, bot, message, call

    async def test_automatic_preview_runs_in_background_for_pending_upload_without_db_changes(self):
        runtime, bot, message, call = self.automatic_setup()
        async with self.stores._database.transaction(write=True) as conn:
            await conn.execute("UPDATE received_media SET status='pending'")
            before = await conn.fetchrow('SELECT * FROM received_media')
        entered, release = asyncio.Event(), asyncio.Event()
        original = self.renderer.side_effect
        async def render(*args, **kwargs):
            entered.set()
            await release.wait()
            return await original(*args, **kwargs)
        self.renderer.side_effect = render
        task = runtime.enqueue_video(message, send_preview=True, bot=bot, telegram_call=call, file_unique_id='uid')
        self.assertIsNotNone(task)
        await asyncio.wait_for(entered.wait(), 2)
        self.assertFalse(task.done())
        bot.send_photo.assert_not_awaited()
        release.set()
        await task
        bot.send_video.assert_awaited_once()
        self.client.get_messages.assert_awaited_once_with(-200, ids=17)
        self.assertEqual(bot.send_photo.await_args.kwargs['chat_id'], 7)
        async with self.stores._database.transaction() as conn:
            self.assertEqual(before, await conn.fetchrow('SELECT * FROM received_media'))
        await runtime.stop()

    async def test_automatic_preview_coalesces_repeats_and_reuses_cache_for_other_recipient(self):
        runtime, bot, message, call = self.automatic_setup()
        task = runtime.enqueue_video(message, send_preview=True, bot=bot, telegram_call=call, file_unique_id='uid')
        self.assertIs(task, runtime.enqueue_video(message, send_preview=True, bot=bot, telegram_call=call, file_unique_id='uid'))
        other = SimpleNamespace(**vars(message))
        other.chat = SimpleNamespace(id=8)
        second = runtime.enqueue_video(other, send_preview=True, bot=bot, telegram_call=call, file_unique_id='uid')
        await asyncio.gather(task, second)
        bot.send_video.assert_awaited_once()
        self.client.get_messages.assert_awaited_once()
        self.assertEqual([args.kwargs['chat_id'] for args in bot.send_photo.await_args_list], [7, 8])
        await runtime.stop()

    async def test_automatic_retry_after_send_failure_resends_cached_png_only(self):
        runtime, bot, message, call = self.automatic_setup()
        bot.send_photo.side_effect = RuntimeError('delivery failed')
        await runtime.enqueue_video(message, send_preview=True, bot=bot, telegram_call=call, file_unique_id='uid')
        await asyncio.sleep(0)
        bot.send_photo.side_effect = None
        await runtime.enqueue_video(message, send_preview=True, bot=bot, telegram_call=call, file_unique_id='uid')
        bot.send_video.assert_awaited_once()
        self.client.get_messages.assert_awaited_once()
        self.assertEqual(bot.send_photo.await_count, 2)
        await runtime.stop()

    async def test_default_generates_only_and_explicit_send_reuses_generated_image(self):
        runtime, bot, message, call = self.automatic_setup()
        generate = runtime.enqueue_video(message, bot=bot, telegram_call=call,
                                         file_unique_id='uid', first_frame_only=True)
        send = runtime.enqueue_video(message, bot=bot, telegram_call=call,
                                     file_unique_id='uid', first_frame_only=True, send_preview=True)
        self.assertIsNot(generate, send)
        result = await generate
        self.assertIsNone(result.message)
        self.assertTrue(result.path.is_file())
        sent = await send
        self.assertIs(sent.message, bot.send_photo.return_value)
        bot.send_photo.assert_awaited_once()
        self.renderer.assert_awaited_once()
        bot.send_video.assert_awaited_once()
        await runtime.stop()

    async def test_default_does_not_send_photo_or_failure_notice(self):
        runtime, bot, message, call = self.automatic_setup()
        result = await runtime.enqueue_video(message, bot=bot, telegram_call=call, file_unique_id='uid')
        self.assertTrue(result.path.is_file())
        bot.send_photo.assert_not_awaited()
        self.renderer.side_effect = RuntimeError('cannot decode')
        failed = await runtime.enqueue_video(message, bot=bot, telegram_call=call, file_unique_id='bad')
        self.assertIsNone(failed)
        bot.send_photo.assert_not_awaited()
        message.reply.assert_not_awaited()
        await runtime.stop()

    async def test_first_frame_and_contact_sheet_use_separate_tasks_and_caches(self):
        runtime, bot, message, call = self.automatic_setup()
        sheet = runtime.enqueue_video(message, send_preview=True, bot=bot, telegram_call=call, file_unique_id='uid')
        first = runtime.enqueue_video(message, send_preview=True, bot=bot, telegram_call=call,
                                      file_unique_id='uid', first_frame_only=True)
        self.assertIsNot(sheet, first)
        self.assertIs(first, runtime.enqueue_video(message, send_preview=True, bot=bot, telegram_call=call,
                                                  file_unique_id='uid', first_frame_only=True))
        await asyncio.gather(sheet, first)
        self.assertEqual(self.renderer.await_count, 2)
        self.assertFalse(self.renderer.await_args_list[0].kwargs['first_frame_only'])
        self.assertTrue(self.renderer.await_args_list[1].kwargs['first_frame_only'])
        self.assertEqual(self.renderer.await_args_list[1].kwargs['count'], 1)
        self.assertEqual(self.renderer.await_args_list[1].kwargs['width'], 480)
        self.assertEqual(bot.send_photo.await_args.kwargs['caption'], '🖼 视频首帧预览')
        other = SimpleNamespace(**vars(message))
        other.chat = SimpleNamespace(id=8)
        await runtime.enqueue_video(other, send_preview=True, bot=bot, telegram_call=call,
                                    file_unique_id='uid', first_frame_only=True)
        self.assertEqual(self.renderer.await_count, 2)
        self.assertEqual(bot.send_video.await_count, 2)
        self.assertEqual(bot.send_photo.await_count, 3)
        await runtime.stop()

    async def test_automatic_timeout_does_not_render_or_affect_upload(self):
        runtime, bot, message, call = self.automatic_setup()
        bot.send_video.side_effect = None
        await runtime.enqueue_video(message, send_preview=True, bot=bot, telegram_call=call, file_unique_id='uid', receipt_timeout=0.01)
        self.renderer.assert_not_awaited()
        self.client.get_messages.assert_not_awaited()
        message.reply.assert_awaited_once()
        await runtime.stop()

    async def test_automatic_supports_video_documents_and_ignores_other_media(self):
        runtime, bot, message, call = self.automatic_setup()
        message.video = None
        message.document = SimpleNamespace(file_id='doc-id', mime_type='application/pdf', file_name='report.pdf')
        self.assertIsNone(runtime.enqueue_video(message, send_preview=True, bot=bot, telegram_call=call, file_unique_id='pdf'))
        message.document.mime_type = 'video/mp4'
        message.document.file_name = 'video.mp4'
        result = await runtime.enqueue_video(message, send_preview=True, bot=bot, telegram_call=call, file_unique_id='uid')
        self.assertIs(result.message, bot.send_photo.return_value)
        self.assertTrue(result.path.is_file())
        bot.send_document.assert_awaited_once()
        bot.send_video.assert_not_awaited()
        await runtime.stop()

    async def test_shutdown_drains_automatic_task_enqueued_before_it_started(self):
        runtime, bot, message, call = self.automatic_setup()
        task = runtime.enqueue_video(message, send_preview=True, bot=bot, telegram_call=call, file_unique_id='uid')
        await runtime.stop()
        self.assertTrue(task.done())
        bot.send_photo.assert_awaited_once()
        self.assertFalse(runtime.accepting)
        self.assertFalse(runtime._requests)

    async def test_temporary_storyboard_copy_does_not_enter_backup_or_stock_pipeline(self):
        source = Path(__file__).resolve().parents[1] / 'main_airport.py'
        tree = ast.parse(source.read_text())
        function = next(node for node in tree.body if isinstance(node, ast.AsyncFunctionDef)
                        and node.name == '_on_userbot_message')
        queue = SimpleNamespace(enqueue=Mock())
        ns = {'bot': SimpleNamespace(id=99), 'userbot_stock_forward_queue': queue}
        exec(compile(ast.Module(body=[function], type_ignores=[]), str(source), 'exec'), ns)
        event = SimpleNamespace(is_private=True, sender_id=99,
                                message=SimpleNamespace(raw_text='storyboard:random-receipt'))
        await ns['_on_userbot_message'](event)
        queue.enqueue.assert_not_called()
