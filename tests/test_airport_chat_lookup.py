import ast
import os
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import AsyncMock, patch

from aiogram.exceptions import TelegramBadRequest, TelegramForbiddenError, TelegramNetworkError
from aiogram.methods import GetChat


class AirportChatLookupTests(unittest.IsolatedAsyncioTestCase):
    def setUp(self):
        source = Path(__file__).resolve().parents[1] / 'main_airport.py'
        tree = ast.parse(source.read_text())
        node = next(n for n in tree.body if isinstance(n, ast.AsyncFunctionDef)
                    and n.name == '_configure_terminal_channel')
        async def call(label, operation):
            return await operation()
        self.bot = SimpleNamespace(id=123, get_chat=AsyncMock(return_value=SimpleNamespace(linked_chat_id=-200)))
        self.shadow = SimpleNamespace(id=456, get_chat=AsyncMock(return_value=SimpleNamespace(linked_chat_id=-300)))
        config = {'id': '26', 'terminal_channels': {'airport': {'title': '26', 'chat_id': -100, 'thread_id': 7}}}
        self.ns = {'os': os, 'bot': self.bot, 'shadow_bot': self.shadow,
                   'SharedConfig': SimpleNamespace(get=lambda name: config.get(name)),
                   '_telegram_call_with_retry': call,
                   'TelegramBadRequest': TelegramBadRequest, 'TelegramForbiddenError': TelegramForbiddenError}
        exec(compile(ast.Module(body=[node], type_ignores=[]), str(source), 'exec'), self.ns)
        env = patch.dict(os.environ, {}, clear=True)
        env.start()
        self.addCleanup(env.stop)

    async def configure(self):
        await self.ns['_configure_terminal_channel']('main_bot')

    async def test_shadow_success_keeps_priority(self):
        await self.configure()
        self.shadow.get_chat.assert_awaited_once_with(chat_id=-100)
        self.bot.get_chat.assert_not_awaited()
        self.assertEqual(self.ns['AIRPORT_LOBBY_GROUP_ID'], -300)

    async def test_shadow_inaccessible_falls_back_to_main_bot(self):
        for error in (TelegramBadRequest, TelegramForbiddenError):
            with self.subTest(error=error):
                self.bot.get_chat.reset_mock()
                self.shadow.get_chat.side_effect = error(GetChat(chat_id=-100), 'chat not found')
                await self.configure()
                self.bot.get_chat.assert_awaited_once_with(chat_id=-100)
                self.assertEqual(self.ns['AIRPORT_LOBBY_GROUP_ID'], -200)

    async def test_both_inaccessible_report_actual_env_override_and_bot_ids(self):
        os.environ['TERMINAL_CHANNEL_ID'] = '-999'
        self.shadow.get_chat.side_effect = TelegramBadRequest(GetChat(chat_id=-999), 'chat not found')
        self.bot.get_chat.side_effect = TelegramForbiddenError(GetChat(chat_id=-999), 'forbidden')
        with self.assertRaisesRegex(RuntimeError, 'TERMINAL_CHANNEL_ID=-999') as error:
            await self.configure()
        self.assertIn('id=123', str(error.exception))
        self.assertIn('id=456', str(error.exception))
        self.assertIsInstance(error.exception.__cause__, TelegramForbiddenError)

    async def test_no_shadow_reports_main_bot_and_channel(self):
        self.ns['shadow_bot'] = None
        self.bot.get_chat.side_effect = TelegramBadRequest(GetChat(chat_id=-100), 'chat not found')
        with self.assertRaisesRegex(RuntimeError, 'TERMINAL_CHANNEL_ID=-100'):
            await self.configure()

    async def test_network_errors_are_not_misreported_as_missing_chat(self):
        self.shadow.get_chat.side_effect = TelegramNetworkError(GetChat(chat_id=-100), 'offline')
        with self.assertRaises(TelegramNetworkError):
            await self.configure()
        self.bot.get_chat.assert_not_awaited()
