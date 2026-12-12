"""Real FFmpeg/Range integration with a synthetic MP4 and fake MTProto transport."""
import asyncio
from datetime import datetime, timezone
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import AsyncMock, patch

from PIL import Image
from telethon.tl.types import Document

from media_storyboard import StoryboardConfig, StoryboardService
from media_storyboard.vthumb import SourceInfo


class FirstFrameProbeTests(unittest.TestCase):
    def test_fallback_does_not_extend_total_timeout(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / 'frame.png'
            source = SourceInfo(url='http://127.0.0.1/source', filename='video.mp4', size=100)
            with patch('media_storyboard.service.perf_counter', side_effect=[100, 121]), \
                    patch('media_storyboard.service.subprocess.run',
                          side_effect=subprocess.TimeoutExpired('ffmpeg', 10)) as run:
                with self.assertRaises(subprocess.TimeoutExpired):
                    StoryboardService._render_first_frame(source, output, width=480, timeout=20)
            run.assert_called_once()

    def test_fast_probe_options_precede_input_and_succeed_without_retry(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / 'frame.png'
            source = SourceInfo(url='http://127.0.0.1/source', filename='video.mp4', size=100)

            def render(args, **kwargs):
                self.assertLess(args.index('-probesize'), args.index('-i'))
                self.assertEqual(args[args.index('-probesize') + 1], '262144')
                self.assertEqual(args[args.index('-analyzeduration') + 1], '500000')
                self.assertLessEqual(kwargs['timeout'], 10)
                Image.new('RGB', (16, 16)).save(output)

            with patch('media_storyboard.service.subprocess.run', side_effect=render) as run:
                StoryboardService._render_first_frame(source, output, width=480, timeout=20)
            run.assert_called_once()

    def test_failed_timed_out_or_empty_fast_probe_retries_original_options(self):
        for failure in ('error', 'timeout', 'empty'):
            with self.subTest(failure=failure), tempfile.TemporaryDirectory() as directory:
                output = Path(directory) / 'frame.png'
                source = SourceInfo(url='http://127.0.0.1/source', filename='video.mp4', size=100)
                calls = []

                def render(args, **kwargs):
                    calls.append(args)
                    if len(calls) == 1:
                        output.write_bytes(b'partial' if failure != 'empty' else b'')
                        if failure == 'error':
                            raise subprocess.CalledProcessError(1, args)
                        if failure == 'timeout':
                            raise subprocess.TimeoutExpired(args, kwargs['timeout'])
                        return
                    self.assertNotIn('-probesize', args)
                    self.assertNotIn('-analyzeduration', args)
                    self.assertFalse(output.exists())
                    self.assertGreater(kwargs['timeout'], 0)
                    self.assertLessEqual(kwargs['timeout'], 20)
                    Image.new('RGB', (16, 16), 'red').save(output)

                with patch('media_storyboard.service.subprocess.run', side_effect=render):
                    StoryboardService._render_first_frame(source, output, width=480, timeout=20)
                self.assertEqual(len(calls), 2)
                with Image.open(output) as image:
                    self.assertEqual(image.format, 'PNG')


@unittest.skipUnless(shutil.which('ffmpeg') and shutil.which('ffprobe'), 'requires FFmpeg')
class StoryboardRendererTests(unittest.IsolatedAsyncioTestCase):
    async def test_first_frame_fits_480_in_both_orientations_without_upscaling(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for source_size, expected_size in [('960x540', (480, 270)),
                                               ('640x960', (320, 480)),
                                               ('160x90', (160, 90))]:
                with self.subTest(source_size=source_size):
                    fixture = root / f'{source_size}.mp4'
                    output = root / f'{source_size}.png'
                    await asyncio.to_thread(subprocess.run, [
                        'ffmpeg', '-hide_banner', '-loglevel', 'error', '-f', 'lavfi',
                        '-i', f'color=red:size={source_size}:rate=1:duration=1',
                        '-c:v', 'mpeg4', str(fixture),
                    ], check=True, capture_output=True)
                    await asyncio.to_thread(
                        StoryboardService._render_first_frame,
                        SourceInfo(url=str(fixture), filename=fixture.name, size=fixture.stat().st_size),
                        output, width=1280, timeout=15,
                    )
                    with Image.open(output) as image:
                        self.assertEqual(image.size, expected_size)

    async def test_real_range_reader_and_renderer_then_offline_cache_hit(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            fixture = root / 'fixture.mp4'
            await asyncio.to_thread(subprocess.run, [
                'ffmpeg', '-hide_banner', '-loglevel', 'error', '-f', 'lavfi',
                '-i', 'color=red:size=320x180:rate=12:duration=1[r];'
                      'color=blue:size=320x180:rate=12:duration=2[b];'
                      '[r][b]concat=n=2:v=1:a=0', '-t', '3', '-c:v', 'mpeg4',
                '-movflags', '+faststart', str(fixture),
            ], check=True, capture_output=True)
            data = fixture.read_bytes()
            message = SimpleNamespace(
                document=Document(id=123, access_hash=456, file_reference=b'ref',
                                  date=datetime.now(timezone.utc), mime_type='video/mp4',
                                  size=len(data), dc_id=2, attributes=[]),
                file=SimpleNamespace(size=len(data), name='fixture.mp4', mime_type='video/mp4'),
                video=True,
            )
            offsets = []
            async def iter_download(media, **kwargs):
                self.assertIs(media, message.document)
                offsets.append(kwargs['offset'])
                self.assertEqual(kwargs['offset'] % (512 * 1024), 0)
                self.assertEqual(kwargs['limit'], 1)
                start = kwargs['offset']
                yield data[start:start + kwargs['chunk_size']]
            client = SimpleNamespace(get_messages=AsyncMock(return_value=message), iter_download=iter_download)
            with socket.socket() as probe:
                probe.bind(('127.0.0.1', 0))
                port = probe.getsockname()[1]
            service = StoryboardService(client, StoryboardConfig(
                cache_dir=root / 'cache', range_port=port, max_concurrent_jobs=1, ffmpeg_timeout=15,
            ))
            try:
                result = await service.generate_from_storage(-100, 5, file_unique_id='synthetic',
                                                              count=4, cols=2, width=640)
                with Image.open(result.path) as image:
                    self.assertEqual(image.format, 'PNG')
                    self.assertEqual(image.width, 640)
                self.assertGreater(result.fetched_bytes, 0)
                self.assertTrue(offsets)
                first = await service.generate_from_storage(
                    -100, 5, file_unique_id='synthetic', count=1, cols=1, width=640,
                    first_frame_only=True,
                )
                self.assertNotEqual(first.cache_key, result.cache_key)
                self.assertFalse(first.cache_hit)
                with Image.open(first.path) as image:
                    self.assertEqual(image.format, 'PNG')
                    self.assertEqual(image.size, (320, 180))
                    # The opening second is red; later frames are blue. No sheet header.
                    for position in [(0, 0), (160, 90), (319, 179)]:
                        red, green, blue = image.convert('RGB').getpixel(position)
                        self.assertGreater(red, 240)
                        self.assertLess(green, 15)
                        self.assertLess(blue, 15)
                client.get_messages.side_effect = AssertionError('cache hit must not contact Telegram')
                cached_first = await service.get_cached_result(
                    file_unique_id='synthetic', count=1, cols=1, width=640, first_frame_only=True,
                )
                self.assertEqual(cached_first.path, first.path)
                cached_first = await service.generate_from_storage(
                    -100, 5, file_unique_id='synthetic', count=1, cols=1, width=640,
                    first_frame_only=True,
                )
                self.assertTrue(cached_first.cache_hit)
                self.assertEqual(cached_first.fetched_bytes, 0)
                second = await service.generate_from_storage(-100, 5, file_unique_id='synthetic',
                                                              count=4, cols=2, width=640)
                self.assertTrue(second.cache_hit)
                self.assertEqual(second.fetched_bytes, 0)
                self.assertEqual(second.path, result.path)
                self.assertFalse(service.range_server.registrations)
                # Only the deliberately generated fixture, never a downloaded source file.
                self.assertEqual(list(root.rglob('*.mp4')), [fixture])
                print(f'STORYBOARD synthetic MP4: source={len(data)} fetched={result.fetched_bytes} cache_hit_fetched=0')
            finally:
                await service.stop()
