"""
Minimal translations used by VThumb's contact-sheet renderer.

Keep this module API-compatible with:
    from .i18n import DEFAULT_LANG, t
"""

LANG_ZH = "zh"
LANG_EN = "en"

DEFAULT_LANG = LANG_ZH
LANGS = (LANG_ZH, LANG_EN)

_STRINGS = {
    "sheet.filename": {
        "zh": "文件名",
        "en": "Filename",
    },
    "sheet.size": {
        "zh": "文件大小",
        "en": "File size",
    },
    "sheet.resolution": {
        "zh": "分辨率",
        "en": "Resolution",
    },
    "sheet.video": {
        "zh": "视频编码",
        "en": "Video codec",
    },
    "sheet.audio": {
        "zh": "音频编码",
        "en": "Audio codec",
    },
    "sheet.duration": {
        "zh": "时长",
        "en": "Duration",
    },
}


def normalize_lang(lang: str | None) -> str:
    """Normalize locale tags such as zh-CN, zh-TW, and en-US."""
    code = (lang or "").strip().lower().replace("_", "-")
    if code.startswith("en"):
        return LANG_EN
    return LANG_ZH


def t(lang: str | None, key: str, **kwargs) -> str:
    """Translate a VThumb key; unknown keys are returned unchanged."""
    table = _STRINGS.get(key)
    if table is None:
        return key

    language = normalize_lang(lang)
    template = table.get(language, table[DEFAULT_LANG])
    return template.format(**kwargs) if kwargs else template
