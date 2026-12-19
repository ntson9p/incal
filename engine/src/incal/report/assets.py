"""Vendored KaTeX and the report's own CSS/JS, prepared for inlining.

Everything the report page needs is read from package data with
``importlib.resources`` and inlined, so a report is one self-contained file
that never touches the network: the KaTeX fonts become ``data:`` URIs (woff2
only) and the scripts are pinned by a Content-Security-Policy hash.
"""

from __future__ import annotations

import base64
import functools
import hashlib
import re
from dataclasses import dataclass
from importlib import resources
from importlib.resources.abc import Traversable

_PACKAGE = "incal.report"

_FONT_FACE = re.compile(r"@font-face\{[^}]*\}")
_FONT_SRC = re.compile(r"src:[^;}]*")
_WOFF2_URL = re.compile(r"""url\((?P<q>["']?)fonts/(?P<name>[A-Za-z0-9_-]+\.woff2)(?P=q)\)""")
_NON_DATA_URL = re.compile(r"""url\((?!["']?data:)""")
_UNSAFE_IN_SCRIPT = re.compile(r"</script|<!--", re.IGNORECASE)


@dataclass(frozen=True, slots=True)
class Assets:
    """Inline-ready page assets."""

    katex_version: str
    katex_license: str
    css: str
    """KaTeX CSS (fonts as data URIs) followed by the report CSS."""
    scripts: tuple[str, ...]
    """Script bodies in load order: KaTeX, auto-render, the report renderer."""
    script_hashes: tuple[str, ...]
    """CSP source expressions (``'sha256-…'``) for ``scripts``."""


def _file(*parts: str) -> Traversable:
    node = resources.files(_PACKAGE)
    for part in parts:
        node = node.joinpath(part)
    return node


def _katex(*parts: str) -> Traversable:
    return _file("vendor", "katex", *parts)


def _inline_fonts(css: str) -> str:
    """Replace every ``@font-face`` ``src`` by a single woff2 ``data:`` URI."""

    def font_src(match: re.Match[str]) -> str:
        woff2 = _WOFF2_URL.search(match.group(0))
        if woff2 is None:
            msg = f"KaTeX @font-face without a woff2 source: {match.group(0)[:120]}"
            raise RuntimeError(msg)
        data = base64.b64encode(_katex("fonts", woff2.group("name")).read_bytes())
        return f'src:url(data:font/woff2;base64,{data.decode("ascii")}) format("woff2")'

    def font_face(match: re.Match[str]) -> str:
        return _FONT_SRC.sub(font_src, match.group(0))

    out = _FONT_FACE.sub(font_face, css)
    if _NON_DATA_URL.search(out):
        msg = "KaTeX CSS still references an external url() after font inlining"
        raise RuntimeError(msg)
    return out


def _checked_script(name: str, body: str) -> str:
    if _UNSAFE_IN_SCRIPT.search(body):
        msg = f"{name} contains a sequence that would end an inline <script>"
        raise RuntimeError(msg)
    return body


def _csp_hash(body: str) -> str:
    digest = hashlib.sha256(body.encode("utf-8")).digest()
    return f"'sha256-{base64.b64encode(digest).decode('ascii')}'"


@functools.cache
def load_assets() -> Assets:
    """Read and prepare the vendored KaTeX and the report's static files (cached)."""
    version = _katex("VERSION").read_text(encoding="utf-8").strip()
    license_text = _katex("LICENSE").read_text(encoding="utf-8").strip()
    katex_css = _inline_fonts(_katex("katex.min.css").read_text(encoding="utf-8"))
    report_css = _file("static", "report.css").read_text(encoding="utf-8")

    notice = license_text.replace("*/", "* /")
    katex_js = _katex("katex.min.js").read_text(encoding="utf-8")
    auto_render_js = _katex("contrib", "auto-render.min.js").read_text(encoding="utf-8")
    report_js = _file("static", "report.js").read_text(encoding="utf-8")
    scripts = (
        _checked_script(
            "katex.min.js",
            f"/*! KaTeX {version} (vendored by incal.report)\n{notice}\n*/\n{katex_js}",
        ),
        _checked_script("auto-render.min.js", auto_render_js),
        _checked_script("report.js", report_js),
    )
    return Assets(
        katex_version=version,
        katex_license=license_text,
        css=f"{katex_css}\n{report_css}",
        scripts=scripts,
        script_hashes=tuple(_csp_hash(s) for s in scripts),
    )
