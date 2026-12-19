"""Localized messages: a strict subset of Project Fluent (ADR-0013).

Supported FTL syntax:

* comments (``#``, ``##``, ``###``) and blank lines;
* messages ``id = pattern`` with indented continuation lines;
* attributes ``    .name = pattern`` (addressed as ``id.name``);
* placeables ``{ $variable }`` and string literals ``{ "{" }``.

Anything else (selectors, terms, message references, functions) is rejected
when the file is loaded, so a message never silently renders wrongly. The
files stay valid Fluent, so standard tooling can be used for translation.

Math in messages: a math parameter renders as ``\\(latex\\)``. Written
*inside* ``\\(`` … ``\\)`` in the pattern, it is inserted as bare LaTeX,
so ``\\(n = { $n }\\)`` reads as one formula.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from functools import cache
from importlib import resources

Part = str | tuple[str]
"""A literal text piece, or ``(name,)`` for a variable."""

_ID = r"[a-zA-Z][a-zA-Z0-9_-]*"
_MESSAGE = re.compile(rf"^({_ID})\s*=\s?(.*)$")
_ATTRIBUTE = re.compile(rf"^\s+\.({_ID})\s*=\s?(.*)$")
_PLACEABLE = re.compile(r"\{\s*(?:\$(" + _ID + r")|\"((?:[^\"\\]|\\.)*)\")\s*\}")


class MessageError(ValueError):
    """A malformed or unsupported message file, or a missing message."""


@dataclass(frozen=True)
class Pattern:
    """A parsed message value."""

    parts: tuple[Part, ...]

    def variables(self) -> tuple[str, ...]:
        """The variables the pattern uses, in order of first use."""
        return tuple(dict.fromkeys(p[0] for p in self.parts if isinstance(p, tuple)))


def parse_ftl(text: str, source: str = "<string>") -> dict[str, Pattern]:
    """Parse FTL text into ``{"id": …, "id.attr": …}``."""
    out: dict[str, Pattern] = {}
    current: str | None = None
    lines: list[str] = []

    def flush() -> None:
        if current is not None:
            if current in out:
                raise MessageError(f"{source}: duplicate message {current!r}")
            out[current] = _parse_pattern("\n".join(lines).strip(), f"{source}: {current}")

    message: str | None = None
    for number, raw in enumerate(text.splitlines(), start=1):
        line = raw.rstrip()
        where = f"{source}:{number}"
        if not line or (line.lstrip().startswith("#") and not raw[:1].isspace()):
            if not line and current is not None:
                lines.append("")
            continue
        if m := _MESSAGE.match(line):
            flush()
            message = m.group(1)
            current, lines = message, [m.group(2)]
            continue
        if m := _ATTRIBUTE.match(line):
            if message is None:
                raise MessageError(f"{where}: attribute outside a message")
            flush()
            current, lines = f"{message}.{m.group(1)}", [m.group(2)]
            continue
        if raw[:1].isspace() and current is not None:
            if line.lstrip().startswith(("[", "*", ".")):
                raise MessageError(f"{where}: unsupported Fluent syntax {line.strip()!r}")
            lines.append(line.strip())
            continue
        raise MessageError(f"{where}: cannot parse {line!r}")
    flush()
    return out


def _parse_pattern(text: str, where: str) -> Pattern:
    parts: list[Part] = []
    pos = 0
    for m in _PLACEABLE.finditer(text):
        literal = text[pos : m.start()]
        _check_literal(literal, where)
        if literal:
            parts.append(literal)
        if m.group(1) is not None:
            parts.append((m.group(1),))
        else:
            parts.append(_unescape(m.group(2)))
        pos = m.end()
    tail = text[pos:]
    _check_literal(tail, where)
    if tail:
        parts.append(tail)
    # merge adjacent literals
    merged: list[Part] = []
    for p in parts:
        if merged and isinstance(p, str) and isinstance(merged[-1], str):
            merged[-1] = merged[-1] + p
        else:
            merged.append(p)
    return Pattern(tuple(merged))


def _check_literal(text: str, where: str) -> None:
    if "{" in text or "}" in text:
        raise MessageError(f"{where}: unsupported placeable in {text!r}")


def _unescape(s: str) -> str:
    return re.sub(r"\\(.)", r"\1", s)


@dataclass(frozen=True)
class MathValue:
    """A math parameter: its LaTeX and its plain-text rendering."""

    latex: str
    text: str


Value = str | int | MathValue


@dataclass(frozen=True)
class Bundle:
    """All messages of one locale."""

    locale: str
    messages: Mapping[str, Pattern]

    def has(self, key: str) -> bool:
        """True if the message (or ``id.attr``) exists."""
        return key in self.messages

    def format(self, key: str, params: Mapping[str, Value], text: bool = False) -> str:
        """Render a message. With ``text=True`` math renders as plain text
        and the ``\\(`` ``\\)`` delimiters are dropped (terminal output)."""
        pattern = self.messages.get(key)
        if pattern is None:
            raise MessageError(f"missing message {key!r} for locale {self.locale!r}")
        out: list[str] = []
        in_math = False
        for part in pattern.parts:
            if isinstance(part, str):
                in_math = _math_state(part, in_math)
                out.append(_strip_delims(part) if text else part)
                continue
            name = part[0]
            if name not in params:
                raise MessageError(f"message {key!r} needs parameter {name!r}")
            out.append(_render(params[name], in_math, text))
        return "".join(out)


def _math_state(literal: str, in_math: bool) -> bool:
    for m in re.finditer(r"\\[()]", literal):
        in_math = m.group(0) == "\\("
    return in_math


def _strip_delims(s: str) -> str:
    return s.replace("\\(", "").replace("\\)", "")


def _render(value: Value, in_math: bool, text: bool) -> str:
    if isinstance(value, MathValue):
        if text:
            return value.text
        return value.latex if in_math else f"\\({value.latex}\\)"
    return str(value)


@cache
def load_bundle(locale: str = "en") -> Bundle:
    """The messages of ``locale``, from ``incal/locales/<locale>/*.ftl``
    (files read in name order)."""
    root = resources.files("incal").joinpath("locales", locale)
    if not root.is_dir():
        raise MessageError(f"unknown locale {locale!r}")
    messages: dict[str, Pattern] = {}
    for entry in sorted(root.iterdir(), key=lambda e: e.name):
        if not entry.name.endswith(".ftl"):
            continue
        for key, pattern in parse_ftl(entry.read_text("utf-8"), entry.name).items():
            if key in messages:
                raise MessageError(f"{entry.name}: message {key!r} defined twice")
            messages[key] = pattern
    return Bundle(locale, messages)


Formatter = Callable[[str, Mapping[str, Value]], str]
