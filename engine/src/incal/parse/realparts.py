r"""``\operatorname{Re}(s) > 0`` after a transform is ``s > 0`` (ADR-0022 §7).

Books write the strip of a transform with the real part of ``s``. Here ``s`` is a real number,
and a strip with these bounds belongs to the real ``s`` between them, so the name is dropped.
Only a real part of one letter next to an inequality sign of a transform is read this way."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import replace
from typing import Final

from incal.ir.nodes import TRANSFORMS
from incal.parse import vocab
from incal.parse.tokens import Kind, Token

_SCRIPTS: Final = ("mathcal", "mathscr", "mathfrak", "laplace")
_SIGNS: Final = ("<", ">", "<=", ">=")
_BRACKETS: Final = {"(": ")", "[": "]", "{": "}"}


def with_real_parts(tokens: Sequence[Token], task: str) -> Sequence[Token]:
    """The scanned tokens without the names of real parts in strips"""
    if not (task in TRANSFORMS or any(t.is_cmd(*_SCRIPTS) for t in tokens)):
        return tokens
    out: list[Token] = []
    i = 0
    while i < len(tokens):
        start = _name_end(tokens, i)
        found = None if start is None else _letter(tokens, start)
        if found is not None:
            letter, end = found
            if _is_sign(tokens[end]) or (out and _is_sign(out[-1])):
                out.append(replace(letter, start=tokens[i].start, end=tokens[end - 1].end))
                i = end
                continue
        out.append(tokens[i])
        i += 1
    return out


def _name_end(tokens: Sequence[Token], i: int) -> int | None:
    """The place after ``\\Re``, ``\\operatorname{Re}``, ``\\mathrm{Re}``, ``\\text{Re}`` or
    ``\\mathfrak{R}``"""
    t = tokens[i]
    if t.is_cmd("Re") or (t.kind is Kind.TEXT and t.text.strip() == "Re"):
        return i + 1
    if not t.is_cmd("operatorname", "mathrm", "mathfrak") or not tokens[i + 1].is_char("{"):
        return None
    name = "R" if t.is_cmd("mathfrak") else "Re"
    end = i + 2 + len(name)
    inside = tokens[i + 2 : end]
    if "".join(x.text for x in inside) != name or not tokens[end].is_char("}"):
        return None
    return end + 1


def _letter(tokens: Sequence[Token], i: int) -> tuple[Token, int] | None:
    """The letter in ``(s)``, ``\\left(s\\right)``, ``\\{s\\}`` or ``\\, s``, and the place after
    it"""
    while tokens[i].is_cmd(",", ";", ":", "!", " ", "left"):
        i += 1
    t = tokens[i]
    if t.text not in _BRACKETS:
        return (t, i + 1) if t.kind is Kind.LETTER else None
    inner, end = tokens[i + 1], i + 2
    if inner.kind is not Kind.LETTER:
        return None
    end += tokens[end].is_cmd("right")
    return (inner, end + 1) if tokens[end].text == _BRACKETS[t.text] else None


def _is_sign(t: Token) -> bool:
    return t.kind in (Kind.CHAR, Kind.CMD) and vocab.RELATIONS.get(t.text) in _SIGNS


__all__ = ["with_real_parts"]
