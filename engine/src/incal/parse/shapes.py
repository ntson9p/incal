r"""Other spellings of the signals in a Fourier transform (ADR-0022 §5): ``\text{rect}(t)``
and ``\Pi(t)`` for ``\operatorname{rect}(t)``, ``\Lambda(t)`` for ``\operatorname{tri}(t)``.

``\Pi`` is also the name of an elliptic integral, and capital Greek letters are not read
elsewhere, so the two letters are signals only where a Fourier transform is asked for, and
``\Pi`` only with one argument."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import replace
from typing import Final

from incal.ir.nodes import TRANSFORMS
from incal.ir.transforms import family
from incal.parse import vocab
from incal.parse.tokens import Kind, Token

_LETTERS: Final = {"EllipticPi": "rect", "Lambda": "tri"}
_WORDS: Final = ("rect", "tri", "sinc", "sgn", "sign", "sech", "csch")
_OPEN, _CLOSE = "([{", ")]}"


def with_shapes(tokens: Sequence[Token], task: str) -> list[Token]:
    """The tokens with a function name for each signal."""
    asked = (task in TRANSFORMS and family(task) == "fourier") or any(
        t.is_cmd("fourier") for t in tokens
    )
    out: list[Token] = []
    for i, t in enumerate(tokens):
        name = None
        if t.kind is Kind.TEXT and t.text.strip() in _WORDS and _bracket(tokens, i) is not None:
            word = t.text.strip()
            name = vocab.FUNCTION_ALIASES.get(word, word)
        elif asked and t.text in _LETTERS and t.kind in (Kind.CMD, Kind.FN):
            inside = _bracket(tokens, i)
            if inside is not None and not any(x.is_char(",;|") or x.is_cmd("mid") for x in inside):
                name = _LETTERS[t.text]
        out.append(t if name is None else replace(t, kind=Kind.FN, text=name))
    return out


def _bracket(tokens: Sequence[Token], i: int) -> list[Token] | None:
    """What stands in the brackets after the name at ``i``."""
    j = i + 1
    if not tokens[j].is_char("(["):
        return None
    depth = 0
    for k in range(j, len(tokens)):
        t = tokens[k]
        if t.kind is Kind.CHAR and t.text in _OPEN:
            depth += 1
        elif t.kind is Kind.CHAR and t.text in _CLOSE:
            depth -= 1
            if depth == 0:
                return list(tokens[j + 1 : k])
    return None


__all__ = ["with_shapes"]
