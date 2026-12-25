r"""Letters with a letter as index, ``T_a``, ``V_{max}``, ``\omega_n`` (docs/04 §2).

``a_n`` can be an element of a sequence (ADR-0019 §3) or the name of one number. It is a name:

* in a problem with a derivative or an integral (``T' = -k(T - T_a)``), for every index;
* elsewhere for an index that does not count (``T_a``, but not ``a_n``), stands nowhere else
  (``a_t = 2t`` is a sequence) and is not one of ``x, y, z, t`` (``u_x`` is a derivative).

It is an element, whatever else the input has, when the index belongs to a sum, a product or a
limit (``\sum_{n=1}^{\infty} a_n``), or when an index of the input is more than letters
(``a_{n+1}``).

A name becomes one letter token, so that the parser reads ``\frac{dT_a}{dt}`` as it reads
``\frac{dT}{dt}``.
"""

from __future__ import annotations

from collections.abc import Sequence
from itertools import pairwise
from typing import Final

from incal.parse import vocab
from incal.parse.tokens import Kind, Token

COUNTING: Final = frozenset("ijklmnN")
"""Letters that stand for whole numbers as an index."""
PLACES: Final = frozenset("xyzt")
"""``u_x``, ``u_{tt}``: partial derivatives."""
OF_PLACES: Final = frozenset({*vocab.FUNCTION_LETTERS, "u", "w", "z", "phi", "psi"})
LONG: Final = 3
"""An index of so many letters is a word: ``T_{env}``."""
_WORDS: Final = frozenset({"mathrm", "text", "textrm", "mathit", "mathsf", "textit", "rm"})
_CALCULUS: Final = frozenset(
    {*vocab.INTEGRALS, *vocab.DOTS, "oint", "prime", "partial", "differentialD"}
)
_BOUND_BY: Final = frozenset({*vocab.BIG_OPERATORS, "lim"})
_NAMED: Final = frozenset({"max", "min", "infty", *vocab.GREEK})


def join_names(tokens: Sequence[Token]) -> list[Token]:
    """The tokens with one letter token for each letter whose index makes it a name."""
    found = {i: end for i in range(len(tokens)) if (end := _end(tokens, i)) is not None}
    if not found:
        return list(tokens)
    words = {i: _word(tokens, i, end) for i, end in found.items()}
    if None in words.values():  # a_{n+1}
        return list(tokens)
    inside = {k for i, end in found.items() for k in range(i, end)}
    alone = {t.text for k, t in enumerate(tokens) if k not in inside and _is_letter(t)}
    calculus, bound = _has_calculus(tokens), _bound(tokens)
    out: list[Token] = []
    i = 0
    while i < len(tokens):
        t, word = tokens[i], words.get(i)
        if word is None or not _is_name(
            t.text,
            word,
            _is_written(tokens[i : found[i]]),
            calculus=calculus,
            alone=alone,
            bound=bound,
        ):
            out.append(t)
            i += 1
            continue
        out.append(Token(Kind.LETTER, f"{t.text}_{word}", t.start, tokens[found[i] - 1].end))
        i = found[i]
    return out


def _is_name(
    base: str, word: str, written: bool, *, calculus: bool, alone: set[str], bound: set[str]
) -> bool:
    letters = {word} if word in _NAMED else {*word}
    if letters & bound and len(word) == 1:
        return False
    if letters <= PLACES:
        return calculus and base not in OF_PLACES
    if calculus or len(word) >= LONG or written:
        return True
    return not letters & COUNTING and word not in alone


def _is_letter(t: Token) -> bool:
    return t.kind is Kind.LETTER or (t.kind is Kind.CMD and t.text in vocab.GREEK)


def _end(tokens: Sequence[Token], i: int) -> int | None:
    """The index after ``T_a`` or ``T_{…}`` at ``i``; None when no letter with an index that has
    a letter in it stands there."""
    if not _is_letter(tokens[i]) or not tokens[i + 1].is_char("_"):
        return None
    j = i + 2
    if not tokens[j].is_char("{"):
        if tokens[j].kind is Kind.CMD and tokens[j].text in _WORDS and tokens[j + 1].is_char("{"):
            j += 1  # T_\mathrm{env}
        elif _is_letter(tokens[j]) or tokens[j].kind is Kind.TEXT or _is_word(tokens[j]):
            return j + 1
        else:
            return None
    depth, start = 0, j
    while tokens[j].kind is not Kind.EOF:
        depth += tokens[j].is_char("{") - tokens[j].is_char("}")
        j += 1
        if depth == 0:
            inner = tokens[start:j]
            return (
                j
                if any(_is_letter(t) or t.kind is Kind.TEXT or _is_word(t) for t in inner)
                else None
            )
    return None


def _is_word(t: Token) -> bool:
    return t.kind in (Kind.CMD, Kind.FN) and t.text in _NAMED


def _is_written(tokens: Sequence[Token]) -> bool:
    """``\\text{in}``, ``\\mathrm{in}``: a word, not the product of i and n."""
    words = [t for t in tokens if t.kind is Kind.TEXT or (t.kind is Kind.CMD and t.text in _WORDS)]
    return bool(words) and len(_word(tokens, 0, len(tokens)) or "") > 1


def _word(tokens: Sequence[Token], i: int, end: int) -> str | None:
    """The letters of the index; None when it has something else in it."""
    out = []
    for t in tokens[i + 2 : end]:
        if t.is_char("{") or t.is_char("}") or (t.kind is Kind.CMD and t.text in _WORDS):
            continue
        if t.kind is Kind.TEXT:
            if not (t.text.strip().isascii() and t.text.strip().isalpha()):
                return None
            out.append(t.text.strip())
        elif _is_letter(t) or _is_word(t):
            out.append(t.text)
        else:
            return None
    many = len(out) > 1 and any(len(w) > 1 for w in out)  # T_{\alpha b}
    return None if many or not out else "".join(out)


def _bound(tokens: Sequence[Token]) -> set[str]:
    """The letters of ``\\sum_{n=1}``, ``\\prod_{k}``, ``\\lim_{n\\to\\infty}``."""
    out: set[str] = set()
    for i, t in enumerate(tokens):
        if t.kind is not Kind.CMD or t.text not in _BOUND_BY:
            continue
        j = i + 1
        while tokens[j].is_cmd("limits", "displaystyle") or tokens[j].is_char("_{"):
            j += 1
        if _is_letter(tokens[j]):
            out.add(tokens[j].text)
    return out


def _has_calculus(tokens: Sequence[Token]) -> bool:
    """A derivative, an integral or a differential stands in the input."""
    differentials = 0
    for i, (t, after) in enumerate(pairwise(tokens)):
        if t.is_char("'") or (t.kind is Kind.CMD and t.text in _CALCULUS):
            return True
        if _is_d(tokens, i):
            written = i > 0 and tokens[i - 1].kind is Kind.CMD and tokens[i - 1].text in _WORDS
            if written or _is_d(tokens, _behind(tokens, i)):
                return True
        if t.kind is Kind.LETTER and t.text == "d" and (_is_letter(after) or after.is_char("/")):
            differentials += 1
    return differentials > 1


def _is_d(tokens: Sequence[Token], i: int) -> bool:
    """A group that starts with ``d``: ``{d}{dx}`` and ``{d^2T}{dt^2}`` have two of them, but a
    number ``\\frac{d}{r - 1}`` has one."""
    if i + 1 >= len(tokens) or not tokens[i].is_char("{"):
        return False
    j = i + 1
    while tokens[j].is_char("{") or (tokens[j].kind is Kind.CMD and tokens[j].text in _WORDS):
        j += 1
    return tokens[j].kind is Kind.LETTER and tokens[j].text == "d"


def _behind(tokens: Sequence[Token], i: int) -> int:
    """The place after the group that starts at ``i``."""
    depth = 0
    for j in range(i, len(tokens)):
        depth += tokens[j].is_char("{") - tokens[j].is_char("}")
        if depth == 0:
            return j + 1
    return len(tokens)


__all__ = ["join_names"]
