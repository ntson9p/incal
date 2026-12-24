r"""What the parser needs to read differential equations (ADR-0020 §3).

* **Differentials** outside an integral: ``M\,dx + N\,dy = 0``,
  ``y\,dy = x\,dx``, ``\frac{dy}{y} = x\,dx``. Tokens are read as differentials
  only when every ``d`` of the input is one, for two letters
  (:func:`differential_places`), and the raw tree is kept only when each term has
  exactly one of them as a factor (:func:`is_form`): dividing by ``dx`` then gives
  an equation for ``y'``. Any other input keeps its reading as a product.
* **The order in brackets**: ``y^{(4)}`` (:func:`numbered_order`).
* **Values**: the sides of ``y(0) = 1`` and ``y'(x_0) = y_1`` in a list
  (:func:`value_call`).
"""

from __future__ import annotations

from collections.abc import Iterator, Mapping, Sequence
from typing import Final

from incal.parse import vocab
from incal.parse.raw import (
    RAtom,
    Raw,
    RDeriv,
    RDifferential,
    RFrac,
    RGroup,
    RLetter,
    RNeg,
    RNum,
    RPow,
    RPrime,
    RProduct,
    RRel,
    RSum,
    RSystem,
    RTuple,
    children,
    strip,
)
from incal.parse.tokens import Kind, Token

MAX_ORDER_DIGITS: Final = 3
TIME: Final = "t"
"""The variable of ``\\dot{x}``."""
MAX_DOTS: Final = 2
"""Derivatives up to this order are printed with dots."""
TIME_ORDER: Final = ("t", "x", "theta")
"""Which of two letters the other one depends on: ``dr`` and ``d\\theta`` give
``r(\\theta)``, ``dx`` and ``dt`` give ``x(t)``, ``dx`` and ``dy`` give
``y(x)``."""


# -- tokens ------------------------------------------------------------------------
def differential_places(
    tokens: Sequence[Token], sizes: Mapping[int, int], braces: Mapping[int, int]
) -> frozenset[int]:
    """Where the differentials of ``M\\,dx + N\\,dy = 0`` start; empty when the
    input is not of that form. ``sizes`` gives the tokens of each ``dx``."""
    if not any(t.is_char("=") for t in tokens):
        return frozenset()
    if any(t.kind is Kind.CMD and t.text in vocab.INTEGRALS for t in tokens):
        return frozenset()
    below = _denominators(tokens, braces)
    names: list[str] = []
    for i, t in enumerate(tokens):
        if not (t.kind is Kind.LETTER and t.text == "d"):
            continue
        size = sizes.get(i, 0)
        if not size or any(a < i < b for a, b in below) or (i and tokens[i - 1].is_char("/")):
            return frozenset()
        name = tokens[i + 1 + (size - 1) // 2].text  # dx, d{x}
        if name not in names:
            names.append(name)
    return frozenset(sizes) if len(names) >= 2 else frozenset()


def _denominators(tokens: Sequence[Token], braces: Mapping[int, int]) -> list[tuple[int, int]]:
    """The groups below the lines of fractions."""
    out = []
    for i, t in enumerate(tokens):
        if t.is_cmd("frac") and i + 1 in braces:
            start = braces[i + 1] + 1
            out.append((start - 1, braces.get(start, start) + 1))
    return out


# -- M dx + N dy = 0 ---------------------------------------------------------------
def rows_of(root: Raw) -> tuple[Raw, ...]:
    """The items of a list, the rows of a system, or the whole input."""
    top = strip(root)
    if isinstance(top, RSystem):
        return tuple(strip(r) for r in top.rows)
    if isinstance(top, RTuple) and top.bracket is None:
        return tuple(strip(r) for r in top.items)
    return (top,)


def has_differentials(raw: Raw) -> bool:
    return any(isinstance(r, RDifferential) for r in walk(raw))


def walk(raw: Raw) -> Iterator[Raw]:
    stack = [raw]
    while stack:
        r = stack.pop()
        yield r
        stack.extend(reversed(children(r)))


def is_form(root: Raw) -> bool:
    """Every row with a differential is an equation in which each term has one
    differential as a factor, for two letters."""
    for row in rows_of(root):
        if not has_differentials(row):
            continue
        if not (isinstance(row, RRel) and row.rel == "=" and row.side is None):
            return False
        if not all(_is_zero(side) or _once(side) for side in (row.lhs, row.rhs)):
            return False
        if len(_letters(row)) != 2:
            return False
    return form_letters(root) is not None


def _is_zero(raw: Raw) -> bool:
    r = strip(raw)
    return isinstance(r, RNum) and r.text == "0"


def _once(raw: Raw) -> bool:
    """Each term of ``raw`` has one differential as a factor."""
    r = strip(raw)
    if isinstance(r, RDifferential):
        return True
    if isinstance(r, RNeg):
        return _once(r.arg)
    if isinstance(r, RSum):
        return all(_once(t) for t in (r.first, *(term for _, _, term in r.rest)))
    if isinstance(r, RFrac):
        return _once(r.num) and not has_differentials(r.den)
    if isinstance(r, RProduct):
        found = [f for f in r.factors if has_differentials(f)]
        return len(found) == 1 and _once(found[0])
    return False


def _letters(row: Raw) -> tuple[str, ...]:
    return tuple(dict.fromkeys(r.var.name for r in walk(row) if isinstance(r, RDifferential)))


def form_letters(root: Raw) -> tuple[tuple[str, ...], str] | None:
    """The functions and their variable: ``(("y",), "x")`` for ``M\\,dx + N\\,dy =
    0``; in several equations the variable is the letter they share."""
    pairs = [_letters(row) for row in rows_of(root) if has_differentials(row)]
    shared = [n for n in pairs[0] if all(n in p for p in pairs)] if pairs else []
    if not shared:
        return None
    if set(shared) == {"x", "y"}:
        var = "x"
    else:
        var = next((n for n in TIME_ORDER if n in shared), shared[-1])
    names = tuple(dict.fromkeys(n for p in pairs for n in p if n != var))
    return (names, var) if len(names) == len(pairs) else None


# -- y^{(4)} -----------------------------------------------------------------------
def numbered_order(raw: Raw) -> int | None:
    """4 for ``y^{(4)}``: a power of a letter whose exponent is a whole number
    in round brackets."""
    if not (isinstance(raw, RPow) and isinstance(strip(raw.base), (RLetter, RAtom))):
        return None
    braced = raw.exp.inner if isinstance(raw.exp, RGroup) and raw.exp.bracket == "{" else None
    if not (isinstance(braced, RGroup) and braced.bracket == "("):
        return None
    order = braced.inner
    if not (isinstance(order, RNum) and order.text.isascii() and order.text.isdigit()):
        return None
    if len(order.text) > MAX_ORDER_DIGITS or int(order.text) < 1:
        return None
    return int(order.text)


# -- y(0) = 1 ----------------------------------------------------------------------
def value_call(raw: Raw) -> tuple[Raw, RGroup] | None:
    """The function and the brackets when a side of an equation is only
    ``y(0)``, ``y'(0)`` or ``y^{(3)}(0)``."""
    side = strip(raw)
    if not (isinstance(side, RProduct) and len(side.factors) == 2 and side.ops == ("juxt",)):
        return None
    f, g = side.factors
    if not (isinstance(g, RGroup) and g.bracket == "("):
        return None
    base = f.base if isinstance(f, (RPrime, RPow)) else f
    if isinstance(f, RPow) and numbered_order(f) is None:
        return None
    return (f, g) if isinstance(base, (RLetter, RAtom)) else None


def has_derivative(raw: Raw) -> bool:
    """A prime, ``\\frac{dy}{dx}``, a dot or a differential stands in ``raw``."""
    return any(
        isinstance(r, (RPrime, RDifferential)) or (isinstance(r, RDeriv) and r.in_numerator)
        for r in walk(raw)
    )


__all__ = [
    "MAX_DOTS",
    "TIME",
    "differential_places",
    "form_letters",
    "has_derivative",
    "has_differentials",
    "is_form",
    "numbered_order",
    "rows_of",
    "value_call",
    "walk",
]
