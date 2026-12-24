r"""Systems of linear equations as rows of numbers, for the checks of steps that find
unknown coefficients or the constants of a solution (ADR-0020 §5).

Two systems for the same letters have the same solutions when their rows, brought to the
reduced echelon form, are the same. Equations that have to hold for every ``x`` give one row
for each of many places ``x``."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from fractions import Fraction
from typing import Final

import mpmath

from incal.ir.nodes import Expr, Int, Sym
from incal.ir.subst import substitute
from incal.verify.evaluate import Mpc
from incal.verify.intervals import UnsupportedError
from incal.verify.odes import real_value

DIGITS: Final = 60
NOTHING: Final = mpmath.mpf(10) ** -30
SOME: Final = (Fraction(7, 5), Fraction(-11, 7), Fraction(13, 9), Fraction(-5, 3), Fraction(17, 11))
"""Values of the letters at which an equation is compared with its row."""

type Row = list[Mpc]
"""The factors of the letters, and the number on the right side."""


def row(gap: Expr, letters: Sequence[Sym], env: Mapping[Sym, Mpc]) -> Row | None:
    """``gap = 0`` as ``a_1 A_1 + a_2 A_2 + … = b``; None where it has no value."""
    zero = dict.fromkeys(letters, mpmath.mpf(0))
    start = real_value(gap, {**env, **zero})
    if start is None:
        return None
    factors = []
    for s in letters:
        v = real_value(gap, {**env, **zero, s: mpmath.mpf(1)})
        if v is None:
            return None
        factors.append(v - start)
    some = {s: _some(i) for i, s in enumerate(letters)}
    whole = real_value(gap, {**env, **some})
    line = start + mpmath.fsum(f * some[s] for f, s in zip(factors, letters, strict=True))
    if whole is None:
        return None
    size = max(1, abs(start), abs(line), *(abs(f) for f in factors))
    if abs(whole - line) > NOTHING * size:
        raise UnsupportedError("an equation that is not linear in the unknown numbers")
    return [*factors, -start]


def _some(i: int) -> Mpc:
    q = SOME[i % len(SOME)] + i // len(SOME)
    return mpmath.mpf(q.numerator) / q.denominator


def without(gap: Expr, letters: Sequence[Sym]) -> Expr:
    """``gap`` with 0 for the letters."""
    return substitute(gap, dict.fromkeys(letters, Int(0)))


def echelon(rows: Sequence[Row]) -> list[Row]:
    """The reduced echelon form: each row starts with a 1, which is alone in its column."""
    left = [[v / _size(r) for v in r] for r in rows if _size(r)]
    out: list[Row] = []
    width = len(rows[0]) if rows else 0
    for col in range(width):
        pivot = max(left, key=lambda r: abs(r[col]), default=None)
        if pivot is None or abs(pivot[col]) < NOTHING:
            continue
        left.remove(pivot)
        first = [v / pivot[col] for v in pivot]
        left = [_less(r, first, col) for r in left]
        out = [_less(r, first, col) for r in out]
        out.append(first)
    return out


def _size(r: Row) -> Mpc:
    return max(abs(v) for v in r)


def _less(r: Row, first: Row, col: int) -> Row:
    """``r`` with 0 in the column; what rounding leaves of the others is 0 too."""
    size = max(_size(r), abs(r[col]) * _size(first))
    found = [v - r[col] * u for v, u in zip(r, first, strict=True)]
    return [
        v if i != col and abs(v) > NOTHING * size else mpmath.mpf(0) for i, v in enumerate(found)
    ]


def same_rows(a: Sequence[Row], b: Sequence[Row]) -> bool:
    """The two systems have the same solutions."""
    one, two = echelon(a), echelon(b)
    if is_impossible(one) and is_impossible(two):
        return True
    return len(one) == len(two) and all(
        abs(u - v) <= NOTHING * max(1, abs(u), abs(v)) * 10**5
        for r, s in zip(one, two, strict=True)
        for u, v in zip(r, s, strict=True)
    )


def is_impossible(rows: Sequence[Row]) -> bool:
    """One of the rows says ``0 = 1``."""
    return any(all(not v for v in r[:-1]) and r[-1] for r in echelon(rows))


__all__ = ["DIGITS", "Row", "echelon", "is_impossible", "row", "same_rows", "without"]
