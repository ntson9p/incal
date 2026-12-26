r"""The strip of a sum whose parts cancel.

``e^{-x} - 1`` is about ``-x`` next to 0, so its strip is not made of the strips of its
parts. The checker measures how fast the function falls at 0 and at infinity; the ends found
here are the numbers and expressions of the problem that agree with it.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction
from typing import Any, Final

import mpmath

from incal.ir.build import num
from incal.ir.nodes import Expr
from incal.ir.subst import free_letters
from incal.solvers.mellin.common import MellinError, Strip, Work, minus, neat, shortened, total
from incal.verify.constants import UnsupportedError
from incal.verify.evaluate import mp_value
from incal.verify.mellin import Reader, drawn

NEAR: Final = mpmath.mpf(1) / 200
DIGITS: Final = 30


def measured(w: Work, f: Expr, ends: Sequence[Expr], powers: Sequence[Expr]) -> Strip:
    """The strip of ``f``; ``ends`` and ``powers`` are the numbers that its parts have."""
    rows = _rows(w, f)
    if any(low > high - NEAR for _, low, high in rows):
        raise MellinError("mellin-none-strip", {"f": f})
    near = [*dict.fromkeys([*(neat(minus(p)) for p in powers), *ends])]
    low = _exact([(env, a) for env, a, _ in rows], near)
    high = _exact([(env, b) for env, _, b in rows], near)
    return Strip(low, high)


def _rows(w: Work, f: Expr) -> list[tuple[dict[Any, Any], Any, Any]]:
    try:
        with mpmath.workdps(DIGITS):
            out = []
            for env in drawn(f, w.x, w.s, (*w.conditions, *w.needs)):
                low, high = Reader(w.x, w.s).strip(f, w.x, env)
                out.append((env, low, high))
            return out
    except (UnsupportedError, ValueError, ZeroDivisionError, OverflowError) as gone:
        raise MellinError("mellin-unknown") from gone


def _exact(rows: Sequence[tuple[dict[Any, Any], Any]], near: Sequence[Expr]) -> tuple[Expr, ...]:
    """The number or the expression with these values"""
    values = [v for _, v in rows]
    if all(mpmath.isinf(v) for v in values):
        return ()
    for e in [*(e for e in near if free_letters(e)), num(0)]:
        gaps = []
        for env, v in rows:
            here = mp_value(e, env)
            if here is None:
                break
            gaps.append(v - here)
        if len(gaps) != len(rows):
            continue
        k = Fraction(str(mpmath.nstr(gaps[0], 12))).limit_denominator(12)
        if all(abs(g - mpmath.mpf(k.numerator) / k.denominator) < NEAR for g in gaps):
            return (neat(total(e, num(k))),)
    raise MellinError("mellin-unknown")


def same_strip(w: Work, a: Strip, b: Strip) -> bool:
    """The strips have the same ends."""
    a, b = shortened(w, a), shortened(w, b)
    return all(
        len(x) == len(y) and all(any(w.same(e, k) for k in y) for e in x)
        for x, y in ((a.low, b.low), (a.high, b.high))
    )


def limits_at(w: Work, value: Expr, strip: Strip) -> list[int]:
    """Whole numbers in the strip at which the formula has no value: 0 for
    ``\\Gamma(s)\\sin\\frac{\\pi s}{2}``"""
    out: list[int] | None = None
    try:
        with mpmath.workdps(DIGITS):
            for env in drawn(value, w.x, w.s, (*w.conditions, *w.needs)):
                ends: list[list[Any]] = [
                    [mp_value(e, env) for e in side] for side in (strip.low, strip.high)
                ]
                low = max(ends[0], default=mpmath.mpf(-6))
                high = min(ends[1], default=mpmath.mpf(6))
                here = [
                    k
                    for k in range(int(mpmath.ceil(low)), int(mpmath.floor(high)) + 1)
                    if low < k < high and mp_value(value, {**env, w.s: mpmath.mpf(k)}) is None
                ]
                out = here if out is None else [k for k in out if k in here]
    except (UnsupportedError, ValueError, ZeroDivisionError, OverflowError, TypeError):
        return []
    return out or []


__all__ = ["limits_at", "measured", "same_strip"]
