r"""The interval on which the solution with given values holds (ADR-0020 §4).

``y = \frac{1}{1 - x}`` with ``y(0) = 1`` holds for ``x < 1``. The claim has three parts:
the starting place is inside, everything that the formula, its derivative and the
equation need (``1 - x \ne 0``) is met on the whole interval, and at each end one of these
needs fails, so the interval is the largest one.

What is needed is known from the parts (:func:`incal.verify.analysis.function_domain`).
That it is met is looked at in many places, and between them where a need comes closest to
failing."""

from __future__ import annotations

from collections.abc import Callable, Iterable
from typing import Final

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.build import sub
from incal.ir.nodes import And, Expr, Ge, Gt, Le, Lt, Ne, Sym
from incal.verify.analysis import function_domain
from incal.verify.evaluate import Mpc, mp_value
from incal.verify.intervals import UnsupportedError

DIGITS: Final = 40
PLACES: Final = 160
"""Places between the ends at which the needs are looked at."""
CLOSER: Final = 80
"""Steps towards the place where a need comes closest to failing."""
NOTHING: Final = mpmath.mpf(10) ** -15


def largest_interval(parts: Iterable[Expr], x: Sym, at: Expr, where: Expr) -> Verification:
    """``where`` is the largest open interval around ``at`` on which ``parts`` have
    values."""
    with mpmath.workdps(DIGITS):
        lo, hi = _ends(where, x)
        start = _number(at)
        if not lo < start < hi:
            return _failed("the starting place is outside the interval")
        needs = [_need(c, x) for c in _conditions(parts, x)]
        for need in needs:
            if not _is_met(need, lo, hi):
                return _failed("the formula has no value in a place of the interval")
        for end in (lo, hi):
            if mpmath.isfinite(end) and not any(_fails_at(need, end) for need in needs):
                return _failed("the interval can be larger")
    return Verification(VStatus.NUMERIC, f"{len(needs)} conditions at {PLACES} places")


def _failed(reason: str) -> Verification:
    return Verification(VStatus.FAILED, reason)


def _conditions(parts: Iterable[Expr], x: Sym) -> list[Expr]:
    found: dict[Expr, None] = {}
    for e in dict.fromkeys(parts):
        own = function_domain(e, x)
        if own is None:
            raise UnsupportedError("a formula with a part whose domain is not known")
        found |= dict.fromkeys(own)
    if any(c.free_symbols() != (x,) for c in found):
        raise UnsupportedError("a formula with letters on an interval")
    return list(found)


def _ends(where: Expr, x: Sym) -> tuple[Mpc, Mpc]:
    lo, hi = -mpmath.inf, mpmath.inf
    for c in where.items if isinstance(where, And) else (where,):
        if not isinstance(c, (Lt, Gt)) or x not in {c.lhs, c.rhs}:
            raise UnsupportedError("a condition that is no interval")
        small, large = (c.lhs, c.rhs) if isinstance(c, Lt) else (c.rhs, c.lhs)
        if large == x:
            lo = max(lo, _number(small))
        else:
            hi = min(hi, _number(large))
    return lo, hi


def _number(e: Expr) -> Mpc:
    v = None if e.free_symbols() else mp_value(e, {})
    if v is None or mpmath.im(v) != 0:
        raise UnsupportedError("an end that is no number")
    return mpmath.re(v)


type _Need = Callable[[Mpc], Mpc | None]
"""A number that has to be positive."""


def _need(c: Expr, x: Sym) -> _Need:
    if not isinstance(c, (Ne, Gt, Ge, Lt, Le)):
        raise UnsupportedError("a condition of another form")
    gap = sub(c.rhs, c.lhs) if isinstance(c, (Lt, Le)) else sub(c.lhs, c.rhs)
    either_sign = isinstance(c, Ne)

    def value(at: Mpc) -> Mpc | None:
        v = mp_value(gap, {x: at})
        if v is None or not mpmath.isfinite(v) or abs(mpmath.im(v)) > NOTHING:
            return None
        return abs(v) if either_sign else mpmath.re(v)

    return value


def _place(t: Mpc, lo: Mpc, hi: Mpc) -> Mpc:
    """From ``0 < t < 1`` to the interval."""
    if mpmath.isfinite(lo) and mpmath.isfinite(hi):
        return lo + t * (hi - lo)
    far = t / (1 - t)
    if mpmath.isfinite(lo):
        return lo + far
    if mpmath.isfinite(hi):
        return hi - far
    return (2 * t - 1) / (t * (1 - t))


def _is_met(need: _Need, lo: Mpc, hi: Mpc) -> bool:
    """The need is met at many places, and where it comes closest to 0 between them."""

    def at(t: Mpc) -> Mpc | None:
        return need(_place(t, lo, hi))

    places = [(mpmath.mpf(2 * i + 1)) / (2 * PLACES) for i in range(PLACES)]
    values = [at(t) for t in places]
    known = [v for v in values if v is not None and v > 0]
    if len(known) < PLACES:
        return False
    for i in range(1, PLACES - 1):
        if known[i] <= known[i - 1] and known[i] <= known[i + 1]:
            least = _least(at, places[i - 1], places[i + 1])
            if least is None or least < NOTHING * max(1, known[i]):
                return False
    return True


def _least(at: Callable[[Mpc], Mpc | None], a: Mpc, b: Mpc) -> Mpc | None:
    """The smallest value between two places with one dip between them."""
    smallest = None
    for _ in range(CLOSER):
        third = (b - a) / 3
        u, v = at(a + third), at(b - third)
        if u is None or v is None:
            return None
        smallest = min(u, v) if smallest is None else min(smallest, u, v)
        a, b = (a, b - third) if u < v else (a + third, b)
    return smallest


def _fails_at(need: _Need, end: Mpc) -> bool:
    v = need(end)
    return v is None or v < NOTHING


__all__ = ["largest_interval"]
