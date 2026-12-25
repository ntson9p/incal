r"""Formulas with an integral that has no closed form (ADR-0020 §4, P5.13):
``y = e^{-\sin x}\left(C + \int_0^x \sqrt{t}\,e^{\sin t}\,dt\right)``.

:func:`incal.verify.intervals.derivative` knows that ``\frac{d}{dx}\int_a^x f(t)\,dt = f(x)``. So
a formula solves an equation when the sides agree with **any** number in the place of the
integral: the integral with another lower limit differs by a constant, and has the same
derivative. The checks put a letter there (:func:`as_letters`). They do not need the value of
the integral then, only that it has one, which :func:`have_values` looks at."""

from __future__ import annotations

from collections.abc import Iterable, Mapping, Sequence
from functools import lru_cache
from itertools import pairwise
from typing import Final

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.nodes import Expr, Int, Integral, Sym
from incal.ir.subst import free_letters, substitute
from incal.verify.check import conditions_hold, seed_for
from incal.verify.evaluate import Mpc, definite, mp_value

DIGITS: Final = 30
PLACES: Final = 5
"""Places on each side of the lower limit at which an integral must have a value."""
NEAR: Final = (64, 8, 2)
"""Parts of the way from the lower limit to a place that are looked at on their own."""


def open_integrals(exprs: Iterable[Expr], x: Sym) -> tuple[Integral, ...]:
    """The integrals from a number to ``x``."""
    found = {
        n: None for e in exprs for _, n in e.walk() if isinstance(n, Integral) and n.upper == x
    }
    return tuple(found)


def letters_for(found: Sequence[Integral]) -> dict[Expr, Sym]:
    return {n: Sym(f"J#{i}") for i, n in enumerate(found)}


def as_letters(exprs: Sequence[Expr], x: Sym) -> tuple[Expr, ...]:
    """The expressions with a letter for each integral."""
    found = letters_for(open_integrals(exprs, x))
    return tuple(substitute(e, found) for e in exprs) if found else tuple(exprs)


def opened(e: Expr, x: Sym) -> Expr:
    """``e`` with ``f(x)`` for ``\\int_a^x f(t)\\,dt``: it needs the same of ``x``."""
    found: dict[Expr, Expr] = {n: substitute(n.expr, {n.var: x}) for n in open_integrals((e,), x)}
    return substitute(e, found) if found else e


def have_values(exprs: Iterable[Expr], x: Sym, conditions: tuple[Expr, ...] = ()) -> Verification:
    """The integrals have values wherever the conditions hold and ``f(x)`` has one. The values
    are not needed with many digits: that a number comes out says that nothing between the
    limits is in the way."""
    own = tuple(c for c in conditions if free_letters(c) <= {x})
    for n in open_integrals(exprs, x):
        found = _values_of(n, x, own)
        if found.status is not VStatus.PASSED and found.status is not VStatus.NUMERIC:
            return found
    return Verification(VStatus.NUMERIC, "the integrals have values")


@lru_cache(maxsize=256)
def _values_of(n: Integral, x: Sym, conditions: tuple[Expr, ...]) -> Verification:
    from incal.verify.analysis import function_domain  # noqa: PLC0415 - imports this module
    from incal.verify.odes import draws, real_value  # noqa: PLC0415 - imports this module

    f = substitute(n.expr, {n.var: x})
    assert n.lower is not None
    with mpmath.workdps(DIGITS):
        start = mp_value(n.lower, {})
        if start is None:
            return Verification(VStatus.UNKNOWN, "an integral from a place with letters")
        if function_domain(f, x) == ():
            return Verification(VStatus.PASSED, "the function inside has values everywhere")
        seen = {True: 0, False: 0}
        for point in draws(f, Int(0), seed_for(f, Int(0))):
            env = {s: mpmath.mpf(v.numerator) / v.denominator for s, v in point.items()}
            at = env.get(x)
            if at is None:
                return Verification(VStatus.PASSED, "the function inside is a number")
            side = bool(at > start)
            if seen[side] == PLACES or (conditions and not conditions_hold(conditions, point)):
                continue
            if real_value(f, env) is None:
                continue
            if not _has_value(n, start, at, env):
                shown = mpmath.nstr(at, 6)
                return Verification(VStatus.FAILED, f"an integral has no value for {shown}")
            seen[side] += 1
            if all(v == PLACES for v in seen.values()):
                break
        if not any(seen.values()):
            return Verification(VStatus.UNKNOWN, "no place at which an integral has a value")
    return Verification(VStatus.NUMERIC, "the integrals have values")


def _has_value(n: Integral, start: Mpc, at: Mpc, env: Mapping[Sym, Mpc]) -> bool:
    """In parts, the first ones short: next to its lower limit an integral can be improper."""
    ends = [start, *(start + (at - start) / k for k in NEAR), at]
    values = [definite(n, a, b, env) for a, b in pairwise(ends)]
    return all(v is not None and abs(mpmath.im(v)) < mpmath.mpf(10) ** -15 for v in values)


__all__ = ["as_letters", "have_values", "letters_for", "open_integrals", "opened"]
