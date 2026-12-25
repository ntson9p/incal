r"""Decimal values of the solution with given starting values (ADR-0020 §4, P5.13):
``y(0.5) \approx 1.1297`` and ``y(1) \approx 1.5341`` for ``y' = \sin(xy)`` with ``y(0) =
1``.

They stand next to an answer from which a number cannot be read: a formula with an integral
that has no closed form, or the first terms of a series. The places are ``\frac{1}{2}``, 1 and
2 behind the starting place, and nearer ones for a solution that ends before."""

from __future__ import annotations

import math
from collections.abc import Iterator
from fractions import Fraction
from typing import Final

import mpmath

from incal.core.steps import Step
from incal.ir.build import num
from incal.ir.nodes import Apply, Approx, Dec, Expr, Neg
from incal.ir.normal import rational_value
from incal.solvers.odes.common import Question
from incal.solvers.odes.undetermined import listed
from incal.verify.evaluate import Mpc
from incal.verify.intervals import UnsupportedError, decimal_text, decimals_for, rounded
from incal.verify.ode_numbers import EndsError, start_of, values_at

BEHIND: Final = tuple(
    tuple(map(Fraction, group))
    for group in (("0.5", "1", "2"), ("0.25", "0.5", "1"), ("0.1", "0.2", "0.4"))
)
"""How far the places are from the starting place."""
ENOUGH: Final = 2
SIGNIFICANT: Final = 4
LARGE: Final = 10**6
"""Larger values are not shown."""
EXACT: Final = mpmath.mpf(10) ** -14


def decimal_values(q: Question) -> tuple[Approx, ...]:
    """The values with at least 4 decimals; none when they cannot be found."""
    if not q.ode.given:
        return ()
    try:
        start, _ = start_of(q.ode)
        found: list[tuple[Fraction, tuple[Mpc, ...]]] = []
        for places in _places(q, start):
            own = values_at(q.ode, places)
            own = [(p, z) for p, z in own if max(abs(v) for v in z) < LARGE]
            if len(own) >= ENOUGH:
                found = own
                break
            found = own if len(own) > len(found) else found
    except (UnsupportedError, EndsError):
        return ()
    out = []
    for place, z in found:
        k = 0
        for name, n in zip(q.ode.names, q.ode.orders, strict=True):
            out.append(Approx(Apply(name, (_place(place),)), _decimal(z[k])))
            k += n
    return tuple(out)


def values_step(q: Question, before: Expr, values: tuple[Approx, ...]) -> Step:
    """The step that states them."""
    given = q.ode.given[0].at
    return q.fact("values", before, listed(values), {"start": given})


def _places(q: Question, start: Mpc) -> Iterator[list[Fraction]]:
    """Behind the starting place, then before it; from the next half when that is no short
    decimal: 3.5 for ``\\pi``."""
    exact = rational_value(q.ode.given[0].at)
    short = exact is not None and (exact * 4).denominator == 1
    for side in (1, -1):
        half = Fraction(side * math.floor(side * 2 * start), 2)
        from_ = exact if short and exact is not None else half
        for group in BEHIND:
            places = [from_ + side * b for b in group]
            yield [
                p for p in places if side * mpmath.mpf(p.numerator) / p.denominator > side * start
            ]


def _place(p: Fraction) -> Expr:
    if p.denominator == 1:
        return num(int(p))
    places = next(k for k in range(1, 9) if (p * 10**k).denominator == 1)
    text = Dec(decimal_text(p, places))
    return Neg(text) if p < 0 else text


def _decimal(v: Mpc) -> Expr:
    v = mpmath.mpf(0) if abs(v) < EXACT else v
    q = Fraction(int(mpmath.nint(v * mpmath.mpf(10) ** 16)), 10**16)
    places = decimals_for(q, q, SIGNIFICANT)
    q = rounded(q, places)
    text = Dec(decimal_text(q, places))
    return Neg(text) if q < 0 else text


__all__ = ["decimal_values", "values_step"]
