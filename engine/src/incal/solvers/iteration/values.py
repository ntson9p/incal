r"""The numbers that a numerical method shows (ADR-0017 §9, ADR-0020 §2).

A value is exact when it is a decimal of at most :data:`PLACES` places, else rounded to
:data:`PLACES` places (``\approx``), and the method goes on with the value as it is shown, so
that a reader can do each step again."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Final

import mpmath

from incal.ir.nodes import Approx, Dec, Eq, Expr, Int, Meta, Neg, Tuple
from incal.ir.normal import rational_value
from incal.verify.evaluate import mp_value
from incal.verify.intervals import decimal_text, rounded

PLACES: Final = 8
"""Decimal places of a value that is not exact."""
DPS: Final = 50
"""Digits of the evaluation of values that are not rational."""


class MethodError(Exception):
    """The method cannot be carried out (no sign change, a division by 0,
    no convergence), with a message key."""

    def __init__(self, key: str, message: str) -> None:
        super().__init__(message)
        self.key = key


@dataclass(frozen=True)
class Value:
    """A value as shown: ``q`` exactly (``=``), or rounded to ``places``
    decimal places (``\\approx``)."""

    q: Fraction
    exact: bool
    places: int = PLACES

    @property
    def node(self) -> Expr:
        """The decimal written."""
        if self.exact:
            return decimal(self.q, places_in(self.q))
        return decimal(self.q, self.places)

    def statement(self, lhs: Expr) -> Expr:
        """``lhs = q`` or ``lhs \\approx q``."""
        return Eq(lhs, self.node) if self.exact else Approx(lhs, self.node)


def places_in(q: Fraction) -> int:
    """The decimal places of a terminating decimal ``q``."""
    places = 0
    while (q * 10**places).denominator != 1:
        places += 1
    return places


def terminates(q: Fraction, places: int) -> bool:
    return bool((q * 10**places).denominator == 1)


def decimal(q: Fraction, places: int) -> Expr:
    """``q`` (a multiple of ``10^{-places}``) written with ``places`` places."""
    if places == 0:
        node: Expr = Int(abs(q.numerator))
    else:
        node = Dec(decimal_text(q, places))
    return Neg(node) if q < 0 else node


def exact(q: Fraction) -> Value:
    if not terminates(q, PLACES):
        return Value(rounded(q, PLACES), False)
    return Value(q, True)


def number(e: Expr) -> Fraction | mpmath.mpf:
    """The value of a number ``e``: exact when rational, else at
    :data:`DPS` digits."""
    q = rational_value(e)
    if q is not None:
        return q
    v = _mp(e)
    if v is None:
        raise MethodError("iteration-undefined", "a value is not defined")
    return v


def _mp(e: Expr) -> mpmath.mpf | None:
    with mpmath.workdps(DPS):
        v = mp_value(e, {})
        if v is None or not mpmath.isfinite(v):
            return None
        if isinstance(v, mpmath.mpc):
            if abs(v.imag) > mpmath.mpf(10) ** -(DPS - 10):
                return None
            v = v.real
        return mpmath.mpf(v)


def _fraction(v: mpmath.mpf) -> Fraction:
    """``v`` to :data:`DPS` - 5 significant digits, exactly."""
    with mpmath.workdps(DPS):
        return Fraction(mpmath.nstr(v, DPS - 5, strip_zeros=False))


def value_of(e: Expr, places: int = PLACES) -> Value | None:
    """The value of ``e``: exact when it is a decimal of at most ``places``
    places, else rounded to ``places`` places; ``None`` where undefined."""
    q = rational_value(e)
    if q is not None:
        if terminates(q, places):
            return Value(q, True, places)
        return Value(rounded(q, places), False, places)
    v = _mp(e)
    if v is None:
        return None
    return Value(rounded(_fraction(v), places), False, places)


def side_by_side(items: Sequence[Expr]) -> Expr:
    """Statements side by side: ``x_0 = 2,\\ x_1 = 2.1``."""
    if len(items) == 1:
        return items[0]
    return Tuple(tuple(items), Meta(hints=("bare",)))


__all__ = [
    "DPS",
    "PLACES",
    "MethodError",
    "Value",
    "decimal",
    "exact",
    "number",
    "places_in",
    "side_by_side",
    "terminates",
    "value_of",
]
