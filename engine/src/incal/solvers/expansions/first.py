r"""The first terms of an expansion and ``O(\dots)``: the point moved to 0, the
function rewritten, its parts expanded and put together (ADR-0019 §5, P5.6)."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Final

from incal.core.steps import Derivation, Param, Step
from incal.ir.build import add
from incal.ir.nodes import Add, Apply, Claim, Eq, Expr, Int, Meta, Neg, Sym, Tuple
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.expansions.forms import rewritten, shortened
from incal.solvers.expansions.plan import Planner
from incal.solvers.expansions.scale import Scale, common
from incal.solvers.sums.common import Chain
from incal.solvers.taylor.derivatives import statement
from incal.solvers.taylor.series import Setting, collected, difference, put_in
from incal.solvers.taylor.solve import solve_polynomial
from incal.solvers.taylor.sums import monomial_of
from incal.verify.constants import (
    ONE,
    ZERO,
    UndecidedError,
    UnsupportedError,
    of,
)
from incal.verify.expansions import Asked, Reader, Side, asked
from incal.verify.growth import (
    UNIT,
    Mono,
    MoreTermsError,
    N,
    Series,
    compare,
    direction,
    times,
    to_power,
)
from incal.verify.local import coefficients

FEW: Final = 3
MOST: Final = 6
"""At most so many terms are written when no degree is asked for."""
_PARTS: Final = Meta(hints=("parts",))


@dataclass(frozen=True)
class Place:
    """The side of the point, with the letter in which the function is
    expanded: ``x - a``, ``a - x``, or ``x`` itself for ``a = 0`` and at
    infinity."""

    side: Side
    letter: Sym
    power: Expr
    """What the letter stands for."""
    whole: Expr
    """``x`` in terms of the letter: ``a + t`` or ``a - t``."""

    @property
    def is_moved(self) -> bool:
        return self.letter != self.side.x

    @property
    def near(self) -> Side:
        """The side for the letter."""
        return Side(self.letter, Int(0), 1) if self.is_moved else self.side

    @property
    def scale(self) -> Scale:
        return Scale(self.letter, self.near.sign, self.side.infinite)

    @staticmethod
    def of(side: Side) -> Place:
        x, a = side.x, side.a
        if side.infinite or rational_value(a) == 0:
            return Place(side, x, x, x)
        t = Sym("t" if x.name != "t" else "s")
        if side.sign > 0:
            return Place(side, t, difference(x, a), add(a, t))
        return Place(side, t, add(a, Neg(x)), add(a, Neg(t)))


def first_terms(q: Asked, side: Side, *, one_sided: bool) -> Derivation | None:
    """``f = P + O(m)`` for one side of the point; ``None`` when the function
    is not made of parts with known expansions."""
    place = Place.of(side)
    chain = Chain(q.f)
    if place.is_moved and rational_value(q.a) is None:
        shortened(chain, q.x, side)
    if place.is_moved:
        g = collected(substitute(chain.current, {q.x: place.whole}), place.letter)
        whole = Eq(q.x, substitute(place.whole, {place.letter: place.power}))
        params: dict[str, Param] = {"x": q.x, "power": place.power, "whole": whole}
        chain.go(g, "series.center", "taylor-center", params)
    try:
        rewritten(chain, place.letter, place.near)
        steps = _expanded(chain.current, q, place, one_sided=one_sided)
    except (UnsupportedError, UndecidedError):
        return None
    every = (*chain.steps, *steps)
    if place.is_moved:
        back: dict[Expr, Expr] = {place.letter: place.power}
        every = tuple(put_in(s, back) for s in every)
    return Derivation(q.f, every[-1].after, every, float(len(every)))


def _expanded(g: Expr, q: Asked, place: Place, *, one_sided: bool) -> list[Step]:
    def close(e: Expr) -> Expr:
        if not one_sided:
            return e
        return Tuple((e, Claim("valid_for", (place.side.condition,))), _PARTS)

    def steps(reader: Reader) -> list[Step]:
        bound = bound_of(reader.of(g), q.degree)
        return Planner(g, reader, place.scale).steps(bound, q.f, close)

    return asked(place.near, steps)


def bound_of(s: Series, degree: int | None) -> Mono:
    """The order of the first term that is left out."""
    if s.rest is None:
        raise UnsupportedError("the expansion ends")
    if not s.terms:
        raise MoreTermsError
    kept = _count(s) if degree is None else _up_to(s, degree)
    if kept >= len(s.terms):
        raise MoreTermsError
    return s.terms[kept][1]


def _up_to(s: Series, degree: int) -> int:
    """The terms up to ``x^n``, or ``\\frac{1}{x^n}`` at infinity; with a common
    exponential factor the terms in the bracket are meant."""
    last = times(to_power(N, of(-degree)), _front(s))
    return max(1, sum(1 for _, m in s.terms if compare(m, last) >= 0))


def _count(s: Series) -> int:
    """Three terms, a fourth one when the powers are close together, and two
    after those that do not tend to 0."""
    first = s.terms[0][1]
    back = to_power(first, -ONE)
    if len(s.terms) <= FEW:
        raise MoreTermsError
    fourth = times(s.terms[FEW][1], back)
    few = FEW + (compare(fourth, to_power(N, of(-FEW))) >= 0)
    front = to_power(_front(s), -ONE)
    large = sum(1 for _, m in s.terms if direction(times(m, front)) >= 0)
    return max(few, large + 2) if 1 < large <= MOST - 2 else few


def _front(s: Series) -> Mono:
    """What stands in front of a bracket."""
    return s.terms[0][1] if common(s) else UNIT


def with_order(s: Setting, degree: int) -> Derivation | None:
    """``\\tan x = x + \\frac{x^3}{3} + O(x^5)`` from the Taylor polynomial: the
    order is the next power with a coefficient that is not 0."""
    found = solve_polynomial(s, degree)
    if found is None or not isinstance(found.d.result, Eq):
        return None
    p = found.d.result.rhs
    own = coefficients(s.f, s.x, s.a, degree + MOST)
    power = next((k for k in range(degree + 1, degree + MOST + 1) if own[k] != ZERO), None)
    if power is None or rational_value(p) == 0:
        return None
    order = monomial_of(Int(1), power, s.power)
    terms = p.terms if isinstance(p, Add) else (p,)
    answer = Eq(s.f, add(*terms, Apply("O", (order,))))
    params: dict[str, Param] = {"f": s.f, "order": order, "call": found.d.result.lhs}
    last = statement("series.order", "series-order", found.d.result, answer, params)
    steps = (*found.d.steps, last)
    return Derivation(s.f, answer, steps, float(len(steps)))


__all__ = ["Place", "bound_of", "first_terms", "with_order"]
