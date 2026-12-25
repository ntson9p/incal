r"""The certificate for answers with a parameter (ADR-0020 §6): ``x = X(p)`` and ``y = Y(p)``,
where ``p`` is the slope ``y'``. The answer of ``y = 2xy' - 3(y')^2`` is ``x = 2p +
\frac{C}{p^2}`` and ``y = p^2 + \frac{2C}{p}``, or ``y = 0``.

It *solves* ``F(x, y, y') = 0`` when ``F(X, Y, p) = 0`` and ``Y'(p) = pX'(p)``: then ``p`` is
the slope of the curve.

It is *complete* for ``y = g(x, p)``. A solution whose slope changes has ``p = g_x + g_p
\frac{dp}{dx}``, so ``(p - g_x)\frac{dx}{dp} = g_p``. Where ``p ≠ g_x`` there is one such curve
through each ``(x_0, p_0)``, and the answer has to have it for some ``C``. All others have ``p =
g_x`` everywhere: then ``p`` is constant, which is a line, or ``g_p = 0`` as well. Those have to
be parts of the answer of their own. With ``x = f(y, p)`` it is the same with the letters
changed: ``(1 - pf_y)\frac{dy}{dp} = pf_p``."""

from __future__ import annotations

import random
from collections.abc import Iterator, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Final

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.build import add, frac, mul, neg, sub
from incal.ir.nodes import And, Eq, Expr, Int, Sym
from incal.ir.subst import free_letters, substitute
from incal.verify.check import SymbolicCheck, conditions_hold, equivalent, seed_for
from incal.verify.intervals import UnsupportedError, derivative
from incal.verify.ode_search import isolate, to_mp, zeros
from incal.verify.odes import (
    Branch,
    Ode,
    agreement,
    close,
    draw,
    in_letters,
    jet,
    real_value,
    sides,
    without_real_value,
    worst,
)

type Mpc = Any

DIGITS: Final = 40
SAMPLES: Final = 12
"""Curves that are looked for in the answer."""
TRIES: Final = 400
NOTHING: Final = mpmath.mpf(10) ** -15
PLACES: Final = 3
"""Places at which the solutions with ``p = g_x`` are looked for."""
_SURE: Final = (VStatus.PASSED, VStatus.NUMERIC)


@dataclass(frozen=True)
class Points:
    """``x = X(p)`` and ``y = Y(p)`` with a constant."""

    p: Sym
    x: Expr
    y: Expr
    constant: Sym


def points_of(ode: Ode, part: Expr) -> tuple[Points, ...]:
    """The answer read with each of its two letters as the slope; none for another part."""
    if len(ode.names) != 1 or not isinstance(part, And) or len(part.items) != 2:
        return ()
    first, second = part.items
    if not (isinstance(first, Eq) and isinstance(second, Eq)):
        return ()
    if first.lhs != ode.x or second.lhs != ode.functions[0]:
        return ()
    own = {ode.x, jet(ode.names[0], 0), *ode.letters}
    x, y = in_letters(first.rhs, ode), in_letters(second.rhs, ode)
    letters = free_letters(x) | free_letters(y)
    if letters & {ode.x, jet(ode.names[0], 0)}:
        return ()
    left = sorted(letters - own, key=lambda s: s.name)
    if len(left) != 2:
        return ()
    a, b = left
    return (Points(a, x, y, b), Points(b, x, y, a))


def solves_with_slope(
    ode: Ode,
    part: Expr,
    conditions: Sequence[Expr] = (),
    symbolic: SymbolicCheck | None = None,
) -> tuple[Points | None, Verification]:
    """The curves of ``part`` solve the equation, with one of the letters as the slope."""
    found: Verification | None = None
    for points in points_of(ode, part):
        said = _solves(ode, points, (*ode.conditions, *conditions), symbolic)
        if said.status in _SURE:
            return points, said
        found = found or said
    if found is None:
        raise UnsupportedError("an answer that is no curve with a parameter")
    return None, found


def _solves(
    ode: Ode, points: Points, conditions: tuple[Expr, ...], symbolic: SymbolicCheck | None
) -> Verification:
    p, x, y = points.p, points.x, points.y
    for e in (x, y):
        nothing = without_real_value(e)
        if nothing is not None:
            return nothing
    rate = derivative(x, p)
    if equivalent(rate, Int(0)).status is not VStatus.FAILED:
        return Verification(VStatus.FAILED, "x does not change with the slope")
    put: dict[Expr, Expr] = {ode.x: x, jet(ode.names[0], 0): y, jet(ode.names[0], 1): p}
    where = tuple(substitute(in_letters(c, ode), put) for c in conditions)
    values = (x, y)
    checks = [agreement(derivative(y, p), mul(p, rate), p, values, where, symbolic)]
    for lhs, rhs in sides(ode):
        a, b = substitute(lhs, put), substitute(rhs, put)
        checks.append(agreement(a, b, p, values, where, symbolic))
    return worst(checks)


# -- no solution is missing ------------------------------------------------------------------------
@dataclass(frozen=True)
class Solved:
    """The equation as ``w = g(v, p)``: ``y = g(x, p)`` or ``x = g(y, p)``. ``rest`` is ``p -
    g_x`` or ``1 - pg_y``, and ``top`` is ``g_p`` or ``pg_p``: ``rest\\,\\frac{dv}{dp} =
    top``. The equation itself is ``front\\,w + below = 0``, with only ``p`` in ``front``."""

    g: Expr
    v: Sym
    p: Sym
    rest: Expr
    top: Expr
    front: Expr
    below: Expr
    for_y: bool

    @property
    def rate(self) -> Expr:
        """``\\frac{dv}{dp}``"""
        return frac(self.top, self.rest)


def solved_for(ode: Ode) -> Iterator[Solved]:
    """The equation solved for ``y`` or for ``x``, when it has the letter with a number or with
    a function of ``y'`` in front."""
    ((lhs, rhs),) = sides(ode)
    if ode.order != 1:
        raise UnsupportedError("an equation of another order")
    x, y, p = ode.x, jet(ode.names[0], 0), jet(ode.names[0], 1)
    gap = sub(lhs, rhs)
    for w, v in ((y, x), (x, y)):
        front = derivative(gap, w)
        only = substitute(front, {x: Int(1), y: Int(1)})
        if equivalent(front, only).status not in _SURE:
            continue
        if equivalent(only, Int(0)).status is not VStatus.FAILED:
            continue
        below = substitute(gap, {w: Int(0)})
        if equivalent(gap, add(mul(only, w), below)).status not in _SURE:
            continue
        g = neg(frac(below, only))
        slope, top = derivative(g, v), derivative(g, p)
        if w == y:
            yield Solved(g, v, p, sub(p, slope), top, only, below, for_y=True)
        else:
            rest = sub(Int(1), mul(p, slope))
            yield Solved(g, v, p, rest, mul(p, top), only, below, for_y=False)


def complete_with_slope(
    ode: Ode, points: Points, others: Sequence[Branch], conditions: Sequence[Expr] = ()
) -> Verification:
    """Every solution is one of the curves, or in ``others``, whose parts have no constant."""
    reason = UnsupportedError("an equation that is not solved for x or y")
    with mpmath.workdps(DIGITS):
        for form in solved_for(ode):
            try:
                return _Look(ode, points, tuple(others), form, tuple(conditions)).verdict()
            except UnsupportedError as unknown:
                reason = unknown
    raise reason


class _Look:
    def __init__(
        self,
        ode: Ode,
        points: Points,
        others: tuple[Branch, ...],
        form: Solved,
        conditions: tuple[Expr, ...],
    ) -> None:
        self.ode, self.points, self.others, self.form = ode, points, others, form
        self.where = tuple(in_letters(c, ode) for c in (*ode.conditions, *conditions))
        if any(b.formula is None or b.constants for b in others):
            raise UnsupportedError("a part with a constant next to curves with a parameter")
        self.rng = random.Random(seed_for(points.x, points.y))
        self.letters = tuple(ode.letters)
        self.y = jet(ode.names[0], 0)

    def verdict(self) -> Verification:
        own = self.form.v
        curve = self.points.x if self.form.for_y else self.points.y
        ways = isolate(curve, self.points.constant, own)
        seen = 0
        for _ in range(TRIES):
            numbers = {s: draw(self.rng, s) for s in self.letters}
            env = {s: to_mp(n) for s, n in numbers.items()}
            v0, p0 = (to_mp(Fraction(self.rng.randint(-48, 48), 16)) for _ in range(2))
            start = {**env, own: v0, self.form.p: p0}
            w0 = real_value(self.form.g, start)
            rate = real_value(self.form.rate, start)
            if w0 is None or rate is None or not self.is_inside(numbers, v0, w0, p0):
                continue
            missing = self.not_listed(start, v0, p0, ways, curve) or self.at_rest(env)
            if missing:
                return Verification(VStatus.FAILED, missing)
            seen += 1
            if seen == SAMPLES:
                said = f"a listed solution passes through each of {seen} points"
                return Verification(VStatus.NUMERIC, said)
        raise UnsupportedError("too few points at which the equation has values")

    def is_inside(self, numbers: dict[Sym, Fraction], v: Mpc, w: Mpc, p: Mpc) -> bool:
        if not self.where:
            return True
        x, y = (v, w) if self.form.for_y else (w, v)
        at = {self.ode.x: x, self.y: y, self.form.p: p}
        near = {s: Fraction(str(mpmath.nstr(n, 25))) for s, n in at.items()}
        return conditions_hold(self.where, {**numbers, **near})

    def not_listed(
        self, start: dict[Sym, Mpc], v0: Mpc, p0: Mpc, ways: Sequence[Expr], curve: Expr
    ) -> str:
        """No ``C`` gives the curve that has the slope ``p_0`` at ``v_0``."""
        there = {**start, self.points.p: p0}
        for way in ways:
            c = real_value(way, there)
            if c is None:
                continue
            v = real_value(curve, {**there, self.points.constant: c})
            if v is not None and close(v, v0):
                return ""
        name = self.form.v.name.partition("#")[0]
        at = ", ".join(mpmath.nstr(n, 6) for n in (v0, p0))
        return f"no listed solution has ({name}, slope) = ({at})"

    def at_rest(self, env: dict[Sym, Mpc]) -> str:
        """Solutions with ``p = g_x`` everywhere: lines, and curves with ``g_p = 0``."""
        form = self.form
        places = [to_mp(Fraction(self.rng.randint(-48, 48), 16)) for _ in range(PLACES)]

        def rest(v: Mpc, p: Mpc) -> Mpc | None:
            return real_value(form.rest, {**env, form.v: v, form.p: p})

        for p in zeros(lambda p: real_value(form.front, {**env, form.p: p})):
            left = real_value(form.below, {**env, form.v: places[0], form.p: p})
            if left is not None and abs(left) < NOTHING:  # each such line solves the equation
                raise UnsupportedError("a slope for which every line is a solution")
        found = [zeros(lambda p, v=v: rest(v, p)) for v in places]  # type: ignore[misc]
        for v, slopes in zip(places, found, strict=True):
            for p in slopes:
                line = all(any(close(p, q, 1) for q in other) for other in found)
                top = real_value(form.top, {**env, form.v: v, form.p: p})
                if not line and not (top is not None and abs(top) < NOTHING):
                    continue  # a place where the curves have p = g_x, not a solution
                w = real_value(form.g, {**env, form.v: v, form.p: p})
                if w is None:
                    continue
                x, y = (v, w) if form.for_y else (w, v)
                if not self.is_listed(env, x, y, p):
                    at = ", ".join(mpmath.nstr(n, 6) for n in (x, y, p))
                    return f"the solution through (x, y, slope) = ({at}) is not in the answer"
        return ""

    def is_listed(self, env: dict[Sym, Mpc], x: Mpc, y: Mpc, p: Mpc) -> bool:
        for part in self.others:
            value, slope = (real_value(e, {**env, self.ode.x: x}) for e in part.derivatives(1))
            if value is not None and slope is not None and close(value, y) and close(slope, p):
                return True
        return False


def turned(ode: Ode, *, for_y: bool) -> Expr:
    """``\\frac{dx}{dp} = \\frac{g_p}{p - g_x}`` in ``x`` and ``p``, from the equation itself:
    along a solution ``F_x dx + F_y dy + F_p dp = 0`` with ``dy = p\\,dx``."""
    form = next((f for f in solved_for(ode) if f.for_y == for_y), None)
    if form is None:
        raise UnsupportedError("an equation that is not solved for this letter")
    return form.rate


__all__ = [
    "Points",
    "Solved",
    "complete_with_slope",
    "points_of",
    "solved_for",
    "solves_with_slope",
    "turned",
]
