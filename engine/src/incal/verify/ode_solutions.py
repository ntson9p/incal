r"""Whether an answer lists *every* solution of a differential equation (ADR-0020
§5).

**Linear equations** of order ``n``: the solutions form an ``n``-dimensional family
where ``a_n(x) \ne 0``. An answer that is linear in ``n`` constants has all of them
when the parts of the constants are independent: their Wronskian is not 0. The answer
must have real values wherever the equation has (``\ln|x|``, not ``\ln x``).

**First order**, not linear. Where ``y' = g(x, y)`` with a smooth ``g``, exactly one
solution passes through each point. So the answer is complete when

1. through random points, with every slope that the equation allows there, a listed
   solution passes; and
2. no solution runs unlisted along the curves on which this could fail. These are the
   constants ``y = c``, the curves on which the constant of the answer has no value
   (``C = -\frac{1}{y} - x`` for ``y = 0``), on which the equation has the root of 0,
   and on which two slopes meet (envelopes).

``y' = y^2`` with the answer ``y = -\frac{1}{x + C}`` fails on ``y = 0``.

**Clairaut's equation** ``y = xy' + f(y')``, for which ``C`` has no formula: its derivative
is ``(x + f'(y'))y'' = 0``, so a solution is a line ``y = Cx + f(C)`` or has ``x + f'(y') =
0``. The answer is complete when it has these lines, and at random ``x`` a curve for every
number ``p`` with ``x + f'(p) = 0``.

**Higher order**, not linear: the answer has a solution for random starting values, for
values with ``y^{(n)} = 0`` such as ``y' = 0`` in ``y'' = (y')^2``, whose solution ``y = c``
is lost in a division, every single solution ``y = c``, and the ones that a family only comes
near to when a constant goes to 0 or has no bound (``y^2 = 2\sqrt{2}x + C`` in ``y'' =
-2y^{-3}``). More is not claimed.

**Starting values**: when the equation has one value for ``y^{(n)}`` at the starting
place and is smooth there, exactly one solution has the values (Picard's theorem).
"""

from __future__ import annotations

import random
from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from functools import cached_property, partial
from itertools import chain, combinations, pairwise, permutations, product
from typing import Final

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.build import add, mul, sub
from incal.ir.nodes import (
    And,
    Apply,
    Domain,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Le,
    Lt,
    Ne,
    Pow,
    Root,
    Sym,
)
from incal.ir.subst import free_letters, substitute
from incal.verify.both_sides import BothSides
from incal.verify.evaluate import Mpc
from incal.verify.intervals import UnsupportedError, derivative
from incal.verify.ode_reach import SEARCHES, Family
from incal.verify.ode_search import (
    cleared,
    critical,
    discriminant,
    isolate,
    nearest,
    only_value,
    polynomial,
    real_roots,
    roots,
    shorter,
    to_mp,
    zeros,
)
from incal.verify.odes import (
    CLOSE,
    MORE,
    Branch,
    Ode,
    close,
    draw,
    in_letters,
    jet,
    real_value,
    short_interval,
    sides,
    signs_said,
)
from incal.verify.open_integrals import letters_for, open_integrals
from incal.verify.real_values import needs

DIGITS: Final = 50
POINTS: Final = 6
PASSES: Final = 16
"""Random points through which a solution must pass."""
TRIES: Final = 80
CLOSER: Final = 8
PARTS: Final = 97
"""Places in a short interval."""
PAIR: Final = 2
SIGNS: Final = ((1, 1), (-1, -1), (1, -1), (-1, 1))
SIZES: Final = ((1, 1), (1, 32), (32, 1))
KINDS: Final = tuple((a * p, b * q) for p, q in SIZES for a, b in SIGNS)
"""What random ``y`` and ``y'`` are divided by: both signs, and one of them small."""
SPECIAL: Final = 2
"""Places at which starting values are looked for whose solution is easily lost."""
MAX_DEGREE: Final = 4
"""The highest power of the highest derivative."""
STEP: Final = Fraction(1, 64)
NEAR: Final = (Fraction(5, 13), Fraction(-7, 11))
"""Places at which curves are always looked for: ``y = \\sqrt{1 - x^2}`` has only few."""
STEADY: Final = mpmath.mpf("0.05")
"""The part by which a constant may change next to its curve. A constant that changes
more, but in step with the distance, is one of large numbers: ``y = 2 + Ce^{-94}``."""
SAME_SLOPE: Final = mpmath.mpf(10) ** -8
"""How close the slopes of two members through one place are when both are next to a limit"""
TURN: Final = Fraction(1, 1024)
"""How far from a place with ``y' = 0`` a solution is looked at"""
LITTLE: Final = 4
"""Steps on this way"""
TURNS: Final = 4
"""Places with ``y' = 0``"""
SOME: Final = mpmath.mpf(1) / 64
"""``y''`` at such a place, so that the two sides are different"""
AS_FOLLOWED: Final = mpmath.mpf(10) ** -10
"""How close a listed solution is to one that was followed"""
SURE: Final = AS_FOLLOWED / 100
HUGE: Final = 10**12
"""No constant of a constant solution ``y = c`` is that large."""
ENDS: Final = ((1, -1), (-1, -1), (1, 1), (-1, 1))
"""A sign and a power of ten: a constant next to 0 or a very large one."""
STEEP: Final = 10**6
Env = Mapping[Sym, Mpc]
SEVERAL: Final = Verification(
    VStatus.UNKNOWN, "more than one solution can have the starting values"
)
"""The theorem on the one solution with given values does not hold at this place."""
EDGE: Final = Verification(VStatus.UNKNOWN, "the equation has no value at the starting place")
"""Solutions next to this place can have the given value there."""
ELSEWHERE: Final = Verification(
    VStatus.UNKNOWN, "the values are not the starting values at one place"
)
"""See :mod:`incal.verify.ode_values`."""
NO_SLOPE: Final = Verification(VStatus.UNKNOWN, "no slope at the starting place")


def complete(ode: Ode, parts: Sequence[Branch], conditions: Sequence[Expr] = ()) -> Verification:
    """Every solution of the one equation is in one of ``parts``, each of which
    solves it (:func:`incal.verify.odes.solves`) and has the given values
    (:func:`incal.verify.odes.fits`), as far as the ``conditions`` hold."""
    if len(ode.names) != 1:
        raise UnsupportedError("several functions")
    with mpmath.workdps(DIGITS):
        look = _Look(ode, tuple(parts), (*ode.conditions, *conditions))
        if ode.given:
            return look.given_values()
        explicit = len(parts) == 1 and parts[0].formula is not None
        if look.is_linear() and (explicit or ode.order > 1):
            return look.independent()
        return look.first_order() if ode.order == 1 else look.starting_values()


def is_listed(
    ode: Ode, parts: Sequence[Branch], curve: Branch, conditions: Sequence[Expr] = ()
) -> bool:
    """The solutions ``curve`` are among ``parts``: ``y = \\pm\\sqrt{2x + C}`` is not among
    ``y = \\pm\\sqrt{\\frac{(C_1x + C_2)^2 - 1}{C_1}}``, where it would need ``C_1 = 0``. Random
    starting values do not show this."""
    with mpmath.workdps(DIGITS):
        look = _Look(ode, tuple(parts), (*ode.conditions, *conditions))
        families = [Family(p, ode.order) for p in parts if len(p.constants) <= ode.order]
        rows, seen = look.rows(curve, ode.order - bool(curve.constants)), 0
        if not curve.constants and curve.formula is not None:
            y = real_value(curve.formula, look.env(look.number(), look.number()))
            if y is not None and look.is_for_0(y):
                return True
        for _ in range(TRIES):
            x, y = look.number(), look.number()
            env = look.env(x, y, constants={c: look.number() for c in curve.constants})
            wanted = [v for r in rows if (v := real_value(r, env)) is not None]
            if len(wanted) < len(rows) or not look.is_inside(x, *wanted):
                continue
            if not look.reaches(families, x, wanted, exact=True):
                return False
            seen += 1
            if seen == LISTED:
                break
        return True


def _verdict(status: VStatus, method: str) -> Verification:
    return Verification(status, method)


@dataclass(frozen=True)
class Curve:
    """A solution near one ``x``, by its values at three places."""

    xs: tuple[Mpc, ...]
    ys: tuple[Mpc, ...]

    def text(self) -> str:
        x, y = (mpmath.nstr(v[1], 6) for v in (self.xs, self.ys))
        return f"the solution through ({x}, {y}) is not in the answer"


LOOKS: Final = 24
LISTED: Final = 3
"""Members of a family that are looked for in an answer."""
MANY: Final = 9
"""Places at which an equation with letters is looked at, and the number of them with values
that is enough: ``\\sqrt{1 - a^2x^2}`` has few for a large ``a``."""


class _Look:
    """The search for solutions that the answer does not have."""

    def __init__(self, ode: Ode, parts: tuple[Branch, ...], conditions: tuple[Expr, ...]) -> None:
        self.ode, self.parts = ode, parts
        ((lhs, rhs),) = sides(ode)
        self.f = sub(lhs, rhs)
        self.name, self.x = ode.names[0], ode.x
        top = jet(self.name, ode.order)
        below = [n for n in critical(self.f) if not n.free_of(top)]
        self.whole = cleared(self.f, top) if below else self.f
        """The equation without denominators and roots around the highest derivative."""
        self.y = jet(self.name, 0)
        self.inside_roots = _inside_roots((lhs, rhs))
        self.rng = random.Random(f"{lhs!r}={rhs!r}")
        self.letters = {s: draw(self.rng, s) for s in ode.letters}
        """The unknown numbers of the input, fixed for the whole search."""
        whole = [e for p in parts for e in (p.lhs, p.rhs)]
        self.integrals = letters_for(open_integrals(whole, self.x))
        """A letter for each integral that stays in the answer: any number will do."""
        written = [in_letters(c, ode) for c in conditions]
        own = {self.y, self.x, *ode.letters}
        self.places = tuple(c for c in written if free_letters(c) <= own)
        """Conditions on ``x``, ``y`` and the numbers of the input."""
        self.of_answer = tuple(c for c in written if c not in self.places)
        """Conditions with the constants of the answer: ``x > -C``."""
        self.interval = short_interval(self.places, self.x)
        self.settle_letters()
        self.letters |= {s: draw(self.rng, s) for s in self.integrals.values()}

    def settle_letters(self) -> None:
        """Numbers for the letters with which ``k > 0`` holds, the given values are real
        (``y(0) = \\ln b``), and the equation has values (``\\sqrt{c - x^2}`` has none for
        ``c < 0``)."""
        about = [c for c in self.places if free_letters(c) <= set(self.letters)]
        values = [e for g in self.ode.given for e in (g.at, g.value) if free_letters(e)]
        signs = signs_said(about)
        allowed: dict[Sym, Fraction] | None = None
        most = -1
        for _ in range(TRIES):
            real = all(real_value(e, self.numbers()) is not None for e in values)
            if real and all(_holds(c, self.numbers()) for c in about):
                seen = self.values_seen()
                if seen >= MANY:
                    return
                if seen > most:
                    allowed, most = self.letters, seen
            new = {s: draw(self.rng, s) for s in self.letters}
            self.letters = {s: abs(q) * signs[s] if s in signs else q for s, q in new.items()}
        if allowed is None:
            raise UnsupportedError("conditions that no numbers were found for")
        self.letters = allowed

    def values_seen(self) -> int:
        """At how many places the equation has values with these numbers for the letters."""
        if not self.letters:
            return LOOKS
        rng = random.Random(repr(sorted((s.name, q) for s, q in self.letters.items())))
        seen = 0
        for _ in range(LOOKS):
            x, *jets = (to_mp(draw(rng, self.x)) for _ in range(self.ode.order + 1))
            env = self.env(x, *jets, mpmath.mpf(1))
            seen += real_value(self.whole, env) is not None
        return seen

    # -- values ----------------------------------------------------------------
    def numbers(self) -> dict[Sym, Mpc]:
        return {s: to_mp(q) for s, q in self.letters.items()}

    def rows(self, part: Branch, order: int) -> list[Expr]:
        """``y, y', …`` with letters for the integrals."""
        return [shorter(substitute(e, self.integrals)) for e in part.derivatives(order)]

    def env(self, x: Mpc, *jets: Mpc, constants: Env | None = None) -> dict[Sym, Mpc]:
        out = {**self.numbers(), self.x: x}
        out |= {jet(self.name, k): v for k, v in enumerate(jets)}
        return out | dict(constants or {})

    def number(self) -> Mpc:
        return to_mp(draw(self.rng, self.x, self.rng.choice((1, 1, 2))))

    def place(self) -> Mpc:
        """A number for ``x``, inside of a short interval when the conditions give one."""
        if self.interval is None:
            return self.number()
        a, b = self.interval
        return to_mp(a + (b - a) * Fraction(self.rng.randint(1, PARTS - 1), PARTS))

    def residual(self, x: Mpc, *jets: Mpc) -> Mpc | None:
        return real_value(self.f, self.env(x, *jets))

    def is_inside(self, x: Mpc, *ys: Mpc) -> bool:
        """The conditions of the problem hold; those on ``y`` where it is given. The roots
        and logarithms in the equation are real."""
        env = self.env(x, *ys)
        if not all(_holds(c, env) for c in self.places if free_letters(c) <= set(env)):
            return False
        inside = [real_value(e, env) for e in self.inside_roots if free_letters(e) <= set(env)]
        return all(v is not None and v > -CLOSE for v in inside)

    def is_defined(self, x: Mpc, y: Mpc) -> bool:
        """The equation has a value for ``y`` itself, not only next to it."""
        env = self.env(x, y)
        found = [d for d in critical(self.f, soft=False) if free_letters(d) <= set(env)]
        values = [real_value(d, env) for d in found]
        return all(v is not None and abs(v) > mpmath.mpf(10) ** -9 for v in values)

    def highest(self, x: Mpc, *jets: Mpc) -> list[Mpc]:
        """The coefficients of ``F(x, y, …, p)`` as a polynomial in the highest
        derivative ``p``; empty where the equation has no value."""
        values = [
            real_value(self.whole, self.env(x, *jets, mpmath.mpf(k))) for k in range(MAX_DEGREE + 2)
        ]
        known = [v for v in values if v is not None]
        if len(known) < len(values):
            return []
        found = polynomial(known)
        if found is None:
            raise UnsupportedError("an equation that is no polynomial in its highest derivative")
        return found

    def tops(self, x: Mpc, *jets: Mpc) -> list[Mpc]:
        """The values that the equation allows for the highest derivative."""
        if self.only is not None:
            found = [v for v in [real_value(self.only, self.env(x, *jets))] if v is not None]
        else:
            found = list(real_roots(self.highest(x, *jets)))
        if self.whole is self.f:
            return found
        values = [(p, self.residual(x, *jets, p)) for p in found]
        return [p for p, v in values if v is not None and abs(v) < CLOSE * max(1, abs(p))]

    @cached_property
    def only(self) -> Expr | None:
        """The highest derivative of ``\\ln y' = x - y``, which is ``e^{x - y}``."""
        top = jet(self.ode.names[0], self.ode.order)
        return only_value(self.f, top, Int(0)) if _is_inside(self.f, top) else None

    # -- linear equations ------------------------------------------------------
    def is_linear(self) -> bool:
        """``F(x, y, y', …)`` is ``a_0 y + a_1 y' + … + b``."""
        n = self.ode.order + 1
        seen = 0
        for _ in range(TRIES):
            x = self.place()
            a, b = [self.number() for _ in range(n)], [self.number() for _ in range(n)]
            line = [
                self.residual(x, *(u + t * (v - u) for u, v in zip(a, b, strict=True)))
                for t in (-1, 0, 1, 2)
            ]
            known = [v for v in line if v is not None]
            if len(known) < len(line):
                continue
            rises = [v - u for u, v in pairwise(known)]
            size = max(abs(v) for v in known)
            if not all(close(r, rises[0], size) for r in rises):
                return False
            seen += 1
            if seen == POINTS:
                return True
        return False

    def independent(self) -> Verification:
        n = self.ode.order
        if len(self.parts) != 1 or self.parts[0].formula is None:
            return _verdict(VStatus.UNKNOWN, "a linear equation with several answers")
        constants = self.parts[0].constants
        if len(constants) != n:
            return _verdict(
                VStatus.FAILED, f"{len(constants)} constants for an equation of order {n}"
            )
        rows = self.rows(self.parts[0], n - 1)
        parts = [[_part(r, c, constants) for c in constants] for r in rows]
        if not all(self.is_sum(r, line, constants) for r, line in zip(rows, parts, strict=True)):
            return _verdict(VStatus.UNKNOWN, "the answer is not linear in its constants")
        rest = substitute(rows[0], dict.fromkeys(constants, Int(0)))
        seen, both = 0, BothSides((), (self.x,))
        for _ in range(TRIES):
            if seen >= POINTS and both.is_enough():
                break
            x = self.place()
            if seen >= POINTS and not both.is_new({self.x: x}):
                continue
            # not at y = 0, where a coefficient without a real value would not be seen
            at = [self.number() for _ in range(n)]
            top = self.highest(x, *at) if self.is_inside(x) else []
            if len(top) != 2:
                continue
            wronskian = self.determinant(parts, x)
            if wronskian is None or real_value(rest, self.env(x)) is None:
                place = mpmath.nstr(x, 6)
                return _verdict(VStatus.FAILED, f"the answer has no real values at x={place}")
            if not wronskian:
                return _verdict(VStatus.FAILED, "the parts of the constants are not independent")
            seen += 1
            both.add({self.x: x})
        if seen < POINTS:
            return _verdict(VStatus.UNKNOWN, "too few places at which the equation has values")
        return _verdict(VStatus.PASSED, f"{n} independent solutions of order {n}")

    def determinant(self, rows: Sequence[Sequence[Expr]], x: Mpc) -> Mpc | None:
        """The determinant of the values at ``x``, each column divided by its largest number;
        0 when nothing but rounding is left. A small number is the same with twice as many
        digits. Without the division a matrix with ``e^{100}`` in one column and ``e^3`` in
        another one counts as singular in :func:`mpmath.det`."""
        found = []
        for digits in (DIGITS, MORE * DIGITS):
            with mpmath.workdps(digits):
                values = [[real_value(u, self.env(x)) for u in line] for line in rows]
                if any(v is None for line in values for v in line):
                    return None
                sizes = [max(map(abs, column)) for column in zip(*values, strict=True)]
                if not all(sizes):
                    return mpmath.mpf(0)
                scaled = [[v / s for v, s in zip(line, sizes, strict=True)] for line in values]
                found.append(mpmath.det(mpmath.matrix(scaled)))
                if abs(found[0]) > CLOSE:
                    return found[0]
        first, second = found
        return second if abs(first - second) <= CLOSE * abs(second) else mpmath.mpf(0)

    def is_sum(self, e: Expr, line: Sequence[Expr], constants: tuple[Sym, ...]) -> bool:
        """``e`` is ``u_1 C_1 + u_2 C_2 + … + `` the rest, without products of them."""
        rest = substitute(e, dict.fromkeys(constants, Int(0)))
        whole = add(rest, *(mul(c, u) for c, u in zip(constants, line, strict=True)))
        seen = 0
        for _ in range(TRIES):
            env = self.env(self.place(), constants={c: self.number() for c in constants})
            va, vb = real_value(e, env), real_value(whole, env)
            if va is None or vb is None:
                continue
            if not close(va, vb):
                return False
            seen += 1
            if seen == POINTS:
                return True
        return False

    # -- first order -----------------------------------------------------------
    def first_order(self) -> Verification:
        try:
            return self.through_points()
        except UnsupportedError:
            found = self.lines_and_curves()
            if found is None:
                raise
            return found

    def lines_and_curves(self) -> Verification | None:
        """The answer of Clairaut's equation; None for other equations and answers."""
        p, zero = jet(self.name, 1), Int(0)
        rest = substitute(self.f, {self.x: zero, self.y: zero})
        a = sub(substitute(self.f, {self.x: zero, self.y: Int(1)}), rest)
        lines = [m for m in self.parts if m.constants]
        if len(lines) != 1 or lines[0].formula is None:
            return None
        (c,) = lines[0].constants
        whole = add(mul(a, sub(self.y, mul(self.x, p))), rest)
        slope = self.rows(lines[0], 1)[1]
        letters = (self.x, self.y, p, c)
        if not self.is_same(self.f, whole, letters) or not self.is_same(slope, c, letters):
            return None
        if not self.is_same(a, substitute(a, {p: Int(1)}), letters):
            return None
        steep = derivative(rest, p)
        members = [_Member(m, self.integrals) for m in self.parts if not m.constants]
        for x in (*map(to_mp, NEAR), *(self.number() for _ in range(POINTS))):
            for q in zeros(partial(self.touching, a, steep, x)):
                at = self.env(x, mpmath.mpf(0), q)
                scale, height = real_value(a, at), real_value(rest, at)
                if scale is None or height is None:
                    continue
                y = x * q - height / scale
                if self.is_inside(x, y) and not any(m.passes(self, x, y, q) for m in members):
                    return _verdict(VStatus.FAILED, Curve((x, x, x), (y, y, y)).text())
        return _verdict(VStatus.NUMERIC, "all lines y = Cx + f(C) and the curves that they touch")

    def touching(self, a: Expr, steep: Expr, x: Mpc, q: Mpc) -> Mpc | None:
        """``x + f'(p)`` at ``p = q``, for ``a(y - xp) + b(p) = 0``: ``f = -\\frac{b}{a}``."""
        at = self.env(x, mpmath.mpf(0), q)
        scale, v = real_value(a, at), real_value(steep, at)
        return None if v is None or not scale else x - v / scale

    def is_same(self, a: Expr, b: Expr, letters: Sequence[Sym]) -> bool:
        seen = 0
        for _ in range(TRIES):
            env = {**self.numbers(), **{s: self.number() for s in letters}}
            va, vb = real_value(a, env), real_value(b, env)
            if va is None or vb is None:
                continue
            if not close(va, vb):
                return False
            seen += 1
            if seen == POINTS:
                return True
        return False

    def through_points(self) -> Verification:
        members = [_Member(p, self.integrals) for p in self.parts]
        seen = 0
        for k in range(2 * TRIES):
            x, y = self.place(), self.number()
            if k >= TRIES:  # \\sqrt{1 - x^2} y' = \\sqrt{1 - y^2} has slopes close to 0 only
                x, y = x / CLOSER, y / CLOSER
            if not self.is_inside(x, y) or not self.tops(x, y) or self.is_where_slopes_meet(x, y):
                continue
            p = self.slope_not_listed(members, x, y)
            if p is not None:  # large numbers that cancel cost digits
                with mpmath.workdps(MORE * DIGITS):
                    p = self.slope_not_listed(members, x, y)
            if p is not None:
                px, py, slope = (mpmath.nstr(v, 6) for v in (x, y, p))
                return _verdict(
                    VStatus.FAILED, f"no listed solution through ({px}, {py}) has slope {slope}"
                )
            seen += 1
            if seen == PASSES:
                break
        if seen < POINTS:
            return _verdict(VStatus.UNKNOWN, f"the equation has slopes at {seen} points only")
        for curve in self.special_curves(members):
            if not any(m.contains(self, curve) for m in members):
                return _verdict(VStatus.FAILED, curve.text())
        return _verdict(VStatus.NUMERIC, f"a listed solution passes through each of {seen} points")

    def is_where_slopes_meet(self, x: Mpc, y: Mpc) -> bool:
        """``x = 2`` for ``y'^2 = 4 - x^2``: on such a curve, not everywhere. The solutions there
        are looked at as :meth:`special_curves`."""

        def gap(s: Mpc) -> Mpc | None:
            found = [] if self.only is not None else self.highest(x + s, y + s)
            return discriminant(found) if len(found) in (3, 4) else None

        here = gap(mpmath.mpf(0))
        if here is None or abs(here) > CLOSE:
            return False
        return any(v is None or abs(v) > CLOSE for v in map(gap, (to_mp(STEP), -to_mp(STEP))))

    def slope_not_listed(self, members: Sequence[_Member], x: Mpc, y: Mpc) -> Mpc | None:
        """A slope that the equation allows at the point, but no listed solution has."""
        slopes = self.tops(x, y)
        return next((p for p in slopes if not any(m.passes(self, x, y, p) for m in members)), None)

    def special_curves(self, members: Sequence[_Member]) -> list[Curve]:
        """The solutions along the curves on which uniqueness can fail."""
        places = [x for x in (self.place() for _ in range(TRIES)) if self.is_inside(x)][:2]
        places += [x for x in map(to_mp, NEAR) if self.is_inside(x)]
        sources: dict[Expr | None, None] = dict.fromkeys(critical(self.f))
        sources |= dict.fromkeys(d for m in members for s in m.solved for d in critical(s))
        if self.only is not None:
            sources |= dict.fromkeys(critical(self.only))
        elif any(len(self.highest(self.number(), self.number())) > 2 for _ in range(POINTS)):
            sources[None] = None
        out = [c for x in places for c in self.constant_solutions(x)]
        for d in sources:
            if d is None or not d.free_of(self.y):
                out += [c for x in places for c in self.along(x, d)]
        return [c for c in out if self.is_inside(c.xs[1], c.ys[1])]

    def constant_solutions(self, x0: Mpc) -> list[Curve]:
        """``y = c`` with ``F(x, c, 0) = 0`` for every ``x``."""
        h, zero = to_mp(STEP), mpmath.mpf(0)
        xs = (x0 - h, x0, x0 + h)
        out = []
        for c in zeros(lambda y: self.residual(x0, y, zero)):
            values = [self.residual(x, c, zero) for x in (*xs, x0 + to_mp(Fraction(5, 7)))]
            small = all(v is not None and abs(v) < mpmath.mpf(10) ** -12 for v in values)
            if small and self.is_small(values[1], x0, c, zero):
                out.append(Curve(xs, (c, c, c)))
        return out

    def along(self, x0: Mpc, d: Expr | None) -> list[Curve]:
        """The solutions on ``d(x, y) = 0``; without ``d`` on the curves where two
        slopes meet."""

        def value(x: Mpc, y: Mpc) -> Mpc | None:
            if d is not None:
                return real_value(d, self.env(x, y))
            found = self.highest(x, y)
            if len(found) < 3:
                return None
            if len(found) in (3, 4):
                return discriminant(found)
            return mpmath.re(mpmath.fprod((a - b) ** 2 for a, b in combinations(roots(found), 2)))

        def near(y0: Mpc, slope: Mpc, h: Mpc) -> tuple[Mpc, Mpc] | None:
            """The curve a step ``h`` to the left and right, close to its tangent."""
            reach = min(h, to_mp(STEP) / 64)
            below, above = (nearest(partial(value, x0 + s), y0 + s * slope, reach) for s in (-h, h))
            return None if below is None or above is None else (below, above)

        h, out = to_mp(STEP), []
        for y0 in zeros(partial(value, x0)):
            slope, ends = mpmath.mpf(0), None
            for step in (h / 1024, h):
                ends = near(y0, slope, step)
                if ends is None:
                    break
                slope = slope if step == h else (ends[1] - ends[0]) / (2 * step)
            if ends is None or not self.is_defined(x0, y0):
                continue
            if self.is_solution_near(x0, y0, slope):
                out.append(Curve((x0 - h, x0, x0 + h), (ends[0], y0, ends[1])))
        return out

    def is_solution_near(self, x0: Mpc, y0: Mpc, slope: Mpc) -> bool:
        """``F(x_0, y_0, p) = 0`` for the slope of the curve, which is known to
        about 8 digits; at the end of the domain from its inside."""
        for step in (0, 1, -1):
            v = self.residual(x0, y0 + step * mpmath.mpf(10) ** -18, slope)
            if v is not None:
                near = abs(v) < mpmath.mpf(10) ** -6
                return bool(near) and self.is_small(v, x0, y0, slope)
        return False

    def is_small(self, v: Mpc, x: Mpc, y: Mpc, *rest: Mpc) -> bool:
        """``v = F(x, y, p)`` is 0, and not just small as ``\\frac{1}{x + y^2}`` is for every
        large ``y``: it is much smaller than next to the curve."""
        beside = [self.residual(x, y + side, *rest) for side in (-1, 1)]
        known = [abs(w) for w in beside if w is not None]
        return v == 0 or not known or bool(abs(v) < max(known) * mpmath.mpf(10) ** -4)

    # -- starting values -------------------------------------------------------
    def given_values(self) -> Verification:
        """The values ``y, y', …, y^{(n-1)}`` at one place belong to one solution
        for each value that the equation allows for ``y^{(n)}`` there, when it changes
        smoothly with them (Picard and Lindel\u00f6f). For ``x`` that is not needed."""
        n = self.ode.order
        given = {g.order: g for g in self.ode.given}
        same_place = all(g.at == self.ode.given[0].at for g in self.ode.given)
        if set(given) != set(range(n)) or len(self.ode.given) != n or not same_place:
            return ELSEWHERE
        x0 = real_value(given[0].at, self.numbers())
        start = [real_value(given[k].value, self.numbers()) for k in range(n)]
        known = [v for v in start if v is not None]
        if x0 is None or len(known) < n:
            return _verdict(VStatus.UNKNOWN, "starting values without a real value")
        shape = [self.residual(x0, *known, mpmath.mpf(k)) for k in (0, 1, 2)]
        if all(v is not None and abs(v) < CLOSE for v in shape):  # 0 y' = 0: any slope will do
            return SEVERAL
        tops = self.tops(x0, *known)
        if not tops:
            return EDGE if all(v is None for v in shape) else NO_SLOPE
        slopes = [derivative(self.f, jet(self.name, k)) for k in range(n)]
        last = derivative(self.f, jet(self.name, n))
        for top in tops:
            env = self.env(x0, *known, top)
            size = real_value(last, env)
            if size is None or abs(size) < CLOSE or any(real_value(s, env) is None for s in slopes):
                return SEVERAL
            if not any(self.starts(p, x0, [*known, top]) for p in self.parts):
                shown = mpmath.nstr(top, 6)
                return _verdict(
                    VStatus.FAILED, f"no listed solution starts with the derivative {shown}"
                )
        if any(p.constants for p in self.parts):
            return _verdict(VStatus.FAILED, "the answer has constants beside the starting values")
        return _verdict(VStatus.PASSED, "one solution has the starting values")

    def starts(self, part: Branch, x0: Mpc, wanted: Sequence[Mpc]) -> bool:
        rows = part.derivatives(len(wanted) - 1)
        env = self.env(x0, wanted[0])
        found = [real_value(v, env) for v in rows]
        if part.formula is not None and found[-1] is None:
            found[-1] = self.beside(rows[-1], x0, wanted[0], wanted[-1])
        return all(v is not None and close(v, w) for v, w in zip(found, wanted, strict=True))

    def beside(self, e: Expr, x0: Mpc, y: Mpc, wanted: Mpc) -> Mpc | None:
        """The value that ``e`` goes to, when the rule for it has none at ``x_0`` itself:
        ``\\sqrt[3]{x}`` as ``\\frac{x}{\\sqrt[3]{x^2}}``."""
        for side in (1, -1):
            at = [x0 + side * mpmath.mpf(10) ** -k for k in (6, 12, 18)]
            values = [real_value(e, self.env(x, y)) for x in at]
            gaps = [abs(v - wanted) for v in values if v is not None]
            if len(gaps) == len(at) and gaps[2] < mpmath.mpf(10) ** -5 and gaps[2] <= gaps[0] / 10:
                return wanted
        return None

    # -- higher order ----------------------------------------------------------
    def starting_values(self) -> Verification:
        """The answer has a solution for random ``y, y', …`` at random ``x``, for those with
        ``y^{(n)} = 0``, which are often lost, and it has every solution ``y = c``."""
        n, seen = self.ode.order, 0
        families = [Family(p, n) for p in self.parts if len(p.constants) <= n]
        tries = chain(
            ((x, start, False) for x, start in self.random_starts()),
            ((x, [_rounded(v) for v in start], True) for x, start in self.special_starts()),
        )
        for x, start, exact in tries:
            tops = self.tops_or_none(x, start)
            if exact and not tops and self.stays(x, start) and not self.is_for_0(start[0]):
                tops = [mpmath.mpf(0)]
            for top in tops:
                wanted = [*start] if top is None else [*start, top]
                if self.reaches(families, x, wanted, exact=exact):
                    continue
                shown = ", ".join(mpmath.nstr(v, 6) for v in (x, *wanted))
                return _verdict(VStatus.FAILED, f"no listed solution has the values {shown}")
            seen += 1
        if seen < POINTS:
            return _verdict(VStatus.UNKNOWN, f"the equation has values at {seen} places only")
        lost = self.through_turns(families) if n == PAIR else None
        return lost or _verdict(VStatus.NUMERIC, f"the answer fits {seen} random starting values")

    def through_turns(self, families: Sequence[Family]) -> Verification | None:
        """A solution of ``y'' = e^y`` falls, and then it rises. A relation for each of the two
        directions has every value of ``y`` and ``y'``, but no solution as a whole: next to a
        place with ``y' = 0``, the same constants have to fit on both sides."""
        seen, zero = 0, mpmath.mpf(0)
        for _ in range(TRIES):
            x, y = self.place(), self.number()
            if not self.is_inside(x, y, zero):
                continue
            for top in self.tops_or_none(x, [y, zero]):
                if top is None or abs(top) < SOME or not self.has_one(x, [y, zero], top):
                    continue
                far = to_mp(TURN) / max(1, mpmath.sqrt(abs(top)))
                before, after = (self.followed(x, [y, zero, top], s * far) for s in (-1, 1))
                if before is None or after is None:
                    continue
                if not self.has_both(families, (x - far, before), (x + far, after)):
                    shown = ", ".join(mpmath.nstr(v, 6) for v in (x, y))
                    return _verdict(VStatus.FAILED, f"no listed solution turns round at ({shown})")
                seen += 1
            if seen >= TURNS:
                break
        return None

    def followed(self, x: Mpc, start: Sequence[Mpc], far: Mpc) -> list[Mpc] | None:
        """``y, y'`` at ``x + far`` on the solution with these ``y, y', y''``; None when
        twice as many steps give another result"""
        one, two = (self.in_steps(x, start, far, n) for n in (LITTLE, 2 * LITTLE))
        if one is None or two is None:
            return None
        return two if all(abs(a - b) < SURE for a, b in zip(one, two, strict=True)) else None

    def in_steps(self, x: Mpc, start: Sequence[Mpc], far: Mpc, steps: int) -> list[Mpc] | None:
        """The classical method of Runge and Kutta"""
        (y, p, near), h = start, far / steps

        def rate(x: Mpc, y: Mpc, p: Mpc) -> tuple[Mpc, Mpc] | None:
            found = [v for v in self.tops_or_none(x, [y, p]) if v is not None]
            return (p, min(found, key=lambda v: abs(v - near))) if found else None

        for k in range(steps):
            at, moves = x + k * h, [(zero := mpmath.mpf(0), zero)]
            for part in (0, h / 2, h / 2, h):
                a, b = moves[-1]
                found = rate(at + part, y + part * a, p + part * b)
                if found is None:
                    return None
                moves.append(found)
            _, *ks = moves
            y, p = (
                v + h / 6 * (a + 2 * b + 2 * c + d)
                for v, (a, b, c, d) in zip((y, p), zip(*ks, strict=True), strict=True)
            )
        return [y, p]

    def has_both(
        self,
        families: Sequence[Family],
        first: tuple[Mpc, Sequence[Mpc]],
        second: tuple[Mpc, Sequence[Mpc]],
    ) -> bool:
        """A solution of one family has ``y, y'`` at the first place and ``y`` at the second."""
        (x, start), (other, (y, _)) = first, second
        env, there = self.env(x, start[0]), self.env(other, y)
        searches = [
            (f, goals, f.ways(goals, env, self.number))
            for f in families
            for goals in [f.goals(start)]
        ]
        for way in range(SEARCHES):
            for f, goals, ways in searches:
                for found in ways[way] if way < len(ways) else ():
                    values = [real_value(r, {**env, **found}) for r in f.rows[:PAIR]]
                    if not all(
                        v is not None and abs(v - w) < AS_FOLLOWED
                        for v, w in zip(values, goals, strict=False)
                    ):
                        continue
                    v = real_value(f.rows[0], {**there, **found})
                    if v is not None and abs(v - (0 if f.is_relation else y)) < AS_FOLLOWED:
                        return True
        return False

    def stays(self, x: Mpc, start: Sequence[Mpc]) -> bool:
        """``y = 0`` solves ``yy'' = (y')^2 + y^3``, though it allows every ``y''`` there."""
        return not any(start[1:]) and self.residual(x, *start, mpmath.mpf(0)) == 0

    def is_for_0(self, y: Mpc) -> bool:
        """A formula is ``y``, whatever ``x`` is, when all its constants are 0: ``\\sqrt{C_1x +
        C_2}`` has the solution ``y = 0``, but no value for its slope there."""
        zero = mpmath.mpf(0)
        for part in self.parts:
            if part.formula is None or not part.constants:
                continue
            envs = [
                self.env(self.number(), y, constants=dict.fromkeys(part.constants, zero))
                for _ in range(POINTS)
            ]
            values = [real_value(part.formula, env) for env in envs]
            if all(v is not None and close(v, y) for v in values):
                return True
        return False

    def random_starts(self) -> Iterator[tuple[Mpc, list[Mpc]]]:
        """Random starting values of each kind"""
        left = [*KINDS]
        for _ in range(TRIES // len(KINDS)):
            for kind in tuple(left):
                x, start = self.place(), self.of_kind(kind)
                if self.is_inside(x, *start) and self.tops_or_none(x, start):
                    left.remove(kind)
                    yield x, start

    def special_starts(self) -> Iterator[tuple[Mpc, list[Mpc]]]:
        """Those of solutions that are easily lost"""
        n, zero = self.ode.order, mpmath.mpf(0)
        for _ in range(SPECIAL):
            x, y, rest = self.place(), self.number(), [zero] * (n - 2)
            if not self.is_inside(x, y):
                continue
            gap = partial(self.residual, x, y)
            slopes = [self.number() for _ in range(PAIR)]
            if any(gap(p, *rest, zero) != 0 for p in slopes):  # else y''' = 0 for every slope
                slopes = zeros(lambda p, gap=gap, rest=rest: gap(p, *rest, zero))  # type: ignore[misc]
            for p in slopes:
                if self.has_one(x, [y, p, *rest], zero):
                    yield x, [y, p, *rest]
            flat = [zero] * n
            if self.residual(x, y, *flat) == 0:
                continue  # every number is a solution, and has been tried
            other = self.number()
            for c in zeros(lambda y, x=x, flat=flat: self.residual(x, y, *flat)):  # type: ignore[misc]
                again = self.residual(other, c, *flat)
                if again is None or abs(again) >= CLOSE:
                    continue
                if self.is_small(again, other, c, *flat):  # not e^{-76}
                    yield x, [c, *flat[1:]]
        yield from self.without_a_constant()
        yield from self.at_the_ends()

    def of_kind(self, kind: tuple[int, int]) -> list[Mpc]:
        """Random ``y, y', …`` with given signs and sizes. ``y'' = -yy'`` has solutions of
        three forms, for ``y' + \\frac{y^2}{2}`` below, at and above 0, and random numbers
        alone can be all on one side."""
        out = [self.number() for _ in range(self.ode.order)]
        return [abs(v) / by for v, by in zip(out, kind, strict=False)] + out[PAIR:]

    def without_a_constant(self) -> Iterator[tuple[Mpc, list[Mpc]]]:
        """``y' = e^y``, which is ``y' = e^y + C`` for ``C = 0``: a relation with ``\\frac{y}{C}``
        in it does not have this solution."""
        for part in self.parts if self.ode.order == PAIR else ():
            if part.formula is not None:
                continue
            slope = self.rows(part, 1)[1]
            below = [
                n.den for e in (part.lhs, part.rhs) for _, n in e.walk() if isinstance(n, Frac)
            ]
            for c in part.constants:
                alone = [d for d in below if not d.free_of(c) and free_letters(d) <= {c}]
                if slope.free_of(c) or not alone:
                    continue
                x, y = self.place(), self.number()
                others = {d: self.number() for d in part.constants}
                with mpmath.workdps(MORE * DIGITS):  # next to 0, where the slope has a value
                    near = {**others, c: mpmath.mpf(10) ** -DIGITS}
                    p = real_value(slope, self.env(x, y, constants=near))
                zero = [real_value(d, {c: mpmath.mpf(0)}) == 0 for d in alone]
                if p is not None and any(zero) and self.is_inside(x, y):
                    yield x, [y, p]

    def at_the_ends(self) -> Iterator[tuple[Mpc, list[Mpc]]]:
        """The values of a solution that a family only comes near to, with a constant that goes
        to 0 or has no bound: ``y = \\sqrt{2x + C}`` for ``\\sqrt{\\frac{(C_1x + C_2)^2 -
        1}{C_1}}``, and ``-\\frac{1}{x + C}`` for ``C_1\\tan(C_1x + C_2)``."""
        formulas = [p for p in self.parts if p.formula is not None and len(p.constants) == PAIR]
        for part in formulas if self.ode.order == PAIR else ():
            value, slope = self.rows(part, 1)
            for c, d in (part.constants, part.constants[::-1]):
                x, first = self.place(), self.number()
                ways = product((first, -first), ENDS, self.other_constant(value, d))
                for y, (sign, power), w in ways:  # -\\sqrt{2x + C} has no y > 0
                    found = []
                    for digits in (DIGITS, 2 * DIGITS):
                        end = {c: sign * mpmath.mpf(10) ** (power * digits)}
                        with mpmath.workdps(MORE * MORE * DIGITS):
                            v = real_value(w, self.env(x, y, constants=end))
                            own = self.env(x, y, constants={**end, d: v or mpmath.mpf(0)})
                            p = None if v is None else real_value(slope, own)
                        found.append(p)
                    p, q = found
                    if p is None or q is None or not close(p, q) or abs(p) > STEEP:
                        continue  # C_1 = \\frac{1}{x}\\ln\\frac{y}{C_2} has no limit
                    if self.is_inside(x, y, p):
                        yield x, [y, p]

    def other_constant(self, value: Expr, d: Sym) -> tuple[Expr, ...]:
        """``C_2`` with which the solution goes through ``(x, y)``"""
        try:
            return isolate(value, d, self.y)
        except UnsupportedError:
            return ()

    def tops_or_none(self, x: Mpc, start: Sequence[Mpc]) -> list[Mpc | None]:
        """The values of the highest derivative; None for one that is not looked for."""
        try:
            return [*self.tops(x, *start)]
        except UnsupportedError:
            return [None]

    def has_one(self, x: Mpc, start: Sequence[Mpc], top: Mpc) -> bool:
        """The theorem on the one solution with these values holds."""
        n = self.ode.order
        env = self.env(x, *start, top)
        size = real_value(derivative(self.f, jet(self.name, n)), env)
        rates = [real_value(derivative(self.f, jet(self.name, k)), env) for k in range(n)]
        return size is not None and abs(size) > CLOSE and None not in rates

    def reaches(
        self, families: Sequence[Family], x: Mpc, wanted: Sequence[Mpc], *, exact: bool = False
    ) -> bool:
        """One of the families has the values ``y, y', …`` for some constants. ``exact``: it
        does not only come near to them (:meth:`is_only_near`)."""
        env = self.env(x, wanted[0])

        def fits(family: Family, goals: Sequence[Mpc], found: Env) -> bool:
            own = {**env, **found}
            values = [real_value(r, own) for r in family.rows]
            near = all(v is not None and close(v, w) for v, w in zip(values, goals, strict=False))
            if near and exact and self.is_only_near(family, found, x, wanted[0], goals):
                return False
            return near and all(_holds(c, own) for c in self.of_answer if free_letters(c) <= {*own})

        searches = [
            (f, goals, f.ways(goals, env, self.number))
            for f in families
            for goals in [f.goals(wanted)]
        ]
        return any(
            fits(f, goals, found)
            for way in range(SEARCHES)
            for f, goals, ways in searches
            for found in (ways[way] if way < len(ways) else ())
        )

    def is_only_near(
        self, family: Family, found: Env, x: Mpc, y: Mpc, goals: Sequence[Mpc]
    ) -> bool:
        """The solution through the same ``(x, y)`` with half of a constant has the same slope:
        the values are a limit of the family, for this constant next to 0 or very large. A
        member with ``C_2 = 10^{-13}`` in ``C_2e^{C_1x}`` has another slope then, and
        ``C_1x + C_2`` has the values for ``C_1 = 0`` itself. ``y = -\\ln(c - x)`` is such a limit
        of the relation ``y - \\ln|e^y + C_1| = C_1(x + C_2)``."""
        if len(found) != PAIR or len(goals) < PAIR:
            return False
        value, slope = family.rows[:PAIR]
        largest = max(abs(v) for v in found.values())
        if largest > HUGE and not any(goals[1:]):  # y = 0 is \frac{1}{C_1x + C_2} for no numbers
            env = self.env(x, y, constants={c: v / largest for c, v in found.items()})
            at_1 = real_value(value, env)
            if at_1 is None or not close(at_1, goals[0]):
                return True
        for c, d in permutations(found):
            env = self.env(x, y, constants={**found, c: mpmath.mpf(0)})
            at_0 = [real_value(r, env) for r in (value, slope)]
            if all(w is not None and close(w, g) for w, g in zip(at_0, goals, strict=False)):
                continue
            env |= {c: found[c] / 2}
            other = family.with_the_other(value, d, env, goals[0], found[d])
            p = None if other is None else real_value(slope, {**env, d: other})
            if p is not None and abs(p - goals[1]) < SAME_SLOPE * max(1, abs(p)):
                return True
        return False


class _Member:
    """A branch with its constant solved for: ``C = \\Phi(x, y)``."""

    def __init__(self, part: Branch, integrals: Mapping[Expr, Sym]) -> None:
        self.part = part
        self.lhs, self.rhs = (substitute(e, integrals) for e in (part.lhs, part.rhs))
        self.solved: tuple[Expr, ...] = ()
        if len(part.constants) > 1:
            raise UnsupportedError("several constants in an equation of the first order")
        if part.constants:
            explicit = part.formula is not None
            left = self.rhs if explicit else sub(self.lhs, self.rhs)
            right = jet(part.name, 0) if explicit else Int(0)
            self.solved = isolate(left, part.constants[0], right)

    def gap(self, look: _Look, x: Mpc, y: Mpc, c: Mpc | None) -> Mpc | None:
        """How far ``(x, y)`` is from the solution with the constant ``c``."""
        env = look.env(x, y, constants={} if c is None else {self.part.constants[0]: c})
        if not all(_holds(k, env) for k in look.of_answer if free_letters(k) <= set(env)):
            return None
        a, b = real_value(self.lhs, env), real_value(self.rhs, env)
        return None if a is None or b is None else (a - b) / max(1, abs(a), abs(b))

    def constants_at(self, look: _Look, x: Mpc, y: Mpc) -> list[Mpc | None]:
        """The constants with which the branch passes through the point; None for a
        branch without a constant."""
        if not self.part.constants:
            return [None]
        found = [real_value(s, look.env(x, y)) for s in self.solved]
        whole = self.part.constants[0].domain is Domain.INTEGER
        return [mpmath.nint(v) if whole else v for v in found if v is not None]

    def passes(self, look: _Look, x: Mpc, y: Mpc, p: Mpc) -> bool:
        """A solution of the branch passes through ``(x, y)`` with slope ``p``."""
        _, slope = look.rows(self.part, 1)
        for c in (*self.constants_at(look, x, y), *([p] if self.part.constants else [])):
            # y = Cx + f(C): the slope is C, also where the formula for C has no value
            gap = self.gap(look, x, y, c)
            constants = {} if c is None else {self.part.constants[0]: c}
            v = real_value(slope, look.env(x, y, constants=constants))
            if gap is not None and abs(gap) <= CLOSE and v is not None and close(v, p):
                return True
        return False

    def contains(self, look: _Look, curve: Curve) -> bool:
        """One solution of the branch is the whole curve. The curve is known to some
        15 digits; at the end of the domain it is taken from the inside. ``y = 0`` is not on
        ``\\arctan\\frac{x}{y} = C``, which has other values on its other side."""
        loose, tiny = mpmath.mpf(10) ** -10, mpmath.mpf(10) ** -18
        for aside in (0, tiny, -tiny):
            ys = [y + aside for y in curve.ys]
            for c in self.constants_at(look, curve.xs[1], ys[1]):
                gaps = [self.gap(look, x, y, c) for x, y in zip(curve.xs, ys, strict=True)]
                if all(v is not None and abs(v) < loose for v in gaps) and (
                    c is None or self.is_steady(look, curve.xs[1], ys[1])
                ):
                    if not aside or c is None:
                        return True
                    beyond = _distance(c, self.constants_at(look, curve.xs[1], ys[1] - 2 * aside))
                    if beyond is None or beyond <= STEADY * max(1, abs(c)):
                        return True
        return False

    def is_steady(self, look: _Look, x: Mpc, y: Mpc) -> bool:
        """The constant has a value on the curve itself. Next to ``y = 0`` the constant
        of ``y = -\\frac{1}{x + C}`` is a huge number that seems to fit."""
        at = self.constants_at(look, x, y)
        for side in (1, -1):
            wide, narrow = (
                self.constants_at(look, x, y + side * mpmath.mpf(10) ** -k) for k in (8, 12)
            )
            for c in at:
                if c is None:
                    return True
                far, near = _distance(c, wide), _distance(c, narrow)
                if far is None or near is None:
                    continue
                if far <= STEADY * max(1, abs(c)) or near <= STEADY**2 * far:
                    return True
        return False


# -- small things ----------------------------------------------------------------------------------
def _rounded(v: Mpc) -> Mpc:
    """``y' = e^{-10^{40}}`` is the limit 0, for which ``\\ln y'`` has no value."""
    return v if abs(v) > mpmath.mpf(10) ** -DIGITS else mpmath.mpf(0)


def _distance(c: Mpc, others: Sequence[Mpc | None]) -> Mpc | None:
    return min((abs(c - d) for d in others if d is not None), default=None)


def _part(e: Expr, c: Sym, constants: tuple[Sym, ...]) -> Expr:
    """``u`` in ``e = u C + …`` for an ``e`` that is linear in the constants."""
    others: dict[Expr, Expr] = dict.fromkeys(constants, Int(0))
    try:  # the derivative for C has no numbers that cancel
        return substitute(derivative(e, c), others)
    except UnsupportedError:
        pass
    return sub(substitute(e, {**others, c: Int(1)}), substitute(e, others))


def _inside_roots(parts: Sequence[Expr]) -> tuple[Expr, ...]:
    """``y - 1`` in ``y\\sqrt{y - 1}``: at ``y = 0`` the product is 0, but the root is not real."""
    found = [need for e in parts for _, n in e.walk() for need in needs(n)]
    return tuple(dict.fromkeys(n.expr for n in found if n.kind in {"positive", "not negative"}))


def _is_inside(e: Expr, top: Sym) -> bool:
    """The derivative stands inside a function: ``\\ln y'``, ``e^{y'}``, ``\\sqrt{y'}``"""
    return any(
        not n.free_of(top)
        for _, n in e.walk()
        if isinstance(n, (Apply, Root)) or (isinstance(n, Pow) and not n.exp.free_of(top))
    )


def _holds(c: Expr, env: Env) -> bool:
    """A condition ``a < b``, ``a \\ne b`` or a chain of them at a point."""
    if isinstance(c, And):
        return all(_holds(i, env) for i in c.items)
    if not isinstance(c, (Lt, Le, Gt, Ge, Ne)):
        raise UnsupportedError("a condition of this form")
    a, b = real_value(c.lhs, env), real_value(c.rhs, env)
    if a is None or b is None:
        return False
    if isinstance(c, Ne):
        return bool(a != b)
    if isinstance(c, (Gt, Ge)):
        a, b = b, a
    return bool(a < b if isinstance(c, (Lt, Gt)) else a <= b)


__all__ = ["Curve", "complete", "is_listed"]
