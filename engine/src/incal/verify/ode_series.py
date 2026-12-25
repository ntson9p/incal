r"""Checks of solutions that are series (ADR-0020 §5, P5.13).

**A linear equation with polynomials as coefficients**, ``\sum_i p_i(u) y^{(i)} = g`` in ``u =
x - a``, turns a power into finitely many powers,

.. math:: L[u^e] = \sum_s Q_s(e)\,u^{e+s},

with polynomials ``Q_s``. So ``L`` of a series ``\sum_k t(k) u^{mk+p}`` has the coefficients
``\sum_j Q_{c+mj}(m(K-j)+p)\,t(K-j)``. Divided by one of the ``t`` this is a rational function
of ``K`` (:func:`incal.verify.series_strands.ratio_of`); when it is 0 the terms cancel for all
``K`` from some place on, and the finitely many ones before it are added up exactly. That is a
proof. The series converges for ``|u|^m < 1/\lim|\frac{t(k+1)}{t(k)}|``.

**First terms**, ``y = 1 + \frac{x^2}{2} + \frac{x^4}{12} + O(x^6)``, are put into the equation.
When the highest derivative is ``F(x, y, …)`` with a power series ``F`` at the starting place,
there is exactly one solution for the values ``y(a), y'(a), …``, and its coefficients are
fixed one after the other: they are right when both sides agree as far as they are known
(:class:`incal.verify.local.Expansion`; for constants ``C`` at several numbers). About a
singular place (``x^2y'' + xy' + x^2y = 0`` at 0) the powers are put into ``L``, also with
logarithms; behind the zeros of ``Q_s`` for the lowest ``s`` every coefficient is fixed by
those before it.

**No solution is missing** when the constants reach all values at the place, or when the
``n`` parts of a linear equation of order ``n`` have independent first terms."""

from __future__ import annotations

import random
from collections.abc import Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from functools import reduce
from math import ceil, comb, factorial
from typing import Final

import mpmath

from incal.algebra import poly
from incal.algebra.poly import Poly
from incal.core.steps import Verification, VStatus
from incal.ir.build import add, mul, neg, sub
from incal.ir.nodes import And, Apply, Eq, Expr, Ge, Gt, Le, Lt, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.verify.check import conditions_hold, equivalent, seed_for
from incal.verify.constants import Num, UndecidedError, of
from incal.verify.constants import UnsupportedError as OtherError
from incal.verify.convergence import constant_value
from incal.verify.intervals import UnsupportedError, derivative
from incal.verify.local import Expansion, Local, NoSeriesError, TooShortError
from incal.verify.ode_numbers import motion_of
from incal.verify.ode_step_base import conditions_of
from incal.verify.odes import Given, Ode, draw, jet, real_value, sides, worst
from incal.verify.series_strands import (
    ONE,
    ZERO,
    Rational,
    Reader,
    Series,
    Strand,
    at_letters,
    centre_of,
    limit_of,
    moved,
    number,
    pole_from,
    ratio_of,
    rational_of,
    scaled,
    without_order,
)

PASSED: Final = Verification(VStatus.PASSED, "the coefficients of every power")
UNIQUE: Final = Verification(VStatus.PASSED, "one solution for the values at a place")
DRAWS: Final = 3
"""Numbers that constants and letters stand for, one after the other."""
TRIES: Final = 60
TINY_STEP: Final = Fraction(1, 10**6)
TINY: Final = (mpmath.mpf(10) ** -10, mpmath.mpf(10) ** -12)
"""How close to the place the sides are compared when the exact way does not decide."""

type Powers = dict[tuple[Fraction, int], dict[Expr, Fraction]]
"""``front \\cdot q`` for each ``u^e (\\ln u)^j``"""


# -- the equation as an operator on powers ---------------------------------------------------------
@dataclass(frozen=True)
class Operator:
    """``L[u^e] = \\sum_s Q_s(e)\\,u^{e+s}``, and the right side times the same factor"""

    order: int
    shifts: tuple[tuple[int, Poly], ...]
    lead: Poly
    """The factor of the highest derivative."""
    right: tuple[Strand, ...]

    @property
    def lowest(self) -> tuple[int, Poly]:
        return self.shifts[0]

    @property
    def is_ordinary(self) -> bool:
        """The factor of ``y^{(n)}`` is not 0 at the place."""
        return bool(self.lead) and self.lead[0] != 0

    @property
    def is_regular(self) -> bool:
        """Every solution near the place is made of powers and logarithms."""
        return poly.degree(self.lowest[1]) == self.order

    def on(self, s: Strand) -> Iterator[tuple[tuple[Fraction, int], Fraction]]:
        """``L[u^e (\\ln u)^j]``, the ``j``-th derivative of ``L[u^e]`` for ``e``"""
        for shift, q in self.shifts:
            rate = q
            for i in range(s.logs + 1):
                c = poly.value(rate, s.power) * comb(s.logs, i)
                if c:
                    yield (s.power + shift, s.logs - i), c
                rate = poly.derivative(rate)


def operator_of(ode: Ode, at: Expr) -> Operator:
    """The equation about ``x = at``. It must be linear, with rational coefficients."""
    if len(ode.names) != 1 or ode.letters:
        raise UnsupportedError("an equation of another kind")
    ((lhs, rhs),) = sides(ode)
    gap, n, x = sub(lhs, rhs), ode.order, ode.x
    letters = [jet(ode.names[0], k) for k in range(n + 1)]
    factors = [derivative(gap, s) for s in letters]
    if any(free_letters(f) & {*letters} for f in factors):
        raise UnsupportedError("an equation that is not linear")
    parts = [rational_of(f, x) for f in factors]
    nothing: dict[Expr, Expr] = dict.fromkeys(letters, ZERO)
    right = neg(substitute(gap, nothing))
    known = _rational(right, x)
    below = reduce(_multiple, (p.below for p in (*parts, *known)))
    a = rational_value(at)
    if a is None and any(len(p.top) > 1 or len(p.below) > 1 for p in parts):
        raise UnsupportedError("a place that is not rational")
    polys = [moved(_times(p, below), a or 0) for p in parts]
    rest = [moved(_times(p, below), a or 0) for p in known]
    below = moved(below, a or 0)
    shifts: dict[int, Poly] = {}
    for i, p in enumerate(polys):
        falling: Poly = (Fraction(1),)
        for j in range(i):
            falling = poly.mul(falling, (Fraction(-j), Fraction(1)))
        for d, c in enumerate(p):
            if c:
                shifts[d - i] = poly.add(shifts.get(d - i, ()), poly.scale(falling, c))
    kept = tuple((s, q) for s, q in sorted(shifts.items()) if q)
    if not kept or not polys[-1]:
        raise UnsupportedError("no equation")
    if known:
        own = tuple(Strand(number(c), Fraction(d)) for d, c in enumerate(rest[0]) if c)
        return Operator(n, kept, polys[-1], own)
    factor = [Strand(number(c), Fraction(d)) for d, c in enumerate(below) if c]
    strands = Reader(x, at).strands(right)
    return Operator(n, kept, polys[-1], tuple(a.times(b) for a in strands for b in factor))


def _rational(e: Expr, x: Sym) -> list[Rational]:
    """The right side as a quotient of polynomials, if it is one"""
    try:
        return [rational_of(e, x)]
    except UnsupportedError:
        return []


def _multiple(a: Poly, b: Poly) -> Poly:
    """The least common multiple."""
    return poly.divide(poly.mul(a, b), poly.gcd(a, b))[0]


def _times(p: Rational, below: Poly) -> Poly:
    whole, rest = poly.divide(poly.mul(p.top, below), p.below)
    assert not rest
    return whole


# -- adding up powers ------------------------------------------------------------------------------
def _put(out: Powers, key: tuple[Fraction, int], front: Expr, c: Fraction) -> None:
    v = rational_value(front)
    front, c = (ONE, c * v) if v is not None else (front, c)
    row = out.setdefault(key, {})
    row[front] = row.get(front, Fraction(0)) + c


def _is_nothing(out: Powers, end: Fraction | None = None) -> Verification:
    """Every coefficient (of the powers below ``end``) is 0."""
    found = [PASSED]
    for (e, _), row in sorted(out.items()):
        if end is not None and e >= end:
            continue
        kept = [scaled(front, c) for front, c in row.items() if c]
        if len(kept) == 1 and rational_value(kept[0]) is not None:
            return Verification(VStatus.FAILED, f"the power {e} does not cancel")
        if kept:
            found.append(equivalent(add(*kept), ZERO))
    return worst(found)


def applied(op: Operator, strands: Sequence[Strand]) -> Verification:
    """``L[y] = g`` for strands whose series cancel in themselves"""
    out: Powers = {}
    for s in strands:
        if s.series is None:
            for key, c in op.on(s):
                _put(out, key, s.front, c)
        else:
            for key, c in _remainder(op, s, s.series):
                _put(out, key, s.front, c)
    for s in op.right:
        _put(out, (s.power, s.logs), s.front, Fraction(-1))
    return _is_nothing(out)


def _remainder(
    op: Operator, s: Strand, t: Series
) -> Iterator[tuple[tuple[Fraction, int], Fraction]]:
    """``L`` of a series: finitely many powers, when the others are seen to cancel. With
    ``(\\ln u)^j`` the parts for ``\\ln u, (\\ln u)^2, …`` cancel one by one."""
    shifts = op.shifts
    for i in range(s.logs + 1):
        for e, c in _left_over([(d, q) for d, q in shifts if q], s, t):
            yield (e, s.logs - i), c * comb(s.logs, i)
        shifts = tuple((d, poly.derivative(q)) for d, q in shifts)


def _left_over(
    shifts: Sequence[tuple[int, Poly]], s: Strand, t: Series
) -> Iterator[tuple[Fraction, Fraction]]:
    """The powers of ``\\sum_s Q_s(e)\\,t(k)\\,u^{e+s}`` that do not cancel"""
    m = t.step
    ratio = ratio_of(t.term, t.k)
    if pole_from(ratio, t.first):
        raise UnsupportedError("a coefficient without a value")
    classes: dict[int, list[tuple[int, Poly]]] = {}
    for shift, q in shifts:
        classes.setdefault(shift % m, []).append((shift // m, q))
    for c, parts in sorted(classes.items()):
        last = max(j for j, _ in parts)
        first = min(j for j, _ in parts)
        # the coefficient of u^{mK + p + c}, for K = k + last
        total = Rational(())
        for j, q in parts:
            own = Rational(moved(q, s.power + m * (last - j), m))
            for i in range(last - j):
                own *= ratio.moved(i)
            total += own
        if total.top:
            raise _NotNothingError
        for big in range(t.first + first, t.first + last):
            v = Fraction(0)
            for j, q in parts:
                k = big - j
                if k >= t.first:
                    v += poly.value(q, m * k + s.power) * t.value(k)
            if v:
                yield m * big + s.power + c, v


class _NotNothingError(Exception):
    """The terms of a series do not cancel."""


# -- an answer with all its terms ------------------------------------------------------------------
@dataclass(frozen=True)
class Claim:
    """``y = …`` as strands about a place, with the power from which on nothing is said"""

    name: str
    at: Expr
    formula: Expr
    strands: tuple[Strand, ...]
    end: Fraction | None
    constants: tuple[Sym, ...]
    log: bool = False
    """The terms that are left out are ``O(x^6\\ln x)``."""

    def direction(self, c: Sym | None) -> tuple[Strand, ...]:
        """The part with the constant ``c``, or the one without constants. The constants must
        be factors."""
        out = []
        for s in self.strands:
            own = [k for k in self.constants if not s.front.free_of(k)]
            if len(own) > 1:
                raise UnsupportedError("a product of constants")
            if (own[0] if own else None) != c:
                continue
            if c is None:
                out.append(s)
                continue
            front = substitute(s.front, {c: ONE})
            line = equivalent(s.front, mul(c, front))
            if line.status not in {VStatus.PASSED, VStatus.NUMERIC}:
                raise UnsupportedError("a constant that is no factor")
            out.append(replace(s, front=front))
        return tuple(out)


def claim_of(ode: Ode, said: Expr, at: Expr | None = None) -> Claim:
    """The answer ``y = …`` read about its place"""
    if not isinstance(said, Eq) or said.lhs not in ode.functions:
        raise UnsupportedError("an answer of another form")
    assert isinstance(said.lhs, Apply)
    formula, order = without_order(said.rhs)
    at = centre_of(said.rhs, ode.x) if at is None else at
    reader, end, log = Reader(ode.x, at), None, False
    if order is not None:
        (last,) = reader.strands(order)
        if last.front != ONE or last.logs > 1 or last.series is not None:
            raise UnsupportedError("an order of another form")
        end, log = last.power, last.logs > 0
    known = {ode.x, *ode.letters}
    constants = tuple(sorted(free_letters(formula) - known, key=lambda s: s.name))
    strands = reader.strands(formula)
    if end is not None and any(s.series is None and s.power >= end for s in strands):
        raise UnsupportedError("a term behind the order")
    return Claim(said.lhs.fn, at, formula, strands, end, constants, log)


def solves_as_series(ode: Ode, said: Expr, conditions: Sequence[Expr] = ()) -> Verification:
    """The series solves the equation: a proof for all its terms, or for the first ones."""
    found = []
    conditions = conditions_of(conditions)
    for values in numbers_for(ode, conditions):
        own, where = at_values(ode, values), tuple(at_letters(c, values) for c in conditions)
        found.append(_solves(own, at_letters(said, values), where))
    status = worst(found)
    if len(found) > 1 and status.status is VStatus.PASSED:
        return Verification(VStatus.NUMERIC, f"{len(found)} values of the letters")
    return status


def numbers_for(ode: Ode, conditions: Sequence[Expr]) -> list[dict[Sym, Fraction]]:
    """Numbers for the letters of the equation, for which its conditions hold."""
    if not ode.letters:
        return [{}]
    rng = _random(e for eq in ode.equations for e in eq.children())
    known = {*ode.letters}
    where = tuple(c for c in (*ode.conditions, *conditions) if free_letters(c) <= known)
    out: list[dict[Sym, Fraction]] = []
    for _ in range(TRIES):
        point = {s: draw(rng, s) for s in ode.letters}
        if conditions_hold(where, point):
            out.append(point)
            if len(out) == DRAWS:
                return out
    raise UnsupportedError("conditions on the letters that hold nowhere")


def _random(said: Iterable[Expr]) -> random.Random:
    return random.Random(seed_for(add(*said), ZERO))


def at_values(ode: Ode, values: dict[Sym, Fraction]) -> Ode:
    if not values:
        return ode
    equations = tuple(
        Eq(at_letters(eq.lhs, values), at_letters(eq.rhs, values)) for eq in ode.equations
    )
    given = tuple(
        replace(g, at=at_letters(g.at, values), value=at_letters(g.value, values))
        for g in ode.given
    )
    conditions = tuple(at_letters(c, values) for c in ode.conditions)
    return replace(ode, equations=equations, given=given, conditions=conditions)


def _solves(ode: Ode, said: Expr, conditions: Sequence[Expr]) -> Verification:
    if len(ode.names) > 1:
        assert isinstance(said, And)
        return first_terms(ode, [claim_of(ode, e) for e in said.items], conditions)
    claim = claim_of(ode, said)
    if claim.end is None:
        return _solves_exactly(ode, claim, conditions)
    if _is_singular(ode, claim.at):
        found = _solves_about(ode, claim, conditions)
    else:
        found = first_terms(ode, [claim], conditions)
    if found.status is VStatus.FAILED or not any(s.series for s in claim.strands):
        return found
    op = operator_of(ode, claim.at)
    whole = replace(op, right=())
    checks = [found]
    for c in claim.constants:  # what is written with all its terms has them right
        own = claim.direction(c)
        if any(s.logs for s in own):  # the factor of the logarithm is a solution too
            own = tuple(replace(s, logs=s.logs - 1) for s in own if s.logs)
        if any(s.series for s in own):
            checks += [_applied(whole, own), converges(ode.x, claim.at, own, conditions, False)]
    return worst(checks)


def _is_singular(ode: Ode, at: Expr) -> bool:
    """A linear equation where the factor of the highest derivative is 0 at the place"""
    try:
        return not operator_of(ode, at).is_ordinary
    except UnsupportedError:
        return False


def _applied(op: Operator, strands: Sequence[Strand]) -> Verification:
    try:
        return applied(op, strands)
    except _NotNothingError:
        return Verification(VStatus.FAILED, "the terms of a series do not cancel")


def solves_near(ode: Ode, said: Expr) -> Verification:
    """One solution of a linear equation without a right side, next to its place: all terms, or
    the first ones"""
    claim = claim_of(ode, said, ZERO)
    op = operator_of(ode, claim.at)
    if claim.constants or op.right:
        raise UnsupportedError("not one solution")
    if not any(rational_value(s.front) for s in claim.strands):
        return Verification(VStatus.FAILED, "the solution 0")
    return _applied(op, claim.strands) if claim.end is None else begins_right(op, claim)


def _solves_exactly(ode: Ode, claim: Claim, conditions: Sequence[Expr]) -> Verification:
    op = operator_of(ode, claim.at)
    checks = [_applied(op, claim.direction(None))]
    checks += [_applied(replace(op, right=()), claim.direction(c)) for c in claim.constants]
    checks.append(converges(ode.x, claim.at, claim.strands, conditions))
    return worst(checks)


# -- where a series converges ----------------------------------------------------------------------
def converges(
    x: Sym, at: Expr, strands: Sequence[Strand], conditions: Sequence[Expr], largest: bool = True
) -> Verification:
    """The conditions on ``x`` say where all the series converge (and, for ``largest``, they
    leave nothing out), and ``x > a`` for other powers than whole ones."""
    side = any(s.logs or s.power.denominator > 1 or s.power < 0 for s in strands)
    bounds = [b for s in strands if s.series is not None and (b := _bound(s.series)) is not None]
    where = tuple(c for c in conditions if not c.free_of(x))
    if not all(isinstance(c, (Lt, Le, Gt, Ge, And)) for c in where):
        raise UnsupportedError("conditions of another form")
    centre = real_value(at, {})
    if centre is None:
        raise UnsupportedError("a place that is no number")
    middle = Fraction(str(mpmath.nstr(centre, 30)))
    reach = min(bounds, default=None)
    ends = [Fraction(1, 10**6), Fraction(1, 3), Fraction(5, 2), Fraction(100)]
    if reach is not None:
        ends = [reach * f for f in (Fraction(1, 10**6), Fraction(1, 2), 1 - Fraction(1, 10**9))]
    outside = [] if reach is None else [reach * f for f in (1 + Fraction(1, 10**9), Fraction(3))]
    for r in outside:
        for sign in (1, -1):
            if conditions_hold(where, {x: middle + sign * r}):
                return Verification(VStatus.FAILED, "a place where the series diverges")
    if side and any(conditions_hold(where, {x: middle - r}) for r in (*ends, *outside)):
        return Verification(VStatus.FAILED, "a place without a value")
    if largest:
        for r in ends:
            for sign in (1,) if side else (1, -1):
                if not conditions_hold(where, {x: middle + sign * r}):
                    return Verification(VStatus.FAILED, "the series converges at other places too")
    return Verification(VStatus.PASSED, "the ratio of neighbouring terms")


def _bound(t: Series) -> Fraction | None:
    """The radius of convergence, rounded, or ``None`` for all numbers."""
    limit = limit_of(ratio_of(t.term, t.k))
    if limit is None:
        raise UnsupportedError("a series that converges nowhere")
    if not limit:
        return None
    with mpmath.workdps(40):
        r = mpmath.root(mpmath.mpf(limit.denominator) / limit.numerator, t.step)
        near = Fraction(str(mpmath.nstr(r, 36)))
    exact = near.limit_denominator(10**9)
    return exact if exact**t.step * limit == 1 else near


# -- first terms where every value starts a solution -----------------------------------------------
def first_terms(ode: Ode, claims: Sequence[Claim], conditions: Sequence[Expr]) -> Verification:
    """The first terms agree with the equations solved for the highest derivatives."""
    if {c.name for c in claims} != {*ode.names} or len({c.at for c in claims}) != 1:
        raise UnsupportedError("an answer without all functions")
    constants = sorted({c for one in claims for c in one.constants}, key=lambda s: s.name)
    where = tuple(c for c in conditions if free_letters(c) <= {*constants})
    rng = _random(c.formula for c in claims)
    found: list[Verification] = []
    for _ in range(TRIES):
        point = {c: draw(rng, c) for c in constants}
        if not conditions_hold(where, point):
            continue
        found.append(_agree(ode, claims, point))
        if found[-1].status is VStatus.FAILED or len(found) == (DRAWS if constants else 1):
            break
    if not found:
        raise UnsupportedError("conditions on the constants that hold nowhere")
    status = worst(found)
    if constants and status.status is VStatus.PASSED:
        return Verification(VStatus.NUMERIC, f"{len(found)} values of the constants")
    return status


def _agree(ode: Ode, claims: Sequence[Claim], point: dict[Sym, Fraction]) -> Verification:
    """Both sides as far as the terms go, for numbers as constants"""
    motion, orders = motion_of(ode), dict(zip(ode.names, ode.orders, strict=True))
    ends = {}
    for c in claims:
        if c.end is None or c.end.denominator != 1 or c.end <= orders[c.name]:
            raise UnsupportedError("too few terms")
        ends[c.name] = int(c.end)
    checks = []
    try:
        reader = Expansion(ode.x, number_at(claims[0].at), max(ends.values()))
        for c in claims:
            own = _known(c, point, ends[c.name])
            for k in range(orders[c.name] + 1):
                reader.put(jet(c.name, k), own)
                own = slope_of(own)
        rates = dict(zip(motion.letters, motion.rates, strict=True))
        for name, n in orders.items():
            right, end = reader.of(rates[jet(name, n - 1)]), ends[name] - n
            if not right.is_nothing and right.v < 0:
                raise NoSeriesError("undefined")
            if not right.is_nothing and right.end < end:
                raise UnsupportedError("a right side that is known to fewer terms")
            left = reader.known[jet(name, n)]
            gaps = [left.at(k) - right.at(k) for k in range(end)]
            wrong = any(not g.is_nothing and g.sign() for g in gaps)
            status = VStatus.FAILED if wrong else VStatus.PASSED
            checks.append(Verification(status, f"{end} coefficients"))
    except NoSeriesError:
        raise
    except (UndecidedError, TooShortError, UnsupportedError, OtherError):
        return _agree_nearby(ode, claims, point)
    return worst(checks)


def number_at(at: Expr) -> Num:
    """The place as an exact number"""
    found = constant_value(at)
    if found is None or found[0]:
        raise UnsupportedError("a place that is no number")
    return found[1]


def _known(claim: Claim, point: dict[Sym, Fraction], end: int) -> Local:
    """The terms of a claim below the power ``end``"""
    return known_terms(claim.strands, point, end)


def known_terms(strands: Sequence[Strand], point: dict[Sym, Fraction], end: int) -> Local:
    """The terms below the power ``end``, with numbers for letters"""
    rows: list[Num] = [of(0)] * end
    for s in strands:
        for one in s.upto(Fraction(end)):
            if one.logs or one.power < 0 or one.power.denominator != 1:
                raise NoSeriesError("not-smooth")
            found = constant_value(at_letters(one.front, point))
            if found is None or found[0]:
                raise UnsupportedError("a coefficient that is no number")
            if one.power < end:
                rows[int(one.power)] += found[1]
    return _from(rows)


def _from(rows: Sequence[Num]) -> Local:
    first = next((k for k, c in enumerate(rows) if not c.is_nothing and c.sign()), len(rows))
    return Local(first, tuple(rows[first:]))


def slope_of(a: Local) -> Local:
    """The derivative, which is known to one term less"""
    return _from([a.at(k).scaled(Fraction(k)) for k in range(1, a.end)])


def _agree_nearby(ode: Ode, claims: Sequence[Claim], point: dict[Sym, Fraction]) -> Verification:
    """The gap between the sides goes to 0 like the first power that is not known. Only used
    where the right side is a sum of powers near the place."""
    motion, orders = motion_of(ode), dict(zip(ode.names, ode.orders, strict=True))
    rates = dict(zip(motion.letters, motion.rates, strict=True))
    checks = []
    with mpmath.workdps(120):
        centre = real_value(claims[0].at, {})
        if centre is None:
            raise UnsupportedError("a place that is no number")
        gaps: dict[str, list[mpmath.mpf]] = {name: [] for name in orders}
        for h in (*TINY, *(-h for h in TINY)):
            env = {ode.x: centre + h}
            for c in claims:
                e = at_letters(c.formula, point)
                for k in range(orders[c.name] + 1):
                    v = real_value(e, {ode.x: centre + h})
                    if v is None:
                        raise UnsupportedError("a formula without a value near the place")
                    env[jet(c.name, k)] = v
                    e = derivative(e, ode.x)
            for name, n in orders.items():
                v = real_value(rates[jet(name, n - 1)], env)
                if v is None:
                    raise NoSeriesError("undefined")
                gaps[name].append(abs(env[jet(name, n)] - v))
        for c in claims:
            assert c.end is not None
            wanted = int(c.end) - orders[c.name]
            small = all(
                g <= abs(h) ** (wanted - mpmath.mpf(1) / 4)
                for g, h in zip(gaps[c.name], (*TINY, *TINY), strict=True)
            )
            status = VStatus.NUMERIC if small else VStatus.FAILED
            checks.append(Verification(status, f"the gap near the place, power {wanted}"))
    return worst(checks)


# -- first terms about a singular place ------------------------------------------------------------
def _solves_about(ode: Ode, claim: Claim, conditions: Sequence[Expr]) -> Verification:
    """The first terms next to a place where the factor of ``y^{(n)}`` is 0"""
    side = converges(ode.x, claim.at, claim.strands, conditions, largest=False)
    return worst([begins_right(operator_of(ode, claim.at), claim), side])


def begins_right(op: Operator, claim: Claim) -> Verification:
    """Every power below the end cancels. When a term ``x^e\\ln x`` with the first power that
    is left out exists, the order must say so."""
    end = claim.end
    assert end is not None
    shift, q = op.lowest
    if not op.is_regular:
        raise UnsupportedError("a place that is not regular")
    if _largest_root(q) >= end:
        raise UnsupportedError("too few terms")
    found = _is_nothing(_sum_of(op, claim.strands, end), end + shift)
    if claim.log or op.right:
        return found
    # a series is written with all its terms, also with the ones from the end on
    whole = [s for s in claim.strands if s.series is not None]
    parts = [s for s in claim.strands if s.series is None and s.power < end]
    beyond = _sum_of(op, [*parts, *(t for s in whole for t in s.upto(end + TINY_STEP))])
    hidden = {k: row for k, row in beyond.items() if k[0] == end + shift and k[1]}
    if _is_nothing(hidden).status not in {VStatus.PASSED, VStatus.NUMERIC}:
        return Verification(VStatus.FAILED, "a term with a logarithm is left out")
    return found


def _sum_of(op: Operator, strands: Iterable[Strand], end: Fraction | None = None) -> Powers:
    """``L[y] - g`` for the terms below the power ``end``"""
    out: Powers = {}
    for s in strands:
        for one in (s,) if end is None else s.upto(end):
            for key, c in op.on(one):
                _put(out, key, one.front, c)
    for s in op.right:
        _put(out, (s.power, s.logs), s.front, Fraction(-1))
    return out


def _largest_root(q: Poly) -> int:
    """A whole number that is not below any real root"""
    if len(q) < 2:
        return -(10**6)
    bound = ceil(1 + max(abs(c / q[-1]) for c in q[:-1]))
    while bound > -(10**4) and poly.count_real_roots(q, Fraction(bound - 1), None) == 0:
        bound -= 1
    return bound


# -- the given values ------------------------------------------------------------------------------
def fits_as_series(ode: Ode, said: Expr) -> Verification:
    """The series has the given values, which are values at its place."""
    parts = said.items if isinstance(said, And) else (said,)
    claims = {c.name: c for c in (claim_of(ode, e) for e in parts)}
    if not ode.given:
        return Verification(VStatus.PASSED, "no values are given")
    checks = []
    for g in ode.given:
        claim = claims[g.name]
        if claim.at != g.at and equivalent(claim.at, g.at).status is not VStatus.PASSED:
            raise UnsupportedError("a value at another place")
        if claim.end is not None and claim.end <= g.order:
            raise UnsupportedError("too few terms")
        checks.append(equivalent(_value_at(claim, g), g.value))
    return worst(checks)


def _value_at(claim: Claim, g: Given) -> Expr:
    """``y^{(k)}(a) = k!\\,c_k``"""
    parts = []
    for s in claim.strands:
        for one in s.upto(Fraction(g.order + 1)):
            if one.logs or one.power < 0 or one.power.denominator != 1:
                raise UnsupportedError("a series without a value at its place")
            if one.power == g.order:
                parts.append(scaled(one.front, Fraction(factorial(g.order))))
    return add(*parts) if parts else ZERO


# -- no solution is missing ------------------------------------------------------------------------
def complete_as_series(ode: Ode, said: Expr, conditions: Sequence[Expr] = ()) -> Verification:
    """The series are all solutions, or the only one with the given values."""
    found = []
    for values in numbers_for(ode, conditions_of(conditions)):
        own = at_values(ode, values)
        found.append(_complete(own, at_letters(said, values)))
    return worst(found)


def _complete(ode: Ode, said: Expr) -> Verification:
    parts = said.items if isinstance(said, And) else (said,)
    claims = [claim_of(ode, e) for e in parts]
    constants = sorted({c for one in claims for c in one.constants}, key=lambda s: s.name)
    if ode.given and not constants:
        if len(claims) == 1 and _is_singular(ode, claims[0].at):
            return _only_bounded(ode, claims[0])
        return _only_one(ode, claims, constants)
    if ode.given:
        return _some_values(ode, claims, constants)
    if len(claims) > 1:
        return _every_value(ode, claims, constants)
    ((claim,), n) = (claims, ode.order)
    if len(constants) != n:
        return Verification(VStatus.FAILED, f"{len(constants)} constants for order {n}")
    try:
        op = operator_of(ode, claim.at)
    except UnsupportedError:
        return _every_value(ode, claims, constants)
    if not op.is_regular:
        raise UnsupportedError("a place that is not regular")
    end = claim.end
    last = _largest_root(op.lowest[1])
    if end is None:
        end = Fraction(last + 1)
    elif end <= last:
        raise UnsupportedError("too few terms")
    rows = [_row(claim.direction(c), end) for c in constants]
    if _rank(rows) < n:
        return Verification(VStatus.FAILED, "solutions that depend on each other")
    return Verification(VStatus.PASSED, f"{n} independent solutions")


def _only_one(ode: Ode, claims: Sequence[Claim], constants: Sequence[Sym]) -> Verification:
    """All values at a place where the equations have a power series are given."""
    wanted = {(name, k) for name, n in zip(ode.names, ode.orders, strict=True) for k in range(n)}
    if {(g.name, g.order) for g in ode.given} != wanted or constants:
        raise UnsupportedError("values that do not fix the solution")
    if len({g.at for g in ode.given}) != 1 or len(ode.given) != len(wanted):
        raise UnsupportedError("values at several places")
    _has_series(ode, claims)
    return UNIQUE


def _only_bounded(ode: Ode, claim: Claim) -> Verification:
    """The values at a singular place of an equation of order 2. With the first powers ``n``, a
    whole number, and ``r < 0`` or ``r = n``, a solution with a finite value of ``y^{(n)}`` is a
    multiple of the one that begins with ``u^n``: ``u^r`` and ``u^n\\ln u`` have none."""
    op = operator_of(ode, claim.at)
    q, places = op.lowest[1], {g.at for g in ode.given}
    if any(equivalent(claim.at, a).status is not VStatus.PASSED for a in places):
        raise UnsupportedError("a value at another place")
    roots = [r for r in poly.rational_roots(q) or () for _ in range(_times_of(q, r))]
    if ode.order != 2 or not op.is_regular or len(roots) != 2 or op.right:
        raise UnsupportedError("a place of another kind")
    low, high = min(roots), max(roots)
    fine = high.denominator == 1 and high >= 0 and (low < 0 or low == high)
    if not fine or int(high) not in {g.order for g in ode.given}:
        raise UnsupportedError("values that do not fix the solution")
    return UNIQUE


def _times_of(q: Poly, r: Fraction) -> int:
    """How often a number is a root"""
    n = 0
    while len(q) > 1 and not poly.value(q, r):
        q, n = poly.derivative(q), n + 1
    return n


def _some_values(ode: Ode, claims: Sequence[Claim], constants: Sequence[Sym]) -> Verification:
    """Some of the values at an ordinary place of a linear equation are given: the solutions
    with these values have one constant for each of the others."""
    if len(claims) > 1 or len({g.at for g in ode.given}) != 1:
        raise UnsupportedError("values at several places")
    (claim,) = claims
    orders, n = {g.order for g in ode.given}, ode.order
    if len(orders) != len(ode.given) or max(orders) >= n:
        raise UnsupportedError("values of another kind")
    if equivalent(claim.at, ode.given[0].at).status is not VStatus.PASSED:
        raise UnsupportedError("a value at another place")
    try:
        op = operator_of(ode, claim.at)
    except UnsupportedError:
        return _every_value(ode, claims, constants)
    if not op.is_ordinary:
        raise UnsupportedError("a place that is singular")
    if len(constants) != n - len(orders):
        return Verification(VStatus.FAILED, f"{len(constants)} constants")
    rows = [_row(claim.direction(c), claim.end or Fraction(n)) for c in constants]
    if _rank(rows) < len(constants):
        return Verification(VStatus.FAILED, "solutions that depend on each other")
    return Verification(VStatus.PASSED, "one solution for each of the other values")


def _every_value(ode: Ode, claims: Sequence[Claim], constants: Sequence[Sym]) -> Verification:
    """The constants are the values at the place that are not given: ``y = C + \\ldots``, ``y' =
    C_2 + \\ldots``"""
    seen, given = [], {(g.name, g.order) for g in ode.given}
    for c in claims:
        n = dict(zip(ode.names, ode.orders, strict=True))[c.name]
        for k in range(n):
            if (c.name, k) in given:
                continue
            value = _value_at(c, Given(c.name, k, c.at, ZERO))
            own = [s for s in constants if _is_times(value, s)]
            if len(own) != 1:
                raise UnsupportedError("values that are no constants")
            seen.append(own[0])
    if sorted(s.name for s in seen) != [c.name for c in constants]:
        return Verification(VStatus.FAILED, "values that depend on each other")
    return Verification(VStatus.PASSED, "every value at the place")


def _is_times(value: Expr, c: Sym) -> bool:
    """``C`` and ``2C``, but not ``C^2`` and 0"""
    nothing: dict[Expr, Expr] = dict.fromkeys(free_letters(value) - {c}, ZERO)
    one = substitute(value, {c: ONE, **nothing})
    alike = equivalent(value, mul(c, one)).status in {VStatus.PASSED, VStatus.NUMERIC}
    return alike and equivalent(one, ZERO).status is VStatus.FAILED


def _has_series(ode: Ode, claims: Sequence[Claim]) -> None:
    """The right sides of ``y^{(n)} = F(x, y, …)`` have a power series at the place, so
    that one solution belongs to the values there. More terms are used when the first ones
    are all 0."""
    size = max(ode.orders) + 2
    ends = [int(c.end) for c in claims if c.end is not None]
    for terms in (size, max(size, min(ends, default=2 * size))):
        try:
            return _have_series(ode, claims, terms)
        except TooShortError:
            continue
    raise UnsupportedError("too few terms")


def _have_series(ode: Ode, claims: Sequence[Claim], size: int) -> None:
    reader = Expansion(ode.x, number_at(claims[0].at), size)
    _rates_have_series(ode, reader, {c.name: _known(c, {}, size) for c in claims})


def _rates_have_series(ode: Ode, reader: Expansion, known: Mapping[str, Local]) -> None:
    motion, orders = motion_of(ode), dict(zip(ode.names, ode.orders, strict=True))
    for name, first in known.items():
        own = first
        for k in range(orders[name]):
            reader.put(jet(name, k), own)
            own = slope_of(own)
    for rate in motion.rates:
        found = reader.of(rate)
        if not found.is_nothing and found.v < 0:
            raise NoSeriesError("undefined")


def only_with_values(
    ode: Ode, formulas: Mapping[str, Expr], conditions: Sequence[Expr] = ()
) -> Verification:
    """These formulas are the only solution with the given values, which are all values at one
    place: the right sides have a power series there."""
    wanted = {(name, k) for name, n in zip(ode.names, ode.orders, strict=True) for k in range(n)}
    places = {g.at for g in ode.given}
    if {(g.name, g.order) for g in ode.given} != wanted or len(places) != 1:
        raise UnsupportedError("values that do not fix the solution")
    for values in numbers_for(ode, conditions_of(conditions)):
        own = at_values(ode, values)
        put = {name: at_letters(f, values) for name, f in formulas.items()}
        try:
            reader = Expansion(own.x, number_at(own.given[0].at), max(own.orders) + 6)
            _rates_have_series(own, reader, {name: reader.of(f) for name, f in put.items()})
        except (NoSeriesError, UndecidedError, TooShortError, OtherError) as unknown:
            raise UnsupportedError("right sides without a power series") from unknown
    return UNIQUE


def _row(strands: Sequence[Strand], end: Fraction) -> dict[tuple[Fraction, int], Fraction]:
    out: dict[tuple[Fraction, int], Fraction] = {}
    for s in strands:
        for one in s.upto(end):
            v = rational_value(one.front)
            if v is None:
                raise UnsupportedError("a coefficient that is not rational")
            key = (one.power, one.logs)
            out[key] = out.get(key, Fraction(0)) + v
    return {key: v for key, v in out.items() if v}


def _rank(rows: Sequence[Mapping[tuple[Fraction, int], Fraction]]) -> int:
    left, rank = [dict(r) for r in rows], 0
    while left:
        row = left.pop()
        if not row:
            continue
        rank += 1
        key = min(row)
        for other in left:
            if key in other:
                c = other[key] / row[key]
                for k, v in row.items():
                    other[k] = other.get(k, Fraction(0)) - c * v
                    if not other[k]:
                        del other[k]
    return rank


__all__ = [
    "Claim",
    "Operator",
    "applied",
    "at_values",
    "begins_right",
    "claim_of",
    "complete_as_series",
    "converges",
    "first_terms",
    "fits_as_series",
    "known_terms",
    "number_at",
    "numbers_for",
    "operator_of",
    "slope_of",
    "solves_as_series",
    "solves_near",
]
