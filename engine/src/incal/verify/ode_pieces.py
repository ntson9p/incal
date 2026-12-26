r"""The check of an answer with step functions (ADR-0021 §6).

``y'' + 4y = u(t-1) + 3\delta(t-2)`` has a formula on each side between the places 0, 1 and 2.
An answer is right when

* between two places its formula solves the equation with the formula of the right side there;
* at every place ``y`` does not jump, and ``y'`` jumps by the weight of the impulse there
  (over the coefficient of ``y''``): for order ``n`` this is about ``y^{(n-1)}``;
* just before 0 it has the starting values. An impulse at 0 comes after them.

Exactly one function does all this. The check does not use transforms. Letters get random
values for which the conditions hold; everything else is exact."""

from __future__ import annotations

from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import pairwise
from typing import Final

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.build import add, frac, mul, neg, num, sub
from incal.ir.nodes import (
    And,
    Apply,
    Claim,
    Expr,
    Ge,
    Gt,
    Int,
    Le,
    Lt,
    Ne,
    Or,
    Piecewise,
    Sym,
)
from incal.ir.subst import free_letters, substitute
from incal.verify.check import conditions_hold, equivalent, seed_for
from incal.verify.evaluate import mp_value
from incal.verify.intervals import UnsupportedError, derivative
from incal.verify.odes import Given, Ode, affine_root, draws, in_letters, jet, worst

TESTS: Final = 3
"""The number of random values for the letters."""
DIGITS: Final = 40
_ZERO, _ONE = Int(0), Int(1)
_NEAR: Final = mpmath.mpf(10) ** -30
_SHOWN: Final = (VStatus.PASSED, VStatus.NUMERIC)


@dataclass(frozen=True)
class Place:
    """A place where a formula changes."""

    at: Expr
    value: mpmath.mpf


def solves_in_pieces(
    ode: Ode,
    formulas: Mapping[str, Expr],
    first: Mapping[str, tuple[Expr, ...]] | None,
    conditions: tuple[Expr, ...] = (),
) -> Verification:
    """``formulas`` solve ``ode`` for ``t > 0`` with the values ``first`` just before 0, or
    (without ``first``) with all the values at other places."""
    parts = [*(e for eq in ode.equations for e in (eq.lhs, eq.rhs)), *formulas.values()]
    parts += [v for values in (first or {}).values() for v in values]
    parts += [e for g in ode.given for e in (g.at, g.value)]
    found: list[Verification] = []
    for point in points_for(ode, parts, conditions):
        put: dict[Expr, Expr] = {s: num(q) for s, q in point.items()}
        found.append(_with_numbers(ode, formulas, first, put))
        if found[-1].status not in _SHOWN:
            return found[-1]
    if not found:
        return Verification(VStatus.UNKNOWN, "no values for the letters")
    return worst(found)


def points_for(
    ode: Ode, parts: Sequence[Expr], conditions: tuple[Expr, ...]
) -> Iterator[Mapping[Sym, Fraction]]:
    letters = {s for p in parts for s in free_letters(p)} - {ode.x}
    if not letters:
        yield {}
        return
    whole = add(*parts)
    seed, count = seed_for(whole, _ONE), 0
    for drawn in draws(whole, _ONE, seed, *conditions):
        point = {s: q for s, q in drawn.items() if s != ode.x}
        if not conditions_hold(conditions, point):
            continue
        yield point
        count += 1
        if count == TESTS:
            return


# -- one equation without letters ------------------------------------------------------------
def _with_numbers(
    ode: Ode,
    formulas: Mapping[str, Expr],
    first: Mapping[str, tuple[Expr, ...]] | None,
    put: Mapping[Expr, Expr],
) -> Verification:
    t = ode.x
    gaps = [
        sub(substitute(in_letters(eq.lhs, ode), put), substitute(in_letters(eq.rhs, ode), put))
        for eq in ode.equations
    ]
    answers = {name: substitute(f, put) for name, f in formulas.items()}
    places = places_of([*gaps, *answers.values()], t)
    found: list[Verification] = []
    slopes: list[dict[str, list[Expr]]] = []
    for low, high in pairwise([*places, None]):
        assert low is not None
        middle = middle_of(low, high)
        smooth = {name: on_piece(f, t, middle) for name, f in answers.items()}
        one = {
            name: derivatives(smooth[name], t, order)
            for name, order in zip(ode.names, ode.orders, strict=True)
        }
        slopes.append(one)
        jets: dict[Expr, Expr] = {
            jet(name, k): f for name, row in one.items() for k, f in enumerate(row)
        }
        inside = (Gt(t, low.at), *(() if high is None else (Lt(t, high.at),)))
        for gap in gaps:
            value = substitute(on_piece(gap, t, middle), jets)
            everywhere = _is_zero(value)  # most formulas make sense outside the interval, too
            found.append(everywhere if everywhere.status in _SHOWN else _is_zero(value, inside))
    for i, place in enumerate(places):
        right = at_place(slopes[i], t, place.at)
        if i:
            left = at_place(slopes[i - 1], t, place.at)
        elif first is not None:
            left = {n: [*(substitute(v, put) for v in first[n]), _ZERO] for n in ode.names}
        else:
            continue
        found += _jumps(ode, gaps, place, left, right)
    found += given_values(ode, places, slopes, put)
    bad = [v for v in found if v.status not in _SHOWN]
    if bad:
        return bad[0]
    status = VStatus.NUMERIC if any(v.status is VStatus.NUMERIC for v in found) else VStatus.PASSED
    return Verification(
        status, f"solves the equation on {len(places)} intervals, with the right jumps and values"
    )


def _is_zero(value: Expr, conditions: tuple[Expr, ...] = ()) -> Verification:
    return equivalent(value, _ZERO, conditions=conditions)


def derivatives(f: Expr, t: Sym, order: int) -> list[Expr]:
    out = [f]
    for _ in range(order):
        out.append(derivative(out[-1], t))
    return out


def at_place(slopes: Mapping[str, Sequence[Expr]], t: Sym, place: Expr) -> dict[str, list[Expr]]:
    return {name: [substitute(f, {t: place}) for f in row] for name, row in slopes.items()}


def middle_of(low: Place, high: Place | None) -> mpmath.mpf:
    with mpmath.workdps(DIGITS):
        return low.value + 1 if high is None else (low.value + high.value) / 2


# -- the places --------------------------------------------------------------------------------
def places_of(parts: Sequence[Expr], t: Sym) -> list[Place]:
    """0 and the positive places where something changes, in order."""
    found = [Place(_ZERO, mpmath.mpf(0))]
    for place, _ in _changes(parts, t):
        if place.value >= 0 and all(abs(place.value - x.value) > _NEAR for x in found):
            found.append(place)
    return sorted(found, key=lambda x: x.value)


@dataclass(frozen=True)
class Changes:
    """What is known about the places where the right sides change their rule."""

    some: bool = False
    early: bool = False
    """At 0 or before: a formula for ``t \\ge 0`` does not hold on the other side."""
    impulse: bool = False
    """There is an impulse at 0."""


def changes_of(parts: Sequence[Expr], t: Sym) -> Changes:
    """A place with letters is not before 0: that is a condition of the answer."""
    out = Changes()
    try:
        for place, name in _changes(parts, t):
            early = place.value <= _NEAR
            at_zero = name == "impulse" and abs(place.value) <= _NEAR
            out = Changes(True, out.early or early, out.impulse or at_zero)
    except UnsupportedError:
        return replace(out, some=True)
    return out


def _changes(parts: Sequence[Expr], t: Sym) -> Iterator[tuple[Place, str]]:
    for p in parts:
        for _, n in p.walk():
            if isinstance(n, Apply) and n.fn in {"step", "impulse", "abs"}:
                name, edges = n.fn, [n.args[0]]
            elif isinstance(n, Piecewise):
                name, edges = "cases", [e for _, c in n.pieces for e in _edges(c)]
            else:
                continue
            for u in edges:
                place = _root(u, t)
                if place is not None:
                    yield place, name


def _edges(c: Expr) -> list[Expr]:
    """The sides of the relations in a condition, as differences."""
    if isinstance(c, (And, Or)):
        return [e for x in c.items for e in _edges(x)]
    if isinstance(c, (Lt, Le, Gt, Ge)):
        return [sub(c.lhs, c.rhs)]
    if isinstance(c, Claim):  # otherwise
        return []
    if isinstance(c, Ne):
        return []
    raise UnsupportedError("a condition of another kind")


def _root(u: Expr, t: Sym) -> Place | None:
    """Where ``u`` is 0; None when ``u`` does not depend on ``t``."""
    if u.free_of(t):
        return None
    at = affine_root(u, t)
    if at is None:
        raise UnsupportedError("a switch at a place that is not linear")
    with mpmath.workdps(DIGITS):
        value = mp_value(at, {})
    if value is None or mpmath.im(value) != 0:
        raise UnsupportedError("a switch without a place")
    return Place(at, mpmath.re(value))


def on_piece(e: Expr, t: Sym, middle: mpmath.mpf) -> Expr:
    """``e`` with the values of step functions and pieces around ``middle``; an impulse is 0
    away from its place."""
    if isinstance(e, Apply) and e.fn == "impulse":
        return _ZERO
    if isinstance(e, Apply) and e.fn == "step":
        return _ONE if _number(e.args[0], t, middle) > 0 else _ZERO
    if isinstance(e, Apply) and e.fn == "abs" and not e.free_of(t):
        inner = on_piece(e.args[0], t, middle)
        return inner if _number(inner, t, middle) > 0 else neg(inner)
    if isinstance(e, Piecewise):
        for value, condition in e.pieces:
            if _holds(condition, t, middle):
                return on_piece(value, t, middle)
        raise UnsupportedError("a place without a value")
    children = e.children()
    new = tuple(on_piece(c, t, middle) for c in children)
    return e if new == children else e.rebuild(new)


def _number(e: Expr, t: Sym, middle: mpmath.mpf) -> mpmath.mpf:
    with mpmath.workdps(DIGITS):
        value = mp_value(e, {t: middle})
    if value is None or mpmath.im(value) != 0:
        raise UnsupportedError("a condition without a value")
    return mpmath.re(value)


def _holds(c: Expr, t: Sym, middle: mpmath.mpf) -> bool:
    if isinstance(c, And):
        return all(_holds(x, t, middle) for x in c.items)
    if isinstance(c, Or):
        return any(_holds(x, t, middle) for x in c.items)
    if isinstance(c, Claim):
        return c.kind == "otherwise"
    if isinstance(c, (Gt, Ge)):
        return bool(_number(sub(c.lhs, c.rhs), t, middle) > 0)
    if isinstance(c, (Lt, Le)):
        return bool(_number(sub(c.lhs, c.rhs), t, middle) < 0)
    if isinstance(c, Ne):
        return True
    raise UnsupportedError("a condition of another kind")


# -- jumps and values ------------------------------------------------------------------------
def _jumps(
    ode: Ode,
    gaps: Sequence[Expr],
    place: Place,
    left: Mapping[str, Sequence[Expr]],
    right: Mapping[str, Sequence[Expr]],
) -> Iterator[Verification]:
    """No jump below the order ``n - 1``; there the jumps belong to the impulses."""
    jumps: dict[str, Expr] = {}
    for name, order in zip(ode.names, ode.orders, strict=True):
        for k in range(order - 1):
            yield equivalent(right[name][k], left[name][k])
        jumps[name] = sub(right[name][order - 1], left[name][order - 1])
    for gap in gaps:
        parts = [weight_at(gap, ode.x, place)]
        for name, order in zip(ode.names, ode.orders, strict=True):
            front = derivative(_without_switches(gap), jet(name, order))
            if not front.free_of(ode.x):
                raise UnsupportedError("a coefficient that is not constant")
            if front != _ZERO:
                parts.append(mul(front, jumps[name]))
        yield _is_zero(add(*parts))


def _without_switches(e: Expr) -> Expr:
    if isinstance(e, Piecewise) or (isinstance(e, Apply) and e.fn in {"step", "impulse"}):
        return _ZERO
    children = e.children()
    new = tuple(_without_switches(c) for c in children)
    return e if new == children else e.rebuild(new)


def weight_at(gap: Expr, t: Sym, place: Place) -> Expr:
    """The weight of the impulses at this place: ``-3`` for ``… - 3\\delta(t - 2)``."""
    parts: list[Expr] = []
    for n in dict.fromkeys(n for _, n in gap.walk() if isinstance(n, Apply) and n.fn == "impulse"):
        at = _root(n.args[0], t)
        if at is None or abs(at.value - place.value) > mpmath.mpf(10) ** -30:
            continue
        if len(n.args) > 1:
            raise UnsupportedError("a derivative of an impulse")
        speed = derivative(n.args[0], t)
        fronts = []
        for side in (-1, 1):
            near = place.value + side * mpmath.mpf(10) ** -12
            on, off = (on_piece(substitute(gap, {n: x}), t, near) for x in (_ONE, _ZERO))
            fronts.append(substitute(sub(on, off), {t: place.at}))
        if equivalent(fronts[0], fronts[1]).status not in _SHOWN:
            raise UnsupportedError("an impulse at a jump")
        parts.append(frac(fronts[0], Apply("abs", (speed,))))
    return add(*parts) if parts else _ZERO


def given_values(
    ode: Ode,
    places: Sequence[Place],
    slopes: Sequence[Mapping[str, Sequence[Expr]]],
    put: Mapping[Expr, Expr],
) -> Iterator[Verification]:
    """The values at other places than 0; those at 0 are ``first``."""
    for g in ode.given:
        at, i = _interval_of(ode, g, places, put)
        if i is None:
            continue
        value = substitute(slopes[i][g.name][g.order], {ode.x: at})
        yield equivalent(value, substitute(g.value, put))


def _interval_of(
    ode: Ode, g: Given, places: Sequence[Place], put: Mapping[Expr, Expr]
) -> tuple[Expr, int | None]:
    """The interval with the place of a value; None for a value at 0."""
    at = substitute(g.at, put)
    with mpmath.workdps(DIGITS):
        value = mp_value(at, {})
    if value is None or mpmath.im(value) != 0:
        raise UnsupportedError("a place without a value")
    where = mpmath.re(value)
    if where == 0:
        return at, None
    if where < 0 and len(places) > 1:
        raise UnsupportedError("a value before 0")
    order = dict(zip(ode.names, ode.orders, strict=True))[g.name]
    near = any(abs(p.value - where) < mpmath.mpf(10) ** -30 for p in places)
    if g.order >= order - 1 and g.order and near:
        raise UnsupportedError("a value where the derivative can jump")
    return at, max((i for i, p in enumerate(places) if p.value <= where), default=0)


def values_fix_one(
    ode: Ode,
    general: Mapping[str, Expr],
    constants: Sequence[Sym],
    conditions: tuple[Expr, ...] = (),
) -> bool:
    """The values at other places than 0 are linear equations for the constants with exactly
    one solution: their determinant is not 0."""
    parts = [*general.values(), *(e for g in ode.given for e in (g.at, g.value))]
    seen = False
    for point in points_for(ode, parts, conditions):
        put: dict[Expr, Expr] = {s: num(q) for s, q in point.items() if s not in constants}
        formulas = {name: substitute(f, put) for name, f in general.items()}
        places = places_of(list(formulas.values()), ode.x)
        rows: list[list[mpmath.mpf]] = []
        for g in ode.given:
            at, i = _interval_of(ode, g, places, put)
            if i is None:
                continue
            high = places[i + 1] if i + 1 < len(places) else None
            f = on_piece(formulas[g.name], ode.x, middle_of(places[i], high))
            value = substitute(derivatives(f, ode.x, g.order)[-1], {ode.x: at})
            with mpmath.workdps(DIGITS):
                row = [mp_value(derivative(value, c), {}) for c in constants]
            if any(x is None for x in row):
                raise UnsupportedError("a value that is not linear in the constants")
            rows.append(row)
        if len(rows) != len(constants):
            return False
        with mpmath.workdps(DIGITS):
            size = mpmath.fprod(max(1, *(abs(x) for x in row)) for row in rows)
            if abs(mpmath.det(mpmath.matrix(rows))) < size * mpmath.mpf(10) ** -25:
                return False
        seen = True
    return seen


__all__ = [
    "DIGITS",
    "Changes",
    "Place",
    "at_place",
    "changes_of",
    "derivatives",
    "given_values",
    "middle_of",
    "on_piece",
    "places_of",
    "points_for",
    "solves_in_pieces",
    "values_fix_one",
    "weight_at",
]
