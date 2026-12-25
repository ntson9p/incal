r"""Two linear differential equations for two functions: the check of an answer ``x = f(t,
C_1, C_2)`` and ``y = g(t, C_1, C_2)`` (ADR-0020 §5, P5.12).

**It solves the system.** Both formulas and their derivatives are put into both equations,
and the sides must agree at random points (:func:`incal.verify.odes.agreement`).

**No solution is missing.** The solutions of a linear system form a family with ``d``
constants on an interval:

* When the two equations can be solved for the highest derivatives ``x^{(p)}`` and
  ``y^{(q)}``, ``d = p + q``: the values ``x, …, x^{(p-1)}, y, …, y^{(q-1)}`` at one place can
  be chosen freely, and they fix the solution (Picard and Lindelöf).
* Otherwise, with constant coefficients, the system is ``P(D)`` applied to ``(x, y)``, and
  ``d`` is the degree of ``\det P`` (Chrystal's theorem): ``x' + y' + 2x = 0, x' + y' - x - y =
  \sin t`` has one constant, not two.

The answer must have ``d`` constants, be linear in them, and the parts of the constants must
be independent. It must have real values wherever the equations have.

**Given values** are linear equations for the constants of the whole family, which say how
many of them stay. Contradictory equations mean that there is no solution. This needs that a
solution goes on in one way only between the places."""

from __future__ import annotations

import random
from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from typing import Final

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.build import add, frac, mul, num, sub
from incal.ir.nodes import And, Apply, Eq, Expr, Int, Sym
from incal.ir.subst import free_letters, substitute
from incal.verify.affine_rows import DIGITS, Row, echelon, is_impossible, row
from incal.verify.both_sides import BothSides
from incal.verify.check import SymbolicCheck, conditions_hold, equivalent, seed_for
from incal.verify.evaluate import Mpc
from incal.verify.intervals import UnsupportedError, derivative
from incal.verify.ode_intervals import Way, Ways, always, has_values_between, on_interval
from incal.verify.odes import (
    CLOSE,
    Given,
    Ode,
    agreement,
    draw,
    draws,
    in_letters,
    jet,
    real_value,
    sides,
    without_real_value,
    worst,
)
from incal.verify.open_integrals import as_letters, have_values, letters_for, open_integrals

FINE: Final = (VStatus.PASSED, VStatus.NUMERIC)
SAMPLES: Final = 3
"""Values of the letters of the equations."""
PLACES: Final = 6
TRIES: Final = 80

type Place = tuple[str, int]
"""``x''`` as the name and the order."""
type Point = Mapping[Sym, Fraction]
type Env = Mapping[Sym, Mpc]


def _numbers(point: Point) -> dict[Sym, Mpc]:
    return {s: mpmath.mpf(q.numerator) / q.denominator for s, q in point.items()}


def _verdict(right: bool, method: str) -> Verification:
    return Verification(VStatus.PASSED if right else VStatus.FAILED, method)


# -- the answer ------------------------------------------------------------------------------------
@dataclass(frozen=True)
class Family:
    """A formula for each function, with the same constants in them."""

    ode: Ode
    formulas: tuple[Expr, ...]
    constants: tuple[Sym, ...]
    _rows: dict[str, list[Expr]] = field(default_factory=dict, compare=False, repr=False)

    def rate(self, name: str, order: int) -> Expr:
        """``f^{(k)}``"""
        found = self._rows.setdefault(name, [self.formulas[self.ode.names.index(name)]])
        while len(found) <= order:
            found.append(derivative(found[-1], self.ode.x))
        return found[order]

    def number(self, e: Expr) -> Expr:
        """``e`` with some number for each integral that stays in a formula. Another number is
        another choice of the constants."""
        found = letters_for(open_integrals(self.formulas, self.ode.x))
        rng = random.Random(repr(self.formulas))
        put: dict[Expr, Expr] = {n: num(draw(rng, s)) for n, s in found.items()}
        return substitute(e, put) if put else e

    def rows(self, orders: Sequence[int]) -> dict[Expr, Expr]:
        """The letters for ``x, x', …, y, y', …`` and what stands for them."""
        pairs = zip(self.ode.names, orders, strict=True)
        return {jet(n, k): self.rate(n, k) for n, top in pairs for k in range(top + 1)}

    def put(self, e: Expr) -> tuple[Expr, dict[Expr, Expr]]:
        """``e``, in letters, with the formulas in it, and those that were needed."""
        letters = set(e.free_symbols())
        used: dict[Expr, Expr] = {}
        for name in self.ode.names:
            k = 0
            left = {s for s in letters if s.name.startswith(f"{name}#")}
            while left:
                s = jet(name, k)
                if s in left:
                    left.remove(s)
                    used[s] = self.rate(name, k)
                k += 1
        return substitute(e, used), used


def family_of(ode: Ode, answer: Expr) -> Family:
    """The answer ``x = … \\text{ and } y = …``, in the order of the functions."""
    if not isinstance(answer, And) or len(answer.items) != len(ode.names):
        raise UnsupportedError("an answer of another form")
    formulas = []
    for function, item in zip(ode.functions, answer.items, strict=True):
        if not isinstance(item, Eq) or item.lhs != function:
            raise UnsupportedError("an answer without a formula for each function")
        if any(isinstance(n, Apply) and n in ode.functions for _, n in item.rhs.walk()):
            raise UnsupportedError("a formula with an unknown function in it")
        formulas.append(item.rhs)
    known = {ode.x, *ode.letters}
    letters = {s for f in formulas for s in free_letters(f)} - known
    return Family(ode, tuple(formulas), tuple(sorted(letters, key=_by_number)))


def _by_number(s: Sym) -> tuple[str, int, str]:
    name, _, number = s.name.partition("_")
    return (name, int(number) if number.isdigit() else 0, s.name)


# -- it solves the system --------------------------------------------------------------------------
def true_for(
    family: Family,
    eq: Eq,
    conditions: Sequence[Expr] = (),
    symbolic: SymbolicCheck | None = None,
) -> Verification:
    """The statement holds for every solution of the family, wherever its sides have values."""
    ode = family.ode
    (a, first), (b, second) = (family.put(in_letters(e, ode)) for e in (eq.lhs, eq.rhs))
    values = tuple({**first, **second}.values())
    found = [family.put(in_letters(c, ode))[0] for c in (*ode.conditions, *conditions)]
    letters = {ode.x, *ode.letters, *family.constants} | free_letters(a) | free_letters(b)
    known = tuple(c for c in found if free_letters(c) <= letters)
    a, b, *rest = as_letters((a, b, *values, *known), ode.x)
    return agreement(a, b, ode.x, rest[: len(values)], tuple(rest[len(values) :]), symbolic)


def solves_all(
    family: Family, conditions: Sequence[Expr] = (), symbolic: SymbolicCheck | None = None
) -> Verification:
    """Every equation holds for every value of the constants."""
    for f in family.formulas:
        nothing = without_real_value(f)
        if nothing is not None:
            return nothing
    found = [true_for(family, eq, conditions, symbolic) for eq in family.ode.equations]
    if open_integrals(family.formulas, family.ode.x):
        where = (*family.ode.conditions, *conditions)
        found.append(have_values(family.formulas, family.ode.x, where))
    return worst(found)


def fits_all(
    family: Family, given: Sequence[Given], symbolic: SymbolicCheck | None = None
) -> Verification:
    """The functions have the given values."""
    checks = [Verification(VStatus.PASSED, "no values are given")]
    for g in given:
        value = substitute(family.rate(g.name, g.order), {family.ode.x: g.at})
        checks.append(equivalent(value, g.value, symbolic, family.ode.conditions))
    return worst(checks)


# -- linear systems --------------------------------------------------------------------------------
@dataclass(frozen=True)
class Matrix:
    """``\\sum a_{ik} y_i^{(k)} + g = 0`` for each equation."""

    ode: Ode
    rows: tuple[Mapping[Place, Expr], ...]
    rest: tuple[Expr, ...]

    @property
    def lead(self) -> Expr:
        """The determinant of the factors of the highest derivatives."""
        (n, m), (p, q) = self.ode.names, self.ode.orders
        a, b = self.rows
        return sub(mul(a[n, p], b[m, q]), mul(a[m, q], b[n, p]))

    @property
    def is_constant(self) -> bool:
        return all(e.free_of(self.ode.x) for r in self.rows for e in r.values())

    def every(self) -> tuple[Expr, ...]:
        return (*(e for r in self.rows for e in r.values()), *self.rest)

    def degree(self, env: Env) -> int:
        """The degree of ``\\det P(r)``; -1 when it is 0 for every ``r``."""
        n, m = self.ode.names
        a, b = ([self._polynomial(r, name, env) for name in (n, m)] for r in self.rows)
        found = _minus(_times(a[0], b[1]), _times(a[1], b[0]))
        size = max((abs(v) for p in (*a, *b) for v in p), default=mpmath.mpf(1))
        kept = [k for k, v in enumerate(found) if abs(v) > CLOSE * max(1, size) ** 2]
        return max(kept, default=-1)

    def _polynomial(self, r: Mapping[Place, Expr], name: str, env: Env) -> list[Mpc]:
        top = self.ode.orders[self.ode.names.index(name)]
        values = [real_value(r[name, k], env) for k in range(top + 1)]
        known = [v for v in values if v is not None]
        if len(known) < len(values):
            raise UnsupportedError("a factor without a real value")
        return known


def _times(p: Sequence[Mpc], q: Sequence[Mpc]) -> list[Mpc]:
    out = [mpmath.mpf(0)] * (len(p) + len(q) - 1)
    for i, u in enumerate(p):
        for j, v in enumerate(q):
            out[i + j] += u * v
    return out


def _minus(p: Sequence[Mpc], q: Sequence[Mpc]) -> list[Mpc]:
    n = max(len(p), len(q))
    a, b = ([*r, *([mpmath.mpf(0)] * (n - len(r)))] for r in (p, q))
    return [u - v for u, v in zip(a, b, strict=True)]


def matrix_of(ode: Ode) -> Matrix:
    """The factors of the functions and their derivatives; the system must be linear."""
    if len(ode.names) != 2 or len(ode.equations) != 2:
        raise UnsupportedError("a system of another size")
    places = [(n, k) for n, top in zip(ode.names, ode.orders, strict=True) for k in range(top + 1)]
    letters = [jet(*place) for place in places]
    nothing: dict[Expr, Expr] = dict.fromkeys(letters, Int(0))
    rows, rest = [], []
    for lhs, rhs in sides(ode):
        gap = sub(lhs, rhs)
        factors = {p: substitute(derivative(gap, jet(*p)), nothing) for p in places}
        last = substitute(gap, nothing)
        line = add(last, *(mul(factors[p], jet(*p)) for p in places))
        if equivalent(gap, line).status not in FINE:
            raise UnsupportedError("a system that is not linear")
        rows.append(factors)
        rest.append(last)
    return Matrix(ode, tuple(rows), tuple(rest))


# -- no solution is missing ------------------------------------------------------------------------
def complete_family(family: Family, conditions: Sequence[Expr] = ()) -> Verification:
    """The family, which solves the system, has every solution of it."""
    ode = family.ode
    m = matrix_of(ode)
    own = (*ode.conditions, *conditions)
    if any(not c.free_of(f) for c in own for f in ode.functions):
        raise UnsupportedError("a condition on a function")
    rng = random.Random(repr(ode.equations))
    size = 0
    with mpmath.workdps(DIGITS):
        for point in _letters(ode, family, own):
            places = tuple(_places(m, point, own, rng))
            found = _dimension(m, places)
            if found < 0:
                return _verdict(False, "one of the functions can be chosen freely")
            if len(family.constants) != found:
                return _verdict(
                    False, f"{len(family.constants)} constants, but {found} are free in the system"
                )
            wrong = _is_missing(family, places)
            if wrong is not None:
                return wrong
            size = found
    return _verdict(True, f"{size} independent solutions of a linear system")


def _dimension(m: Matrix, places: Sequence[Env]) -> int:
    lead = [real_value(m.lead, env) for env in places]
    known = [v for v in lead if v is not None]
    if len(known) == len(lead) and all(abs(v) > CLOSE for v in known):
        return sum(m.ode.orders)
    if any(abs(v) > CLOSE for v in known) or not m.is_constant:
        raise UnsupportedError("a system that cannot be solved for its highest derivatives")
    return m.degree(places[0])


def _is_missing(family: Family, places: Sequence[Env]) -> Verification | None:
    """The parts of the constants are independent wherever the equations have values."""
    d = len(family.constants)
    for env in places:
        rows = []
        for name, top in zip(family.ode.names, family.ode.orders, strict=True):
            for k in range(max(top, d)):
                found = row(family.number(family.rate(name, k)), family.constants, env)
                if found is None:
                    at = mpmath.nstr(env[family.ode.x], 6)
                    return _verdict(False, f"the answer has no real values at {at}")
                rows.append(found[:-1])
        if d and _rank(rows) != d:
            return _verdict(False, "the parts of the constants are not independent")
    return None


def _rank(rows: Sequence[Row]) -> int:
    """The number of independent rows. A column can have large numbers only, ``e^{40}``."""
    sizes = [max(abs(v) for v in col) for col in zip(*rows, strict=True)]
    if not all(sizes):
        return 0
    scaled = [[v / s for v, s in zip(r, sizes, strict=True)] + [mpmath.mpf(0)] for r in rows]
    return len(echelon(scaled))


def _places(
    m: Matrix, letters: Point, conditions: Sequence[Expr], rng: random.Random
) -> Iterator[Env]:
    """Some places at which the equations have values and the conditions hold."""
    x = m.ode.x
    own = tuple(c for c in conditions if free_letters(c) <= {x, *letters})
    parts = [e for e in m.every() if free_letters(e)]
    seen, both = 0, BothSides((), (x,))
    for _ in range(TRIES):
        if seen >= PLACES and both.is_enough():
            return
        point = {**letters, x: draw(rng, x, rng.choice((1, 1, 2)))}
        env = _numbers(point)
        if seen >= PLACES and not both.is_new(env):
            continue
        if any(real_value(e, env) is None for e in parts):
            continue
        if own and not conditions_hold(own, point):
            continue
        yield env
        seen += 1
        both.add(env)
    if seen < PLACES:
        raise UnsupportedError("too few places at which the equations have values")


def _letters(ode: Ode, family: Family, conditions: Sequence[Expr], *more: Expr) -> Iterator[Point]:
    """Some values of the letters for which the conditions hold."""
    letters = {*ode.letters, *(s for e in more for s in free_letters(e))}
    letters -= {ode.x, *family.constants}
    if not letters:
        yield {}
        return
    own = tuple(c for c in conditions if free_letters(c) <= letters)
    a, b = family.formulas[0], family.formulas[-1]
    seen = 0
    for point in draws(a, b, seed_for(a, b), *more, *own, *letters):
        if own and not conditions_hold(own, point):
            continue
        yield {s: q for s, q in point.items() if s in letters}
        seen += 1
        if seen == SAMPLES:
            return
    raise UnsupportedError("conditions that no numbers were found for")


# -- given values ----------------------------------------------------------------------------------
def value_gaps(family: Family, given: Sequence[Given]) -> list[Expr]:
    """What the given values say about the constants: ``C_1 + C_2 - 1``."""
    x = family.ode.x
    return [sub(substitute(family.rate(g.name, g.order), {x: g.at}), g.value) for g in given]


def complete_with_given(
    general: Family,
    given: Sequence[Given],
    answer: Family | None,
    conditions: Sequence[Expr] = (),
) -> Verification:
    """``answer`` has all solutions with the given values, or there are none when it is
    None. ``general`` is the whole family."""
    known = complete_family(general, conditions)
    if known.status is not VStatus.PASSED:
        return known
    ode = general.ode
    if not _goes_on(matrix_of(ode), [g.at for g in given]):
        raise UnsupportedError("solutions that can go on in several ways")
    gaps = value_gaps(general, given)
    stay = 0
    with mpmath.workdps(DIGITS):
        for point in _letters(ode, general, (*ode.conditions, *conditions), *gaps):
            env = _numbers(point)
            rows = [r for gap in gaps if (r := row(gap, general.constants, env)) is not None]
            if len(rows) < len(gaps):
                raise UnsupportedError("a value of the solutions that does not exist")
            if is_impossible(rows):
                if answer is not None:
                    return _verdict(False, "no solution has the given values")
                continue
            if answer is None:
                return _verdict(False, "a solution has the given values")
            stay = len(general.constants) - len(echelon(rows))
            if len(answer.constants) != stay:
                return _verdict(False, f"the values leave {stay} constants")
            if stay and _free(answer, env) != stay:
                return _verdict(False, "the parts of the constants are not independent")
    if answer is None:
        return _verdict(True, "the values contradict each other")
    return _verdict(True, f"the values leave {stay} constants of {len(general.constants)}")


def _free(family: Family, env: Env) -> int:
    """How many parts of the constants are independent."""
    rows: list[Row] = []
    first = family.formulas[0]
    for point in draws(first, Int(0), seed_for(first, Int(0)), family.ode.x):
        at = {**env, **_numbers({family.ode.x: point[family.ode.x]})}
        found = [row(family.number(f), family.constants, at) for f in family.formulas]
        rows += [r[:-1] for r in found if r is not None]
        if len(rows) >= len(family.formulas) * (len(family.constants) + PLACES):
            return _rank(rows)
    raise UnsupportedError("too few places at which the answer has values")


def _goes_on(m: Matrix, places: Sequence[Expr]) -> bool:
    """The factors and the right sides have values at the places and between them, and the
    system can be solved for its highest derivatives there."""
    parts = [*m.every()]
    if not m.lead.free_of(m.ode.x):
        parts.append(frac(Int(1), m.lead))
    return has_values_between(parts, m.ode.x, places)


# -- where the answer holds ------------------------------------------------------------------------
def needed_by_all(family: Family) -> Ways:
    """What must have a value: the formulas, their derivatives, and the sides of the
    equations with these."""
    rows = family.rows(family.ode.orders)
    pairs = tuple((substitute(a, rows), substitute(b, rows)) for a, b in sides(family.ode))
    shown = [as_letters(pair, family.ode.x) for pair in pairs]
    every = (*rows.values(), *(e for pair in pairs for e in pair))
    return (Way(every, tuple((a, b) for a, b in shown)),)


def holds_where(family: Family, given: Sequence[Given], conditions: Sequence[Expr]) -> Verification:
    """The places of the given values are in one interval on which the solution holds."""
    x = family.ode.x
    places = tuple(dict.fromkeys(g.at for g in given))
    if not places:
        return Verification(VStatus.PASSED, "no values are given")
    where = [c for c in conditions if not c.free_of(x)]
    ways = needed_by_all(family)
    formulas = [family.number(f) for f in family.formulas]
    if any({*e.free_symbols()} - {x} for e in (*formulas, *places, *where)):
        if len(places) > 1 and (where or not always(ways, x)):
            raise UnsupportedError("an interval with letters")
        return Verification(VStatus.PASSED, "one place, or formulas that always have a value")
    return on_interval(ways, x, places, where)


def without_values(family: Family) -> Family:
    """The same formulas for the question without given values."""
    return replace(family, ode=replace(family.ode, given=()))


__all__ = [
    "Family",
    "complete_family",
    "complete_with_given",
    "family_of",
    "fits_all",
    "holds_where",
    "matrix_of",
    "needed_by_all",
    "solves_all",
    "true_for",
    "value_gaps",
    "without_values",
]
