r"""Checks for the steps to a solution that is a series (P5.13).

The coefficients ``a_0, a_1, …`` are numbers here:

* *any* numbers for steps that say what the equation means for ``y = \sum a_k x^k``: both
  sides then have the same powers as the operator of :mod:`incal.verify.ode_series`;
* the numbers of a real *solution* for steps that work out coefficients: the free ones are
  random, or the given values, and the others follow from the operator.

A statement with an index ``k`` is looked at for the first :data:`MANY` numbers ``k``. Both
sides are polynomials in ``k`` times coefficients, so this leaves no room for an error; a
formula for all coefficients is proved again in the check of the answer."""

from __future__ import annotations

import random
from collections.abc import Callable, Iterable
from dataclasses import dataclass, field
from fractions import Fraction
from math import factorial, prod
from typing import Final

from incal.algebra import poly
from incal.core.steps import Step, Verification, VStatus
from incal.ir.nodes import And, Derivative, Eq, Expr, Int, Sum, Sym, Tuple
from incal.ir.normal import rational_value
from incal.ir.sequences import elements, is_element
from incal.ir.subst import free_letters, substitute
from incal.verify.check import equivalent, seed_for
from incal.verify.evaluate import exact_value
from incal.verify.intervals import UnsupportedError
from incal.verify.ode_linear_steps import LinearChecks
from incal.verify.ode_series import Operator, operator_of, solves_as_series
from incal.verify.odes import Ode, worst
from incal.verify.series_strands import Reader, Series, number, scaled

MANY: Final = 12
DRAWS: Final = 3
RIGHT: Final = Verification(VStatus.PASSED, f"the first {MANY} coefficients")
WRONG: Final = Verification(VStatus.FAILED, "another coefficient")

type Numbers = Callable[[int], Fraction]


@dataclass
class About:
    """The place, the letter of the coefficients, and what is known about them"""

    op: Operator
    at: Expr
    name: str
    r: Fraction = Fraction(0)
    known: dict[int, Fraction] = field(default_factory=dict)

    def right(self, power: Fraction) -> Fraction:
        out = Fraction(0)
        for s in self.op.right:
            v = rational_value(s.front)
            if v is None or s.logs or s.series is not None:
                raise UnsupportedError("a right side of another form")
            out += v if s.power == power else 0
        return out

    def gap(self, power: int, a: Numbers) -> Fraction:
        """The factor of ``u^{power+r}`` in ``L[y] - g``"""
        out = -self.right(power + self.r)
        for s, q in self.op.shifts:
            if power - s >= 0:
                out += poly.value(q, power - s + self.r) * a(power - s)
        return out

    def any_numbers(self, rng: random.Random) -> Numbers:
        found: dict[int, Fraction] = {}

        def a(k: int) -> Fraction:
            while len(found) <= k:
                found[len(found)] = _some(rng)
            return found[k]

        return a

    def solution(self, rng: random.Random) -> Numbers:
        """The coefficients of a solution"""
        found: list[Fraction] = []
        low, lead = self.op.lowest

        def a(k: int) -> Fraction:
            while len(found) <= k:
                i = len(found)
                c = poly.value(lead, i + self.r)
                rest = self.right(i + low + self.r)
                for s, q in self.op.shifts[1:]:
                    j = i + low - s
                    if j >= 0:
                        rest -= poly.value(q, j + self.r) * found[j]
                if c:
                    found.append(rest / c)
                elif rest:
                    raise UnsupportedError("no series with this first power")
                else:
                    found.append(self.known[i] if i in self.known else _some(rng))
            return found[k]

        return a


def _some(rng: random.Random) -> Fraction:
    return Fraction(rng.randint(1, 60), rng.randint(1, 7)) * rng.choice((1, -1))


def valued(e: Expr, a: Numbers, k: Sym | None = None, at: int = 0) -> Fraction:
    """The value for numbers as coefficients, and a number for the index"""
    if k is not None:
        e = substitute(e, {k: Int(at)})
    put: dict[Expr, Expr] = {}
    for one in elements(e):
        index = exact_value(one.args[0], {})
        if index is None or index.denominator != 1 or index < 0:
            raise UnsupportedError("a coefficient with another index")
        put[one] = number(a(int(index)))
    v = exact_value(substitute(e, put), {})
    if v is None:
        raise UnsupportedError("a statement without rational values")
    return v


def powers_in(e: Expr, about: About, x: Sym, a: Numbers) -> dict[Fraction, Fraction]:
    """The factors of the first powers of ``u`` in a sum of series"""
    out: dict[Fraction, Fraction] = {}
    for s in Reader(x, about.at).strands(e):
        front = valued(s.front, a)
        if s.logs:
            raise UnsupportedError("a logarithm in a series")
        if s.series is None:
            out[s.power] = out.get(s.power, Fraction(0)) + front
            continue
        t: Series = s.series
        for k in range(t.first, t.first + MANY + 4):
            p = s.power + t.step * k
            out[p] = out.get(p, Fraction(0)) + front * valued(t.term, a, t.k, k)
    return out


def equations_in(e: Expr) -> tuple[Eq, ...]:
    found = e.items if isinstance(e, (And, Tuple)) else (e,)
    assert all(isinstance(eq, Eq) for eq in found)
    return tuple(eq for eq in found if isinstance(eq, Eq))


@dataclass
class SeriesChecks(LinearChecks):
    """The checks of the steps with series"""

    centre: About | None = None

    def random(self) -> random.Random:
        eq = self.ode.equations[0]
        return random.Random(seed_for(eq.lhs, eq.rhs))

    @property
    def series(self) -> About:
        assert self.centre is not None
        return self.centre

    def _series_try(self, step: Step) -> Verification:
        """The factor of the highest derivative is not 0 at the place, and the equation has a
        power series there: so has every solution."""
        eq = step.after
        assert isinstance(eq, Eq)
        assert eq.lhs == self.ode.functions[0]
        assert isinstance(eq.rhs, Sum)
        at = dict(step.bindings)["place"]
        op = operator_of(Ode(self.ode.names, self.ode.x, self.ode.equations, self.ode.orders), at)
        (one,) = Reader(self.ode.x, at).strands(eq.rhs)
        assert one.series is not None
        t = one.series.term
        assert is_element(t)
        (named,) = elements(t)
        assert named.args[0] == one.series.k
        assert (int(one.power), one.power.denominator, one.series.first) == (0, 1, 0)
        assert one.series.step == 1
        self.centre = About(op, at, named.fn)
        smooth = all(
            s.power >= 0 and s.power.denominator == 1 and not s.logs and s.series is None
            for s in op.right
        )
        fine = op.is_ordinary and smooth
        return Verification(VStatus.PASSED if fine else VStatus.FAILED, "the factor at the place")

    def _series_rates(self, step: Step) -> Verification:
        """``y' = \\sum k a_k x^{k-1}``"""
        a = self.series.any_numbers(self.random())
        for eq in equations_in(step.after):
            assert isinstance(eq.lhs, Derivative)
            assert eq.lhs.expr == self.ode.functions[0]
            found, n = powers_in(eq.rhs, self.series, self.ode.x, a), eq.lhs.order
            for k in range(MANY):
                power = k + self.series.r
                if found.pop(power - n, 0) != a(k) * prod(power - i for i in range(n)):
                    return WRONG
            if any(v for p, v in found.items() if p < self.series.r):
                return WRONG
        return RIGHT

    def _series_put(self, step: Step) -> Verification:
        return RIGHT if is_multiple(self.both_sides(step)) else WRONG

    def both_sides(self, step: Step) -> list[tuple[Fraction, Fraction]]:
        """The equation for ``y = \\sum a_k x^k``, with any numbers ``a_k``: the factor of every
        power, as it is and as it has to be"""
        (eq,) = equations_in(step.after)
        a, x = self.series.any_numbers(self.random()), self.ode.x
        left, right = (powers_in(e, self.series, x, a) for e in (eq.lhs, eq.rhs))
        low = min(0, self.series.op.lowest[0])
        pairs = []
        for p in range(low, MANY):
            q = p + self.series.r
            pairs.append((left.pop(q, Fraction(0)) - right.pop(q, 0), self.series.gap(p, a)))
        for q in {*left, *right}:  # powers that are none of these
            if q < MANY + self.series.r:
                pairs.append((left.get(q, Fraction(0)) - right.get(q, 0), Fraction(0)))
        return pairs

    def _series_compare(self, step: Step) -> Verification:
        """Each statement is the one for a power, and no power is left out."""
        return self.compared(step, range(min(0, self.series.op.lowest[0]), MANY))

    def compared(self, step: Step, powers: range) -> Verification:
        found, needed = self.matches(step, powers)
        if not all(found):
            return WRONG
        left = needed - {p for one in found for p in one}
        return RIGHT if not left else Verification(VStatus.FAILED, "a power that is left out")

    def matches(self, step: Step, powers: range) -> tuple[list[dict[int, Fraction]], set[int]]:
        """For every statement, also for each number ``k``, the powers for which it is a
        multiple of the equation, with the factors; and all powers that say something"""
        rng = self.random()
        draws = [self.series.any_numbers(rng) for _ in range(DRAWS)]
        said = dict(step.bindings)
        k, first = said.get("k"), rational_value(said.get("first", Int(0)))
        assert isinstance(k, Sym)
        assert first is not None
        wanted = {p: [self.series.gap(p, a) for a in draws] for p in powers}
        out: list[dict[int, Fraction]] = []
        for eq in equations_in(step.after):
            free = k in free_letters(eq)
            for i in range(int(first), MANY) if free else (0,):
                own = [valued(eq.lhs, a, k, i) - valued(eq.rhs, a, k, i) for a in draws]
                rows = {p: factor_of(zip(own, row, strict=True)) for p, row in wanted.items()}
                out.append({p: c for p, c in rows.items() if c})
        return out, {p for p, row in wanted.items() if any(row)}

    def _true_for_solutions(self, step: Step) -> Verification:
        """Statements about the coefficients of a solution"""
        a = self.series.solution(self.random())
        said = dict(step.bindings)
        k, first = said.get("k"), rational_value(said.get("first", Int(0)))
        assert first is not None
        said_of = [eq.lhs for eq in equations_in(step.after)]
        if len(set(said_of)) < len(said_of):
            return Verification(VStatus.FAILED, "one coefficient twice")
        for eq in equations_in(step.after):
            free = isinstance(k, Sym) and k in free_letters(eq)
            for i in range(int(first), int(first) + MANY) if free else (0,):
                letter = k if isinstance(k, Sym) else None
                if valued(eq.lhs, a, letter, i) != valued(eq.rhs, a, letter, i):
                    return WRONG
        return RIGHT

    _series_recurrence = _true_for_solutions
    _series_first = _true_for_solutions
    _series_general = _true_for_solutions

    def _series_start(self, step: Step) -> Verification:
        """``a_i = \\frac{y^{(i)}(a)}{i!}``"""
        given = {g.order: g for g in self.ode.given}
        checks, orders = [], []
        for eq in equations_in(step.after):
            (one,) = elements(eq.lhs)
            i = exact_value(one.args[0], {})
            assert one == eq.lhs
            assert i is not None
            orders.append(int(i))
            g = given[int(i)]
            assert one.fn == self.series.name
            checks.append(equivalent(g.at, self.series.at))
            checks.append(equivalent(eq.rhs, scaled(g.value, Fraction(1, factorial(int(i))))))
            v = rational_value(eq.rhs)
            if v is not None:
                self.series.known[int(i)] = v
        if sorted(orders) != sorted(given):
            return Verification(VStatus.FAILED, "a value that is left out")
        return worst(checks)

    def _series_answer(self, step: Step) -> Verification:
        return solves_as_series(self.ode, step.after, self.conditions)

    _series_where = _series_answer


def factor_of(pairs: Iterable[tuple[Fraction, Fraction]]) -> Fraction | None:
    """The number ``c``, not 0, when the first numbers are ``c`` times the second ones"""
    rows = [*pairs]
    c = next((a / b for a, b in rows if b), None)
    return c if c and all(a == c * b for a, b in rows) else None


def is_multiple(pairs: Iterable[tuple[Fraction, Fraction]]) -> bool:
    return factor_of(pairs) is not None


__all__ = ["About", "SeriesChecks", "equations_in", "is_multiple"]
