r"""Checks for the steps of the method of Frobenius (P5.13).

Statements with the unknown first power ``r`` are polynomials in ``r`` of degree 2 at most, so
they hold for all ``r`` when they hold at :data:`PLACES` numbers. With the root in place of
``r`` the checks are those of :mod:`incal.verify.ode_series_steps`. A solution ``y_1`` or
``y_2`` is put into the equation (:func:`incal.verify.ode_series.solves_near`)."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, field, replace
from fractions import Fraction
from math import ceil
from typing import Final

from incal.algebra import poly
from incal.core.steps import Step, Verification, VStatus
from incal.ir.build import add, frac, ln, mul, sub
from incal.ir.nodes import Apply, Eq, Expr, Sum, Sym
from incal.ir.normal import rational_value
from incal.ir.sequences import elements, is_element
from incal.ir.subst import free_letters, substitute
from incal.verify.check import equivalent
from incal.verify.evaluate import exact_value
from incal.verify.intervals import UnsupportedError, derivative
from incal.verify.ode_series import (
    begins_right,
    claim_of,
    complete_as_series,
    fits_as_series,
    operator_of,
    solves_as_series,
    solves_near,
)
from incal.verify.ode_series_steps import (
    MANY,
    RIGHT,
    WRONG,
    About,
    SeriesChecks,
    equations_in,
    is_multiple,
    powers_in,
)
from incal.verify.ode_step_base import FINE
from incal.verify.odes import in_letters, jet, worst
from incal.verify.series_strands import ONE, ZERO, Reader, Strand, number, without_order

PLACES: Final = tuple(Fraction(n, d) for n, d in ((7, 3), (-11, 5), (29, 7), (-13, 11), (41, 13)))
"""Numbers for the unknown power ``r``"""
_LOG: Final = Sym("ln#x")


@dataclass
class FrobeniusChecks(SeriesChecks):
    """The checks of the steps to solutions ``x^r\\sum a_k x^k``"""

    power: Sym | None = None
    """``r``"""
    solutions: dict[str, Expr] = field(default_factory=dict)
    """``y_1`` and ``y_2`` as they are found"""
    second: tuple[Expr, Apply, Sum] | None = None
    """``c``, the function ``z`` and its series"""

    def with_powers(self, step: Step) -> Iterator[Step]:
        """The step for numbers in place of ``r``"""
        assert self.power is not None
        for v in PLACES:
            self.centre = replace(self.series, r=v)
            yield replace(step, after=substitute(step.after, {self.power: number(v)}))

    def _frobenius_try(self, step: Step) -> Verification:
        """The factor of ``y''`` is 0 at the place, and the solutions there are made of powers
        and logarithms."""
        said = dict(step.bindings)
        at, r = said["place"], said["r"]
        assert isinstance(r, Sym)
        (eq,) = equations_in(step.after)
        assert eq.lhs == self.ode.functions[0]
        op = operator_of(self.ode, at)
        for v in PLACES:
            (one,) = Reader(self.ode.x, at).strands(substitute(eq.rhs, {r: number(v)}))
            assert one.series is not None
            assert is_element(one.series.term)
            (named,) = elements(one.series.term)
            assert named.args[0] == one.series.k
            if (one.power, one.series.first, one.series.step) != (v, 0, 1):
                return WRONG
        self.centre, self.power = About(op, at, named.fn), r
        fine = not op.is_ordinary and op.is_regular and not op.right
        return Verification(VStatus.PASSED if fine else VStatus.FAILED, "the factor at the place")

    def _frobenius_rates(self, step: Step) -> Verification:
        return worst([self._series_rates(s) for s in self.with_powers(step)])

    def _frobenius_put(self, step: Step) -> Verification:
        """The same multiple of the equation for every ``r``"""
        pairs = [p for s in self.with_powers(step) for p in self.both_sides(s)]
        return RIGHT if is_multiple(pairs) else WRONG

    def _frobenius_compare(self, step: Step) -> Verification:
        """Each statement belongs to a power, with the same factor for every ``r``."""
        low = self.series.op.lowest[0]
        rows = [self.matches(s, range(low, low + MANY)) for s in self.with_powers(step)]
        left = set().union(*(needed for _, needed in rows))
        for one in zip(*(found for found, _ in rows), strict=True):
            same = {p for p, c in one[0].items() if all(o.get(p) == c for o in one)}
            if not same:
                return WRONG
            left -= same
        return RIGHT if not left else Verification(VStatus.FAILED, "a power that is left out")

    def _frobenius_indicial(self, step: Step) -> Verification:
        """The factor of the lowest power, without a number"""
        assert self.power is not None
        (eq,) = equations_in(step.after)
        rows = []
        for v in PLACES:
            own = exact_value(substitute(sub(eq.lhs, eq.rhs), {self.power: number(v)}), {})
            if own is None:
                raise UnsupportedError("no polynomial in r")
            rows.append((own, poly.value(self.series.op.lowest[1], v)))
        return RIGHT if is_multiple(rows) else WRONG

    # -- one solution --------------------------------------------------------------
    def at_root(self, step: Step) -> Fraction:
        root = rational_value(dict(step.bindings)["root"])
        assert root is not None
        if poly.value(self.series.op.lowest[1], root):
            raise UnsupportedError("a number that is no root")
        return root

    def _frobenius_recurrence(self, step: Step) -> Verification:
        """The chosen coefficients are those that the equations leave free."""
        root = self.at_root(step)
        known: dict[int, Fraction] = {}
        for eq in equations_in(step.after):
            v, index = rational_value(eq.rhs), None
            if is_element(eq.lhs):
                index = exact_value(eq.lhs.children()[0], {})
            if v is None or index is None or index.denominator != 1:
                continue
            if not poly.value(self.series.op.lowest[1], index + root):
                known[int(index)] = v
        if known.get(0) != 1:
            return Verification(VStatus.FAILED, "the first coefficient")
        self.centre = replace(self.series, r=root, known=known)
        return self._true_for_solutions(step)

    def _frobenius_solution(self, step: Step) -> Verification:
        """It solves the equation: with all terms, or as far as they go."""
        (eq,) = equations_in(step.after)
        assert isinstance(eq.lhs, Apply)
        y, value = self.ode.functions[0], eq.rhs
        self.solutions[eq.lhs.fn] = value
        others = [f for f in self.solutions if f != eq.lhs.fn and _has(value, self.named_one(f))]
        if not others:
            if self.first_factor(value) != 1:
                return Verification(VStatus.FAILED, "the first coefficient")
            return solves_near(self.ode, Eq(y, value))
        (first,) = others
        whole, order = without_order(value)
        known, end = without_order(self.solutions[first])
        own = Eq(y, substitute(whole, {self.named_one(first): known}))
        if order is None:
            if end is not None:
                raise UnsupportedError("too few terms of the first solution")
            return solves_near(self.ode, own)
        own = Eq(y, add(own.rhs, Apply("O", (order,))))
        claim = claim_of(self.ode, own, ZERO)
        if end is not None:  # terms of y_1 are missing: a factor ln x is lost with them
            (last,) = Reader(self.ode.x, ZERO).strands(end)
            if claim.end is None or last.power < claim.end:
                raise UnsupportedError("too few terms of the first solution")
            claim = replace(claim, log=True)
        return begins_right(self.series.op, claim)

    def first_factor(self, value: Expr) -> Fraction | None:
        """The factor of the lowest power"""
        whole, _ = without_order(value)
        found = powers_in(whole, self.series, self.ode.x, self.series.any_numbers(self.random()))
        return next((found[p] for p in sorted(found) if found[p]), None)

    def named_one(self, name: str) -> Apply:
        return replace(self.ode.functions[0], fn=name)

    # -- a second solution with a logarithm ----------------------------------------
    def _frobenius_log_try(self, step: Step) -> Verification:
        """The roots differ by a whole number, and there is no series for the smaller one."""
        first, second = equations_in(step.after)
        root, (_, q) = self.at_root(step), self.series.op.lowest
        assert isinstance(second.rhs, Sum)
        assert isinstance(second.lhs, Apply)
        x, z = self.ode.x, second.lhs
        (one,) = Reader(x, ZERO).strands(second.rhs)
        assert one.series is not None
        assert is_element(one.series.term)
        if (one.power, one.series.first, one.series.step) != (root, 0, 1):
            return WRONG
        (y1,) = (self.named_one(f) for f in self.solutions)
        self.second = _factor_of(first.rhs, z, y1, ln(x)), z, second.rhs
        gap = -q[1] / q[2] - 2 * root
        if gap.denominator != 1 or gap < 0:
            return Verification(VStatus.FAILED, "a difference that is no whole number")
        if gap:
            a = replace(self.series, r=root, known={0: Fraction(1)}).solution(self.random())
            try:
                a(int(gap))
            except UnsupportedError:
                return Verification(VStatus.PASSED, "no series with this first power")
            return Verification(VStatus.FAILED, "a series with this first power")
        return Verification(VStatus.PASSED, "one first power")

    def _frobenius_log_put(self, step: Step) -> Verification:
        """The equation for ``c\\,y_1\\ln x + z``, without the multiple of ``\\ln x``"""
        assert self.second is not None
        c, z, _ = self.second
        (eq,), x = equations_in(step.after), self.ode.x
        (y1,) = self.solutions
        both = replace(self.ode, names=(z.fn, y1), orders=(2, 2))
        said = sub(in_letters(eq.lhs, both), in_letters(eq.rhs, both))
        zs, ys = ([jet(n, k) for k in range(3)] for n in both.names)
        over = frac(ONE, x)
        rows = [
            add(mul(c, ys[0], _LOG), zs[0]),
            add(mul(c, ys[1], _LOG), mul(c, ys[0], over), zs[1]),
            add(
                mul(c, ys[2], _LOG),
                mul(number(Fraction(2)), c, ys[1], over),
                mul(number(Fraction(-1)), c, ys[0], over, over),
                zs[2],
            ),
        ]
        own = self.gap
        whole = substitute(own, {self.letter(k): rows[k] for k in range(3)})
        rest = substitute(whole, {_LOG: ZERO})
        a, b = derivative(said, zs[2]), derivative(rest, zs[2])
        return self.says_same(mul(said, b), mul(rest, a))

    def _frobenius_log_first(self, step: Step) -> Verification:
        """``c`` and ``b_0, b_1, …`` make every power cancel, as far as they go."""
        assert self.second is not None
        c, _, series = self.second
        (one,) = Reader(self.ode.x, ZERO).strands(series)
        assert one.series is not None
        front, found = Fraction(1), dict[int, Fraction]()
        for eq in equations_in(step.after):
            v = rational_value(eq.rhs)
            assert v is not None
            if eq.lhs == c:
                front = v
                continue
            (named,) = elements(eq.lhs)
            assert named == eq.lhs
            index = exact_value(named.args[0], {})
            assert index is not None
            found[int(index)] = v
        if [*found] != [*range(len(found))] or not front:
            return WRONG
        about, end = self.series, one.power + len(found)
        a = about.solution(self.random())
        ks = range(ceil(end - about.r))
        strands = [Strand(number(front * a(k)), about.r + k, 1) for k in ks]
        strands += [Strand(number(v), one.power + k) for k, v in found.items()]
        said = Eq(self.ode.functions[0], Apply("O", (ONE,)))
        claim = replace(claim_of(self.ode, said, ZERO), strands=tuple(strands), end=end, log=True)
        return begins_right(about.op, claim)

    _frobenius_answer = SeriesChecks._series_answer

    def _frobenius_start(self, step: Step) -> Verification:
        """The only solution with the values at the place"""
        solved = solves_as_series(self.ode, step.after, self.conditions)
        fine = [fits_as_series(self.ode, step.after), complete_as_series(self.ode, step.after)]
        return worst([solved, *fine])


def _has(e: Expr, f: Apply) -> bool:
    return any(n == f for _, n in e.walk())


def _factor_of(e: Expr, z: Expr, y1: Expr, log: Expr) -> Expr:
    """``c`` in ``c\\,y_1\\ln x + z``"""
    letters: dict[Expr, Expr] = {z: Sym("z#0"), y1: Sym("y#1"), log: _LOG}
    flat = substitute(e, letters)
    front = derivative(derivative(flat, Sym("y#1")), _LOG)
    known = [ONE, *sorted(free_letters(flat) - {*letters.values()}, key=lambda s: s.name)]
    found = [c for c in known if equivalent(front, c).status in FINE]
    if len(found) != 1:
        raise UnsupportedError("a second solution of another form")
    whole = add(mul(found[0], Sym("y#1"), _LOG), Sym("z#0"))
    if equivalent(flat, whole).status not in FINE:
        raise UnsupportedError("a second solution of another form")
    return found[0]


__all__ = ["FrobeniusChecks"]
