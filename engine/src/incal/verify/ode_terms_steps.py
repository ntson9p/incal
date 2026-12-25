r"""Checks for the steps to the first terms of a solution, for equations that are not linear
and for systems (P5.13).

The equations are solved for the highest derivatives here too
(:func:`incal.verify.ode_numbers.highest_of`), and expanded in powers of ``x - a`` by
:class:`incal.verify.local.Expansion`, with numbers for the constants and for the letters of
the equation. The unknown coefficients ``a_2, a_3, …`` are *any* numbers, :data:`DRAWS` times,
for the statements about both sides; the numbers that are found for them must solve the
equation."""

from __future__ import annotations

import random
from collections.abc import Iterator, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from math import factorial
from typing import Final

from incal.core.steps import Step, Verification, VStatus
from incal.ir.build import ZERO, add
from incal.ir.nodes import And, Apply, At, Derivative, Eq, Expr, Sym
from incal.ir.sequences import elements, is_element
from incal.ir.subst import free_letters, substitute
from incal.verify.check import conditions_hold, equivalent
from incal.verify.constants import Num, UndecidedError
from incal.verify.constants import UnsupportedError as OtherError
from incal.verify.evaluate import exact_value
from incal.verify.intervals import UnsupportedError
from incal.verify.local import Expansion, Local, NoSeriesError, TooShortError
from incal.verify.ode_frobenius_steps import FrobeniusChecks
from incal.verify.ode_numbers import highest_of
from incal.verify.ode_series import (
    at_values,
    known_terms,
    number_at,
    numbers_for,
    slope_of,
    solves_as_series,
)
from incal.verify.ode_series_steps import equations_in
from incal.verify.odes import Ode, draw, in_letters, jet, worst
from incal.verify.series_strands import Reader, at_letters, number, scaled, without_order

DRAWS: Final = 3
TRIES: Final = 60
MORE: Final = 5
"""How many more terms are worked with, for those that are divided away: ``\\frac{\\sin
x}{x}``."""
WRONG: Final = Verification(VStatus.FAILED, "another coefficient")


@dataclass(frozen=True)
class Series:
    """One statement ``e = 1 + a_2x^2 + O(x^3)`` in numbers"""

    terms: Local
    end: int


@dataclass
class Draw:
    """Numbers for the letters of the equation, the constants and the coefficients"""

    ode: Ode
    point: dict[Sym, Fraction]
    rng: random.Random
    coefficients: dict[Expr, Expr] = field(default_factory=dict)

    def valued(self, e: Expr) -> Expr:
        for one in elements(e):
            if one not in self.coefficients:
                v = Fraction(self.rng.randint(1, 30), self.rng.randint(1, 7))
                self.coefficients[one] = number(v * self.rng.choice((1, -1)))
        return at_letters(substitute(e, self.coefficients), self.point)

    def series(self, e: Expr, at: Expr) -> Series:
        """A sum of powers with its order"""
        formula, order = without_order(e)
        if order is None:
            raise UnsupportedError("a series without an end")
        reader = Reader(self.ode.x, at)
        (last,) = reader.strands(order)
        if last.power.denominator != 1 or last.logs or last.series is not None:
            raise UnsupportedError("an order of another form")
        end = int(last.power)
        return Series(known_terms(reader.strands(self.valued(formula)), {}, end), end)


@dataclass
class TermsChecks(FrobeniusChecks):
    """The checks of the steps to the first terms"""

    place: Expr | None = None
    begins: dict[tuple[str, int], Expr] = field(default_factory=dict)
    """``y^{(k)}`` at the place, as it is given or found"""
    tried: dict[str, Expr] = field(default_factory=dict)
    """``y = 1 + a_2x^2 + O(x^3)``"""

    # -- the equation and the values ---------------------------------------------------
    def _terms_solve(self, step: Step) -> Verification:
        """``y'' = F`` for each function"""
        rates = dict(zip(self.tops, highest_of(self.ode), strict=True))
        checks = []
        for eq in equations_in(step.after):
            top = in_letters(eq.lhs, self.ode)
            assert isinstance(top, Sym)
            checks.append(self.says_same(in_letters(eq.rhs, self.ode), rates.pop(top)))
        assert not rates
        return worst(checks)

    @property
    def tops(self) -> list[Sym]:
        return [jet(f, n) for f, n in zip(self.ode.names, self.ode.orders, strict=True)]

    def _terms_start(self, step: Step) -> Verification:
        """The given values, a constant for each of the others, and what the equation says"""
        ode, found = self.ode, dict[tuple[str, int], Expr]()
        places = set()
        for eq in equations_in(step.after):
            (f, k), at = _value(eq.lhs, ode)
            assert (f, k) not in found
            places.add(at)
            found[f, k] = eq.rhs
        (self.place,) = places
        given = {(g.name, g.order): g for g in ode.given}
        assert all(g.at == self.place for g in given.values())
        checks, seen = [], set[Sym]()
        put: dict[Expr, Expr] = {ode.x: self.place}
        for f, n in zip(ode.names, ode.orders, strict=True):
            for k in range(n):
                v = found[f, k]
                if (f, k) in given:
                    checks.append(self.at_the_place(v, given[f, k].value))
                else:
                    assert isinstance(v, Sym)
                    assert v not in {ode.x, *ode.letters, *seen}
                    seen.add(v)
                put[jet(f, k)] = v
        for (f, n), rate in zip(zip(ode.names, ode.orders, strict=True), self.highest, strict=True):
            checks.append(self.at_the_place(found[f, n], substitute(rate, put)))
        assert len(found) == sum(n + 1 for n in ode.orders)
        self.begins = found
        return worst(checks)

    def at_the_place(self, a: Expr, b: Expr) -> Verification:
        return equivalent(a, b, self.symbolic, self.on_constants())

    def on_constants(self) -> tuple[Expr, ...]:
        return tuple(c for c in self.conditions if c.free_of(self.ode.x))

    @property
    def highest(self) -> list[Expr]:
        return highest_of(self.ode)

    def _terms_try(self, step: Step) -> Verification:
        """Every coefficient is a letter, or the one that belongs to the value"""
        ode = self.ode
        self.place = dict(step.bindings)["place"]
        begins = {(g.name, g.order): g.value for g in ode.given} | self.begins
        assert all(g.at == self.place for g in ode.given)
        checks, names = [], set[str]()
        for eq in equations_in(step.after):
            assert isinstance(eq.lhs, Apply)
            assert eq.lhs in ode.functions
            f, (formula, order) = eq.lhs.fn, without_order(eq.rhs)
            assert order is not None
            (last,) = Reader(ode.x, self.place).strands(order)
            row: dict[Fraction, list[Expr]] = {}
            for one in Reader(ode.x, self.place).strands(formula):  # x - 1 = (1 + u) - 1
                assert not one.logs
                assert one.series is None
                row.setdefault(one.power, []).append(one.front)
            own = set()
            for k in range(int(last.power)):
                parts = row.pop(Fraction(k), [])
                e = parts[0] if len(parts) == 1 else add(*parts) if parts else ZERO
                if isinstance(e, Apply) and is_element(e):
                    assert exact_value(e.args[0], {}) == k
                    own.add(e.fn)
                    continue
                checks.append(self.at_the_place(scaled(e, Fraction(factorial(k))), begins[f, k]))
            assert not row
            assert len(own) <= 1
            assert not own & names
            names |= own
            self.tried[f] = eq.rhs
        assert {*self.tried} == {*ode.names}
        return worst([Verification(VStatus.PASSED, "the values at the place"), *checks])

    # -- both sides --------------------------------------------------------------------
    def draws(self) -> Iterator[tuple[Draw, Expansion]]:
        """The equation in numbers, and the functions as series with any coefficients"""
        assert self.place is not None
        rng, seen = self.random(), 0
        values = numbers_for(self.ode, self.conditions)
        letters = {s for e in self.tried.values() for s in free_letters(e)}
        letters -= {self.ode.x, *self.ode.letters}
        constants = sorted(letters, key=lambda s: s.name)
        for i in range(TRIES):
            point = {c: draw(rng, c) for c in constants} | values[i % len(values)]
            if not conditions_hold(self.on_constants(), point):
                continue
            one = Draw(at_values(self.ode, values[i % len(values)]), point, rng)
            yield one, self.expansion(one)
            seen += 1
            if seen == DRAWS:
                return
        raise UnsupportedError("conditions on the constants that hold nowhere")

    def expansion(self, one: Draw) -> Expansion:
        assert self.place is not None
        at = at_letters(self.place, one.point)
        rows = {f: one.series(e, at).terms for f, e in self.tried.items()}
        reader = Expansion(self.ode.x, number_at(at), max(r.end for r in rows.values()) + MORE)
        for f, n in zip(self.ode.names, self.ode.orders, strict=True):
            own = rows[f]
            for k in range(n + 1):
                reader.put(jet(f, k), own)
                own = slope_of(own)
        return reader

    def inside(self, step: Step) -> tuple[Step, ...]:
        if step.rule_id == "ode.terms-put":
            return self.steps(step.children)
        return super().inside(step)

    def _terms_inside(self, step: Step) -> Verification:
        """The series of one part of the right side"""
        return self.expanded(equations_in(step.after))

    def _terms_put(self, step: Step) -> Verification:
        """The series of both sides"""
        said = [(in_letters(eq.lhs, self.ode), eq) for eq in equations_in(step.after)]
        left = [e for e, _ in said if e in self.tops]
        right = [e for e, _ in said if e not in self.tops]
        assert left == self.tops
        assert len(right) == len(left)
        checks = [self.says_same(a, b) for a, b in zip(right, self.highest, strict=True)]
        return worst([self.expanded([eq for _, eq in said]), *checks])

    def expanded(self, said: Sequence[Eq]) -> Verification:
        assert self.place is not None
        checks = []
        for one, reader in self.draws():
            at = at_letters(self.place, one.point)
            for eq in said:
                wanted = one.series(eq.rhs, at)
                found = _expansion(reader, at_letters(in_letters(eq.lhs, self.ode), one.point))
                checks.append(_same(found, wanted.terms, wanted.end))
        return worst(checks)

    def _terms_compare(self, step: Step) -> Verification:
        """One statement for each power, and no power is left out"""
        said = [*equations_in(step.after)]
        for one, reader in self.draws():
            gaps = [number_at(one.valued(eq.lhs)) - number_at(one.valued(eq.rhs)) for eq in said]
            for (f, n), rate in zip(
                zip(self.ode.names, self.ode.orders, strict=True), self.highest, strict=True
            ):
                left = _expansion(reader, jet(f, n))
                right = _expansion(reader, at_letters(rate, one.point))
                for k in range(left.end):
                    own = left.at(k) - right.at(k) if right.end > k or right.is_nothing else None
                    if own is None:
                        raise UnsupportedError("a right side that is known to fewer terms")
                    if _is_zero(own):
                        continue
                    i = next((i for i, g in enumerate(gaps) if _is_zero(g - own)), None)
                    if i is None:
                        return Verification(VStatus.FAILED, f"the factor of the power {k}")
                    del gaps[i]
            if any(not _is_zero(g) for g in gaps):
                return WRONG
        return Verification(VStatus.PASSED, "the factor of every power")

    def _terms_values(self, step: Step) -> Verification:
        """The numbers solve the equation."""
        put: dict[Expr, Expr] = {}
        for eq in equations_in(step.after):
            assert is_element(eq.lhs)
            assert eq.lhs not in put
            put[eq.lhs] = eq.rhs
        rows = {f: substitute(e, put) for f, e in self.tried.items()}
        left = {one for e in rows.values() for one in elements(e)}
        letters: dict[Expr, Expr] = {
            one: Sym(f"{one.fn}#{exact_value(one.args[0], {})}") for one in left
        }
        parts = [Eq(self.ode.function(f), substitute(e, letters)) for f, e in rows.items()]
        said = parts[0] if len(parts) == 1 else And(tuple(parts))
        return solves_as_series(self.ode, said, self.conditions)


def _value(e: Expr, ode: Ode) -> tuple[tuple[str, int], Expr]:
    """``y`` and 1 for ``y'(0)``, and the place 0"""
    if isinstance(e, Apply):
        assert e.fn in ode.names
        return (e.fn, 0), e.args[0]
    assert isinstance(e, At)
    assert isinstance(e.expr, Derivative)
    assert isinstance(e.expr.expr, Apply)
    assert e.expr.expr in ode.functions
    return (e.expr.expr.fn, e.expr.order), e.point


def _is_zero(v: Num) -> bool:
    try:
        return v.is_nothing or not v.sign()
    except UndecidedError:
        raise UnsupportedError("a number that may be 0") from None


def _expansion(reader: Expansion, e: Expr) -> Local:
    try:
        return reader.of(e)
    except (UndecidedError, TooShortError, OtherError) as unknown:
        if isinstance(unknown, NoSeriesError):
            raise UnsupportedError("a part without a series") from None
        raise UnsupportedError("a part that cannot be expanded") from None


def _same(found: Local, wanted: Local, end: int) -> Verification:
    if found.end < end and not found.is_nothing:
        raise UnsupportedError("a part that is known to fewer terms")
    low = min([k for k in (found.v, wanted.v) if k < end], default=0)
    if any(not _is_zero(found.at(k) - wanted.at(k)) for k in range(low, end)):
        return WRONG
    return Verification(VStatus.PASSED, f"{end} coefficients, {DRAWS} times")


__all__ = ["TermsChecks"]
