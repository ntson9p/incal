r"""Checks for the steps to the solutions of two linear differential equations (P5.12).

The answer is checked first (:mod:`incal.verify.ode_systems`): it is every solution. So a
statement of a step holds for all solutions when it holds with the formulas of the answer in
it. In addition each step has to follow from the ones before it:

* a function from an equation: the equation solved for the same function gives the same;
* put into the other equation: the sides of this equation with the function and its
  derivatives in them; a formula that was found before: the same;
* a combination of two equations: ``p`` times the one minus ``r`` times the other;
* an equation for one function has its own checks inside (:mod:`incal.verify.ode_steps`), and
  its solutions are all that it has;
* given values: the equations for the constants are the ones that the values give, and have
  exactly the solutions that the step says; the interval is the largest one."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, field, replace
from typing import Final

import mpmath

from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import mul, sub
from incal.ir.nodes import EMPTY_SET, And, Apply, Derivative, Expr, In, Int, Tuple
from incal.ir.subst import free_letters, substitute
from incal.verify.check import SymbolicCheck, seed_for
from incal.verify.intervals import UnsupportedError
from incal.verify.ode_intervals import largest_interval
from incal.verify.ode_linear_steps import derivatives_of
from incal.verify.ode_step_base import FINE, conditions_of, equation, symbol
from incal.verify.ode_steps import EquationChecks
from incal.verify.ode_systems import (
    Family,
    family_of,
    fits_all,
    needed_by_all,
    solves_all,
    true_for,
    value_gaps,
)
from incal.verify.odes import (
    CLOSE,
    Ode,
    affine_root,
    branches,
    draws,
    fits,
    in_letters,
    jet,
    real_value,
    solves,
    total_derivative,
    worst,
)

PLACES: Final = 12
"""Places at which a false statement is looked at."""


def verify_system_steps(
    d: Derivation,
    ode: Ode,
    general: Family | None,
    conditions: tuple[Expr, ...] = (),
    symbolic: SymbolicCheck | None = None,
) -> Derivation:
    """Every step verified; ``general`` is known to be every solution, or None when the steps
    say that there is no solution."""
    checker = _SystemChecks(ode, (*ode.conditions, *conditions), symbolic, general=general)
    checker.said = [*ode.equations]
    return replace(d, steps=checker.steps(d.steps))


@dataclass
class _SystemChecks(EquationChecks):
    """The checks of the steps about a system."""

    general: Family | None = None
    said: list[Expr] = field(default_factory=list)
    """The equations of the system, and what follows from them."""
    expressed: dict[str, Expr] = field(default_factory=dict)
    """A function by the other one: ``y = \\frac{x' - x}{2}``, in letters."""
    formulas: dict[str, Expr] = field(default_factory=dict)
    """The formulas that were found."""

    @property
    def family(self) -> Family:
        assert self.general is not None
        return self.general

    def holds(self, e: Expr) -> Verification:
        """The statement is true for every solution. When there is none, it has to be one
        that was found before."""
        if isinstance(e, (And, Tuple)):
            return worst([self.holds(item) for item in e.children()])
        if self.general is None:
            found = VStatus.PASSED if e in self.said else VStatus.FAILED
            return Verification(found, "a statement from before")
        return true_for(self.family, equation(e), self.conditions, self.symbolic)

    def verified(self, step: Step) -> Step:
        done = super().verified(step)
        if done.verification is not None and done.verification.status in FINE:
            self.said += _all(step.after)
        return done

    def inside(self, step: Step) -> tuple[Step, ...]:
        if step.children and step.rule_id in {"ode.system-solve", "ode.system-solve-values"}:
            return self.about(step).steps(step.children)
        return super().inside(step)

    def about(self, step: Step) -> EquationChecks:
        """The checks for the equation of one function."""
        eq = equation(step.before)
        (name,) = {
            n.expr.fn
            for _, n in eq.walk()
            if isinstance(n, Derivative) and isinstance(n.expr, Apply)
        }
        where = (*self.conditions, *conditions_of(step.conditions_added))
        ode = self.ode.about(name, eq)
        if step.rule_id == "ode.system-solve-values":
            ode = replace(ode, given=tuple(g for g in self.ode.given if g.name == name))
        return EquationChecks(ode, where, self.symbolic)

    # -- in letters --------------------------------------------------------------------
    def sides_of(self, e: Expr) -> tuple[Expr, Expr]:
        eq = equation(e)
        return in_letters(eq.lhs, self.ode), in_letters(eq.rhs, self.ode)

    def difference(self, e: Expr) -> Expr:
        return sub(*self.sides_of(e))

    def place_of(self, e: Expr) -> tuple[str, int]:
        """The name and the order of ``x''``."""
        name, _, order = symbol(in_letters(e, self.ode)).name.partition("#")
        return name, int(order)

    def rows(self, name: str, e: Expr, top: int) -> dict[Expr, Expr]:
        """The letters for ``y, y', …`` and what they are for ``y = e``, with letters in it."""
        out: dict[Expr, Expr] = {}
        for k in range(top + 1):
            out[jet(name, k)] = e
            e = total_derivative(e, self.ode.x)
        return out

    def order_of(self, name: str) -> int:
        return self.ode.orders[self.ode.names.index(name)]

    def same_for(self, a: Expr, b: Expr) -> Verification:
        """Two equations, as differences in letters, say the same: solved for the same letter
        they give the same."""
        found = sorted(
            {s for e in (a, b) for s in free_letters(e) if "#" in s.name}, key=lambda s: s.name
        )
        for s in found:
            one, two = affine_root(a, s), affine_root(b, s)
            if one is not None and two is not None:
                return self.says_same(one, two)
        raise UnsupportedError("two equations without a function in common")

    # -- one function by the other one -------------------------------------------------
    def _system_express(self, step: Step) -> Verification:
        """The equation solved for ``y``, of which it has no derivative."""
        name, order = self.place_of(equation(step.after).lhs)
        assert order == 0
        e = self.sides_of(step.after)[1]
        assert e.free_of(jet(name, 0))
        self.expressed[name] = e
        return worst(
            [
                self.holds(step.before),
                self.same_for(self.difference(step.before), self.difference(step.after)),
            ]
        )

    def _system_rate(self, step: Step) -> Verification:
        """``y', y'', …`` from ``y = \\frac{x' - x}{2}``."""
        name, _ = self.place_of(equation(step.before).lhs)
        assert self.sides_of(step.before)[1] == self.expressed[name]
        return self.derivatives(step, name, self.expressed[name])

    def derivatives(self, step: Step, name: str, e: Expr) -> Verification:
        found = [equation(i) for i in _all(step.after)]
        rows = self.rows(name, e, len(found) + self.order_of(name))
        checks = []
        for eq in found:
            own, k = self.place_of(eq.lhs)
            assert own == name
            assert k > 0
            checks.append(self.says_same(in_letters(eq.rhs, self.ode), rows[jet(name, k)]))
        return worst(checks)

    def _system_put(self, step: Step) -> Verification:
        """Both sides of the equation with ``y`` and its derivatives in them."""
        ((name, e),) = self.expressed.items()
        put = self.rows(name, e, self.order_of(name))
        pairs = zip(self.sides_of(step.before), self.sides_of(step.after), strict=True)
        return worst(
            [self.holds(step.before), *(self.says_same(substitute(a, put), b) for a, b in pairs)]
        )

    def _system_arrange(self, step: Step) -> Verification:
        """The same equation in another order."""
        before, after = self.difference(step.before), self.difference(step.after)
        self.keep_formula(step.after)
        return worst([self.holds(step.after), self.same_for(before, after)])

    def keep_formula(self, e: Expr) -> None:
        """An equation can come out as a formula already: ``x = t - 1``."""
        eq, own = equation(e), self.ode.functions
        if eq.lhs in own and all(eq.rhs.free_of(f) for f in own):
            self.formulas[self.place_of(eq.lhs)[0]] = eq.rhs

    # -- formulas ----------------------------------------------------------------------
    def _system_solve(self, step: Step) -> Verification:
        """All solutions of the equation for one function, with the constants of the answer."""
        inner = self.about(step)
        ((name, order),) = [self.place_of(equation(step.after).lhs)]
        assert (name, order) == (inner.ode.names[0], 0)
        self.formulas[name] = equation(step.after).rhs
        return worst([inner.every(step.after, inner.ode), self.holds(step.after)])

    # -- functions that stay at their starting values ----------------------------------
    def _system_rest(self, step: Step) -> Verification:
        """Constants that solve the system and are the given values."""
        found = self.answer(step.after)
        assert all(f.free_of(self.ode.x) for f in found.formulas)
        return self._start_solution(step)

    def _system_rest_one(self, step: Step) -> Verification:
        """With this constant the equation holds for *every* other function."""
        eq = equation(step.after)
        name, order = self.place_of(eq.lhs)
        assert order == 0
        assert eq.rhs.free_of(self.ode.x)
        put = self.rows(name, eq.rhs, max(self.ode.orders))
        self.formulas[name] = eq.rhs
        a, b = (substitute(e, put) for e in self.sides_of(step.before))
        return worst([self.holds(step.before), self.says_same(a, b), self.holds(step.after)])

    def _system_solve_values(self, step: Step) -> Verification:
        """The solution of the equation for one function that has the given values."""
        inner, eq = self.about(step), equation(step.after)
        name, order = self.place_of(eq.lhs)
        assert (name, order) == (inner.ode.names[0], 0)
        self.formulas[name] = eq.rhs
        (branch,) = branches(inner.ode, eq)
        solved = solves(inner.ode, branch, inner.conditions, self.symbolic)
        return worst([solved, fits(inner.ode, branch, self.symbolic), self.holds(eq)])

    def _system_direct(self, step: Step) -> Verification:
        """An equation with ``x`` and no derivative of it."""
        name, order = self.place_of(equation(step.after).lhs)
        assert order == 0
        self.formulas[name] = equation(step.after).rhs
        same = self.same_for(self.difference(step.before), self.difference(step.after))
        return worst([self.holds(step.before), same])

    def _system_rates(self, step: Step) -> Verification:
        """The derivatives of a formula that was found."""
        name, _ = self.place_of(equation(step.before).lhs)
        assert equation(step.before).rhs == self.formulas[name]
        return self.derivatives(step, name, self.formulas[name])

    def _system_put_known(self, step: Step) -> Verification:
        """The equation with the formula for one of the functions in it."""
        ((name, f),) = self.formulas.items()
        put = self.rows(name, f, self.order_of(name))
        before = substitute(self.difference(step.before), put)
        return worst([self.holds(step.before), self.same_for(before, self.difference(step.after))])

    def _system_other(self, step: Step) -> Verification:
        """The second function from the formula of the first one."""
        ((name, e),) = self.expressed.items()
        ((first, f),) = self.formulas.items()
        eq = equation(step.after)
        assert self.place_of(eq.lhs) == (name, 0)
        assert self.sides_of(step.before)[1] == e
        self.formulas[name] = eq.rhs
        found = substitute(e, self.rows(first, f, self.order_of(first) + self.order_of(name)))
        return self.says_same(found, eq.rhs)

    def _system_together(self, step: Step) -> Verification:
        """The answer: both formulas."""
        found = family_of(self.family.ode, step.after)
        assert found.formulas == self.family.formulas
        pairs = zip(self.ode.names, found.formulas, strict=True)
        return worst([self.says_same(self.formulas[name], f) for name, f in pairs])

    # -- two equations -----------------------------------------------------------------
    def _system_differentiate(self, step: Step) -> Verification:
        """The derivative of both sides, or a higher one."""
        before, after = self.difference(step.before), self.difference(step.after)
        times = _order(after) - _order(before)
        assert times > 0
        for _ in range(times):
            before = total_derivative(before, self.ode.x)
        return worst([self.holds(step.before), self.says_same(before, after)])

    def _system_combine(self, step: Step) -> Verification:
        """``p`` times one equation minus ``r`` times the other one."""
        said = dict(step.bindings)
        assert {said["one"], said["two"]} == set(_all(step.before))
        assert all(not {self.ode.x} & free_letters(said[k]) for k in ("p", "r"))
        one, two = (self.difference(said[k]) for k in ("one", "two"))
        both = sub(mul(said["p"], one), mul(said["r"], two))
        same = self.says_same(both, self.difference(step.after))
        self.keep_formula(step.after)
        return worst([self.holds(step.before), same])

    def _system_nothing(self, step: Step) -> Verification:
        """All terms with the functions cancel."""
        after = self.difference(step.after)
        assert not any("#" in s.name for s in free_letters(after))
        same = self.says_same(self.difference(step.before), after)
        return worst([self.holds(step.before), same])

    def _system_contradiction(self, step: Step) -> Verification:
        """The statement is false on every interval."""
        assert step.after == In(Tuple(self.ode.functions), EMPTY_SET)
        gap, seen = self.difference(step.before), 0
        if free_letters(gap) - {self.ode.x}:
            raise UnsupportedError("a contradiction with letters")
        for point in draws(gap, Int(0), seed_for(gap, Int(0)), self.ode.x):
            env = {s: mpmath.mpf(q.numerator) / q.denominator for s, q in point.items()}
            v = real_value(gap, env)
            if v is not None and abs(v) < CLOSE:
                return Verification(VStatus.FAILED, "a statement that can be true")
            seen += v is not None
            if seen == PLACES:
                false = Verification(VStatus.PASSED, "a false statement")
                return worst([self.holds(step.before), false])
        raise UnsupportedError("too few places at which the statement has values")

    # -- given values ------------------------------------------------------------------
    def answer(self, answer: Expr) -> Family:
        """The solution with the given values."""
        return family_of(self.ode, answer)

    def _general_rates(self, step: Step) -> Verification:
        """The derivatives for which values are given."""
        found = family_of(self.family.ode, step.before)
        assert found.formulas == self.family.formulas
        checks = []
        for i in _all(step.after):
            eq = equation(i)
            name, k = self.place_of(eq.lhs)
            f = found.formulas[self.ode.names.index(name)]
            checks.append(self.says_same(eq.rhs, derivatives_of(f, self.ode.x, k)[k]))
        return worst(checks)

    def _start_system(self, step: Step) -> Verification:
        """The equations for the constants say that the solutions have the given values."""
        found = family_of(self.family.ode, step.before)
        assert found.formulas == self.family.formulas
        gaps = value_gaps(found, self.ode.given)
        after = [sub(equation(i).lhs, equation(i).rhs) for i in _all(step.after)]
        return worst([self.says_same(a, b) for a, b in zip(gaps, after, strict=True)])

    def _start_solution(self, step: Step) -> Verification:
        """A solution of the system with the given values."""
        found = self.answer(step.after)
        solved = solves_all(found, self.conditions, self.symbolic)
        return worst([solved, fits_all(found, self.ode.given, self.symbolic)])

    def _start_bars(self, step: Step) -> Verification:
        """The same formulas without ``|t|``, where the solution holds."""
        before, after = self.answer(step.before), self.answer(step.after)
        pairs = zip(before.formulas, after.formulas, strict=True)
        return worst([self.says_same(a, b) for a, b in pairs])

    def _start_interval(self, step: Step) -> Verification:
        """The largest interval with the given place in it on which the formulas, their
        derivatives and the equations have values."""
        found, at = self.answer(step.after), dict(step.bindings)["at"]
        assert at in {g.at for g in self.ode.given}
        (where,) = step.conditions_added
        inside = largest_interval(needed_by_all(found), self.ode.x, at, where)
        return worst([self._start_solution(step), inside])


def _all(e: Expr) -> Sequence[Expr]:
    return e.children() if isinstance(e, (And, Tuple)) else (e,)


def _order(e: Expr) -> int:
    """The order of the highest derivative in an equation in letters."""
    return max(int(s.name.partition("#")[2]) for s in free_letters(e) if "#" in s.name)


__all__ = ["verify_system_steps"]
