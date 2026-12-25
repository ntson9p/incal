r"""Checks of the steps to a formula with rounded numbers (P5.13):
``r \approx -0.6823``, ``y \approx C_1e^{-0.6823x} + \ldots``, ``C_1 \approx 0.4172``.

Each statement is checked on its own with the accurate numbers
(:mod:`incal.verify.ode_decimals`), not with the rounded ones of the step before it."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, replace

from incal.core.steps import Step, Verification, VStatus
from incal.ir.nodes import And, Approx, Eq, Expr, Or, Sym
from incal.ir.subst import substitute
from incal.verify.intervals import UnsupportedError
from incal.verify.ode_decimals import are_roots, solves_about
from incal.verify.ode_step_base import equation
from incal.verify.ode_terms_steps import TermsChecks
from incal.verify.odes import worst
from incal.verify.polynomial import read_polynomial


def _pairs(e: Expr) -> Iterator[tuple[Expr, Expr]]:
    for i in e.items if isinstance(e, (Or, And)) else (e,):
        if not isinstance(i, (Eq, Approx)):
            raise UnsupportedError("a statement of another form")
        yield i.lhs, i.rhs


@dataclass
class DecimalChecks(TermsChecks):
    """The checks of the rules with rounded numbers."""

    def _roots_about(self, step: Step) -> Verification:
        eq, said = equation(step.before), list(_pairs(step.after))
        r = said[0][0]
        assert isinstance(r, Sym)
        assert all(left == r for left, _ in said)
        p = read_polynomial(eq.lhs, r)
        q = read_polynomial(eq.rhs, r)
        if p is None or q != ():
            raise UnsupportedError("an equation of another form")
        if are_roots(p, [v for _, v in said]):
            return Verification(VStatus.NUMERIC, "the roots of the polynomial")
        return Verification(VStatus.FAILED, "not the roots of the equation")

    def _general_about(self, step: Step) -> Verification:
        """All solutions of the equation with 0 on the right side"""
        own = self.homogeneous_in(equation(step.before))
        return solves_about(own, step.after, self.conditions, self.ode)

    def _sum_about(self, step: Step) -> Verification:
        return solves_about(replace(self.ode, given=()), step.after, self.conditions)

    def _start_constants_about(self, step: Step) -> Verification:
        """The formula with these numbers has the starting values."""
        assert isinstance(step.before, Approx)
        put = dict(_pairs(step.after))
        assert all(isinstance(c, Sym) for c in put)
        general = solves_about(replace(self.ode, given=()), step.before, self.conditions)
        whole = Approx(step.before.lhs, substitute(step.before.rhs, put))
        return worst([general, solves_about(self.ode, whole, self.conditions)])

    def _start_about(self, step: Step) -> Verification:
        return solves_about(self.ode, step.after, self.conditions)


__all__ = ["DecimalChecks"]
