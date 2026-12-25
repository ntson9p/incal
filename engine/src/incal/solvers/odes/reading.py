r"""The forms ``y' = g(x, y)`` and ``M + N y' = 0`` of an equation of the first order."""

from __future__ import annotations

from dataclasses import dataclass

from incal.core.steps import Step
from incal.ir.nodes import Eq, Expr, Or, Sym
from incal.ir.subst import substitute
from incal.solvers.equation.solver import solve_equation
from incal.solvers.odes.common import (
    ONE,
    SURE,
    ZERO,
    Question,
    Solution,
    coefficient,
    either,
    linear_in,
    minus,
    neat,
    quotient,
    same,
    total,
)
from incal.verify.intervals import UnsupportedError
from incal.verify.ode_solutions import complete
from incal.verify.odes import branches, solves


@dataclass(frozen=True)
class Slope:
    """``y' = g``, and the step to it when the equation is not written so."""

    g: Expr
    steps: tuple[Step, ...]
    m: Expr
    n: Expr
    """The equation as ``m + n y' = 0``."""

    @property
    def ready(self) -> bool:
        return not self.steps

    @staticmethod
    def front(side: Expr, p: Sym) -> Expr | None:
        """``a`` for the side ``a y'``."""
        a = coefficient(side, p)
        return a if a is not None and a.free_of(p) and _is_all(side, a, p) else None


def _is_all(side: Expr, a: Expr, p: Sym) -> bool:
    return neat(substitute(side, {p: ZERO})) == ZERO and a != ZERO


def slope_of(q: Question) -> Slope | None:
    """The equation solved for ``y'``; ``None`` when it is not linear in ``y'``."""
    eq = q.equation
    p = q.slope
    found = linear_in(total(eq.lhs, minus(eq.rhs)), p)
    if found is None:
        return None
    n, m = found
    if same(n, ZERO):
        return None
    if eq.lhs == p and eq.rhs.free_of(p):
        return Slope(eq.rhs, (), m, n)
    if eq.rhs == p and eq.lhs.free_of(p):
        return Slope(eq.lhs, (), m, n)
    g = neat(minus(m)) if n == ONE else neat(quotient(minus(m), n))
    step = q.fact("solve-slope", q.ode.equations[0], q.eq(p, g), {"slope": q.said(p)})
    return Slope(g, (step,), m, n)


def is_whole(q: Question, found: Solution) -> bool:
    """The answer is right, and no solution is missing."""
    try:
        parts = branches(q.ode, either(found.parts))
        checks = [solves(q.ode, p, found.conditions) for p in parts]
        return all(v.status in SURE for v in checks) and (
            complete(q.ode, parts, found.conditions).status in SURE
        )
    except UnsupportedError:
        return False


def constants_where(q: Question, e: Expr) -> tuple[Eq, ...]:
    """The solutions ``y = c`` (or ``y = f(x)``) on which ``e`` is 0."""
    found = solve_equation(Eq(e, ZERO), q.y, q.ctx)
    if found is None:
        return ()
    items = found.result.items if isinstance(found.result, Or) else (found.result,)
    out = [q.eq(q.y, i.rhs) for i in items if isinstance(i, Eq) and i.lhs == q.y]
    return tuple(eq for eq in out if is_solution(q, eq))


def is_solution(q: Question, eq: Eq, *where: Expr) -> bool:
    try:
        (branch,) = branches(q.ode, eq)
        return solves(q.ode, branch, where).status in SURE
    except UnsupportedError:
        return False


__all__ = ["Slope", "constants_where", "is_solution", "slope_of"]
