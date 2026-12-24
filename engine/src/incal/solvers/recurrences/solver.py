r"""The closed form of a recurrence with steps (P5.7): the method for its kind."""

from __future__ import annotations

from dataclasses import replace

from incal.algebra.factorials import shifted
from incal.core.rules import Context
from incal.ir.build import neg
from incal.ir.nodes import Eq, Expr, Frac, Int, Ne, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.recurrences.common import (
    Linear,
    Names,
    Solution,
    fact,
    flat,
    lettered,
    linear_parts,
    read_linear,
    times,
    worked,
)
from incal.solvers.recurrences.first import solve_first
from incal.solvers.recurrences.halving import solve_halving
from incal.solvers.recurrences.linear import solve_constant
from incal.solvers.recurrences.nonlinear import solve_nonlinear
from incal.solvers.recurrences.several import solve_several
from incal.solvers.recurrences.variable import solve_second
from incal.verify.constants import UnsupportedError
from incal.verify.recurrences import Recurrence, one_fraction


def solve_recurrence(rec: Recurrence, names: Names, ctx: Context) -> Solution | None:
    """The formulas and the steps to them, or ``None``. Raises
    :class:`~.common.RecurrenceError` when there is no answer for a reason."""
    if rec.base > 1:
        return solve_halving(rec, names, ctx, solve_recurrence)
    if len(rec.names) > 1:
        return solve_several(rec, names, ctx, solve_recurrence)
    (eq,) = rec.equations
    lin = read_linear(rec, eq)
    if lin is None:
        cleared = _cleared(rec, eq)
        if cleared is not None:
            found = solve_recurrence(replace(rec, equations=(cleared,)), names, ctx)
            step = fact("rec.standard", "rec-solved", eq, cleared)
            return None if found is None else _not_zero(rec, found.after([step]))
        return solve_nonlinear(rec, names, ctx, solve_recurrence)
    if lin.order == 1 and _in_first_order_ways(lin, rec.n):
        found = solve_first(rec, lin, names, ctx)
        if found is not None:
            return found
    found = solve_constant(rec, lin.whole(), names, ctx)
    if found is None and lin.order == 1:
        found = solve_first(rec, lin, names, ctx)
    if found is None and lin.order == 2:
        found = solve_second(rec, lin, names, ctx, solve_recurrence)
    return found


def _cleared(rec: Recurrence, eq: Eq) -> Eq | None:
    """``a_{n+1} = 2a_n`` for ``\\frac{a_{n+1}}{a_n} = 2``: linear without the
    fractions."""
    d, letters = lettered(rec, eq)
    top, below = one_fraction(d)
    if all(below.free_of(v) for v in letters.values()):
        return None
    back: dict[Expr, Expr] = {
        v: rec.element(name, shifted(rec.n, j)) for (name, j), v in letters.items()
    }
    lin = read_linear(rec, Eq(substitute(top, back), Int(0)))
    if lin is None or lin.low == lin.high:
        return None
    front = lin.coefficients[lin.high]
    terms = [
        times(worked(Frac(neg(c), front)), rec.element(lin.name, shifted(rec.n, j)))
        for j, c in sorted(lin.coefficients.items(), reverse=True)
        if j != lin.high
    ]
    rest = worked(Frac(lin.right, front))
    return Eq(rec.element(lin.name, shifted(rec.n, lin.high)), flat(*terms, rest))


def _not_zero(rec: Recurrence, found: Solution) -> Solution:
    """The elements stand in a denominator."""
    if not found.constants:
        return found
    (name,) = rec.names
    nothing: dict[Expr, Expr] = {c: Int(0) for c in found.constants}
    only = worked(substitute(found.formulas[name], nothing)) == Int(0)
    (first, *others) = found.constants
    shown = first if only and not others else rec.element(name, rec.n)
    return replace(found, conditions=(*found.conditions, Ne(shown, Int(0))))


def is_linear(rec: Recurrence) -> bool:
    """``a_{n+1} = na_n + 1``, also for several sequences."""
    try:
        return all(linear_parts(rec, eq) is not None for eq in rec.equations)
    except UnsupportedError:
        return False


def _in_first_order_ways(lin: Linear, n: Sym) -> bool:
    """``a_{n+1} = 2a_n + 1`` and ``a_{n+1} = a_n + n``: not with unknown
    coefficients."""
    slope = rational_value(lin.coefficients[lin.low])
    top = rational_value(lin.coefficients[lin.high])
    return lin.right.free_of(n) or (slope is not None and top is not None and slope == -top)


__all__ = ["is_linear", "solve_recurrence"]
