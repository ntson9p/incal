r"""Equations with an absolute value of the unknown (docs/06 §4), as in
``|x - 3| = 2``, ``|3x - 2| = x + 2`` or ``|x - 1| = |x + 3|``.

1. isolate the absolute value (``eq.isolate``, ``eq.divide``):
   ``|u| = B`` with ``B`` a polynomial, when it is the only one with ``x``
   and every other term is a polynomial;
2. split it into cases (``eq.abs_split``):

   * ``B`` a number: ``u = B`` or ``u = -B`` when ``B > 0``; ``u = 0`` when
     ``B = 0``; no solution when ``B < 0`` (``eq.abs_negative``);
   * otherwise ``(u = B or u = -B) and B \geq 0``: an absolute value is
     never negative;
   * ``|u| = |w|``: ``u = w`` or ``u = -w``;

3. solve each case by the other methods, under the condition, and keep
   the solutions that satisfy it (:mod:`.conditions`).
"""

from __future__ import annotations

from fractions import Fraction

from incal.algebra import poly
from incal.core.rules import Context
from incal.core.steps import Derivation, Param
from incal.ir.build import num
from incal.ir.nodes import EMPTY_SET, Apply, Eq, Expr, Ge, In, Int, Neg, Or, Sym
from incal.solvers.equation.common import Steps, polynomial
from incal.solvers.equation.conditions import Solver, finish, isolate_term, solve_statement, under


def solve_absolute(goal: Eq, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    """Steps for an equation with one absolute value of ``x`` (or one on
    each side), or ``None``."""
    s = Steps(goal)
    left, right = goal.lhs, goal.rhs
    if _is_abs(left) and _is_abs(right) and not (left.free_of(x) or right.free_of(x)):
        assert isinstance(left, Apply) and isinstance(right, Apply)
        u, w = left.args[0], right.args[0]
        cases = Or((Eq(u, w), Eq(u, Neg(w))))
        s.go(cases, "eq.abs_split", "eq-abs-split-abs")
        return _done(s, cases, (), x=x, ctx=ctx, solve=solve)
    found = isolate_term(s, goal, x, _is_abs, "abs")
    if found is None:
        return None
    t, b = found
    assert isinstance(t, Apply)
    u = t.args[0]
    b_expr = polynomial(b, x)
    params: dict[str, Param] = {"value": b_expr}
    if poly.degree(b) <= 0:
        k = b[0] if b else Fraction(0)
        if k < 0:
            s.go(In(x, EMPTY_SET), "eq.abs_negative", "eq-abs-negative", params)
            return s.derivation()
        if k == 0:
            zero = Eq(u, Int(0))
            s.go(zero, "eq.abs_split", "eq-abs-zero", params)
            return _done(s, zero, (), x=x, ctx=ctx, solve=solve)
        cases = Or((Eq(u, b_expr), Eq(u, num(-k))))
        s.go(cases, "eq.abs_split", "eq-abs-split-number", params)
        return _done(s, cases, (), x=x, ctx=ctx, solve=solve)
    cases = Or((Eq(u, b_expr), Eq(u, Neg(b_expr))))
    conditions = (Ge(b_expr, Int(0)),)
    params["condition"] = conditions[0]
    s.go(under(conditions, cases), "eq.abs_split", "eq-abs-split", params)
    return _done(s, cases, conditions, x=x, ctx=ctx, solve=solve)


def _done(
    s: Steps,
    statement: Expr,
    conditions: tuple[Expr, ...],
    *,
    x: Sym,
    ctx: Context,
    solve: Solver,
) -> Derivation | None:
    if not finish(s, statement, conditions, x, ctx, solve=solve_statement(solve)):
        return None
    return s.derivation()


def _is_abs(e: Expr) -> bool:
    return isinstance(e, Apply) and e.fn == "abs" and len(e.args) == 1
