r"""Inequalities with an absolute value of the unknown (docs/06 §4), as in
``|2x - 1| < 5``, ``|x - 3| \ge 2`` or ``|x - 1| < |x + 3|``.

1. isolate the absolute value (``ineq.isolate``, ``ineq.divide``):
   ``|u| kind B`` with ``B`` a polynomial, when it is the only one with
   ``x`` and every other term is a polynomial;
2. remove it (``ineq.abs``):

   * ``|u| < B`` exactly when ``-B < u < B``, and ``|u| > B`` exactly when
     ``u < -B`` or ``u > B`` (likewise with ``\le``, ``\ge``), whatever
     ``B`` is;
   * ``B`` a number: an absolute value is never negative, so
     ``|u| < B`` has no solution for ``B \le 0`` and ``|u| > B`` holds
     for every ``x`` when ``B < 0``; ``|u| \le 0`` is ``u = 0`` and
     ``|u| > 0`` is ``u \ne 0``;
   * ``|u| kind |w|``: both sides are not negative, so we square them;

3. solve what is left by the other methods (a chain, an ``or`` of two
   inequalities, or a polynomial inequality).
"""

from __future__ import annotations

from fractions import Fraction

from incal.algebra import poly
from incal.core.rules import Context
from incal.core.steps import Derivation, Param
from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    And,
    Apply,
    Eq,
    Expr,
    Ge,
    Gt,
    In,
    Int,
    Le,
    Lt,
    Ne,
    Or,
    Pow,
    Sym,
)
from incal.solvers.equation.common import Steps, is_polynomial, polynomial
from incal.solvers.inequality.common import Relation, Solver, is_inequality, isolate, then_solve


def solve_absolute(goal: Expr, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    """Steps for an inequality with one absolute value of ``x`` (or one on
    each side), or ``None``."""
    if not is_inequality(goal):
        return None
    assert isinstance(goal, Relation)
    s = Steps(goal)
    left, right = goal.lhs, goal.rhs
    if _is_abs(left) and _is_abs(right) and not (left.free_of(x) or right.free_of(x)):
        assert isinstance(left, Apply) and isinstance(right, Apply)
        u, w = left.args[0], right.args[0]
        if not (is_polynomial(u, x) and is_polynomial(w, x)):
            return None
        squared = type(goal)(Pow(u, Int(2)), Pow(w, Int(2)))
        s.go(squared, "ineq.abs", "ineq-abs-square")
        return then_solve(s, x, ctx, solve)
    found = isolate(s, goal, x, _is_abs, "abs")
    if found is None:
        return None
    t, b, kind = found
    assert isinstance(t, Apply)
    u = t.args[0]
    if not is_polynomial(u, x):
        return None
    bound = polynomial(b, x)
    negative = polynomial(poly.scale(b, Fraction(-1)), x)
    params: dict[str, Param] = {"bound": bound, "negative": negative, "x": x}
    if poly.degree(b) <= 0:
        k = b[0] if b else Fraction(0)
        new, key = _against_number(kind, u, k, (bound, negative), x)
    elif kind in (Lt, Le):
        new, key = And((kind(negative, u), kind(u, bound))), "ineq-abs-between"
    elif kind in (Gt, Ge):
        lower = Lt if kind is Gt else Le
        new, key = Or((lower(u, negative), kind(u, bound))), "ineq-abs-outside"
    else:
        return None
    s.go(new, "ineq.abs", key, params)
    return then_solve(s, x, ctx, solve)


def _against_number(
    kind: type[Relation], u: Expr, k: Fraction, bounds: tuple[Expr, Expr], x: Sym
) -> tuple[Expr, str]:
    """``|u| kind k`` for a number ``k`` (``bounds``: ``k`` and ``-k``),
    without the absolute value."""
    bound, negative = bounds
    if kind in (Lt, Le):
        if k < 0 or (k == 0 and kind is Lt):
            return In(x, EMPTY_SET), "ineq-abs-never"
        if k == 0:
            return Eq(u, Int(0)), "ineq-abs-zero"
        return And((kind(negative, u), kind(u, bound))), "ineq-abs-between"
    if kind is Ne:
        if k < 0:
            return In(x, REALS), "ineq-abs-always"
        if k == 0:
            return Ne(u, Int(0)), "ineq-abs-not-zero"
        return And((Ne(u, bound), Ne(u, negative))), "ineq-abs-ne"
    if k < 0 or (k == 0 and kind is Ge):
        return In(x, REALS), "ineq-abs-always"
    if k == 0:
        return Ne(u, Int(0)), "ineq-abs-not-zero"
    lower = Lt if kind is Gt else Le
    return Or((lower(u, negative), kind(u, bound))), "ineq-abs-outside"


def _is_abs(e: Expr) -> bool:
    return isinstance(e, Apply) and e.fn == "abs" and len(e.args) == 1
