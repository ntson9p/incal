r"""Inequalities with a root of the unknown (docs/06 §4), as in
``\sqrt{x - 1} < 3``, ``\sqrt{x + 2} > x`` or ``\sqrt[3]{x} \ge 2``.

1. isolate the root (``ineq.isolate``, ``ineq.divide``): ``\sqrt[n]{A}
   kind B`` with ``B`` a polynomial, when it is the only root with ``x``
   and every other term is a polynomial;
2. remove it (``ineq.root``):

   * an odd root keeps the order of real numbers: ``A kind B^n``;
   * an even root is defined for ``A \ge 0`` and is never negative. So
     ``\sqrt{A} < B`` exactly when ``A \ge 0``, ``B > 0`` and ``A < B^2``;
     ``\sqrt{A} > B`` exactly when ``A \ge 0`` and ``B < 0``, or ``B \ge 0``
     and ``A > B^2`` (likewise with ``\le``, ``\ge``). With ``B`` a number
     the cases that cannot happen are left out;

3. solve what is left by the other methods, part by part.
"""

from __future__ import annotations

from fractions import Fraction

from incal.algebra import poly
from incal.core.rules import Context
from incal.core.steps import Derivation, Param
from incal.ir.build import num
from incal.ir.nodes import EMPTY_SET, And, Expr, Ge, Gt, In, Int, Le, Lt, Or, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.solvers.equation.common import Steps, is_polynomial, polynomial
from incal.solvers.inequality.common import Relation, Solver, is_inequality, isolate, then_solve

MAX_INDEX = 6
"""The highest root index removed here."""


def solve_radical(goal: Expr, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    """Steps for an inequality with one root of ``x``, or ``None``."""
    if not is_inequality(goal):
        return None
    assert isinstance(goal, Relation)
    s = Steps(goal)
    found = isolate(s, goal, x, _is_root, "root")
    if found is None:
        return None
    t, b, kind = found
    assert isinstance(t, Root)
    n = _index(t)
    a = t.radicand
    if n is None or not is_polynomial(a, x) or kind not in (Lt, Le, Gt, Ge):
        return None
    bound = polynomial(b, x)
    params: dict[str, Param] = {"x": x, "n": n, "radicand": a, "bound": bound}
    power: Expr = Pow(bound, Int(n))
    if poly.degree(b) <= 0:
        power = num((b[0] if b else Fraction(0)) ** n)
    params["power"] = power
    new: Expr
    if n % 2:
        new, key = kind(a, power), "ineq-root-odd"
    elif poly.degree(b) <= 0:
        new, key = _even_against_number(kind, a, b[0] if b else Fraction(0), power, x)
    elif kind in (Lt, Le):
        positive = Gt(bound, Int(0)) if kind is Lt else Ge(bound, Int(0))
        new = And((Ge(a, Int(0)), positive, kind(a, power)))
        key = "ineq-root-less" if kind is Lt else "ineq-root-less-equal"
    else:
        new = Or(
            (
                And((Ge(a, Int(0)), Lt(bound, Int(0)))),
                And((Ge(bound, Int(0)), kind(a, power))),
            )
        )
        key = "ineq-root-greater"
    s.go(new, "ineq.root", key, params)
    return then_solve(s, x, ctx, solve)


def _even_against_number(
    kind: type[Relation], a: Expr, k: Fraction, power: Expr, x: Sym
) -> tuple[Expr, str]:
    """``\\sqrt[n]{A} kind k`` for a number ``k`` and an even ``n``."""
    if kind in (Lt, Le):
        if k < 0 or (k == 0 and kind is Lt):
            return In(x, EMPTY_SET), "ineq-root-never"
        return And((Le(Int(0), a), kind(a, power))), "ineq-root-less-number"
    if k < 0 or (k == 0 and kind is Ge):
        return Ge(a, Int(0)), "ineq-root-defined"
    return kind(a, power), "ineq-root-greater-number"


def _is_root(e: Expr) -> bool:
    return isinstance(e, Root) and _index(e) is not None


def _index(r: Root) -> int | None:
    n = rational_value(r.index)
    if n is None or n.denominator != 1 or not 2 <= n <= MAX_INDEX:
        return None
    return int(n)
