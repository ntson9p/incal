r"""Equations with a root of the unknown (docs/06 §4), as in
``\sqrt{x+1} = x - 1``, ``\sqrt[3]{x-1} = 2`` or
``\sqrt{x+2} = \sqrt{2x-3}``.

1. isolate the root (``eq.isolate``, ``eq.divide``): ``\sqrt[n]{A} = B``
   with ``B`` a polynomial, when the root is the only one with ``x`` and
   every other term is a polynomial;
2. raise both sides to the power ``n`` (``eq.raise_power``):

   * ``n`` odd: ``A = B^n``, the same solutions (an odd root takes each
     real value once);
   * ``n`` even and ``B`` a number: ``A = B^n`` when ``B \geq 0``; no
     solution when ``B < 0`` (``eq.root_negative``);
   * ``n`` even otherwise: ``A = B^n`` and ``B \geq 0``, which keeps the
     solutions (an even root is never negative);
   * ``\sqrt[n]{A} = \sqrt[n]{C}``: ``A = C`` and ``A \geq 0`` (or
     ``C \geq 0``, the simpler of the two), for even ``n``;

3. solve the new equation by the other methods, under the condition, and
   keep the solutions that satisfy it (:mod:`.conditions`).

Two roots that are not alone on the two sides (``\sqrt{x} + \sqrt{x-5} =
5``) are not handled here.
"""

from __future__ import annotations

from fractions import Fraction

from incal.algebra import poly
from incal.core.rules import Context
from incal.core.steps import Derivation, Param
from incal.ir.build import num
from incal.ir.nodes import EMPTY_SET, Eq, Expr, Ge, In, Int, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.solvers.equation.common import Steps, polynomial
from incal.solvers.equation.conditions import Solver, finish, isolate_term, solve_statement, under
from incal.solvers.integral.common import as_poly

MAX_INDEX = 12
"""Roots of a higher index are left to other methods."""


def solve_radical(goal: Eq, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    """Steps for an equation with one root of ``x`` (or a root on each
    side, of the same index), or ``None``."""
    s = Steps(goal)
    both = _two_roots(goal, x)
    if both is not None:
        a, c, n = both
        statement = Eq(a, c)
        conditions: tuple[Expr, ...] = ()
        params: dict[str, Param] = {"n": n}
        if n % 2:
            key = _odd(n)
        else:
            keep = min((a, c), key=lambda e: _size(e, x))
            conditions = (Ge(keep, Int(0)),)
            key = "eq-square-both-roots" if n == 2 else "eq-raise-even-roots"
            params["condition"] = conditions[0]
        s.go(under(conditions, statement), "eq.raise_power", key, params)
        return _done(s, statement, conditions, x=x, ctx=ctx, solve=solve)
    found = isolate_term(s, goal, x, _is_root, "root")
    if found is None:
        return None
    root, b = found
    assert isinstance(root, Root)
    index = _index(root)
    if index is None:
        return None
    return _raise(s, root.radicand, b, index, x=x, ctx=ctx, solve=solve)


def _raise(
    s: Steps, a: Expr, b: poly.Poly, n: int, *, x: Sym, ctx: Context, solve: Solver
) -> Derivation | None:
    r"""From ``\sqrt[n]{a} = b``: raise both sides to the power ``n``."""
    b_expr = polynomial(b, x)
    params: dict[str, Param] = {"n": n, "value": b_expr}
    conditions: tuple[Expr, ...] = ()
    statement: Expr
    if poly.degree(b) <= 0:
        k = b[0] if b else Fraction(0)
        if n % 2 == 0 and k < 0:
            s.go(In(x, EMPTY_SET), "eq.root_negative", "eq-root-never-negative", params)
            return s.derivation()
        statement = Eq(a, num(k**n))
        even = "eq-square-both-number" if n == 2 else "eq-raise-even-number"
        key = _odd(n) if n % 2 else even
    else:
        statement = Eq(a, Pow(b_expr, Int(n)))
        key = _odd(n)
        if n % 2 == 0:
            conditions = (Ge(b_expr, Int(0)),)
            key = "eq-square-both" if n == 2 else "eq-raise-even"
            params["condition"] = conditions[0]
    s.go(under(conditions, statement), "eq.raise_power", key, params)
    return _done(s, statement, conditions, x=x, ctx=ctx, solve=solve)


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


def _odd(n: int) -> str:
    return "eq-cube-both" if n == 3 else "eq-raise-odd"


def _is_root(e: Expr) -> bool:
    return isinstance(e, Root)


def _index(r: Root) -> int | None:
    n = rational_value(r.index)
    if n is None or n.denominator != 1 or not 2 <= n <= MAX_INDEX:
        return None
    return int(n)


def _two_roots(goal: Eq, x: Sym) -> tuple[Expr, Expr, int] | None:
    """``(A, C, n)`` for ``\\sqrt[n]{A} = \\sqrt[n]{C}``, both with ``x``."""
    left, right = goal.lhs, goal.rhs
    if not (isinstance(left, Root) and isinstance(right, Root)):
        return None
    if left.free_of(x) or right.free_of(x):
        return None
    n, m = _index(left), _index(right)
    if n is None or n != m:
        return None
    return left.radicand, right.radicand, n


def _size(e: Expr, x: Sym) -> tuple[int, int]:
    """Simpler first: lower degree, then fewer nodes."""
    p = as_poly(e, x)
    return (poly.degree(p) if p is not None else 99, sum(1 for _ in e.walk()))
