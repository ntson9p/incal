"""Routing of sums, products and series (ADR-0019 §2–3).

* ``auto``: an expression made of sums and products, finite or infinite
  (``\\sum_{k=1}^{n} k^2``, ``2\\sum_{k=1}^{n} k + n``): kind ``sum``.
* ``convergence``: one infinite sum or product: kind ``convergence``.
* ``taylor``: a function, then ``x=a`` (the centre, 0 without it) and
  ``n=4`` (the degree): kind ``taylor``.
* ``series``: the same, with ``x=\\infty`` and one side (``x=0^+``) too: kind
  ``expansion``.
"""

from __future__ import annotations

from typing import Final

from incal.ir.nodes import (
    COMBINATORIAL,
    And,
    Apply,
    Approx,
    At,
    BigOperator,
    Bounds,
    Claim,
    Const,
    ConstKind,
    Derivative,
    Domain,
    Eq,
    Expr,
    Ge,
    Gt,
    In,
    Int,
    Integral,
    Le,
    Limit,
    Lt,
    Ne,
    Neg,
    Or,
    Sym,
    Table,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.router.analysis import function_definition
from incal.router.problem import Expansion, Function, Problem, RouteError

EXPANSION_TASKS: Final = ("taylor", "series")
TASKS: Final = ("convergence", *EXPANSION_TASKS)
"""Every task of ADR-0019 besides ``auto``."""

_SIDES: Final = {"from_right": "+", "from_left": "-"}
MAX_DEGREE: Final = 20
"""The highest degree of a Taylor polynomial or an expansion."""


def has_sums(expr: Expr) -> bool:
    """A ``\\sum`` or ``\\prod`` stands in the input."""
    return any(isinstance(n, BigOperator) for _, n in expr.walk())


def whole_letters(expr: Expr) -> tuple[Sym, ...]:
    """The letters that stand for whole numbers (ADR-0019 §3)."""
    return tuple(s for s in expr.free_symbols() if s.domain is Domain.INTEGER)


def series_problem(expr: Expr, task: str) -> Problem:
    """The problem for a task of ADR-0019."""
    if task == "convergence":
        return _convergence_problem(expr)
    return _expansion_problem(expr, task)


# -- sums and products ---------------------------------------------------------------------
def sum_problem(expr: Expr, task: str) -> Problem:
    """An expression with sums or products in it, under ``auto``."""
    if task != "auto":
        raise RouteError(
            "route-sum-task",
            "a sum or a product takes the task auto (its value) or convergence",
        )
    nodes = [n for _, n in expr.walk()]
    if any(isinstance(n, _CALCULUS) for n in nodes):
        raise RouteError(
            "route-sum-calculus",
            "a sum together with a derivative, an integral or a limit is not supported yet",
        )
    if any(isinstance(n, _STATEMENTS) for n in nodes):
        raise RouteError("route-sum-form", "write the sum or product alone, without an equation")
    for n in nodes:
        if isinstance(n, BigOperator):
            _check_bounds(n)
    first = next(n for n in nodes if isinstance(n, BigOperator))
    return Problem("auto", expr, first.var, kind="sum")


def factorial_problem(expr: Expr, task: str) -> Problem | None:
    """``5!``, ``\\binom{10}{3}``, ``\\frac{(n+1)!}{n!}`` under ``auto``: a
    number, or an expression in whole-number letters only, to work out."""
    if task != "auto" or not any(
        isinstance(n, Apply) and n.fn in COMBINATORIAL for _, n in expr.walk()
    ):
        return None
    if any(isinstance(n, (*_STATEMENTS, *_CALCULUS)) for _, n in expr.walk()):
        return None
    if any(s.domain is not Domain.INTEGER for s in expr.free_symbols()):
        return None
    return Problem("auto", expr, None, kind="sum")


_CALCULUS: Final = (Derivative, At, Bounds, Integral, Limit)

_STATEMENTS: Final = (Eq, Approx, Ne, Lt, Le, Gt, Ge, And, Or, In, Tuple, Table, Claim)
"""Relations, lists and claims: not a part of an expression."""


def _check_bounds(n: BigOperator) -> None:
    """Whole bounds, or ``∞`` at the top; numbers in the right order."""
    lower, upper = rational_value(n.lower), rational_value(n.upper)
    whole = all(v is None or v.denominator == 1 for v in (lower, upper))
    infinite = any(isinstance(x, Const) for _, x in n.lower.walk()) or (
        not n.is_infinite and any(isinstance(x, Const) for _, x in n.upper.walk())
    )
    if not whole or infinite:
        raise RouteError(
            "route-sum-bounds",
            "the bounds are whole numbers or letters, and the upper one can be \\infty",
        )
    if lower is not None and upper is not None and upper < lower - 1:
        raise RouteError("route-sum-order", "the upper bound is below the lower bound")


def _convergence_problem(expr: Expr) -> Problem:
    inner = [] if not isinstance(expr, BigOperator) else [n for _, n in expr.expr.walk()]
    if not (isinstance(expr, BigOperator) and expr.is_infinite) or any(
        isinstance(n, BigOperator) and n.is_infinite for n in inner
    ):
        raise RouteError(
            "route-convergence-form",
            "write one infinite sum, such as \\sum_{n=1}^{\\infty} \\frac{1}{n^2}",
        )
    if any(isinstance(n, _CALCULUS) for _, n in expr.walk()):
        raise RouteError(
            "route-sum-calculus",
            "a sum together with a derivative, an integral or a limit is not supported yet",
        )
    _check_bounds(expr)
    return Problem("convergence", expr, expr.var, kind="convergence")


# -- expansions ----------------------------------------------------------------------------
def _expansion_problem(expr: Expr, task: str) -> Problem:
    items = expr.items if isinstance(expr, Tuple) and "bare" in expr.hints() else (expr,)
    whole = whole_letters(items[0])
    if has_sums(items[0]) or (whole and task == "taylor"):
        raise RouteError(
            "route-taylor-form", "write a function of x, not a sum, a factorial or a binomial"
        )
    name, args, body = function_definition(items[0])
    x = _variable(args, body)
    centre: Expr | None = None
    degree: int | None = None
    side: str | None = None
    for item in items[1:]:
        if isinstance(item, Claim) and item.kind in _SIDES and task == "taylor":
            raise RouteError(
                "route-taylor-side", 'one side of a number, such as x=0^+, needs the task "series"'
            )
        if (
            isinstance(item, Claim)
            and item.kind in _SIDES
            and item.items[0] == x
            and centre is None
        ):
            centre, side = _centre(item.items[1], "taylor"), _SIDES[item.kind]
            continue
        if not (isinstance(item, Eq) and isinstance(item.lhs, Sym)):
            raise RouteError(
                "route-taylor-form",
                "after the function write its centre, x=a, and its degree, n=4",
            )
        if item.lhs == x and centre is None:
            centre = _centre(item.rhs, task)
        elif item.lhs.name == "n" and degree is None and x.name != "n":
            degree = _degree(item.rhs)
        else:
            raise RouteError(
                "route-taylor-form",
                f"after the function write its centre, {x.name}=a, and its degree, n=4",
            )
    if whole and centre is None:
        centre = Const(ConstKind.INF)
    if whole and centre != Const(ConstKind.INF):
        raise RouteError(
            "route-series-whole",
            f"{x.name} is a whole number here, so write {x.name}=\\infty after the expression",
        )
    fn = Function(name, (x,), body)
    where = Expansion(fn, centre if centre is not None else Int(0), degree, side)
    kind = "taylor" if task == "taylor" else "expansion"
    at: Expr = Eq(x, where.centre)
    if side is not None:
        at = Claim("from_right" if side == "+" else "from_left", (x, where.centre))
    parts: tuple[Expr, ...] = (Eq(fn.call, body), at)
    if degree is not None:
        parts = (*parts, Eq(Sym("n"), Int(degree)))
    return Problem(task, Tuple(parts), x, kind=kind, shown=expr, function=fn, expansion=where)


def _variable(args: tuple[Sym, ...] | None, body: Expr) -> Sym:
    """The one variable: the argument of ``f(x) = …``, else the only letter
    (``x`` for a constant)."""
    letters = args if args is not None else body.free_symbols() or (Sym("x"),)
    others = [s for s in body.free_symbols() if s not in letters]
    if len(letters) != 1 or others:
        raise RouteError(
            "route-taylor-variables",
            "a series takes a function of one variable, without other letters",
        )
    return letters[0]


def _centre(a: Expr, task: str) -> Expr:
    """A number; ``\\infty`` and ``-\\infty`` for ``series`` only."""
    ends = (ConstKind.INF, ConstKind.NEG_INF)
    if a == Neg(Const(ConstKind.INF)):
        a = Const(ConstKind.NEG_INF)
    infinite = any(isinstance(n, Const) and n.kind in ends for _, n in a.walk())
    at_infinity = task == "series" and isinstance(a, Const)
    if a.free_symbols() or (infinite and not at_infinity):
        raise RouteError(
            "route-taylor-centre",
            "the centre is a number, as in x=1 (for the task series also x=\\infty)",
        )
    return a


def _degree(n: Expr) -> int:
    v = rational_value(n)
    if v is None or v.denominator != 1 or not 0 <= v <= MAX_DEGREE:
        raise RouteError(
            "route-taylor-degree", f"the degree is a whole number from 0 to {MAX_DEGREE}"
        )
    return int(v)
