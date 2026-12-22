"""Convenience constructors for IR nodes.

None of these simplify. ``add(a)`` returns ``a`` and ``add()`` returns
``0`` only because an ``Add`` needs two terms; nothing else is folded.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    Add,
    And,
    Apply,
    Const,
    ConstKind,
    Derivative,
    Domain,
    Eq,
    Expr,
    Frac,
    In,
    Int,
    Mul,
    Neg,
    Or,
    Pow,
    Root,
    Sym,
    Tuple,
)

E = Const(ConstKind.E)
PI = Const(ConstKind.PI)
I = Const(ConstKind.I)  # noqa: E741 - the imaginary unit
INF = Const(ConstKind.INF)
ZERO = Int(0)
ONE = Int(1)
TWO = Int(2)


def sym(name: str, domain: Domain = Domain.REAL) -> Sym:
    """A symbol, real by default."""
    return Sym(name, domain)


def num(value: int | Fraction) -> Expr:
    """A number in its *readable* form: ``-3`` → ``Neg(3)``,
    ``-1/2`` → ``Neg(Frac(1, 2))``."""
    value = Fraction(value)
    magnitude = abs(value)
    if magnitude.denominator == 1:
        node: Expr = Int(magnitude.numerator)
    else:
        node = Frac(Int(magnitude.numerator), Int(magnitude.denominator))
    return Neg(node) if value < 0 else node


def add(*terms: Expr) -> Expr:
    """A sum in the given order (no flattening, no folding)."""
    if not terms:
        return ZERO
    if len(terms) == 1:
        return terms[0]
    return Add(tuple(terms))


def mul(*factors: Expr) -> Expr:
    """A product in the given order (no flattening, no folding)."""
    if not factors:
        return ONE
    if len(factors) == 1:
        return factors[0]
    return Mul(tuple(factors))


def sub(a: Expr, b: Expr) -> Expr:
    """``a - b`` as ``Add(a, Neg(b))``."""
    return Add((a, Neg(b)))


def neg(a: Expr) -> Expr:
    """``-a``."""
    return Neg(a)


def frac(num_: Expr, den: Expr) -> Expr:
    """A written fraction."""
    return Frac(num_, den)


def power(base: Expr, exp: Expr | int) -> Expr:
    """``base ^ exp``; an int exponent is converted with :func:`num`."""
    return Pow(base, num(exp) if isinstance(exp, int) else exp)


def sqrt(x: Expr) -> Expr:
    """``\\sqrt{x}``."""
    return Root(x, Int(2))


def apply(fn: str, *args: Expr) -> Expr:
    """Function application."""
    return Apply(fn, tuple(args))


def sin(x: Expr) -> Expr:
    """``\\sin x``."""
    return Apply("sin", (x,))


def cos(x: Expr) -> Expr:
    """``\\cos x``."""
    return Apply("cos", (x,))


def exp(x: Expr) -> Expr:
    """``e^x`` written as a function."""
    return Apply("exp", (x,))


def ln(x: Expr) -> Expr:
    """Natural logarithm."""
    return Apply("ln", (x,))


def deriv(expr: Expr, var: Sym, order: int = 1) -> Derivative:
    """``d^order/dvar^order expr``."""
    return Derivative(expr, var, order)


def unknowns_of(unknowns: Sequence[Sym]) -> Expr:
    """The unknowns of a system as one element: ``x`` alone, or the tuple
    ``(x, y)``."""
    return unknowns[0] if len(unknowns) == 1 else Tuple(tuple(unknowns))


def system_answer(points: Sequence[Sequence[Expr | None]], unknowns: Sequence[Sym]) -> Expr:
    """The solved form of the real solutions of a system (ADR-0017 §6):
    a point is ``x = a and y = b``, several points are an ``or`` of them,
    and none is ``(x, y) \\in \\varnothing``. A value ``None`` marks a free
    unknown, stated as ``y \\in \\mathbb{R}`` (the other values are then
    written in terms of it)."""
    cases: list[Expr] = []
    for point in points:
        items: list[Expr] = [
            In(u, REALS) if v is None else Eq(u, v) for u, v in zip(unknowns, point, strict=True)
        ]
        cases.append(items[0] if len(items) == 1 else And(tuple(items)))
    if not cases:
        return In(unknowns_of(unknowns), EMPTY_SET)
    return cases[0] if len(cases) == 1 else Or(tuple(cases))
