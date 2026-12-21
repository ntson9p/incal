"""Explicit normal-form helpers (docs/03 §4). Nothing here runs implicitly."""

from __future__ import annotations

from fractions import Fraction

from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    Dec,
    Expr,
    Frac,
    Int,
    Mul,
    Neg,
    Pow,
    Rat,
    Sym,
    Wild,
    WildSeq,
    int_text,
)

_MAX_EXPONENT = 10_000  # guard against 2^(10^9) during exact folding


def rational_value(expr: Expr) -> Fraction | None:
    """The exact rational value of a purely numeric rational sub-tree, or
    ``None`` (symbols, constants such as π, roots, division by zero, huge
    exponents)."""
    if isinstance(expr, Int):
        return Fraction(expr.value)
    if isinstance(expr, Rat):
        return Fraction(expr.p, expr.q)
    if isinstance(expr, Dec):
        return Fraction(expr.text)
    if isinstance(expr, Neg):
        v = rational_value(expr.arg)
        return None if v is None else -v
    if isinstance(expr, Add):
        total = Fraction(0)
        for t in expr.terms:
            v = rational_value(t)
            if v is None:
                return None
            total += v
        return total
    if isinstance(expr, Mul):
        prod = Fraction(1)
        for f in expr.factors:
            v = rational_value(f)
            if v is None:
                return None
            prod *= v
        return prod
    if isinstance(expr, Frac):
        n, d = rational_value(expr.num), rational_value(expr.den)
        if n is None or d is None or d == 0:
            return None
        return n / d
    if isinstance(expr, Pow):
        b, e = rational_value(expr.base), rational_value(expr.exp)
        if b is None or e is None or e.denominator != 1 or abs(e) > _MAX_EXPONENT:
            return None
        if b == 0 and e <= 0:  # 0^0 and 0^(-n) are undefined
            return None
        return b ** int(e)
    return None


def is_numeric(expr: Expr) -> bool:
    """True if the tree contains no symbols or wildcards (constants such as
    π count as numeric)."""
    return not any(isinstance(n, (Sym, Wild, WildSeq)) for _, n in expr.walk())


def is_rational_literal(expr: Expr) -> bool:
    """True for a single readable number: ``3``, ``-3``, ``\\frac{1}{2}``,
    ``-\\frac{1}{2}`` (what :func:`incal.ir.build.num` produces)."""
    if isinstance(expr, Neg):
        expr = expr.arg
    if isinstance(expr, (Int, Rat)):
        return True
    return isinstance(expr, Frac) and isinstance(expr.num, Int) and isinstance(expr.den, Int)


def numeric_fold(expr: Expr) -> Expr | None:
    """Evaluate a purely rational sub-tree to its readable number, or ``None``
    if it is not rational or is already a single number."""
    if is_rational_literal(expr):
        return None
    v = rational_value(expr)
    return None if v is None else num(v)


def flatten(expr: Expr) -> Expr:
    """Merge nested ``Add`` into ``Add`` and ``Mul`` into ``Mul``,
    recursively, keeping operand order."""
    kids = tuple(flatten(c) for c in expr.children())
    if isinstance(expr, (Add, Mul)):
        cls = type(expr)
        merged: list[Expr] = []
        for k in kids:
            if type(k) is cls:
                merged.extend(k.children())
            else:
                merged.append(k)
        return expr.rebuild(tuple(merged))
    return expr.rebuild(kids) if kids else expr


def canonical_key(expr: Expr) -> str:
    """An order-independent textual key: equal for trees that differ only in
    the order of ``Add``/``Mul`` operands or in nesting of ``Add``/``Mul``.

    Used for cache keys, memoization and deterministic sorting. It is *not*
    a mathematical normal form (``x + x`` and ``2x`` have different keys).
    """
    return _key(flatten(expr))


def _key(expr: Expr) -> str:
    kids = [_key(c) for c in expr.children()]
    if isinstance(expr, (Add, Mul)):
        kids.sort()
    head = ",".join(int_text(h) if type(h) is int else repr(h) for h in expr.head())
    return f"{head}({';'.join(kids)})" if kids else head
