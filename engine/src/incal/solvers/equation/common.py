"""Helpers of the equation methods: reading sides as polynomials and
building steps. Exact and deterministic; a helper may refuse (``None``)
but never guesses."""

from __future__ import annotations

from collections.abc import Mapping
from fractions import Fraction

from incal.algebra import poly
from incal.core.steps import Level, Param, Step
from incal.ir.nodes import Add, Eq, Expr, Frac, Mul, Neg, Pow, Sym
from incal.ir.normal import rational_value
from incal.solvers.integral.common import as_poly, poly_expr, rewrite_step


def is_solved(e: Expr, x: Sym) -> bool:
    """``x = a`` with ``a`` free of ``x``."""
    return isinstance(e, Eq) and e.lhs == x and e.rhs.free_of(x)


def sides(eq: Eq, x: Sym) -> tuple[poly.Poly, poly.Poly] | None:
    """Both sides as polynomials in ``x`` with rational coefficients."""
    left, right = as_poly(eq.lhs, x), as_poly(eq.rhs, x)
    if left is None or right is None:
        return None
    return left, right


def plain(side: Expr, x: Sym) -> bool:
    """A side written as a polynomial already: a sum of terms ``c``,
    ``c x^n``, ``\\frac{x^n}{c}`` or ``\\frac{c x^n}{d}`` (numbers ``c``, ``d``),
    each power of ``x`` once, so there is nothing to multiply out or
    collect."""
    terms = side.terms if isinstance(side, Add) else (side,)
    seen: set[int] = set()
    for t in terms:
        power = _monomial_power(t.arg if isinstance(t, Neg) else t, x)
        if power is None or power in seen:
            return False
        seen.add(power)
    return True


def _monomial_power(t: Expr, x: Sym) -> int | None:
    """``n`` for a term ``c x^n`` written in one of the plain forms."""
    if isinstance(t, Frac):
        if rational_value(t.den) is None:
            return None
        if rational_value(t.num) is not None:
            return 0
        t = t.num
    if isinstance(t, Mul):
        if len(t.factors) != 2 or rational_value(t.factors[0]) is None:
            return None
        t = t.factors[1]
    if rational_value(t) is not None:
        return 0
    if t == x:
        return 1
    if isinstance(t, Pow) and t.base == x:
        n = rational_value(t.exp)
        if n is not None and n.denominator == 1 and n > 1:
            return int(n)
    return None


def coefficient(p: poly.Poly, i: int) -> Fraction:
    """The coefficient of ``x^i`` (0 beyond the degree)."""
    return p[i] if i < len(p) else Fraction(0)


def polynomial(p: poly.Poly, x: Sym) -> Expr:
    """``p`` in descending powers of ``x``."""
    return poly_expr(p, x)


def equation(left: poly.Poly, right: poly.Poly, x: Sym) -> Eq:
    """The equation ``left = right`` with tidy sides."""
    return Eq(polynomial(left, x), polynomial(right, x))


def step(
    rule_id: str,
    message: str,
    before: Expr,
    after: Expr,
    params: Mapping[str, Param] | None = None,
    *,
    cost: float = 1.0,
    level: Level = Level.MAJOR,
) -> Step:
    """One step on the whole equation."""
    return rewrite_step(rule_id, message, before, after, params, cost=cost, level=level)
