"""Helpers of the equation methods: reading sides as polynomials and
building steps. Exact and deterministic; a helper may refuse (``None``)
but never guesses."""

from __future__ import annotations

from collections.abc import Mapping
from fractions import Fraction

from incal.algebra import poly
from incal.core.steps import Derivation, Level, Param, Step
from incal.ir.build import add
from incal.ir.nodes import Add, Approx, Eq, Expr, Frac, Mul, Neg, Pow, Sym
from incal.ir.normal import rational_value
from incal.solvers.integral.common import as_poly, poly_expr, rewrite_step


def is_solved(e: Expr, x: Sym) -> bool:
    """``x = a`` with ``a`` free of ``x``."""
    return isinstance(e, Eq) and e.lhs == x and e.rhs.free_of(x)


def is_value(e: Expr, x: Sym) -> bool:
    """``x = a`` with ``a`` free of ``x``, or a numerical root ``x \\approx d``
    (ADR-0017 §7)."""
    return is_solved(e, x) or (isinstance(e, Approx) and e.lhs == x and e.rhs.free_of(x))


def is_polynomial(e: Expr, x: Sym) -> bool:
    """``e`` is written as a polynomial in ``x``: sums, products, numbers
    and powers with whole exponents of ``x``, divided by numbers only. A
    form such as ``\\frac{x}{x}`` or ``\\sqrt{x}\\sqrt{x}`` is not: reading it
    as ``1`` or ``x`` would forget where it is undefined."""
    if e.free_of(x) or e == x:
        return True
    if isinstance(e, Add):
        return all(is_polynomial(t, x) for t in e.terms)
    if isinstance(e, Mul):
        return all(is_polynomial(f, x) for f in e.factors)
    if isinstance(e, Neg):
        return is_polynomial(e.arg, x)
    if isinstance(e, Frac):
        return e.den.free_of(x) and is_polynomial(e.num, x)
    if isinstance(e, Pow):
        n = rational_value(e.exp)
        return n is not None and n.denominator == 1 and n >= 0 and is_polynomial(e.base, x)
    return False


def sides(eq: Eq, x: Sym) -> tuple[poly.Poly, poly.Poly] | None:
    """Both sides as polynomials in ``x`` with rational coefficients."""
    if not (is_polynomial(eq.lhs, x) and is_polynomial(eq.rhs, x)):
        return None
    left, right = as_poly(eq.lhs, x), as_poly(eq.rhs, x)
    if left is None or right is None:
        return None
    return left, right


def plain(side: Expr, x: Sym) -> bool:
    """A side written as a polynomial already: a sum of terms ``c``,
    ``c x^n``, ``\\frac{x^n}{c}`` or ``\\frac{c x^n}{d}`` (numbers ``c``, ``d``),
    each power of ``x`` once, so there is nothing to multiply out or
    collect. A term ``0`` beside others, or a coefficient ``1`` written
    out (``1x``), is not plain: it still has to be dropped."""
    terms = side.terms if isinstance(side, Add) else (side,)
    seen: set[int] = set()
    for t in terms:
        if len(terms) > 1 and rational_value(t) == 0:
            return False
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
        c = rational_value(t.factors[0])
        if len(t.factors) != 2 or not c or c == 1:
            return None  # a coefficient 0 (0x) or 1 (1x) is dropped first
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


def one_fraction(e: Expr) -> Expr:
    """A sum of fractions with one denominator written over it, a positive
    term first: ``\\frac{4\\sqrt{6}}{5} - \\frac{1}{5}`` is
    ``\\frac{4\\sqrt{6} - 1}{5}``."""
    if not isinstance(e, Add):
        return e
    tops: list[Expr] = []
    den: Expr | None = None
    for t in e.terms:
        negative = isinstance(t, Neg)
        body = t.arg if isinstance(t, Neg) else t
        if not isinstance(body, Frac) or rational_value(body.den) is None:
            return e
        if den is not None and body.den != den:
            return e
        den = body.den
        tops.append(Neg(body.num) if negative else body.num)
    if den is None:
        return e
    positive = [k for k, t in enumerate(tops) if not isinstance(t, Neg)]
    if positive and positive[0] > 0:
        tops.insert(0, tops.pop(positive[0]))
    return Frac(add(*tops), den)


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


class Steps:
    """The steps so far and the statement they reach."""

    def __init__(self, start: Expr) -> None:
        self.start = start
        self.steps: list[Step] = []
        self.current: Expr = start

    def go(
        self,
        new: Expr,
        rule_id: str,
        message: str,
        params: Mapping[str, Param] | None = None,
        level: Level = Level.MAJOR,
    ) -> None:
        self.steps.append(step(rule_id, message, self.current, new, params, level=level))
        self.current = new

    def derivation(self) -> Derivation:
        if not self.steps:
            return Derivation.identity(self.start)
        return Derivation(self.start, self.current, tuple(self.steps), float(len(self.steps)))
