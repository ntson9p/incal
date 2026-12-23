r"""Gosper's algorithm: a term as the difference of two neighbours.

For a term ``t(k)`` whose quotient ``\frac{t(k+1)}{t(k)}`` is a rational
function of ``k`` (factorials, binomials, powers ``q^k``, rational
functions), the algorithm finds ``T`` with ``t(k) = T(k+1) - T(k)``, or
shows that no such ``T`` with a rational ``\frac{T}{t}`` exists:

1. ``\frac{t(k+1)}{t(k)} = \frac{p(k+1)}{p(k)} \cdot \frac{q(k)}{r(k+1)}``
   with polynomials such that ``q(k)`` and ``r(k+j)`` have no common factor
   for ``j \ge 1``;
2. a polynomial ``s`` with ``p(k) = q(k) s(k+1) - r(k) s(k)``;
3. ``T(k) = \frac{r(k) s(k)}{p(k)} t(k)``.

(R. W. Gosper, 1978; Petkovšek, Wilf, Zeilberger, *A = B*, chapter 5.)
"""

from __future__ import annotations

from fractions import Fraction
from typing import Final

from incal.algebra import poly
from incal.algebra.factorials import absorb_factors, cancel_factorials, has_combinatorial
from incal.algebra.simplify import simplified, tidy
from incal.algebra.terms import read_sum
from incal.ir.build import add, mul
from incal.ir.nodes import Apply, Expr, Frac, Int, Neg, Pow, Sum, Sym
from incal.ir.subst import substitute
from incal.solvers.integral.common import as_poly, poly_expr
from incal.solvers.sums.forms import combined, whole_number
from incal.solvers.sums.telescope import normal
from incal.verify.evaluate import exact_value

MAX_DISPERSION: Final = 20
MAX_DEGREE: Final = 8

ONE: Final[poly.Poly] = (Fraction(1),)


def neighbours(op: Sum) -> Expr | None:
    """The term of ``op`` as ``T(k+1) - T(k)`` with a ``T`` that has a value
    at the lower bound; terms with a positive sign first."""
    k = op.var
    t = _without_binomials(op.expr, k)
    ratio = term_ratio(t, k)
    if ratio is None:
        return None
    r = gosper(*ratio)
    if r is None:
        return None
    top, bottom = r
    here = _tidied(mul(Frac(poly_expr(top, k), poly_expr(bottom, k)), t))
    there = _tidied(substitute(here, {k: add(k, Int(1))}))
    lower = whole_number(op.lower)
    if lower is not None and exact_value(here, {k: Fraction(lower)}) is None:
        return None
    if isinstance(here, Neg) and isinstance(there, Neg):
        return add(here.arg, Neg(there.arg))
    return add(there, _minus(here))


def _minus(e: Expr) -> Expr:
    return e.arg if isinstance(e, Neg) else Neg(e)


def _tidied(e: Expr) -> Expr:
    return tidy(absorb_factors(simplified(cancel_factorials(tidy(normal(e))))))


def _without_binomials(t: Expr, k: Sym) -> Expr:
    """Binomials that contain the index as quotients of factorials."""
    if isinstance(t, Apply) and t.fn == "binomial" and not t.free_of(k):
        a, b = t.args
        below = combined(add(a, Neg(b)))
        fact = [Apply("factorial", (u,)) for u in (a, b, below)]
        return Frac(fact[0], mul(fact[1], fact[2]))
    kids = t.children()
    new = tuple(_without_binomials(c, k) for c in kids)
    return t if new == kids else t.rebuild(new)


def term_ratio(t: Expr, k: Sym) -> tuple[poly.Poly, poly.Poly] | None:
    """``\\frac{t(k+1)}{t(k)}`` as a quotient of polynomials in ``k``."""
    if not has_combinatorial(t) and not any(
        isinstance(n, Pow) and not n.exp.free_of(k) for _, n in t.walk()
    ):
        return None  # rational terms telescope by partial fractions
    if any(len(read_sum(f)) > 1 and has_combinatorial(f) for f in (t,)):
        return None
    after = normal(substitute(t, {k: add(k, Int(1))}))
    quotient = tidy(cancel_factorials(tidy(Frac(after, t))))
    size = quotient.arg if isinstance(quotient, Neg) else quotient
    top, bottom = (size.num, size.den) if isinstance(size, Frac) else (size, Int(1))
    a, b = as_poly(top, k), as_poly(bottom, k)
    if not a or not b:
        return None
    if isinstance(quotient, Neg):
        a = poly.scale(a, Fraction(-1))
    g = poly.gcd(a, b)
    return poly.divide(a, g)[0], poly.divide(b, g)[0]


def _shifted(p: poly.Poly, j: int) -> poly.Poly:
    """``p(k + j)``."""
    out: poly.Poly = ()
    for c in reversed(p):
        out = poly.add(poly.mul(out, (Fraction(j), Fraction(1))), (c,) if c else ())
    return out


def gosper(a: poly.Poly, b: poly.Poly) -> tuple[poly.Poly, poly.Poly] | None:
    """``\\frac{T}{t}`` for ``\\frac{t(k+1)}{t(k)} = \\frac{a}{b}``."""
    p, q, r = ONE, a, _shifted(b, -1)
    for j in range(1, MAX_DISPERSION + 1):
        while poly.degree(g := poly.gcd(q, _shifted(r, j))) >= 1:
            q = poly.divide(q, g)[0]
            r = poly.divide(r, _shifted(g, -j))[0]
            for i in range(1, j):
                p = poly.mul(p, _shifted(g, -i))
    s = _solve(p, q, r)
    if s is None:
        return None
    top, bottom = poly.mul(r, s), p
    g = poly.gcd(top, bottom)
    return poly.divide(top, g)[0], poly.divide(bottom, g)[0]


def _solve(p: poly.Poly, q: poly.Poly, r: poly.Poly) -> poly.Poly | None:
    """A polynomial ``s`` with ``p(k) = q(k) s(k+1) - r(k) s(k)``, of the
    lowest degree."""
    for degree in range(MAX_DEGREE + 1):
        columns = []
        for i in range(degree + 1):
            power = (*([Fraction(0)] * i), Fraction(1))
            columns.append(poly.sub(poly.mul(q, _shifted(power, 1)), poly.mul(r, power)))
        found = _linear(columns, p)
        if found is not None:
            return poly.trim(found)
    return None


def _linear(columns: list[poly.Poly], target: poly.Poly) -> list[Fraction] | None:
    """``x`` with ``\\sum x_i c_i = target`` (exact elimination; free
    unknowns are 0)."""
    size = max((len(c) for c in (*columns, target)), default=0)
    rows = [[c[i] if i < len(c) else Fraction(0) for c in (*columns, target)] for i in range(size)]
    pivots: list[int] = []
    at = 0
    for col in range(len(columns)):
        pivot = next((i for i in range(at, size) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[at], rows[pivot] = rows[pivot], rows[at]
        lead = rows[at][col]
        rows[at] = [v / lead for v in rows[at]]
        for i in range(size):
            if i != at and rows[i][col]:
                c = rows[i][col]
                rows[i] = [u - c * v for u, v in zip(rows[i], rows[at], strict=True)]
        pivots.append(col)
        at += 1
    if any(row[-1] and not any(row[:-1]) for row in rows):
        return None
    out = [Fraction(0)] * len(columns)
    for i, col in enumerate(pivots):
        out[col] = rows[i][-1]
    return out if any(out) else None


__all__ = ["gosper", "neighbours", "term_ratio"]
