"""Rational functions (docs/06 §2.5).

* ``int.divide``: when the degree of the numerator is at least that of the
  denominator, divide first: ``\\frac{N}{D} = Q + \\frac{R}{D}``.
* ``int.partial_fractions``: factor the denominator over the rationals
  (rational roots, then a quadratic or the square of a quadratic that is
  left) and write the fraction as a sum of simple fractions; the
  coefficients come from an exact linear system.
* ``int.linear_over_quadratic``: ``\\frac{px + q}{ax^2 + bx + c}`` as a
  multiple of ``\\frac{D'}{D}`` (a logarithm) plus a constant over ``D``
  (an arctangent after completing the square).
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, lcm

from incal.algebra import poly
from incal.core.steps import Derivation
from incal.ir.build import add, mul, num, sub
from incal.ir.nodes import Eq, Expr, Frac, Int, Integral, Neg, Pow, Sym
from incal.solvers.integral.common import as_poly, poly_expr, rational, rewrite_step, tidy
from incal.solvers.integral.rewrite import rewritten
from incal.solvers.integral.search import Method, Search, tidied

Poly = poly.Poly


def _fraction(f: Expr, x: Sym) -> tuple[Poly, Poly, Expr] | None:
    """``(N, D, D as written)`` for a quotient of polynomials."""
    if not isinstance(f, Frac):
        return None
    n, d = as_poly(f.num, x), as_poly(f.den, x)
    if n is None or d is None or poly.degree(d) < 1 or not n:
        return None
    return n, d, f.den


# -- division ------------------------------------------------------------------------------
def _divide(node: Integral, search: Search) -> Iterator[Derivation]:
    x = node.var
    found = _fraction(node.expr, x)
    if found is None:
        return
    n, d, den = found
    if poly.degree(n) < poly.degree(d):
        return
    q, r = poly.divide(n, d)
    if not r:
        g = poly_expr(q, x)
    elif r[-1] < 0:  # q - \frac{4}{d}, not q + \frac{-4}{d}
        g = sub(poly_expr(q, x), Frac(poly_expr(tuple(-c for c in r), x), den))
    else:
        g = add(poly_expr(q, x), Frac(poly_expr(r, x), den))
    params = {"q": poly_expr(q, x), "r": poly_expr(r, x), "d": den}
    out = rewritten(node, g, "int.divide", "int-divide", dict(params), search, 1.0)
    if out is not None:
        yield out


# -- factoring -------------------------------------------------------------------------------
@dataclass(frozen=True)
class _Factor:
    p: Poly
    """Primitive, integer coefficients, positive leading coefficient."""
    multiplicity: int


def _mul(a: Poly, b: Poly) -> Poly:
    if not a or not b:
        return ()
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i + j] += ai * bj
    return poly.trim(out)


def _power(a: Poly, k: int) -> Poly:
    out: Poly = (Fraction(1),)
    for _ in range(k):
        out = _mul(out, a)
    return out


def _primitive(p: Poly) -> Poly:
    """``p`` scaled to coprime integer coefficients, leading one positive."""
    den = lcm(*(c.denominator for c in p))
    ints = [int(c * den) for c in p]
    g = 0
    for c in ints:
        g = gcd(g, c)
    sign = 1 if ints[-1] > 0 else -1
    return tuple(Fraction(sign * c, g) for c in ints)


def _divisors(n: int) -> list[int]:
    n = abs(n)
    return [k for k in range(1, n + 1) if n % k == 0] if n <= 10**6 else [1]


def _rational_roots(p: Poly) -> list[Fraction]:
    ints = _primitive(p)
    a0, an = int(ints[0]), int(ints[-1])
    if a0 == 0:
        return [Fraction(0)]
    out: list[Fraction] = []
    for num_ in _divisors(a0):
        for den in _divisors(an):
            for r in (Fraction(num_, den), Fraction(-num_, den)):
                if r not in out and _evaluate(p, r) == 0:
                    out.append(r)
    return sorted(out)


def _evaluate(p: Poly, v: Fraction) -> Fraction:
    total = Fraction(0)
    for c in reversed(p):
        total = total * v + c
    return total


def factor(d: Poly) -> tuple[Fraction, list[_Factor]] | None:
    """``d = λ Π f_i^{m_i}`` with linear factors and at most quadratic
    leftovers; ``None`` when a factor of degree three or more is left."""
    rest = d
    factors: list[_Factor] = []
    while poly.degree(rest) >= 1:
        roots = _rational_roots(rest)
        if not roots:
            break
        lin = _primitive((-roots[0], Fraction(1)))
        m = 0
        while poly.degree(rest) >= 1:
            q, rem = poly.divide(rest, lin)
            if rem:
                break
            rest, m = q, m + 1
        factors.append(_Factor(lin, m))
    degree = poly.degree(rest)
    if degree == 2:
        factors.append(_Factor(_primitive(rest), 1))
    elif degree == 4:
        g = poly.gcd(rest, _derivative(rest))
        if poly.degree(g) != 2:
            return None
        q, rem = poly.divide(rest, _power(g, 2))
        if rem or poly.degree(q) != 0:
            return None
        factors.append(_Factor(_primitive(g), 2))
    elif degree > 2:
        return None
    total: Poly = (Fraction(1),)
    for f in factors:
        total = _mul(total, _power(f.p, f.multiplicity))
    return d[-1] / total[-1], factors


def _derivative(p: Poly) -> Poly:
    return poly.trim([c * i for i, c in enumerate(p)][1:])


def _solve(matrix: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction] | None:
    """Gaussian elimination over the rationals (square system)."""
    n = len(rhs)
    a = [[*row, b] for row, b in zip(matrix, rhs, strict=True)]
    for col in range(n):
        pivot = next((r for r in range(col, n) if a[r][col] != 0), None)
        if pivot is None:
            return None
        a[col], a[pivot] = a[pivot], a[col]
        for r in range(n):
            if r != col and a[r][col] != 0:
                k = a[r][col] / a[col][col]
                a[r] = [v - k * w for v, w in zip(a[r], a[col], strict=True)]
    return [a[i][n] / a[i][i] for i in range(n)]


def decompose(n: Poly, d: Poly, x: Sym) -> Expr | None:
    """The partial fraction decomposition of ``N/D`` (``deg N < deg D``)."""
    found = factor(d)
    if found is None:
        return None
    lam, factors = found
    if len(factors) == 1 and factors[0].multiplicity == 1:
        return None  # already a simple fraction
    whole: Poly = (Fraction(1),)
    for f in factors:
        whole = _mul(whole, _power(f.p, f.multiplicity))
    columns: list[Poly] = []
    shapes: list[tuple[_Factor, int, int]] = []  # factor, power j, 0 = constant / 1 = x
    for f in factors:
        for j in range(1, f.multiplicity + 1):
            cofactor, rem = poly.divide(whole, _power(f.p, j))
            assert not rem
            for k in range(poly.degree(f.p)):
                columns.append(_mul(cofactor, (Fraction(0),) * k + (lam,)))
                shapes.append((f, j, k))
    size = poly.degree(d)
    if len(columns) != size:
        return None
    matrix = [[_coef(c, i) for c in columns] for i in range(size)]
    values = _solve(matrix, [_coef(n, i) for i in range(size)])
    if values is None:
        return None
    terms: list[Expr] = []
    i = 0
    while i < len(shapes):
        f, j, _ = shapes[i]
        width = poly.degree(f.p)
        numerator = poly.trim(values[i : i + width])
        i += width
        if not numerator:
            continue
        base = poly_expr(f.p, x)
        den: Expr = base if j == 1 else Pow(base, Int(j))
        terms.append(_simple(numerator, den, x))
    return add(*terms) if len(terms) > 1 else (terms[0] if terms else None)


def _coef(p: Poly, i: int) -> Fraction:
    return p[i] if i < len(p) else Fraction(0)


def _simple(numerator: Poly, den: Expr, x: Sym) -> Expr:
    """``\\frac{A}{den}`` or ``\\frac{Bx + C}{den}``, sign in front."""
    if len(numerator) == 1:
        a = numerator[0]
        top = num(abs(a.numerator))
        bottom = den if a.denominator == 1 else mul(Int(a.denominator), den)
        body: Expr = Frac(top, bottom)
        return Neg(body) if a < 0 else body
    lead = numerator[-1]
    if lead < 0:
        return Neg(Frac(poly_expr(tuple(-c for c in numerator), x), den))
    return Frac(poly_expr(numerator, x), den)


def _partial_fractions(node: Integral, search: Search) -> Iterator[Derivation]:
    x, f = node.var, node.expr
    found = _fraction(f, x)
    if found is None:
        return
    n, d, _den = found
    if poly.degree(n) >= poly.degree(d) or poly.degree(d) < 2:
        return
    g = decompose(n, d, x)
    if g is None:
        return
    params = {"decomposition": Eq(f, g)}
    out = rewritten(
        node, g, "int.partial_fractions", "int-partial-fractions", dict(params), search, 1.5
    )
    if out is not None:
        yield out


# -- (px + q) / (ax^2 + bx + c) ---------------------------------------------------------------
def _linear_over_quadratic(node: Integral, search: Search) -> Iterator[Derivation]:
    x, f = node.var, node.expr
    found = _fraction(f, x)
    if found is None:
        return
    n, d, den = found
    if poly.degree(d) != 2 or poly.degree(n) != 1:
        return
    q, p = n
    _c, b, a = d
    k = p / (2 * a)
    rest = q - k * b
    dd = poly_expr(_derivative(d), x)
    log_part = Frac(dd, den) if k == 1 else mul(num(k), Frac(dd, den))
    g = log_part if rest == 0 else add(log_part, Frac(num(rest), den))
    params = {"d": den, "dd": dd}
    out = rewritten(
        node,
        g,
        "int.linear_over_quadratic",
        "int-split-derivative",
        dict(params),
        search,
        1.0,
    )
    if out is not None:
        yield out


# -- powers of an irreducible quadratic ----------------------------------------------------
_U, _K, _N = Sym("u"), Sym("k"), Sym("n")


def _reduction_formula() -> Eq:
    """``∫ \\frac{du}{(u^2 + k)^n} = \\frac{u}{2k(n-1)(u^2 + k)^{n-1}}
    + \\frac{2n - 3}{2k(n-1)} ∫ \\frac{du}{(u^2 + k)^{n-1}}``."""
    q = add(Pow(_U, Int(2)), _K)
    m = sub(_N, Int(1))
    lower = Integral(Frac(Int(1), Pow(q, m)), _U)
    return Eq(
        Integral(Frac(Int(1), Pow(q, _N)), _U),
        add(
            Frac(_U, mul(Int(2), _K, m, Pow(q, m))),
            mul(Frac(sub(mul(Int(2), _N), Int(3)), mul(Int(2), _K, m)), lower),
        ),
    )


def _quadratic_power(node: Integral, search: Search) -> Iterator[Derivation]:
    """``∫ \\frac{dx}{q^n}`` for ``q = (x + h)^2 + k`` with ``k > 0`` and
    ``n ≥ 2``: the reduction formula (from integration by parts) lowers
    ``n`` by one; ``n = 1`` is an arctangent."""
    x, f = node.var, node.expr
    if not (isinstance(f, Frac) and f.num == Int(1) and isinstance(f.den, Pow)):
        return
    q, exp = f.den.base, rational(f.den.exp)
    p = as_poly(q, x)
    if exp is None or exp.denominator != 1 or exp < 2 or p is None or poly.degree(p) != 2:
        return
    c, b, a = p
    if a != 1:
        return
    h, k = b / 2, c - b * b / 4
    if k <= 0:
        return
    n = int(exp)
    u = tidy(add(x, num(h))) if h else x
    m = n - 1
    lower: Expr = q if m == 1 else Pow(q, Int(m))
    after = add(
        Frac(u, mul(num(Fraction(2 * m) * k), lower)),
        mul(num(Fraction(2 * n - 3) / (2 * m * k)), Integral(Frac(Int(1), lower), x)),
    )
    params = {"formula": _reduction_formula(), "u": u, "k": num(k), "n": Int(n)}
    step = rewrite_step(
        "int.reduction_quadratic", "int-reduction-quadratic", node, after, dict(params), cost=1.0
    )
    rest = search.everything(after)
    if rest is not None:
        yield tidied(Derivation(node, after, (step,), step.cost).then(rest), search.ctx)


METHODS = [
    Method("int.reduction_quadratic", 1.0, _quadratic_power),
    Method("int.divide", 1.0, _divide),
    Method("int.linear_over_quadratic", 1.0, _linear_over_quadratic),
    Method("int.partial_fractions", 1.5, _partial_fractions),
]
