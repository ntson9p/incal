"""Rational functions (docs/06 §2.5).

* ``int.divide``: when the degree of the numerator is at least that of the
  denominator, divide first: ``\\frac{N}{D} = Q + \\frac{R}{D}``.
* ``int.partial_fractions``: factor the denominator over the rationals
  (rational roots, then a quadratic, the square of a quadratic or two
  quadratics ``(x^2 + m)^2 - k^2x^2`` that are left) and write the
  fraction as a sum of simple fractions; the coefficients come from an
  exact linear system.
* ``int.linear_over_quadratic``: ``\\frac{px + q}{ax^2 + bx + c}`` as a
  multiple of ``\\frac{D'}{D}`` (a logarithm) plus a constant over ``D``
  (an arctangent after completing the square); the coefficients may be
  surds ``c\\sqrt{n}`` (after a factorization that needs a square root).
* ``int.partial_fractions_linear``: distinct linear factors with a parameter
  (``\\frac{1}{(x - a)(x - b)}``), by the cover-up rule; the guards state
  that the factors differ (``a ≠ b``).
* ``int.partial_fractions_biquadratic``: ``x^4 + px^2 + q =
  (x^2 + m)^2 - k^2x^2`` with ``k`` irrational
  (``x^4 + 1 = (x^2 - \\sqrt{2}x + 1)(x^2 + \\sqrt{2}x + 1)``), then two
  fractions over the quadratic factors; a rational ``k`` is handled by
  ``int.partial_fractions`` itself.
"""

from __future__ import annotations

import math
from collections.abc import Iterator
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, isqrt, lcm

from incal.algebra import poly
from incal.algebra.terms import Term, normalize, read_sum, write_sum
from incal.algebra.values import Surd, _surd_div, surd_expr, surd_of, times_sqrt
from incal.core.steps import Derivation, Param
from incal.ir.build import add, mul, num, sub
from incal.ir.nodes import Add, Eq, Expr, Frac, Int, Integral, Mul, Ne, Neg, Pow, Root, Sym
from incal.ir.normal import canonical_key
from incal.ir.subst import substitute
from incal.solvers.integral.common import (
    EXPANDED,
    as_poly,
    constant_coefficients,
    depends,
    linear_parts,
    poly_expr,
    rational,
    rewrite_step,
    tidy,
)
from incal.solvers.integral.rewrite import rewritten
from incal.solvers.integral.search import Method, Search, tidied
from incal.solvers.integral.table import sqrt_rational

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
    if n > 10**6:
        return [1]
    small = [k for k in range(1, isqrt(n) + 1) if n % k == 0]
    return sorted({*small, *(n // k for k in small)})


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
        found = _square_of_quadratic(rest) or _biquadratic(rest)
        if found is None:
            return None
        factors.extend(found)
    elif degree > 2:
        return None
    total: Poly = (Fraction(1),)
    for f in factors:
        total = _mul(total, _power(f.p, f.multiplicity))
    return d[-1] / total[-1], factors


def is_beyond_roots(f: Expr, x: Sym) -> bool:
    """``\\frac{1}{x^3 + x + 1}``: the formula of the antiderivative needs the root of a cubic
    written with square roots inside cube roots, and is some 10,000 characters long.
    ``x^3 - 2`` has a short root."""
    found = _quotient(f, x)
    if found is None or poly.degree(found[1]) < 1:
        return False
    n, d = found
    rest = poly.squarefree(poly.divide(d, poly.gcd(n, d))[0])
    for r in _rational_roots(rest) if poly.degree(rest) >= 1 else ():
        rest = poly.divide(rest, (-r, Fraction(1)))[0]
    if poly.degree(rest) != 3:
        return False
    c = poly.monic(rest)  # (x + h)^3 + k has 3h^2 where x^3 + 3hx^2 + px + q has p
    return c[1] != c[2] ** 2 / 3


def _quotient(f: Expr, x: Sym) -> tuple[Poly, Poly] | None:
    """``N`` and ``D`` with ``f = \\frac{N}{D}``, for a sum of fractions as well."""
    if isinstance(f, Neg):
        found = _quotient(f.arg, x)
        return None if found is None else (poly.scale(found[0], Fraction(-1)), found[1])
    if isinstance(f, Add):
        n: Poly = ()
        d: Poly = (Fraction(1),)
        for t in f.terms:
            found = _quotient(t, x)
            if found is None:
                return None
            n = poly.add(poly.mul(n, found[1]), poly.mul(found[0], d))
            d = poly.mul(d, found[1])
        return n, d
    if isinstance(f, Frac):
        above, below = as_poly(f.num, x), as_poly(f.den, x)
        return None if above is None or not below else (above, below)
    whole = as_poly(f, x)
    return None if whole is None else (whole, (Fraction(1),))


def _square_of_quadratic(p: Poly) -> list[_Factor] | None:
    """``p = λ g^2`` with ``g`` quadratic."""
    g = poly.gcd(p, _derivative(p))
    if poly.degree(g) != 2:
        return None
    q, rem = poly.divide(p, _power(g, 2))
    if rem or poly.degree(q) != 0:
        return None
    return [_Factor(_primitive(g), 2)]


def _biquadratic(p: Poly) -> list[_Factor] | None:
    """``x^4 + px^2 + q = (x^2 + m)^2 - k^2x^2 = (x^2 - kx + m)(x^2 + kx + m)``
    with ``m^2 = q`` and ``k^2 = 2m - p``, when ``m`` and ``k > 0`` are
    rational (``x^4 + 4 = (x^2 - 2x + 2)(x^2 + 2x + 2)``)."""
    for m, k_squared in biquadratic_splits(p):
        k = _rational_sqrt(k_squared)
        if k is not None:
            return [
                _Factor(_primitive((m, -k, Fraction(1))), 1),
                _Factor(_primitive((m, k, Fraction(1))), 1),
            ]
    return None


def biquadratic_splits(p: Poly) -> list[tuple[Fraction, Fraction]]:
    """Each ``(m, k^2)`` with ``x^4 + px^2 + q = (x^2 + m)^2 - k^2 x^2`` for a
    quartic with only even powers (made monic), ``m`` rational and
    ``k^2 > 0``; ``m > 0`` first."""
    if poly.degree(p) != 4 or p[1] != 0 or p[3] != 0:
        return []
    c, b = p[0] / p[4], p[2] / p[4]
    root = _rational_sqrt(c)
    if root is None or root == 0:
        return []
    return [(m, 2 * m - b) for m in (root, -root) if 2 * m - b > 0]


def _rational_sqrt(v: Fraction) -> Fraction | None:
    if v < 0:
        return None
    a, b = math.isqrt(v.numerator), math.isqrt(v.denominator)
    if a * a != v.numerator or b * b != v.denominator:
        return None
    return Fraction(a, b)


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


# -- x^4 + px^2 + q with factors that need a square root -----------------------------------
Mixed = tuple[Fraction, Fraction]
"""``r + s\\sqrt{d}`` (one ``d`` per problem)."""


def _biquadratic_split(d: Poly) -> tuple[Fraction, Surd] | None:
    """``(m, k)`` with ``d = (x^2 + m)^2 - k^2x^2`` for a monic ``d``,
    ``m > 0`` rational and ``k = c\\sqrt{n}`` irrational with ``k^2 < 4m``,
    so that both factors ``x^2 ± kx + m`` have no real roots."""
    if not d or d[-1] != 1:
        return None
    for m, k_squared in biquadratic_splits(d):
        if m > 0 and k_squared < 4 * m and _rational_sqrt(k_squared) is None:
            return m, sqrt_rational(k_squared)
    return None


def _mixed_expr(v: Mixed, root: Expr, x: Expr | None = None) -> list[Expr]:
    """The terms of ``(r + s\\sqrt{d})·x`` (``x`` left out when ``None``)."""
    out: list[Expr] = []
    for c, factors in ((v[0], ()), (v[1], (root,))):
        if c == 0:
            continue
        rest = (*factors, *(() if x is None else (x,)))
        body = mul(num(abs(c)), *rest) if abs(c) != 1 or not rest else mul(*rest)
        out.append(Neg(body) if c < 0 else body)
    return out


def _over_quadratic(top: tuple[Mixed, Mixed], den: Expr, root: Expr, x: Sym) -> Expr:
    """``\\frac{αx + β}{den}`` with the common denominator of the
    coefficients taken below and a leading minus sign in front."""
    values = [c for v in top for c in v]
    scale = lcm(*(c.denominator for c in values))
    (a0, a1), (b0, b1) = top
    terms = _mixed_expr((a0 * scale, a1 * scale), root, x)
    terms += _mixed_expr((b0 * scale, b1 * scale), root)
    negative = isinstance(terms[0], Neg)
    if negative:
        terms = [t.arg if isinstance(t, Neg) else Neg(t) for t in terms]
    body: Expr = Frac(add(*terms), den if scale == 1 else mul(Int(scale), den))
    return Neg(body) if negative else body


def biquadratic_fractions(f: Expr, x: Sym) -> tuple[Expr, dict[str, Param]] | None:
    """``\\frac{N}{x^4 + px^2 + q}`` as partial fractions over
    ``(x^2 - kx + m)(x^2 + kx + m)`` with ``k = c\\sqrt{n}`` irrational
    (``x^4 + 1 = (x^2 + 1)^2 - (\\sqrt{2}x)^2``), when each numerator
    coefficient is rational or a rational multiple of ``\\sqrt{n}``."""
    found = _fraction(f, x)
    if found is None:
        return None
    n, d, den = found
    if poly.degree(n) >= 4 or factor(d) is not None:
        return None
    split = _biquadratic_split(d)
    if split is None:
        return None
    m, k = split
    n0, n1, n2, n3 = (_coef(n, i) for i in range(4))
    # (Ax + B)(x^2 + kx + m) + (Cx + D)(x^2 - kx + m) = N gives
    # A + C = n3, B + D = n0/m, k(A - C) = n2 - n0/m, k(B - D) = n1 - m n3;
    # 1/k = \sqrt{n} / (c n)
    inv = 1 / (k[0] * k[1])
    a_minus_c, b_minus_d = (n2 - n0 / m) * inv, (n1 - m * n3) * inv
    first = ((n3 / 2, a_minus_c / 2), (n0 / (2 * m), b_minus_d / 2))  # over x^2 - kx + m
    second = ((n3 / 2, -a_minus_c / 2), (n0 / (2 * m), -b_minus_d / 2))  # over x^2 + kx + m
    if any(r != 0 and s_ != 0 for top in (first, second) for r, s_ in top):
        return None  # a coefficient r + s\sqrt{n}: not offered
    root = Root(Int(k[1]), Int(2))
    kx = tidy(mul(surd_expr(k), x))
    minus = add(Pow(x, Int(2)), Neg(kx), num(m))
    plus = add(Pow(x, Int(2)), kx, num(m))
    g = add(_over_quadratic(second, plus, root, x), _over_quadratic(first, minus, root, x))
    squares = sub(Pow(add(Pow(x, Int(2)), num(m)), Int(2)), Pow(kx, Int(2)))
    params: dict[str, Param] = {
        "d": den,
        "squares": squares,
        "factored": mul(minus, plus),
        "decomposition": Eq(f, g),
    }
    return g, params


def _partial_fractions_biquadratic(node: Integral, search: Search) -> Iterator[Derivation]:
    found = biquadratic_fractions(node.expr, node.var)
    if found is None:
        return
    g, params = found
    out = rewritten(
        node,
        g,
        "int.partial_fractions_biquadratic",
        "int-partial-fractions-biquadratic",
        params,
        search,
        1.5,
    )
    if out is not None:
        yield out


# -- linear factors with parameters (cover-up rule) -----------------------------------------
@dataclass(frozen=True)
class _Linear:
    factor: Expr
    """``px + q`` as written."""
    p: Fraction
    q: Expr
    shift: Expr
    """``q / p``, so that the root is ``-q/p``."""


def _linear_factors(den: Expr, x: Sym) -> list[_Linear] | None:
    """``den`` as a product of distinct factors ``px + q`` (``p`` a number),
    at least one with a parameter in ``q``."""
    if not isinstance(den, Mul):
        return None
    out: list[_Linear] = []
    for f in den.factors:
        parts = linear_parts(f, x)
        if parts is None:
            return None
        p = rational(parts[0])
        if p is None:
            return None
        q = parts[1]
        shift = q if p == 1 else tidy(Frac(q, num(p)))
        out.append(_Linear(f, p, q, shift))
    keys = {canonical_key(f.shift) for f in out}
    if len(keys) != len(out) or all(rational(f.q) is not None for f in out):
        return None
    return out


def _difference(a: _Linear, b: _Linear) -> tuple[Expr, bool]:
    """``p_a q_b - p_b q_a`` (``q_b - q_a`` for monic factors): the value of
    ``b`` at the root of ``a``, times ``p_a``; with a leading minus sign
    taken out (``-2 - a = -(a + 2)``) as the flag."""
    first = b.q if a.p == 1 else mul(num(a.p), b.q)
    second = a.q if b.p == 1 else mul(num(b.p), a.q)
    value = normalize(sub(first, second), EXPANDED)
    if _leading_minus(value):
        terms = value.terms if isinstance(value, Add) else (value,)
        return normalize(add(*(Neg(t) for t in terms)), EXPANDED), True
    return value, False


def _leading_minus(e: Expr) -> bool:
    if isinstance(e, Add):
        e = e.terms[0]
    v = rational(e)
    return isinstance(e, Neg) or (v is not None and v < 0)


def _distinct(a: _Linear, b: _Linear) -> Expr:
    """The condition that the roots differ: ``a ≠ b`` for ``x + a`` and
    ``x + b``; ``a ≠ 0`` for ``x`` and ``x + a``, or ``x - a`` and ``x + a``."""
    difference, _ = _difference(a, b)
    if not isinstance(difference, Add):
        terms = read_sum(difference)
        if len(terms) == 1 and terms[0].factors:
            return Ne(write_sum([Term(Fraction(1), terms[0].factors)]), Int(0))
    return Ne(a.shift, b.shift)


def cover_up(f: Expr, x: Sym) -> tuple[Expr, tuple[Expr, ...]] | None:
    """``\\frac{N}{(p_1 x + q_1) \\cdots (p_n x + q_n)}`` with ``N`` constant or linear
    as ``Σ \\frac{A_i}{p_i x + q_i}``, each ``A_i`` the rest of the fraction
    at the root of its factor (the cover-up rule), and the conditions that
    the roots differ."""
    if not isinstance(f, Frac):
        return None
    factors = _linear_factors(f.den, x)
    if factors is None or (depends(f.num, x) and linear_parts(f.num, x) is None):
        return None
    n = len(factors)
    terms: list[Expr] = []
    conditions: list[Expr] = []
    for i, a in enumerate(factors):
        # \\prod_{j \\ne i} (p_j r_i + q_j) = \\prod (±δ) / p_i^{n-1}
        below: list[Expr] = []
        negative = False
        for j, b in enumerate(factors):
            if j == i:
                continue
            difference, flipped = _difference(b, a) if j < i else _difference(a, b)
            negative ^= flipped ^ (j < i)
            below.append(difference)
            if j > i:
                conditions.append(_distinct(a, b))
        top = f.num
        if depends(top, x):  # N at the root -q/p of the factor
            root = tidy(Neg(a.shift))
            top = normalize(substitute(top, {x: root}), EXPANDED)
        if a.p != 1:
            top = tidy(mul(top, num(a.p ** (n - 1))))
        term: Expr = Frac(top, mul(*below, a.factor))
        terms.append(Neg(term) if negative else term)
    return add(*terms), tuple(conditions)


def _cover_up(node: Integral, search: Search) -> Iterator[Derivation]:
    found = cover_up(node.expr, node.var)
    if found is None:
        return
    g, conditions = found
    after = Integral(g, node.var)
    step = rewrite_step(
        "int.partial_fractions_linear",
        "int-partial-fractions-linear",
        node,
        after,
        {"decomposition": Eq(node.expr, g)},
        cost=1.5,
        conditions=conditions,
    )
    rest = search.everything(after)
    if rest is not None:
        yield tidied(Derivation(node, after, (step,), step.cost).then(rest), search.ctx)


# -- (px + q) / (ax^2 + bx + c)^n ---------------------------------------------------------------
def _linear_over_quadratic(node: Integral, search: Search) -> Iterator[Derivation]:
    x, f = node.var, node.expr
    found = _fraction(f, x)
    if found is None:
        out = _surd_linear_over_quadratic(node, search)
        if out is not None:
            yield out
        return
    n, d, den = found
    if poly.degree(n) != 1:
        return
    inner, key = den, "int-split-derivative"
    if isinstance(den, Pow) and (base := as_poly(den.base, x)) is not None:
        if poly.degree(base) != 2 or not base[1] or _splits(base):
            return  # \\frac{3x + 1}{(x^2 + 4)^2} is split into its two terms
        d, inner, key = base, den.base, "int-split-derivative-power"
    if poly.degree(d) != 2:
        return
    q, p = n
    _c, b, a = d
    k = p / (2 * a)
    rest = q - k * b
    dd = poly_expr(_derivative(d), x)
    log_part = Frac(dd, den) if k == 1 else mul(num(k), Frac(dd, den))
    g = log_part if rest == 0 else add(log_part, Frac(num(rest), den))
    params = {"d": inner, "dd": dd}
    out = rewritten(
        node,
        g,
        "int.linear_over_quadratic",
        key,
        dict(params),
        search,
        1.0,
    )
    if out is not None:
        yield out


def _surds(e: Expr, x: Sym, degree: int) -> list[Surd] | None:
    """The coefficients of a polynomial of the given degree in ``x``, each a
    number ``c\\sqrt{n}``."""
    coefficients = constant_coefficients(e, x)
    if coefficients is None or len(coefficients) != degree + 1:
        return None
    out: list[Surd] = []
    for c in coefficients:
        v = surd_of(c)
        if v is None:
            return None
        out.append(v)
    return out


_UNIT: Surd = (Fraction(1), 1)


def _surd_times(a: Surd, b: Surd) -> Surd:
    return times_sqrt(a[0] * b[0], a[1], b[1])


def _surd_minus(a: Surd, b: Surd) -> Surd | None:
    if b[0] == 0:
        return a
    if a[0] == 0:
        return (-b[0], b[1])
    return (a[0] - b[0], a[1]) if a[1] == b[1] else None


def _signed(c: Surd, e: Expr) -> tuple[Expr, bool]:
    """``|c|·e`` and whether ``c`` is negative."""
    size: Surd = (abs(c[0]), c[1])
    return (e if size == _UNIT else mul(surd_expr(size), e)), c[0] < 0


def _surd_linear_over_quadratic(node: Integral, search: Search) -> Derivation | None:
    """``\\frac{px + q}{ax^2 + bx + c}`` with coefficients ``c\\sqrt{n}``, not all
    rational (``\\frac{\\sqrt{2}x + 2}{x^2 + \\sqrt{2}x + 1}``, from the partial
    fractions of ``\\frac{1}{x^4 + 1}``)."""
    x, f = node.var, node.expr
    if not isinstance(f, Frac):
        return None
    top, bottom = _surds(f.num, x, 1), _surds(f.den, x, 2)
    if top is None or bottom is None or all(v[1] == 1 for v in (*top, *bottom)):
        return None
    (q, p), (_c, b, a) = top, bottom
    k = _surd_div(p, (2 * a[0], a[1]))
    if k is None:
        return None
    rest = _surd_minus(q, _surd_times(k, b))
    if rest is None or k[0] == 0:
        return None
    two_a: Surd = (2 * a[0], a[1])
    dd = tidy(add(mul(surd_expr(two_a), x) if two_a != _UNIT else x, surd_expr(b)))
    log_part, negative = _signed(k, Frac(dd, f.den))
    g: Expr = Neg(log_part) if negative else log_part
    if rest[0] != 0:
        const, minus = _signed(rest, Int(1))
        g = add(g, Neg(Frac(const, f.den)) if minus else Frac(const, f.den))
    params: dict[str, Param] = {"d": f.den, "dd": dd}
    return rewritten(
        node, g, "int.linear_over_quadratic", "int-split-derivative", params, search, 1.0
    )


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


def _splits(q: Poly) -> bool:
    """A quadratic that is a product of factors with rational numbers"""
    c, b, a = q
    return _rational_sqrt(b * b - 4 * a * c) is not None


def _quadratic_power(node: Integral, search: Search) -> Iterator[Derivation]:
    """``∫ \\frac{dx}{q^n}`` for ``q = a((x + h)^2 + k)`` and ``n ≥ 2``: the reduction
    formula (from integration by parts) lowers ``n`` by one; ``n = 1`` is an arctangent, or
    a logarithm when ``q`` has irrational roots (``x^2 - 2``)."""
    x, f = node.var, node.expr
    if not (isinstance(f, Frac) and f.num == Int(1) and isinstance(f.den, Pow)):
        return
    q, exp = f.den.base, rational(f.den.exp)
    p = as_poly(q, x)
    if exp is None or exp.denominator != 1 or exp < 2 or p is None or poly.degree(p) != 2:
        return
    c, b, a = p
    h = b / (2 * a)
    k = c / a - h * h
    if _splits(p):
        return
    n = int(exp)
    u = tidy(add(x, num(h))) if h else x
    m = n - 1
    lower: Expr = q if m == 1 else Pow(q, Int(m))
    after = add(
        Frac(u, mul(num(2 * m * k * a), lower)),
        mul(num(Fraction(2 * n - 3) / (2 * m * k * a)), Integral(Frac(Int(1), lower), x)),
    )
    params: dict[str, Param] = {"formula": _reduction_formula(), "u": u, "k": num(k), "n": Int(n)}
    key = "int-reduction-quadratic"
    if a != 1:  # 2x^2 + 2x + 5 = 2((x + 1/2)^2 + 9/4)
        key = "int-reduction-quadratic-factor"
        square = mul(num(a), add(Pow(u, Int(2)), num(k)))
        params |= {"q": Eq(q, square), "a": num(a)}
    step = rewrite_step("int.reduction_quadratic", key, node, after, params, cost=1.0)
    rest = search.everything(after)
    if rest is not None:
        yield tidied(Derivation(node, after, (step,), step.cost).then(rest), search.ctx)


METHODS = [
    Method("int.reduction_quadratic", 1.0, _quadratic_power),
    Method("int.divide", 1.0, _divide),
    Method("int.linear_over_quadratic", 1.0, _linear_over_quadratic),
    Method("int.partial_fractions", 1.5, _partial_fractions),
    Method("int.partial_fractions_linear", 1.5, _cover_up),
    Method("int.partial_fractions_biquadratic", 1.5, _partial_fractions_biquadratic),
]
