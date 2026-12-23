"""Exact real zeros of an expression in ``x`` on an interval, for splitting
definite integrals (absolute values, removable singularities).

Zeros are located **exactly**, and all of them, or not at all (``None``):

* polynomials with rational coefficients: rational roots and quadratic
  surds ``\\frac{1 + \\sqrt{5}}{2}``, from the factorization of
  :func:`incal.solvers.integral.rational.factor` (an irreducible factor of
  degree three or more is not solved);
* ``\\sin(kx + c)`` and ``\\cos(kx + c)`` with ``k`` rational: ``kx + c = nπ``
  and ``(n + \\frac{1}{2})π``;
* ``\\ln u`` for a polynomial ``u`` (where ``u = 1``), and ``\\ln(\\ln x)``;
  ``e^u`` and ``c^u`` (``c > 0``) have none;
* products, negatives, positive whole powers and odd roots: the zeros of
  their parts.

Numbers are compared exactly when the normal form of their difference is a
rational number, else with :data:`DIGITS` digits; a difference too small to
be sure of its sign makes the comparison undecided (``None``), and then the
callers do not apply.
"""

from __future__ import annotations

from fractions import Fraction
from math import ceil, floor, lcm

import mpmath

from incal.algebra import poly
from incal.algebra.terms import normalize
from incal.algebra.values import pi_multiple, square_part
from incal.ir.build import PI, add, mul, num, sub
from incal.ir.nodes import Apply, Const, ConstKind, Expr, Frac, Int, Mul, Neg, Pow, Root, Sym
from incal.solvers.integral.common import FULL, as_poly, depends, linear_parts, rational, tidy
from incal.solvers.integral.rational import factor
from incal.verify.evaluate import mp_value

DIGITS = 40
"""Working precision for ordering numbers and reading signs."""
TINY = mpmath.mpf(10) ** (10 - DIGITS)
"""Numbers closer than this (relative) are not told apart numerically."""
E = Const(ConstKind.E)
MAX_ZEROS = 12
"""More zeros than this on the interval: give up."""
MAX_SQUAREFREE = 10**10
"""Largest discriminant whose square part is extracted."""


def zeros_on(
    exprs: list[Expr], x: Sym, lo: Expr, hi: Expr, *, closed: bool = False
) -> list[Expr] | None:
    """Every zero of the expressions between the numbers ``lo < hi`` (the
    bounds included when ``closed``), exactly, without repeats and in
    increasing order; ``None`` when one cannot be located."""
    lo_v, hi_v = number(lo), number(hi)
    if lo_v is None or hi_v is None:
        return None
    found: list[tuple[mpmath.mpf, Expr]] = []
    for g in exprs:
        candidates = zeros(g, x, lo_v, hi_v)
        if candidates is None:
            return None
        for z in candidates:
            above, below = compare(z, lo), compare(z, hi)
            if above is None or below is None:
                return None
            inside = (above >= 0 and below <= 0) if closed else (above > 0 and below < 0)
            if inside:
                v = number(z)
                if v is None:
                    return None
                found.append((v, z))
    found.sort(key=lambda item: item[0])
    out: list[Expr] = []
    for _, z in found:
        if out:
            same = compare(z, out[-1])
            if same is None:
                return None
            if same == 0:
                continue
        out.append(z)
    return out if len(out) <= MAX_ZEROS else None


def zeros(g: Expr, x: Sym, lo: mpmath.mpf, hi: mpmath.mpf) -> list[Expr] | None:
    """All real zeros of ``g`` (those of ``\\sin`` and ``\\cos`` only near
    ``[lo, hi]``), possibly with repeats, or ``None`` when they cannot all
    be located exactly."""
    if not depends(g, x):
        return [] if rational(g) != 0 else None
    p = as_poly(g, x)
    if p is not None:
        return poly_zeros(p)
    if isinstance(g, Neg):
        return zeros(g.arg, x, lo, hi)
    if isinstance(g, Mul):
        out: list[Expr] = []
        for part in g.factors:
            found = zeros(part, x, lo, hi)
            if found is None:
                return None
            out.extend(found)
        return out
    if isinstance(g, Frac) and not depends(g.den, x):
        return zeros(g.num, x, lo, hi)
    if isinstance(g, Pow) and not depends(g.base, x):
        base = number(g.base)  # e^u, 2^u: never zero for a positive base
        return [] if base is not None and base > 0 else None
    if isinstance(g, Pow):
        k = rational(g.exp)
        if k is None or k <= 0 or k.denominator != 1:
            return None
        return zeros(g.base, x, lo, hi)
    if isinstance(g, Root):
        k = rational(g.index)
        if k is None or k.denominator != 1 or k % 2 == 0:
            return None  # an even root is not real where its radicand is negative
        return zeros(g.radicand, x, lo, hi)
    if isinstance(g, Apply) and len(g.args) == 1:
        u = g.args[0]
        if g.fn == "exp":
            return []
        if g.fn in ("sin", "cos"):
            return _trig_zeros(g.fn, u, x, lo, hi)
        if g.fn == "ln":  # \ln u = 0 where u = 1
            q = as_poly(u, x)
            if q is None:
                return _nested_log_zero(u, x)
            if poly.degree(q) < 1:
                return None
            return poly_zeros(poly.trim([q[0] - 1, *q[1:]]))
    return None


def _nested_log_zero(u: Expr, x: Sym) -> list[Expr] | None:
    """Where ``u = \\ln(\\dots\\ln(mx + b))`` is 1: ``\\ln(\\ln x) = 0`` at
    ``x = e``."""
    value: Expr = Int(1)
    while isinstance(u, Apply) and u.fn == "ln":
        value = E if value == Int(1) else Pow(E, value)
        u = u.args[0]
    line = as_poly(u, x)
    if line is None or poly.degree(line) != 1:
        return None
    return [normalize(Frac(sub(value, num(line[0])), num(line[1])), FULL)]


def poly_zeros(p: poly.Poly) -> list[Expr] | None:
    """The real roots of a polynomial with rational coefficients (constant
    first), or ``None`` when they cannot all be written down."""
    if poly.degree(p) < 1:
        return [] if p else None  # the zero polynomial is zero everywhere
    found = factor(p)
    if found is None:
        return None  # an irreducible factor of degree three or more
    out: list[Expr] = []
    for f in found[1]:
        if poly.degree(f.p) == 1:
            out.append(num(-f.p[0] / f.p[1]))
        elif poly.degree(f.p) == 2:
            roots = _quadratic_roots(f.p)
            if roots is None:
                return None
            out.extend(roots)
        else:
            return None
    return out


def _quadratic_roots(q: poly.Poly) -> list[Expr] | None:
    """The real roots ``p ± r\\sqrt{m}`` of ``c + bx + ax^2``."""
    c, b, a = q
    disc = b * b - 4 * a * c
    if disc < 0:
        return []
    middle = -b / (2 * a)
    if disc == 0:
        return [num(middle)]
    # \sqrt{n/d} = \sqrt{nd}/d = (k/d)\sqrt{m} with m square-free
    radicand = disc.numerator * disc.denominator
    if radicand > MAX_SQUAREFREE:
        return None
    k, m = _square_part(radicand)
    half_width = abs(Fraction(k, disc.denominator) / (2 * a))
    if m == 1:
        return [num(middle - half_width), num(middle + half_width)]
    return [_surd(middle, -half_width, m), _surd(middle, half_width, m)]


def _square_part(n: int) -> tuple[int, int]:
    """``n = k^2 m`` (:func:`incal.algebra.values.square_part`)."""
    return square_part(n)


def _surd(p: Fraction, r: Fraction, m: int) -> Expr:
    """``p + r\\sqrt{m}`` as a textbook writes it: ``\\frac{1 + \\sqrt{5}}{2}``."""
    den = lcm(p.denominator, r.denominator)
    top_p, top_r = int(p * den), int(r * den)
    root: Expr = Root(Int(m)) if abs(top_r) == 1 else Mul((Int(abs(top_r)), Root(Int(m))))
    if top_p == 0:
        body = root if den == 1 else Frac(root, Int(den))
        return Neg(body) if top_r < 0 else body
    numer = add(num(top_p), root) if top_r > 0 else sub(num(top_p), root)
    return numer if den == 1 else Frac(numer, Int(den))


def _trig_zeros(fn: str, u: Expr, x: Sym, lo: mpmath.mpf, hi: mpmath.mpf) -> list[Expr] | None:
    """The zeros of ``\\sin(kx + c)`` (``kx + c = nπ``) or ``\\cos(kx + c)``
    (``kx + c = (n + \\frac{1}{2})π``) for ``x`` near ``[lo, hi]``."""
    found = linear_parts(u, x)
    if found is None:
        return None
    slope, c = found
    k = rational(slope)
    c_value = number(c)
    if k is None or c_value is None or c.free_symbols():
        return None
    shift = Fraction(0) if fn == "sin" else Fraction(1, 2)
    with mpmath.workdps(DIGITS):
        ends = sorted((k.numerator * t / k.denominator + c_value) / mpmath.pi for t in (lo, hi))
        first, last = floor(ends[0]) - 1, ceil(ends[1]) + 1
    if last - first > MAX_ZEROS + 4:
        return None
    c_pi = pi_multiple(c)
    out: list[Expr] = []
    for n in range(first, last + 1):
        if c_pi is not None:
            out.append(_pi_times((n + shift - c_pi) / k))
        else:
            out.append(tidy(Frac(sub(_pi_times(n + shift), c), num(k))))
    return out


def _pi_times(k: Fraction) -> Expr:
    if k == 0:
        return Int(0)
    return tidy(mul(num(k), PI))


# -- numbers -------------------------------------------------------------------------------------
def number(e: Expr) -> mpmath.mpf | None:
    """The real value of a number (``None`` if it is not one)."""
    with mpmath.workdps(DIGITS):
        v = mp_value(e, {})
        if v is None or not mpmath.isfinite(v) or mpmath.im(v) != 0:
            return None
        return mpmath.re(v)


def compare(p: Expr, q: Expr) -> int | None:
    """``-1``, ``0`` or ``1`` as ``p < q``, ``p = q``, ``p > q`` for two
    numbers; ``None`` when they cannot be told apart for sure."""
    rp, rq = rational(p), rational(q)
    if rp is not None and rq is not None:
        return (rp > rq) - (rp < rq)
    difference = normalize(sub(p, q), FULL)
    exact = rational(difference)
    if exact is not None:
        return (exact > 0) - (exact < 0)
    v, vp, vq = number(difference), number(p), number(q)
    if v is None or vp is None or vq is None:
        return None
    if abs(v) <= TINY * max(abs(vp), abs(vq), 1):
        return None
    return 1 if v > 0 else -1


def sign_at(g: Expr, x: Sym, t: mpmath.mpf) -> int | None:
    """The sign of ``g`` at ``x = t`` (``None`` where it is not a real number
    clearly away from zero)."""
    with mpmath.workdps(DIGITS):
        v = mp_value(g, {x: t})
        if v is None or not mpmath.isfinite(v) or mpmath.im(v) != 0:
            return None
        v = mpmath.re(v)
        if abs(v) <= TINY:
            return None
        return 1 if v > 0 else -1


__all__ = ["DIGITS", "compare", "number", "poly_zeros", "sign_at", "zeros", "zeros_on"]
