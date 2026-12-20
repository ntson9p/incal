r"""The standard limits (docs/06 §3, work package P3.4).

As ``u → 0`` (with ``u ≠ 0``) each of these numerators behaves like
``c · u^m``, so ``\lim_{u\to 0} \frac{N(u)}{u^m} = c``:

==========================  ===  ==========  ==========================
numerator ``N(u)``          m    c           rule
==========================  ===  ==========  ==========================
``\sin u``                  1    1           ``lim.standard_sin``
``\tan u``                  1    1           ``lim.standard_tan``
``\arcsin u``               1    1           ``lim.standard_arcsin``
``\arctan u``               1    1           ``lim.standard_arctan``
``\sinh u``                 1    1           ``lim.standard_sinh``
``\tanh u``                 1    1           ``lim.standard_tanh``
``\operatorname{arsinh} u``  1    1           ``lim.standard_arsinh``
``\cosh u - 1``             2    ``1/2``     ``lim.standard_cosh``
``1 - \cos u``              2    ``1/2``     ``lim.standard_cos``
``e^u - 1``                 1    1           ``lim.standard_exp``
``a^u - 1`` (``a > 0``,     1    ``\ln a``   ``lim.standard_exp_base``
``a ≠ 1``)
``\ln(1 + u)``              1    1           ``lim.standard_ln``
==========================  ===  ==========  ==========================

:func:`standard` reads an expression as ``±N(u)``: ``\cos 2x - 1`` is
``-(1 - \cos 2x)`` with ``u = 2x``, ``\ln x`` is ``\ln(1 + u)`` with
``u = x - 1``. Whether ``u`` tends to 0 is for the caller to check (the
facts of :mod:`.analysis`).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import lcm

from incal.algebra import poly
from incal.algebra.terms import normalize
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Eq,
    Expr,
    Frac,
    Int,
    Limit,
    Mul,
    Neg,
    Pow,
    Sym,
)
from incal.solvers.integral.common import FULL, as_poly, bracketed, depends, poly_expr, rational

E = Const(ConstKind.E)
U = Sym("u")
"""The variable of the standard limits as they are quoted in messages."""

_ODD = ("sin", "tan", "arcsin", "arctan", "sinh", "tanh", "arsinh")
"""Functions with ``f(u) ≈ u`` as ``u → 0``."""


@dataclass(frozen=True)
class Standard:
    """``e = sign · N(u)`` for a numerator ``N`` of the table."""

    key: str
    u: Expr
    m: int
    value: Expr
    """``\\lim_{u\\to 0} \\frac{e}{u^m}``: ``sign · c``."""
    law: Expr
    """The standard limit itself, ``\\lim_{u\\to 0} \\frac{N(u)}{u^m} = c``,
    in the letter ``u`` (for messages)."""
    sign: int = 1

    @property
    def rule(self) -> str:
        """The rule id of the standard limit."""
        return f"lim.standard_{self.key}"

    def power(self) -> Expr:
        """``u^m``."""
        return self.u if self.m == 1 else Pow(bracketed(self.u), Int(self.m))


def standard(e: Expr, t: Sym) -> Standard | None:
    """``e`` as ``±N(u)`` for a numerator ``N`` of the table, ``u``
    depending on ``t``; ``None`` when it is not one."""
    if isinstance(e, Apply) and len(e.args) == 1:
        (u,) = e.args
        if e.fn in _ODD and depends(u, t):
            law = _law(Apply(e.fn, (U,)), 1, Int(1))
            return Standard(e.fn, u, 1, Int(1), law)
        if e.fn == "ln":
            w = together(Add((u, Neg(Int(1)))), t)
            if depends(w, t):
                law = _law(Apply("ln", (Add((Int(1), U)),)), 1, Int(1))
                return Standard("ln", w, 1, Int(1), law)
        return None
    if not isinstance(e, Add) or len(e.terms) != 2:
        return None
    split = _one_and_term(e)
    if split is None:
        return None
    one, sign, h = split
    if isinstance(h, Apply) and h.fn == "cos" and len(h.args) == 1:
        # 1 - cos u (one = 1, sign = -1), or cos u - 1 = -(1 - cos u)
        if one == -sign and depends(h.args[0], t):
            law = _law(Add((Int(1), Neg(Apply("cos", (U,))))), 2, Frac(Int(1), Int(2)))
            s = -sign
            value: Expr = Frac(Int(1), Int(2)) if s > 0 else Neg(Frac(Int(1), Int(2)))
            return Standard("cos", h.args[0], 2, value, law, s)
        return None
    if isinstance(h, Apply) and h.fn == "cosh" and len(h.args) == 1:
        # cosh u - 1 (one = -1, sign = 1), or 1 - cosh u = -(cosh u - 1)
        if one == -sign and depends(h.args[0], t):
            law = _law(Add((Apply("cosh", (U,)), Neg(Int(1)))), 2, Frac(Int(1), Int(2)))
            half: Expr = Frac(Int(1), Int(2)) if sign > 0 else Neg(Frac(Int(1), Int(2)))
            return Standard("cosh", h.args[0], 2, half, law, sign)
        return None
    base, exponent = _exponential(h)
    if base is None or exponent is None or one != -sign or not depends(exponent, t):
        return None
    s = sign
    if base == E:
        law = _law(Add((Pow(E, U), Neg(Int(1)))), 1, Int(1))
        return Standard("exp", exponent, 1, Int(1) if s > 0 else Neg(Int(1)), law, s)
    c = Apply("ln", (base,))
    law = _law(Add((Pow(base, U), Neg(Int(1)))), 1, c)
    return Standard("exp_base", exponent, 1, c if s > 0 else Neg(c), law, s)


def together(e: Expr, t: Sym) -> Expr:
    """``e`` normalized; a rational function of ``t`` as one quotient in
    lowest terms (``\\frac{x+1}{x-1} - 1 = \\frac{2}{x-1}``)."""
    simple = normalize(e, FULL)
    if as_poly(simple, t) is not None:
        return simple
    pair = _quotient_polys(e, t)
    if pair is None:
        return simple
    n, d = pair
    g = poly.gcd(n, d)
    n, d = poly.divide(n, g)[0], poly.divide(d, g)[0]
    scale = Fraction(lcm(*(c.denominator for c in (*n, *d))))
    whole = [c * scale for c in (*n, *d)]
    common = Fraction(_gcd_all([abs(c.numerator) for c in whole if c]))
    scale /= common if d[-1] > 0 else -common
    n, d = poly.scale(n, scale), poly.scale(d, scale)
    if poly.degree(d) == 0:
        return poly_expr(poly.scale(n, 1 / d[0]), t)
    if n and poly.degree(n) == 0 and n[0] < 0:
        return Neg(Frac(poly_expr(poly.scale(n, Fraction(-1)), t), poly_expr(d, t)))
    return Frac(poly_expr(n, t), poly_expr(d, t))


def _gcd_all(values: list[int]) -> int:
    from math import gcd  # noqa: PLC0415

    out = 0
    for v in values:
        out = gcd(out, v)
    return out or 1


def _quotient_polys(e: Expr, t: Sym) -> tuple[poly.Poly, poly.Poly] | None:
    """``(N, D)`` with ``e = N / D`` for a rational function of ``t``."""
    p = as_poly(e, t)
    if p is not None:
        return p, (Fraction(1),)
    if isinstance(e, Neg):
        inner = _quotient_polys(e.arg, t)
        return None if inner is None else (poly.scale(inner[0], Fraction(-1)), inner[1])
    if isinstance(e, Add):
        n: poly.Poly = ()
        d: poly.Poly = (Fraction(1),)
        for term in e.terms:
            q = _quotient_polys(term, t)
            if q is None:
                return None
            n, d = poly.add(poly.mul(n, q[1]), poly.mul(q[0], d)), poly.mul(d, q[1])
        return n, d
    if isinstance(e, Mul):
        n, d = (Fraction(1),), (Fraction(1),)
        for f in e.factors:
            q = _quotient_polys(f, t)
            if q is None:
                return None
            n, d = poly.mul(n, q[0]), poly.mul(d, q[1])
        return n, d
    if isinstance(e, Frac):
        a, b = _quotient_polys(e.num, t), _quotient_polys(e.den, t)
        if a is None or b is None or not b[0]:
            return None
        return poly.mul(a[0], b[1]), poly.mul(a[1], b[0])
    if isinstance(e, Pow):
        k = rational(e.exp)
        base = _quotient_polys(e.base, t)
        if k is None or k.denominator != 1 or base is None:
            return None
        n, d = poly.power(base[0], abs(int(k))), poly.power(base[1], abs(int(k)))
        return (n, d) if k > 0 else ((d, n) if n else None)
    return None


def _law(n: Expr, m: int, c: Expr) -> Expr:
    den: Expr = U if m == 1 else Pow(U, Int(m))
    return Eq(Limit(Frac(n, den), U, Int(0)), c)


def _one_and_term(e: Add) -> tuple[int, int, Expr] | None:
    """``e = one + sign · h`` with ``one = ±1``."""
    first, second = e.terms
    for c, other in ((first, second), (second, first)):
        k = rational(c)
        if k is not None and abs(k) == 1:
            if isinstance(other, Neg):
                return int(k), -1, other.arg
            return int(k), 1, other
    return None


def _exponential(h: Expr) -> tuple[Expr | None, Expr | None]:
    """``(a, u)`` for ``h = a^u`` (``e^u``, ``\\exp u``) with a constant base
    ``a > 0``, ``a ≠ 1``."""
    if isinstance(h, Apply) and h.fn == "exp" and len(h.args) == 1:
        return E, h.args[0]
    if isinstance(h, Pow):
        if h.base == E:
            return E, h.exp
        a = rational(h.base)
        if a is not None and a > 0 and a != 1 and isinstance(h.base, Int | Frac):
            return h.base, h.exp
    return None, None


__all__ = ["Standard", "U", "standard", "together"]
