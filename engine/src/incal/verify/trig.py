r"""Exact certificates for trigonometric identities in one variable
(ADR-0018 §7).

**Rational functions of t.** Every argument of a trigonometric function is
``q x + r π`` with rational ``q`` and ``r``. With ``w = g x``, ``g`` the
greatest common divisor of the ``q`` (so that each ``q x = k w`` with a
whole ``k``), and ``t = \tan\frac{w}{2}``,

    \cos kw + i \sin kw = \frac{(1 + i t)^{2k}}{(1 + t^2)^k},

so ``\sin kw`` and ``\cos kw`` are rational functions of ``t`` with rational
coefficients. A shift ``r π`` is allowed in ``\sin``, ``\cos``, ``\sec`` and
``\csc`` where its sine and cosine are rational (``r`` a multiple of
``\frac{1}{2}``), and in ``\tan`` and ``\cot`` where its tangent is (a
multiple of ``\frac{1}{4}``; ``\tan(u + rπ) = \frac{\tan u + τ}{1 - τ\tan
u}``). An expression built from rational numbers, these functions, ``+``,
``-``, ``\times``, ``÷`` and whole powers is then one rational function
``F(t)``. Anything else (``x`` outside a trigonometric function, a root,
another function, another constant) leaves it unread (``None``).

**Why equal functions prove the identity.** ``F`` agrees with the
expression wherever both are defined except at finitely many ``t`` in a
period (a removable gap of a formula on the way), and the expression is
continuous on its domain, which is open: so wherever the expression is
defined, ``F`` is too and has the same value (a pole of ``F`` there would
make the expression unbounded near a point where it is continuous). Also
``t`` is infinite where ``w`` is an odd multiple of π, isolated points of
the domain, where the value follows by continuity. So ``F_L = F_R`` gives
``L(x) = R(x)`` on the whole common domain. If ``F_L \ne F_R`` they differ
at all but finitely many ``t``; the common domain leaves out finitely many
points in each period (no denominator is the zero function, or the reading
fails), so the sides differ at infinitely many of its points.

**Values at special angles.** At ``x = r π`` where every argument is a
multiple of ``\frac{π}{12}``, sines and cosines lie in
``\mathbb{Q}(\sqrt{2}, \sqrt{3})`` (:class:`Surd4`), where the arithmetic is
exact: a counterexample ``x_0`` is checked exactly (both sides defined,
their values equal to the claimed ones, which differ). Elsewhere interval
arithmetic bounds the values (``numeric``). Nothing here calls SymPy.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import comb, gcd, isqrt, lcm
from typing import Final, cast

from mpmath import iv

from incal.algebra import poly
from incal.algebra.terms import read_sum
from incal.core.steps import Verification, VStatus
from incal.ir.nodes import (
    Add,
    Apply,
    Claim,
    Const,
    ConstKind,
    Dec,
    Eq,
    Expr,
    Frac,
    Int,
    Mul,
    Ne,
    Neg,
    Pow,
    Rat,
    Root,
    Sym,
)
from incal.verify.intervals import UnsupportedError, enclose, precision
from incal.verify.relations import pi_multiple

TRIG: Final = frozenset({"sin", "cos", "tan", "cot", "sec", "csc"})
MAX_DEGREE: Final = 400
"""The highest degree of a numerator or denominator in ``t`` read (a
power of a multiple angle grows fast: ``\\sin^{8} 6x`` has degree 96)."""
MAX_EXPONENT: Final = 64
SEPARATION: Final = Fraction(1, 10**30)
"""How tight the enclosure of a value must be to stand for the claimed
value when it cannot be computed exactly (``numeric``)."""
PI: Final = Const(ConstKind.PI)


class _UnreadError(Exception):
    """The expression is outside the class this module reads."""


class _UndefinedError(Exception):
    """A value is undefined (a division by 0, ``\\tan\\frac{\\pi}{2}``)."""


# -- rational functions of t ------------------------------------------------------------------
@dataclass(frozen=True)
class RF:
    """``num / den``, polynomials in ``t`` without a common factor, ``den``
    monic."""

    num: poly.Poly
    den: poly.Poly

    @staticmethod
    def of(num: poly.Poly, den: poly.Poly) -> RF:
        if not den:
            raise _UndefinedError("a division by the zero function")
        if not num:
            return RF((), (Fraction(1),))
        g = poly.gcd(num, den)
        if poly.degree(g) > 0:
            num, den = poly.divide(num, g)[0], poly.divide(den, g)[0]
        lead = den[-1]
        num, den = poly.scale(num, 1 / lead), poly.scale(den, 1 / lead)
        if max(poly.degree(num), poly.degree(den)) > MAX_DEGREE:
            raise _UnreadError("too large a degree in t")
        return RF(num, den)

    @staticmethod
    def const(q: Fraction) -> RF:
        return RF.of((q,) if q else (), (Fraction(1),))

    def __add__(self, other: RF) -> RF:
        return RF.of(
            poly.add(poly.mul(self.num, other.den), poly.mul(other.num, self.den)),
            poly.mul(self.den, other.den),
        )

    def __neg__(self) -> RF:
        return RF(poly.scale(self.num, Fraction(-1)), self.den)

    def __sub__(self, other: RF) -> RF:
        return self + (-other)

    def __mul__(self, other: RF) -> RF:
        return RF.of(poly.mul(self.num, other.num), poly.mul(self.den, other.den))

    def inverse(self) -> RF:
        if not self.num:
            raise _UndefinedError("a division by the zero function")
        return RF.of(self.den, self.num)

    def power(self, n: int) -> RF:
        if n < 0:
            return self.inverse().power(-n)
        out = RF.const(Fraction(1))
        for _ in range(n):
            out = out * self
        return out


@cache
def _multiple(k: int) -> tuple[RF, RF]:
    """``(\\cos kw, \\sin kw)`` as rational functions of ``t = \\tan\\frac{w}{2}``."""
    if k < 0:
        c, s = _multiple(-k)
        return c, -s
    n = 2 * k
    re = [Fraction(0)] * (n + 1)
    im = [Fraction(0)] * (n + 1)
    for j in range(n + 1):
        sign = -1 if (j // 2) % 2 else 1  # i^j = sign (j even) or sign·i (j odd)
        if j % 2 == 0:
            re[j] = Fraction(sign * comb(n, j))
        else:
            im[j] = Fraction(sign * comb(n, j))
    den = [Fraction(0)] * (n + 1)
    for m in range(k + 1):
        den[2 * m] = Fraction(comb(k, m))
    d = poly.trim(den)
    return RF.of(poly.trim(re), d), RF.of(poly.trim(im), d)


# -- the field Q(√2, √3) ----------------------------------------------------------------------
@dataclass(frozen=True)
class Surd4:
    """``a + b\\sqrt{2} + c\\sqrt{3} + d\\sqrt{6}`` with rational ``a, b, c, d``."""

    a: Fraction
    b: Fraction = Fraction(0)
    c: Fraction = Fraction(0)
    d: Fraction = Fraction(0)

    def __add__(self, o: Surd4) -> Surd4:
        return Surd4(self.a + o.a, self.b + o.b, self.c + o.c, self.d + o.d)

    def __neg__(self) -> Surd4:
        return Surd4(-self.a, -self.b, -self.c, -self.d)

    def __sub__(self, o: Surd4) -> Surd4:
        return self + (-o)

    def __mul__(self, o: Surd4) -> Surd4:
        a, b, c, d = self.a, self.b, self.c, self.d
        e, f, g, h = o.a, o.b, o.c, o.d
        return Surd4(
            a * e + 2 * b * f + 3 * c * g + 6 * d * h,
            a * f + b * e + 3 * c * h + 3 * d * g,
            a * g + c * e + 2 * b * h + 2 * d * f,
            a * h + d * e + b * g + c * f,
        )

    def is_zero(self) -> bool:
        return not (self.a or self.b or self.c or self.d)

    def rational(self) -> Fraction | None:
        return self.a if not (self.b or self.c or self.d) else None

    def inverse(self) -> Surd4:
        """``1 / self``: times its three conjugates, the product is rational."""
        if self.is_zero():
            raise _UndefinedError("a division by 0")
        s2 = Surd4(self.a, -self.b, self.c, -self.d)
        s3 = Surd4(self.a, self.b, -self.c, -self.d)
        s23 = Surd4(self.a, -self.b, -self.c, self.d)
        others = s2 * s3 * s23
        norm = (self * others).rational()
        assert norm is not None and norm != 0
        return others * Surd4(1 / norm)

    def interval(self) -> object:
        """An enclosure of the number (mpmath ``iv``)."""
        return (
            iv.mpf(self.a.numerator) / self.a.denominator
            + iv.mpf(self.b.numerator) / self.b.denominator * iv.sqrt(2)
            + iv.mpf(self.c.numerator) / self.c.denominator * iv.sqrt(3)
            + iv.mpf(self.d.numerator) / self.d.denominator * iv.sqrt(6)
        )


@cache
def _twelfths() -> tuple[tuple[Surd4, Surd4], ...]:
    """``(\\cos\\frac{nπ}{12}, \\sin\\frac{nπ}{12})`` for ``n = 0, …, 23``, by
    turning ``n`` times by ``\\frac{π}{12}`` (cosine and sine
    ``\\frac{\\sqrt{6} \\pm \\sqrt{2}}{4}``)."""
    quarter = Fraction(1, 4)
    c1 = Surd4(Fraction(0), quarter, Fraction(0), quarter)
    s1 = Surd4(Fraction(0), -quarter, Fraction(0), quarter)
    out = [(Surd4(Fraction(1)), Surd4(Fraction(0)))]
    for _ in range(23):
        c, s = out[-1]
        out.append((c * c1 - s * s1, s * c1 + c * s1))
    return tuple(out)


def special(fn: str, r: Fraction) -> Surd4:
    """The exact value of ``fn(r π)`` for ``r`` a multiple of
    ``\\frac{1}{12}``; :class:`_UndefinedError` where it is not defined."""
    n = r * 12
    if n.denominator != 1:
        raise _UnreadError("not a multiple of π/12")
    c, s = _twelfths()[int(n) % 24]
    if fn == "sin":
        return s
    if fn == "cos":
        return c
    if fn == "tan":
        return s * c.inverse()
    if fn == "cot":
        return c * s.inverse()
    if fn == "sec":
        return c.inverse()
    if fn == "csc":
        return s.inverse()
    raise _UnreadError(fn)


# -- reading an expression --------------------------------------------------------------------
def angle(arg: Expr, x: Sym) -> tuple[Fraction, Fraction] | None:
    """``(q, r)`` when ``arg = q x + r π`` with rational ``q`` and ``r``."""
    q = r = Fraction(0)
    for term in read_sum(arg):
        if not term.factors:
            if term.coef:
                return None
            continue
        if len(term.factors) != 1 or term.factors[0][1] != 1:
            return None
        base = term.factors[0][0]
        if base == x:
            q += term.coef
        elif base == PI:
            r += term.coef
        else:
            return None
    return q, r


def _arguments(e: Expr) -> list[Expr]:
    return [n.args[0] for _, n in e.walk() if isinstance(n, Apply) and n.fn in TRIG and n.args]


def _scale(exprs: tuple[Expr, ...], x: Sym) -> Fraction | None:
    """The greatest common divisor ``g`` of the multiples of ``x`` in the
    arguments (``1`` when none depends on ``x``), or ``None`` when an
    argument is not ``q x + r π``."""
    qs: list[Fraction] = []
    for e in exprs:
        for arg in _arguments(e):
            found = angle(arg, x)
            if found is None:
                return None
            if found[0]:
                qs.append(abs(found[0]))
    if not qs:
        return Fraction(1)
    num = 0
    den = 1
    for q in qs:
        num = gcd(num, q.numerator)
        den = lcm(den, q.denominator)
    return Fraction(num, den)


def _rational(e: Expr) -> Fraction | None:
    if isinstance(e, Int):
        return Fraction(e.value)
    if isinstance(e, Rat):
        return Fraction(e.p, e.q)
    if isinstance(e, Dec):
        return Fraction(e.text)
    return None


class _Reader:
    """Reads expressions in ``x`` as rational functions of ``t``, with
    ``w = g x``."""

    def __init__(self, x: Sym, g: Fraction) -> None:
        self.x, self.g = x, g

    def read(self, e: Expr) -> RF:
        q = _rational(e)
        if q is not None:
            return RF.const(q)
        if isinstance(e, Neg):
            return -self.read(e.arg)
        if isinstance(e, Add):
            total = RF.const(Fraction(0))
            for part in e.terms:
                total = total + self.read(part)
            return total
        if isinstance(e, Mul):
            prod = RF.const(Fraction(1))
            for part in e.factors:
                prod = prod * self.read(part)
            return prod
        if isinstance(e, Frac):
            return self.read(e.num) * self.read(e.den).inverse()
        if isinstance(e, Pow):
            n = _rational(e.exp)
            if n is None or n.denominator != 1 or n == 0 or abs(n) > MAX_EXPONENT:
                raise _UnreadError("not a whole power")
            return self.read(e.base).power(int(n))
        if isinstance(e, Apply) and e.fn in TRIG and len(e.args) == 1:
            return self._trig(e.fn, e.args[0])
        raise _UnreadError(type(e).__name__)

    def _trig(self, fn: str, arg: Expr) -> RF:
        found = angle(arg, self.x)
        if found is None:
            raise _UnreadError("an argument that is not q x + r π")
        q, r = found
        if q == 0:
            value = special(fn, r).rational()
            if value is None:
                raise _UnreadError("an irrational value")
            return RF.const(value)
        k = q / self.g
        assert k.denominator == 1
        c, s = _multiple(int(k))
        if fn in ("tan", "cot") and (r * 2).denominator != 1:
            tau = special("tan", r).rational()
            if tau is None:
                raise _UnreadError("a shift whose tangent is not rational")
            one = RF.const(Fraction(1))
            t0 = RF.const(tau)
            tangent = s * c.inverse()
            shifted = (tangent + t0) * (one - t0 * tangent).inverse()
            return shifted if fn == "tan" else shifted.inverse()
        cr, sr = special("cos", r).rational(), special("sin", r).rational()
        if cr is None or sr is None:
            raise _UnreadError("a shift whose sine and cosine are not rational")
        cos = c * RF.const(cr) - s * RF.const(sr)
        sin = s * RF.const(cr) + c * RF.const(sr)
        if fn == "sin":
            return sin
        if fn == "cos":
            return cos
        if fn == "tan":
            return sin * cos.inverse()
        if fn == "cot":
            return cos * sin.inverse()
        return cos.inverse() if fn == "sec" else sin.inverse()


def rational_forms(exprs: tuple[Expr, ...], x: Sym) -> tuple[RF, ...] | None:
    """The expressions as rational functions of ``t = \\tan\\frac{w}{2}``
    for one common ``w``, or ``None`` outside the class read."""
    if any(s != x for e in exprs for s in e.free_symbols()):
        return None
    g = _scale(exprs, x)
    if g is None:
        return None
    reader = _Reader(x, g)
    try:
        return tuple(reader.read(e) for e in exprs)
    except (_UnreadError, _UndefinedError, ZeroDivisionError):
        return None


def same_function(a: Expr, b: Expr, x: Sym) -> bool | None:
    """Are ``a`` and ``b`` equal wherever both are defined? ``None`` when
    either is outside the class read (module docstring)."""
    forms = rational_forms((a, b), x)
    if forms is None:
        return None
    fa, fb = forms
    return fa == fb


def identity_check(a: Expr, b: Expr, x: Sym) -> Verification | None:
    """The exact certificate of ``a = b`` on the common domain (``None``
    outside the class read)."""
    same = same_function(a, b, x)
    if same is None:
        return None
    if same:
        return Verification(
            VStatus.PASSED, "exact: both sides are one rational function of t = tan(w/2)"
        )
    return Verification(
        VStatus.FAILED, "the two sides are different rational functions of t = tan(w/2)"
    )


# -- values at a point ------------------------------------------------------------------------
def _sqrt(q: Fraction) -> Surd4:
    """``\\sqrt{q}`` for a rational ``q \\ge 0`` when it lies in the field."""
    if q < 0:
        raise _UndefinedError("the root of a negative number")
    m = q.numerator * q.denominator  # sqrt(p/q) = sqrt(p q) / q
    out = Fraction(1, q.denominator)
    for n, slot in ((6, "d"), (3, "c"), (2, "b"), (1, "a")):
        if m % n == 0:
            r = isqrt(m // n)
            if r * r * n == m:
                parts = dict.fromkeys("abcd", Fraction(0))
                parts[slot] = out * r
                return Surd4(**parts)
    raise _UnreadError("a root outside Q(√2, √3)")


class _Values:
    """Exact values at ``x = r π`` (``r`` rational), in ``Q(√2, √3)``."""

    def __init__(self, x: Sym, r: Fraction | None) -> None:
        self.x, self.r = x, r

    def value(self, e: Expr) -> Surd4:
        q = _rational(e)
        if q is not None:
            return Surd4(q)
        if isinstance(e, Neg):
            return -self.value(e.arg)
        if isinstance(e, Add):
            total = Surd4(Fraction(0))
            for part in e.terms:
                total = total + self.value(part)
            return total
        if isinstance(e, Mul):
            prod = Surd4(Fraction(1))
            for part in e.factors:
                prod = prod * self.value(part)
            return prod
        if isinstance(e, Frac):
            return self.value(e.num) * self.value(e.den).inverse()
        if isinstance(e, Pow):
            n = _rational(e.exp)
            if n is not None and n.denominator == 2 and n.numerator == 1:
                base = self.value(e.base).rational()
                if base is None:
                    raise _UnreadError("a root of an irrational number")
                return _sqrt(base)
            if n is None or n.denominator != 1 or abs(n) > MAX_EXPONENT:
                raise _UnreadError("not a whole power")
            factor = self.value(e.base)
            if n < 0:
                factor, n = factor.inverse(), -n
            out = Surd4(Fraction(1))
            for _ in range(int(n)):
                out = out * factor
            return out
        if isinstance(e, Root) and e.index == Int(2):
            radicand = self.value(e.radicand).rational()
            if radicand is None:
                raise _UnreadError("a root of an irrational number")
            return _sqrt(radicand)
        if isinstance(e, Apply) and e.fn in TRIG and len(e.args) == 1:
            found = angle(e.args[0], self.x)
            if found is None:
                raise _UnreadError("an argument that is not q x + r π")
            q, s = found
            if q and self.r is None:
                raise _UnreadError("x is not a multiple of π")
            return special(e.fn, q * (self.r or 0) + s)
        raise _UnreadError(type(e).__name__)


def exact_value(e: Expr, x: Sym, r: Fraction | None) -> Surd4 | None:
    """The value of ``e`` at ``x = r π`` (``r = None``: ``e`` is a number).
    Raises :class:`ValueError` where ``e`` is undefined; ``None`` when the
    value is not computed exactly here."""
    try:
        return _Values(x, r).value(e)
    except _UndefinedError as err:
        raise ValueError(str(err)) from err
    except (_UnreadError, ZeroDivisionError):
        return None


def _enclosure(e: Expr, x: Sym, at: Expr) -> object | None:
    """A finite enclosure of ``e`` at ``x = at`` (so ``e`` is defined there),
    or ``None``."""
    with precision():
        try:
            point = enclose(at, x, iv.mpf(0))
            if point is None:
                return None
            v = enclose(e, x, point)
        except UnsupportedError:
            return None
        if v is None or not (abs(v.a) < iv.inf and abs(v.b) < iv.inf):
            return None
        return cast("object", v)


def _tight(v: object) -> bool:
    return bool(v.delta < iv.mpf(SEPARATION.numerator) / SEPARATION.denominator)  # type: ignore[attr-defined]


def _overlap(u: object, v: object) -> bool:
    return not (u.b < v.a or v.b < u.a)  # type: ignore[attr-defined]


def counterexample_check(claim: Expr, lhs: Expr, rhs: Expr, x: Sym) -> Verification:
    """``\\text{counterexample: } x = x_0,\\ a \\ne b``: both sides defined at
    ``x_0``, ``L(x_0) = a``, ``R(x_0) = b`` and ``a \\ne b``. Exact at
    multiples of ``\\frac{π}{12}`` (values in ``\\mathbb{Q}(\\sqrt{2},
    \\sqrt{3})``), else by interval arithmetic (``numeric``)."""
    if not (isinstance(claim, Claim) and claim.kind == "counterexample" and len(claim.items) == 2):
        return Verification(VStatus.FAILED, "a counterexample is x = x_0 and a \\ne b")
    point, values = claim.items
    if not (isinstance(point, Eq) and point.lhs == x and isinstance(values, Ne)):
        return Verification(VStatus.FAILED, "a counterexample is x = x_0 and a \\ne b")
    x0, a, b = point.rhs, values.lhs, values.rhs
    if x0.free_symbols():
        return Verification(VStatus.FAILED, "the point is not a number")
    r = pi_multiple(x0)
    try:
        exact = [exact_value(e, x, r) for e in (lhs, rhs)]
        claimed = [exact_value(e, x, None) for e in (a, b)]
    except ValueError:
        return Verification(VStatus.FAILED, "a side is undefined at the point")
    if None not in exact and None not in claimed:
        la, rb, ca, cb = (v for v in (*exact, *claimed) if v is not None)
        if not (la - ca).is_zero() or not (rb - cb).is_zero():
            return Verification(VStatus.FAILED, "a claimed value is not the side's value")
        if (ca - cb).is_zero():
            return Verification(VStatus.FAILED, "the two values are equal")
        return Verification(VStatus.PASSED, "exact values at the point differ")
    found = [_enclosure(e, x, x0) for e in (lhs, rhs)]
    shown = [_enclosure(e, x, x0) for e in (a, b)]
    if None in found or None in shown:
        return Verification(VStatus.UNKNOWN, "cannot bound the values at the point")
    lv, rv, av, bv = found + shown
    if not (_overlap(lv, av) and _overlap(rv, bv) and _tight(lv) and _tight(rv)):
        return Verification(VStatus.FAILED, "a claimed value is not the side's value")
    if _overlap(lv, rv) or _overlap(av, bv):
        return Verification(VStatus.UNKNOWN, "the values are too close to tell apart")
    return Verification(VStatus.NUMERIC, "interval bounds of the values at the point are apart")


__all__ = [
    "MAX_DEGREE",
    "RF",
    "TRIG",
    "Surd4",
    "angle",
    "counterexample_check",
    "exact_value",
    "identity_check",
    "rational_forms",
    "same_function",
    "special",
]
