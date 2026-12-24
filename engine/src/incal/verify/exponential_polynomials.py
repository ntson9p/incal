r"""Sums of terms ``c \cdot n^k \cdot \rho^n``, read exactly (ADR-0019 §6, P5.7).

The closed form of a linear recurrence with constant coefficients is such a
sum, with real or complex ``\rho``: ``2^{n+1} - 1``, ``n 3^n``,
``\left(\frac{1+\sqrt{5}}{2}\right)^n``, ``2^{n/2} \cos\frac{n\pi}{4}`` (``\rho
= 1 \pm i``). A sum in which every coefficient is 0 is 0 for every whole
``n``. That is a proof, which a comparison of values is not.

* Constants are exact (:mod:`incal.verify.constants`), complex ones as pairs.
* Other letters (``C_1``, a first value ``c``) may stand in the coefficients
  as powers: a term is ``c`` times a product of letters times ``\rho^n``.
* ``\cos(n\theta + \varphi)`` is ``\frac{1}{2}(e^{i\varphi} (e^{i\theta})^n +
  e^{-i\varphi} (e^{-i\theta})^n)``, and ``e^{i\theta}`` is exact for a multiple of
  ``\pi`` and for ``\theta = \arctan t``: ``\frac{1 + ti}{\sqrt{1+t^2}}``.

What is not of this form raises :class:`UnsupportedError`.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from typing import Final

from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Expr,
    Frac,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.verify.constants import (
    ONE,
    PI,
    PI_ATOM,
    ZERO,
    E,
    Num,
    UnsupportedError,
    arctangent,
    exponential,
    inverse,
    logarithm,
    of,
    power,
    sine_cosine,
)

MAX_TERMS: Final = 400
MAX_LOWER: Final = 8
"""The largest lower number of a binomial coefficient that is multiplied out."""
MAX_POWER: Final = 60


@dataclass(frozen=True, slots=True)
class Complex:
    """``re + im \\cdot i`` with exact parts."""

    re: Num
    im: Num = ZERO

    def __add__(self, other: Complex) -> Complex:
        return Complex(self.re + other.re, self.im + other.im)

    def __neg__(self) -> Complex:
        return Complex(-self.re, -self.im)

    def __mul__(self, other: Complex) -> Complex:
        if self.im == ZERO and other.im == ZERO:
            return Complex(self.re * other.re)
        return Complex(
            self.re * other.re - self.im * other.im, self.re * other.im + self.im * other.re
        )

    def inverse(self) -> Complex:
        if self.im == ZERO:
            return Complex(inverse(self.re))
        size = inverse(self.re * self.re + self.im * self.im)
        return Complex(self.re * size, -(self.im * size))

    def power(self, k: int) -> Complex:
        """The whole power ``k``."""
        if self.im == ZERO:
            return Complex(power(self.re, Fraction(k)))
        if abs(k) > MAX_POWER:
            raise UnsupportedError("a long power of a complex number")
        base, out = self if k >= 0 else self.inverse(), UNIT
        for _ in range(abs(k)):
            out *= base
        return out

    @property
    def is_nothing(self) -> bool:
        return self.re.is_nothing and self.im.is_nothing


UNIT: Final = Complex(ONE)
Letters = tuple[tuple[Sym, int], ...]
"""A product of powers of letters, by name; ``n`` is one of them."""
Key = tuple[Complex, Letters]


@dataclass(frozen=True, slots=True)
class ExpPoly:
    """``\\sum c \\cdot`` (letters) ``\\cdot \\rho^n``: the ``c`` by ``(\\rho,
    letters)``."""

    parts: Mapping[Key, Complex]

    def __add__(self, other: ExpPoly) -> ExpPoly:
        out = dict(self.parts)
        for key, c in other.parts.items():
            out[key] = out[key] + c if key in out else c
        return _kept(out)

    def __neg__(self) -> ExpPoly:
        return ExpPoly({key: -c for key, c in self.parts.items()})

    def __mul__(self, other: ExpPoly) -> ExpPoly:
        out: dict[Key, Complex] = {}
        for (r1, l1), c1 in self.parts.items():
            for (r2, l2), c2 in other.parts.items():
                key = (r1 * r2, _together(l1, l2))
                c = c1 * c2
                out[key] = out[key] + c if key in out else c
        return _kept(out)

    def power(self, k: int) -> ExpPoly:
        if k < 0:
            return self.inverse().power(-k)
        if len(self.parts) == 1:
            ((rho, letters), c), *_ = self.parts.items()
            raised = tuple((s, e * k) for s, e in letters) if k else ()
            return ExpPoly({(rho.power(k), raised): c.power(k)})
        if k > MAX_POWER:
            raise UnsupportedError("a high power of a sum")
        out = constant(UNIT)
        for _ in range(k):
            out *= self
        return out

    def inverse(self) -> ExpPoly:
        """``1`` over one term without letters."""
        if len(self.parts) != 1:
            raise UnsupportedError("a division by a sum, or by 0")
        ((rho, letters), c), *_ = self.parts.items()
        if letters:
            raise UnsupportedError("a division by a letter")
        return ExpPoly({(rho.inverse(), ()): c.inverse()})

    @property
    def number(self) -> Complex | None:
        """The value, when this is a constant."""
        if not self.parts:
            return Complex(ZERO)
        if len(self.parts) == 1 and (UNIT, ()) in self.parts:
            return self.parts[UNIT, ()]
        return None

    @property
    def is_zero(self) -> bool:
        """Every coefficient is 0: a proof that the sum is 0 for every whole
        ``n``."""
        return all(c.is_nothing for c in self.parts.values())


def _kept(parts: dict[Key, Complex]) -> ExpPoly:
    out = {key: c for key, c in parts.items() if c.re.parts or c.im.parts}
    if len(out) > MAX_TERMS:
        raise UnsupportedError("a sum with too many terms")
    return ExpPoly(out)


def _together(a: Letters, b: Letters) -> Letters:
    if not a or not b:
        return a or b
    out = dict(a)
    for s, e in b:
        out[s] = out.get(s, 0) + e
    return tuple(sorted(out.items(), key=lambda p: p[0].name))


def constant(c: Complex) -> ExpPoly:
    return ExpPoly({(UNIT, ()): c} if c.re.parts or c.im.parts else {})


def real(c: Num) -> ExpPoly:
    return constant(Complex(c))


# -- reading an expression -------------------------------------------------------------------------
def read(e: Expr, n: Sym) -> ExpPoly:
    """``e`` as a sum of such terms in the whole number ``n``."""
    q = rational_value(e)
    if q is not None:
        return real(of(q))
    if isinstance(e, Sym):
        return ExpPoly({(UNIT, ((e, 1),)): UNIT})
    if isinstance(e, Const):
        return constant(_constant(e))
    if isinstance(e, Neg):
        return -read(e.arg, n)
    if isinstance(e, Add):
        out = read(e.terms[0], n)
        for t in e.terms[1:]:
            out += read(t, n)
        return out
    if isinstance(e, Mul):
        out = read(e.factors[0], n)
        for f in e.factors[1:]:
            out *= read(f, n)
        return out
    if isinstance(e, Frac):
        return read(e.num, n) * read(e.den, n).inverse()
    if isinstance(e, Pow):
        return _power(e.base, e.exp, n)
    if isinstance(e, Root):
        k = rational_value(e.index)
        if k is None or k.denominator != 1 or k < 2:
            raise UnsupportedError("a root with this index")
        return _raised(read(e.radicand, n), 1 / k)
    if isinstance(e, Apply):
        return _apply(e, n)
    raise UnsupportedError(f"{type(e).__name__} in a sum of powers")


def _constant(e: Const) -> Complex:
    if e.kind is ConstKind.PI:
        return Complex(PI)
    if e.kind is ConstKind.E:
        return Complex(E)
    if e.kind is ConstKind.I:
        return Complex(ZERO, ONE)
    raise UnsupportedError("a constant without a value")


def _power(base: Expr, exp: Expr, n: Sym) -> ExpPoly:
    q = rational_value(exp)
    if q is not None:
        value = read(base, n)
        return value.power(int(q)) if q.denominator == 1 else _raised(value, q)
    b = read(base, n).number
    k = read(exp, n).number
    if b is not None and k is not None:  # 2^{\\log_2 3} = 3
        if b.im != ZERO or k.im != ZERO or b.re.sign() <= 0:
            raise UnsupportedError("a power of a number that is not positive")
        return real(exponential(k.re * logarithm(b.re)))
    slope, rest = _line(exp, n)
    if b is None:
        raise UnsupportedError("a power with letters in the base and in the exponent")
    return ExpPoly({(_number_power(b, slope), ()): _number_power(b, rest)})


def _line(e: Expr, n: Sym) -> tuple[Fraction, Fraction]:
    """``(\\alpha, \\beta)`` for ``\\alpha n + \\beta``."""
    slope = rest = Fraction(0)
    for (rho, letters), c in read(e, n).parts.items():
        q = c.re.rational
        if rho != UNIT or c.im != ZERO or q is None or letters not in ((), ((n, 1),)):
            raise UnsupportedError("an exponent that is not a line")
        if letters:
            slope = q
        else:
            rest = q
    return slope, rest


def _number_power(b: Complex, q: Fraction) -> Complex:
    if q.denominator == 1:
        return b.power(int(q)) if q else UNIT
    if b.im != ZERO or b.re.sign() <= 0:
        raise UnsupportedError("a root of a number that is not positive")
    return Complex(power(b.re, q))


def _raised(value: ExpPoly, q: Fraction) -> ExpPoly:
    """A power that is not whole, of one term ``c \\rho^n`` with ``c, \\rho >
    0``: ``\\sqrt{2^n}``."""
    if len(value.parts) != 1:
        raise UnsupportedError("a root of a sum")
    ((rho, letters), c), *_ = value.parts.items()
    if letters:
        raise UnsupportedError("a root of a letter")
    return ExpPoly({(_number_power(rho, q), ()): _number_power(c, q)})


def _apply(e: Apply, n: Sym) -> ExpPoly:
    if e.fn in ("sin", "cos"):
        return _wave(e.fn, read(e.args[0], n), n)
    if e.fn == "exp":
        return _power(Const(ConstKind.E), e.args[0], n)
    if e.fn == "log":
        return read(Frac(Apply("ln", (e.args[1],)), Apply("ln", (e.args[0],))), n)
    if e.fn == "binomial":
        return _binomial(read(e.args[0], n), rational_value(e.args[1]))
    value = read(e.args[0], n).number if len(e.args) == 1 else None
    if value is None or value.im != ZERO:
        raise UnsupportedError(f"{e.fn} in a sum of powers")
    if e.fn == "ln":
        return real(logarithm(value.re))
    if e.fn == "arctan":
        return real(arctangent(value.re))
    if e.fn == "abs":
        return real(value.re if value.re.sign() >= 0 else -value.re)
    raise UnsupportedError(f"{e.fn} in a sum of powers")


def _binomial(upper: ExpPoly, m: Fraction | None) -> ExpPoly:
    """``\\binom{u}{m} = \\frac{u(u-1)…(u-m+1)}{m!}`` for a small number ``m``."""
    if m is None or m.denominator != 1 or not 0 <= m <= MAX_LOWER:
        raise UnsupportedError("a binomial coefficient that is not a polynomial")
    out = real(ONE)
    for i in range(int(m)):
        out = out * (upper + real(of(-i))) * real(of(Fraction(1, i + 1)))
    return out


def _wave(fn: str, angle: ExpPoly, n: Sym) -> ExpPoly:
    """``\\sin`` or ``\\cos`` of ``\\theta n + \\varphi``."""
    turn = phase = ZERO
    for (rho, letters), c in angle.parts.items():
        if rho != UNIT or c.im != ZERO or letters not in ((), ((n, 1),)):
            raise UnsupportedError("an angle that is not a line")
        if letters:
            turn = c.re
        else:
            phase = c.re
    rho, front = on_circle(turn), on_circle(phase)
    back, other = Complex(rho.re, -rho.im), Complex(front.re, -front.im)
    half = of(Fraction(1, 2))
    if fn == "cos":
        one, two = Complex(half), Complex(half)
    else:  # \\sin u = \\frac{1}{2i}(e^{iu} - e^{-iu})
        one, two = Complex(ZERO, -half), Complex(ZERO, half)
    return ExpPoly({(rho, ()): front * one}) + ExpPoly({(back, ()): other * two})


def on_circle(angle: Num) -> Complex:
    """``e^{i\\theta} = \\cos\\theta + i\\sin\\theta``."""
    out, rest = UNIT, ZERO
    for key, q in angle.parts:
        atom = key[0][0] if len(key) == 1 and key[0][1] == 1 else None
        if atom is not None and atom.call is not None and atom.call[0] == "arctan":
            _, t, s = atom.call
            if q.denominator == 1 and abs(q) <= MAX_POWER:
                size = power(ONE + t * t, Fraction(-1, 2))
                out *= Complex(size, t * size).power(int(q) * s)
                continue
        if atom is not None and atom == PI_ATOM:
            sine, cosine = sine_cosine(PI.scaled(q))
            out *= Complex(cosine, sine)
            continue
        rest += Num(((key, q),))
    if rest != ZERO:
        sine, cosine = sine_cosine(rest)
        out *= Complex(cosine, sine)
    return out


def vanishes(e: Expr, n: Sym) -> bool:
    """``e = 0`` for every whole ``n`` (and all values of the other letters)
    is proven."""
    return read(e, n).is_zero


__all__ = [
    "UNIT",
    "Complex",
    "ExpPoly",
    "UnsupportedError",
    "constant",
    "on_circle",
    "read",
    "real",
    "vanishes",
]
