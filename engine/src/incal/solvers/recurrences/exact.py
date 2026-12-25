r"""The roots of a characteristic equation, exactly, and the solutions they
give (P5.7).

A root ``\rho`` of multiplicity ``m`` gives the solutions ``n^k \rho^n`` for ``k
< m``. A pair ``u \pm vi = R(\cos\theta \pm i\sin\theta)`` gives ``n^k R^n \cos n\theta`` and
``n^k R^n \sin n\theta``. Constants are the exact numbers of
:mod:`incal.verify.constants`.

The polynomial is taken apart over the rational numbers: rational roots,
quadratic factors with rational coefficients, then ``r^2 = t`` in what is left
(``r^4 + 1``) and ``r^m = c``. What still is of degree 3 or more has no roots
here.
"""

from __future__ import annotations

from collections.abc import Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm
from typing import Final

from incal.algebra import poly
from incal.ir.build import add, mul, neg, num, sub
from incal.ir.nodes import Apply, Const, ConstKind, Expr, Frac, Int, Mul, Neg, Pow, Root, Sym
from incal.verify.constants import (
    ONE,
    ZERO,
    Num,
    UndecidedError,
    UnsupportedError,
    inverse,
    number_expr,
    of,
    power,
)
from incal.verify.exponential_polynomials import UNIT, Complex, Letters, on_circle, read

HALF: Final = Fraction(1, 2)
PI: Final = Const(ConstKind.PI)
MAX_CONSTANT: Final = 10**6
"""The largest last coefficient whose divisors are tried for a quadratic
factor."""


@dataclass(frozen=True)
class Radical:
    """A root of the characteristic equation; ``value.im > 0`` stands for the
    pair of ``value`` and its conjugate."""

    value: Complex
    times: int

    @property
    def is_real(self) -> bool:
        return self.value.im == ZERO

    @property
    def size(self) -> Num:
        """``R = |\\rho|``."""
        v = self.value
        if self.is_real:
            return v.re if v.re.sign() >= 0 else -v.re
        return power(v.re * v.re + v.im * v.im, HALF)

    @property
    def is_rational(self) -> bool:
        return self.is_real and self.value.re.rational is not None


# -- the polynomial taken apart --------------------------------------------------------------------
def roots(c: Sequence[Num]) -> list[Radical] | None:
    """The roots of ``c_0 + c_1 r + …``, each with its multiplicity, real ones
    first; ``None`` when they have no form here."""
    rational = [x.rational for x in c]
    if any(q is None for q in rational):
        found = quadratic(c[0], c[1], c[2]) if len(c) == 3 else _linear(c) if len(c) == 2 else None
        return None if found is None else _ordered(found)
    p = poly.monic(poly.trim([q for q in rational if q is not None]))
    out: list[Radical] = []
    for factor, times in factors(p):
        found = _roots_of_factor(factor)
        if found is None:
            return None
        out += [Radical(r.value, r.times * times) for r in found]
    return _ordered(out)


def _ordered(found: list[Radical]) -> list[Radical]:
    def key(r: Radical) -> tuple[bool, float, float]:
        return (not r.is_real, float(r.value.re.value()), float(r.value.im.value()))

    return sorted(found, key=key)


def _linear(c: Sequence[Num]) -> list[Radical]:
    return [Radical(Complex(-(c[0] * inverse(c[1]))), 1)]


def factors(p: poly.Poly) -> list[tuple[poly.Poly, int]]:
    """``p`` as a product of monic factors with their exponents: linear and
    quadratic ones with rational coefficients, and what is left."""
    out: list[tuple[poly.Poly, int]] = []
    rest = poly.monic(p)
    for r in poly.rational_roots(rest) or ():
        rest, times = _divided(rest, (-r, Fraction(1)))
        out.append(((-r, Fraction(1)), times))
    while poly.degree(rest) > 2:
        found = next(_quadratic_factors(rest), None)
        if found is None:
            break
        rest, times = _divided(rest, found)
        out.append((found, times))
    if poly.degree(rest) > 0:
        plain = poly.squarefree(rest)
        times = poly.degree(rest) // poly.degree(plain)
        if poly.power(poly.monic(plain), times) == rest:
            out.append((poly.monic(plain), times))
        else:
            out.append((rest, 1))
    return out


def _divided(p: poly.Poly, d: poly.Poly) -> tuple[poly.Poly, int]:
    times = 0
    while True:
        q, r = poly.divide(p, d)
        if r:
            return p, times
        p, times = q, times + 1


def _quadratic_factors(p: poly.Poly) -> Iterator[poly.Poly]:
    """Quadratic factors ``r^2 + ar + b`` of a polynomial without rational
    roots: with ``r = \\frac{s}{d}`` it has whole coefficients, and ``b`` divides
    the last one."""
    d = lcm(*(c.denominator for c in p))
    size = poly.degree(p)
    whole = [c * d ** (size - i) for i, c in enumerate(p)]
    last = abs(int(whole[0]))
    if not 0 < last <= MAX_CONSTANT:
        return
    reach = 2 * max(_kth_root(abs(int(c)), size - i) for i, c in enumerate(whole[:-1])) * 2
    small = [b for b in range(1, isqrt(last) + 1) if last % b == 0]
    divisors = sorted({*small, *(last // b for b in small)})
    for b, sign in product(divisors, (1, -1)):
        for a in sorted(range(-reach, reach + 1), key=abs):
            f = (Fraction(sign * b, d * d), Fraction(a, d), Fraction(1))
            if not poly.divide(p, f)[1]:
                yield f


def _kth_root(c: int, k: int) -> int:
    """A whole number from ``c^{1/k}`` on."""
    x = max(1, round(c ** (1 / k)))
    while x**k < c:
        x += 1
    return x


def _roots_of_factor(p: poly.Poly) -> list[Radical] | None:
    if len(p) == 2:
        return [Radical(Complex(of(-p[0])), 1)]
    if len(p) == 3:
        return quadratic(of(p[0]), of(p[1]), ONE)
    size = poly.degree(p)
    if not any(p[1:-1]):
        return _pure(-p[0], size)
    if size == 4 and not p[1] and not p[3]:
        halves = quadratic(of(p[0]), of(p[2]), ONE)
        return [r for h in halves for r in _square_roots(h.value)]
    return None


def quadratic(c: Num, b: Num, a: Num) -> list[Radical]:
    """The roots of ``a r^2 + b r + c``."""
    d = b * b - (a * c).scaled(Fraction(4))
    half = inverse(a.scaled(Fraction(2)))
    sign = d.sign()
    if sign == 0:
        return [Radical(Complex(-(b * half)), 2)]
    root = power(d if sign > 0 else -d, HALF) * half
    if root.sign() < 0:
        root = -root
    middle = -(b * half)
    if sign > 0:
        return [Radical(Complex(middle - root), 1), Radical(Complex(middle + root), 1)]
    return [Radical(Complex(middle, root), 1)]


def _square_roots(t: Complex) -> list[Radical]:
    """The solutions of ``r^2 = t`` (of ``r^2 = \\bar{t}`` too, for a complex
    ``t``)."""
    if t.im == ZERO:
        root = power(t.re if t.re.sign() > 0 else -t.re, HALF)
        if t.re.sign() > 0:
            return [Radical(Complex(-root), 1), Radical(Complex(root), 1)]
        return [Radical(Complex(ZERO, root), 1)]
    size = power(t.re * t.re + t.im * t.im, HALF)
    u = power((size + t.re).scaled(HALF), HALF)
    v = power((size - t.re).scaled(HALF), HALF)
    return [Radical(Complex(-u, v), 1), Radical(Complex(u, v), 1)]


def _pure(c: Fraction, m: int) -> list[Radical]:
    """The solutions of ``r^m = c``."""
    size = power(of(abs(c)), Fraction(1, m))
    out = []
    for k in range(m):
        turns = Fraction(2 * k, m) if c > 0 else Fraction(2 * k + 1, m)
        if turns > 1:
            continue
        at = on_circle(_pi(turns))
        if not set(_atoms(at.re) + _atoms(at.im)) <= {"root"}:
            raise UnsupportedError("a root with a sine that has no short form")
        value = Complex(at.re * size, at.im * size)
        out.append(Radical(value, 1))
    return out


def _pi(turns: Fraction) -> Num:
    c = read(mul(num(turns), PI), Sym("n")).number
    assert c is not None
    return c.re


def _atoms(c: Num) -> list[str]:
    return ["root" if atom.name.isdigit() else "other" for key, _ in c.parts for atom, _ in key]


# -- the angle -------------------------------------------------------------------------------------
_ANGLES: Final = tuple(Fraction(k, 12) for k in range(1, 12))


def angle(r: Radical) -> Expr:
    """``\\theta`` between 0 and ``\\pi`` with ``\\rho = R(\\cos\\theta +
    i\\sin\\theta)``: a multiple of ``\\pi`` when it is one, ``1`` for ``\\cos 1 +
    i\\sin 1``, else with an arctangent."""
    size = inverse(r.size)
    re, im = r.value.re * size, r.value.im * size
    for turns in _ANGLES:
        at = on_circle(_pi(turns))
        if (at.re - re).is_nothing and (at.im - im).is_nothing:
            return mul(num(turns), PI)
    for theta in _arguments(re):
        at = on_circle(theta)
        if (at.re - re).is_nothing and (at.im - im).is_nothing:
            return expression(theta)
    t = r.value.im * inverse(r.value.re)
    slope = expression(t if t.sign() > 0 else -t)
    arc = Apply("arctan", (slope,))
    return arc if t.sign() > 0 else sub(PI, arc)


def _arguments(c: Num) -> Iterator[Num]:
    """``\\pm 1`` for ``\\cos 1``."""
    for key, _ in c.parts:
        for atom, _ in key:
            if atom.call is not None and atom.call[0] == "cos":
                yield atom.call[1]
                yield -atom.call[1]


# -- numbers as a textbook writes them -------------------------------------------------------------
def expression(c: Num) -> Expr:
    """``\\frac{1 + \\sqrt{5}}{2}``, ``\\frac{1}{\\sqrt{5}}``, ``-3\\sqrt{2}``."""
    q = c.rational
    if q is not None:
        return num(q)
    if set(_atoms(c)) - {"root"}:
        nested = _nested_root(c)
        if nested is not None:
            return nested
        named = number_expr(c, named=True)
        if named is None:
            raise UnsupportedError("a constant without a name")
        return named
    if len(c.parts) == 1:
        return _one_root(c)
    below = lcm(*(q.denominator for _, q in c.parts))
    parts = sorted(c.scaled(Fraction(below)).parts, key=lambda p: (len(p[0]) > 0, p[1] < 0))
    terms = [_one_root(Num((p,))) for p in parts]
    first = next((i for i, t in enumerate(terms) if not isinstance(t, Neg)), 0)
    top = add(terms[first], *terms[:first], *terms[first + 1 :])
    return top if below == 1 else mul_frac(top, Int(below))


def _nested_root(c: Num) -> Expr | None:
    """``\\sqrt{2 - \\sqrt{2}}`` for the root of ``a + b\\sqrt{d}``, but
    ``\\frac{\\sqrt{5} - 1}{2}`` for ``\\sqrt{\\frac{3 - \\sqrt{5}}{2}}``."""
    if len(c.parts) != 1 or any(k != HALF for _, k in c.parts[0][0]):
        return None
    square = c * c
    if set(_atoms(square)) - {"root"}:
        return None
    size = _square_in(square) or Root(expression(square), Int(2))
    return neg(size) if c.parts[0][1] < 0 else size


def _square_in(t: Num) -> Expr | None:
    """The root of ``t = a + b\\sqrt{d}`` as ``u + v\\sqrt{d}``, when it is such a number:
    ``2u^2 = a \\pm s`` with ``s^2 = a^2 - b^2 d``."""
    a = next((q for key, q in t.parts if not key), Fraction(0))
    rest = t - of(a)
    below = (of(a * a) - rest * rest).rational
    s = None if below is None else _root_of(below)
    if len(rest.parts) != 1 or s is None:
        return None
    for one, two in ((a + s, a - s), (a - s, a + s)):
        if _root_of(one / 2) is None or two < 0:
            continue
        first, second = power(of(one / 2), HALF), power(of(two / 2), HALF)
        value = first + second if rest.sign() > 0 else first - second
        return expression(value if value.sign() > 0 else -value)
    return None


def _root_of(q: Fraction) -> Fraction | None:
    """The root of a rational number, when it is rational too."""
    if q < 0:
        return None
    p, r = isqrt(q.numerator), isqrt(q.denominator)
    return Fraction(p, r) if (p * p, r * r) == (q.numerator, q.denominator) else None


def mul_frac(top: Expr, below: Expr) -> Expr:
    return neg(Frac(top.arg, below)) if isinstance(top, Neg) else Frac(top, below)


def _one_root(c: Num) -> Expr:
    """``q\\sqrt{d}`` with ``\\frac{1}{\\sqrt{5}}`` for ``\\frac{\\sqrt{5}}{5}``."""
    ((key, q),) = c.parts
    if not key:
        return num(q)
    if any(k != HALF for _, k in key):
        named = number_expr(c)
        if named is None:
            raise UnsupportedError("a constant without a name")
        return named
    d = 1
    for atom, _ in key:
        d *= int(atom.name)
    root = Root(Int(d), Int(2))
    size = abs(q)
    if size.denominator % d == 0:  # \\frac{\\sqrt{5}}{5}
        size *= d
        e: Expr = mul_frac(num(Fraction(size.numerator)), _times(size.denominator, root))
    else:
        e = _times(size.numerator, root)
        if size.denominator != 1:
            e = mul_frac(e, Int(size.denominator))
    return neg(e) if q < 0 else e


def _times(k: int, root: Expr) -> Expr:
    return root if k == 1 else mul(Int(k), root)


def with_letters(parts: Mapping[Letters, Num]) -> Expr:
    """A sum of numbers times letters: ``a_1 - 5a_0``, ``\\frac{a_0 + a_1}{2}``. The
    number without letters comes last."""
    items = sorted(parts.items(), key=lambda p: (not p[0], [(s.name, q) for s, q in p[0]]))
    if not items:
        return Int(0)
    keys = {key for _, c in items for key, _ in c.parts}
    if len(items) > 1 and len(keys) == 1 and all(len(c.parts) == 1 for _, c in items):
        (key,) = keys
        sizes = [c.parts[0][1] for _, c in items]
        common = Fraction(gcd(*(q.numerator for q in sizes)), lcm(*(q.denominator for q in sizes)))
        if common != 1 or key:
            front = expression(Num(((key, common),)))
            inside = _sum_of([(k, of(q / common)) for (k, _), q in zip(items, sizes, strict=True)])
            top, below = (front.num, front.den) if isinstance(front, Frac) else (front, Int(1))
            if top != Int(1):
                inside = mul(*(top.factors if isinstance(top, Mul) else (top,)), inside)
            return inside if below == Int(1) else Frac(inside, below)
    return _sum_of(items)


def _sum_of(items: Iterable[tuple[Letters, Num]]) -> Expr:
    """The terms, a positive one first."""
    terms = []
    for letters, c in items:
        powers = [s if q == 1 else Pow(s, Int(q)) for s, q in letters]
        value = expression(c)
        minus = isinstance(value, Neg)
        front = value.arg if isinstance(value, Neg) else value
        factors = [] if front == Int(1) and powers else [front]
        if powers and isinstance(front, Mul):
            factors = list(front.factors)
        if powers and isinstance(front, Frac):
            top = [] if front.num == Int(1) else [front.num]
            whole: Expr = Frac(mul(*top, *powers), front.den)
        else:
            whole = mul(*factors, *powers)
        terms.append(neg(whole) if minus else whole)
    first = next((i for i, t in enumerate(terms) if not isinstance(t, Neg)), 0)
    return add(terms[first], *terms[:first], *terms[first + 1 :])


def is_plain(c: Num) -> bool:
    """Only numbers and square roots, no ``\\cos 1``."""
    return not set(_atoms(c)) - {"root"}


# -- linear equations ------------------------------------------------------------------------------
def inverse_matrix(rows: list[list[Num]]) -> list[list[Num]] | None:
    """The inverse of a square matrix, or ``None`` when it has none."""
    size = len(rows)
    left = [[*r, *(ONE if i == j else ZERO for j in range(size))] for i, r in enumerate(rows)]
    for col in range(size):
        pivot = next((i for i in range(col, size) if not left[i][col].is_nothing), None)
        if pivot is None:
            return None
        left[col], left[pivot] = left[pivot], left[col]
        head = inverse(left[col][col])
        left[col] = [x * head for x in left[col]]
        for i in range(size):
            if i != col and left[i][col] != ZERO:
                q = left[i][col]
                left[i] = [_clean(x - q * y) for x, y in zip(left[i], left[col], strict=True)]
    return [r[size:] for r in left]


def _clean(c: Num) -> Num:
    return ZERO if c.is_nothing else c


# -- the solutions ---------------------------------------------------------------------------------
@dataclass(frozen=True)
class Basis:
    """``n^k \\rho^n``, or ``n^k R^n`` times the cosine or the sine of ``n\\theta``."""

    root: Radical
    k: int
    wave: str = ""
    """``cos``, ``sin`` or nothing."""

    def at(self, m: int) -> Num:
        """The value at ``n = m``."""
        front = of(Fraction(m) ** self.k) if self.k else ONE
        whole = self.root.value.power(m) if m else UNIT
        return front * (whole.im if self.wave == "sin" else whole.re)


def basis(found: Sequence[Radical]) -> list[Basis]:
    """Independent solutions, one for each root counted with its
    multiplicity."""
    out: list[Basis] = []
    for r in found:
        for k in range(r.times):
            waves = ("",) if r.is_real else ("cos", "sin")
            out += [Basis(r, k, w) for w in waves]
    return out


def constant_of(e: Expr, n: Sym) -> Num | None:
    """A real constant, exactly."""
    try:
        c = read(e, n).number
    except (UndecidedError, UnsupportedError):
        return None
    return None if c is None or c.im != ZERO else c.re


__all__ = [
    "Basis",
    "Radical",
    "angle",
    "basis",
    "constant_of",
    "expression",
    "factors",
    "inverse_matrix",
    "is_plain",
    "roots",
    "with_letters",
]
