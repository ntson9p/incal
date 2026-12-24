r"""Exact constants for the growth of sequences (:mod:`incal.verify.growth`).

A :class:`Num` is a sum of rational multiples of products of **atoms**: the
primes with an exponent between 0 and 1 (``\sqrt{2}``), ``e``, ``\pi``,
``\ln 2``, ``\ln 3``, … and, for any other constant (``\sin 1``,
``\frac{1}{1+\sqrt{2}}``), an atom of its own. Atoms are positive.

Whether such a number is 0 is decided by its form: like products are put
together, so ``\ln 6 - \ln 2 - \ln 3`` has no terms left. A number with
terms left has the sign of its value at :data:`DIGITS` digits, unless that
value is nearly 0; then it may be 0 for a reason that the form does not
show (``\sin^2 1 + \cos^2 1 - 1``), and :class:`UndecidedError` is raised.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field
from fractions import Fraction
from functools import lru_cache
from typing import Any, Final

import mpmath

from incal.algebra.simplify import CANCEL
from incal.algebra.terms import normalize
from incal.algebra.values import _sin_cos, prime_exponents
from incal.ir.build import add, mul, neg, num
from incal.ir.nodes import Apply, Const, ConstKind, Expr, Int, Pow

DIGITS: Final = 60
NEAR_ZERO: Final = mpmath.mpf(10) ** -30
"""Relative to the size of its terms; a smaller sum is not decided."""
MAX_TERMS: Final = 150
MAX_BITS: Final = 4000


class UndecidedError(Exception):
    """The sign of a constant, or a leading term, cannot be told."""


class UnsupportedError(Exception):
    """An expression outside the class that can be expanded."""


@dataclass(frozen=True, slots=True)
class Atom:
    """A positive constant with a name; ``log_of`` is the ``(x, s)`` with
    ``atom = s \\ln x``, ``power_of_e`` the ``u`` with ``atom = e^u``, and
    ``whole`` the sum that the atom stands for: ``1 + \\sqrt{5}``."""

    name: str
    value: Any = field(compare=False, repr=False)
    log_of: tuple[Atom, int] | None = field(default=None, compare=False, repr=False)
    power_of_e: Num | None = field(default=None, compare=False, repr=False)
    whole: Num | None = field(default=None, compare=False, repr=False)


Key = tuple[tuple[Atom, Fraction], ...]
"""A product of atoms with exponents, by name."""


@dataclass(frozen=True, slots=True)
class Num:
    """``\\sum q_i \\cdot`` (a product of atoms)."""

    parts: tuple[tuple[Key, Fraction], ...]

    # -- arithmetic ----------------------------------------------------------------------
    def __add__(self, other: Num) -> Num:
        out = dict(self.parts)
        for key, q in other.parts:
            out[key] = out.get(key, Fraction(0)) + q
        return _num(out)

    def __neg__(self) -> Num:
        return Num(tuple((key, -q) for key, q in self.parts))

    def __sub__(self, other: Num) -> Num:
        return self + (-other)

    def __mul__(self, other: Num) -> Num:
        out: dict[Key, Fraction] = {}
        for k1, q1 in self.parts:
            for k2, q2 in other.parts:
                key, q = _times(k1, k2)
                out[key] = out.get(key, Fraction(0)) + q1 * q2 * q
        return _num(out)

    def scaled(self, q: Fraction) -> Num:
        return Num(tuple((key, c * q) for key, c in self.parts)) if q else ZERO

    # -- reading -------------------------------------------------------------------------
    @property
    def rational(self) -> Fraction | None:
        """The value when it is rational by its form."""
        if not self.parts:
            return Fraction(0)
        if len(self.parts) == 1 and self.parts[0][0] == ():
            return self.parts[0][1]
        return None

    def value(self) -> Any:
        """The value to about :data:`DIGITS` digits."""
        with mpmath.workdps(DIGITS):
            return mpmath.fsum(_values(self.parts))

    def sign(self) -> int:
        if not self.parts:
            return 0
        q = self.rational
        if q is not None:
            return 1 if q > 0 else -1
        with mpmath.workdps(DIGITS):
            values = _values(self.parts)
            total = mpmath.fsum(values)
            if abs(total) <= NEAR_ZERO * max(abs(v) for v in values):
                raise UndecidedError(f"the constant {self.name()} is nearly 0")
            return 1 if total > 0 else -1

    def name(self) -> str:
        """A name that is the same for equal forms."""
        return " + ".join(
            "*".join([str(q), *(f"{a.name}^{k}" for a, k in key)]) for key, q in self.parts
        )


def _values(parts: tuple[tuple[Key, Fraction], ...]) -> list[Any]:
    out = []
    for key, q in parts:
        v = mpmath.mpf(q.numerator) / q.denominator
        for atom, k in key:
            v *= mpmath.power(atom.value, mpmath.mpf(k.numerator) / k.denominator)
        out.append(v)
    return out


def _num(parts: Mapping[Key, Fraction]) -> Num:
    kept = [(key, q) for key, q in parts.items() if q]
    if len(kept) > MAX_TERMS:
        raise UnsupportedError("a constant with too many terms")
    if any(q.numerator.bit_length() + q.denominator.bit_length() > MAX_BITS for _, q in kept):
        raise UnsupportedError("a constant that is too long")
    return Num(tuple(sorted(kept, key=_order)))


def _order(part: tuple[Key, Fraction]) -> tuple[tuple[str, Fraction], ...]:
    return tuple((a.name, k) for a, k in part[0])


def _times(k1: Key, k2: Key) -> tuple[Key, Fraction]:
    """The product of two products of atoms, with a rational factor: whole
    powers of a prime go there."""
    exponents: dict[Atom, Fraction] = dict(k1)
    for atom, k in k2:
        exponents[atom] = exponents.get(atom, Fraction(0)) + k
    q = Fraction(1)
    for atom, k in list(exponents.items()):
        if atom.name.isdigit():
            whole = k.numerator // k.denominator
            q *= Fraction(int(atom.name)) ** whole
            exponents[atom] = k - whole
    kept = [(a, k) for a, k in exponents.items() if k]
    return tuple(sorted(kept, key=lambda p: p[0].name)), q


ZERO: Final = Num(())
ONE: Final = Num((((), Fraction(1)),))


def of(q: Fraction | int) -> Num:
    """A rational number."""
    return Num((((), Fraction(q)),)) if q else ZERO


# -- atoms -------------------------------------------------------------------------------------
@lru_cache(maxsize=4096)
def _prime(p: int) -> Atom:
    return Atom(str(p), mpmath.mpf(p))


@lru_cache(maxsize=4096)
def _log_of_prime(p: int) -> Atom:
    with mpmath.workdps(DIGITS):
        return Atom(f"ln {p}", mpmath.log(p), (_prime(p), 1))


def _constant(name: str) -> Atom:
    with mpmath.workdps(DIGITS):
        return Atom(name, +(mpmath.e if name == "e" else mpmath.pi))


E_ATOM: Final = _constant("e")
PI_ATOM: Final = _constant("pi")
E: Final = Num((((((E_ATOM, Fraction(1)),)), Fraction(1)),))
PI: Final = Num((((((PI_ATOM, Fraction(1)),)), Fraction(1)),))


def _single(atom: Atom, q: Fraction = Fraction(1), k: Fraction = Fraction(1)) -> Num:
    key, factor = _times(((atom, k),), ())
    return Num(((key, q * factor),))


def opaque(name: str, value: Any, log_of: Atom | None = None) -> Num:
    """A constant that is only known by its name and value."""
    if not mpmath.isfinite(value) or mpmath.im(value) != 0:
        raise UnsupportedError(f"{name} has no real value")
    value = mpmath.re(value)
    if abs(value) <= NEAR_ZERO:
        raise UndecidedError(f"the constant {name} is nearly 0")
    s = 1 if value > 0 else -1
    logarithm = None if log_of is None else (log_of, s)
    return _single(Atom(name, abs(value), logarithm), Fraction(s))


# -- functions -----------------------------------------------------------------------------------
def inverse(c: Num) -> Num:
    return power(c, Fraction(-1))


def power(c: Num, r: Fraction) -> Num:
    """``c^r`` for ``c > 0``, or for any ``c`` that is not 0 and a whole
    ``r``."""
    if r == 0:
        return ONE
    if r == 1:
        return c
    s = c.sign()
    if s == 0:
        if r > 0:
            return ZERO
        raise UnsupportedError("a division by 0")
    if s < 0:
        if r.denominator != 1:
            raise UnsupportedError("a root of a negative number")
        out = power(-c, r)
        return -out if r.numerator % 2 else out
    if len(c.parts) == 1:
        key, q = c.parts[0]
        out = _rational_power(q, r)
        for atom, k in key:
            out *= _single(atom, k=k * r)
        return out
    if r.denominator == 1 and 0 < r <= 6:
        out = c
        for _ in range(int(r) - 1):
            out *= c
        return out
    norm = _norm(c)
    if norm is not None and r.denominator == 1 and -6 <= r < 0:  # \\frac{1}{1 + \\sqrt{5}}
        return power(_conjugate(c).scaled(1 / norm), -r)
    content = _content(c)
    rest = c.scaled(1 / content)
    whole = Atom(f"({rest.name()})", rest.value(), whole=rest)
    return _rational_power(content, r) * _single(whole, k=r)


def _norm(c: Num) -> Fraction | None:
    """``u^2 - v^2`` for ``c = u + v`` with two square roots of rational
    numbers, as in ``1 + \\sqrt{5}``."""
    if len(c.parts) != 2:
        return None
    u, v = (_rational_square(*p) for p in c.parts)
    return None if u is None or v is None else u - v


def _rational_square(key: Key, q: Fraction) -> Fraction | None:
    out = q * q
    for atom, k in key:
        if not atom.name.isdigit() or k != Fraction(1, 2):
            return None
        out *= int(atom.name)
    return out


def _conjugate(c: Num) -> Num:
    """``u - v`` for ``c = u + v``."""
    (one, a), (two, b) = c.parts
    return Num(((one, a), (two, -b)))


def _content(c: Num) -> Fraction:
    """A positive rational factor that numbers with the same ratio share."""
    return abs(c.parts[0][1])


def _rational_power(q: Fraction, r: Fraction) -> Num:
    """``q^r`` for ``q > 0``."""
    if q == 1:
        return ONE
    if abs(r.numerator) * max(q.numerator.bit_length(), q.denominator.bit_length()) > MAX_BITS:
        raise UnsupportedError("a power that is too long")
    if r.denominator == 1:
        return of(q ** int(r))
    primes = prime_exponents(q)
    if primes is None:
        with mpmath.workdps(DIGITS):
            v = mpmath.mpf(q.numerator) / q.denominator
        return _single(Atom(f"({q})", v), k=r)
    out = ONE
    for p, times in primes.items():
        out *= _single(_prime(p), k=times * r)
    return out


def logarithm(c: Num) -> Num:
    """``\\ln c`` for ``c > 0``."""
    if c.sign() <= 0:
        raise UnsupportedError("the logarithm of a number that is not positive")
    if len(c.parts) != 1:
        return _opaque_log(c)
    key, q = c.parts[0]
    primes = prime_exponents(q)
    if primes is None:
        return _opaque_log(c)
    out = ZERO
    for p, times in primes.items():
        out += _single(_log_of_prime(p), Fraction(times))
    for atom, k in key:
        out += _log_of_atom(atom).scaled(k)
    return out


def _log_of_atom(atom: Atom) -> Num:
    if atom == E_ATOM:
        return ONE
    if atom.power_of_e is not None:
        return atom.power_of_e
    if atom.name.isdigit():
        return _single(_log_of_prime(int(atom.name)))
    with mpmath.workdps(DIGITS):
        return opaque(f"ln {atom.name}", mpmath.log(atom.value), atom)


def _opaque_log(c: Num) -> Num:
    if c == ONE:
        return ZERO
    norm = _norm(c)
    if norm is not None and prime_exponents(abs(norm)) is not None:
        (_, a), (_, b) = c.parts
        if (a > 0) is not (b > 0):  # \\ln(\\sqrt{5} - 1) = \\ln 4 - \\ln(\\sqrt{5} + 1)
            both = Num(tuple((key, abs(q)) for key, q in c.parts))
            return logarithm(of(abs(norm))) + -logarithm(both)
    content = _content(c)
    if len(c.parts) > 1 and content != 1 and prime_exponents(content) is not None:
        return logarithm(of(content)) + _opaque_log(c.scaled(1 / content))
    with mpmath.workdps(DIGITS):
        whole = Atom(f"({c.name()})", c.value(), whole=c)
        return opaque(f"ln {whole.name}", mpmath.log(whole.value), whole)


def exponential(c: Num) -> Num:
    """``e^c``."""
    out = ONE
    for key, q in c.parts:
        if key == ():
            out *= _single(E_ATOM, k=q)
        elif len(key) == 1 and key[0][1] == 1 and key[0][0].log_of is not None:
            atom, s = key[0][0].log_of
            out *= _single(atom, k=q * s)
        else:
            unit = Num(((key, Fraction(1)),))
            with mpmath.workdps(DIGITS):
                atom = Atom(f"exp({unit.name()})", mpmath.exp(unit.value()), None, unit)
            out *= _single(atom, k=q)
    return out


def sine_cosine(c: Num) -> tuple[Num, Num]:
    """``\\sin c`` and ``\\cos c``. Equal values get the same name where the
    symmetries of the circle show it: ``\\cos\\frac{47\\pi}{24}`` and
    ``\\sin\\frac{11\\pi}{24}`` are both the sine of an angle between 0 and
    ``\\frac{\\pi}{2}``."""
    if c == ZERO:
        return ZERO, ONE
    if len(c.parts) == 1 and c.parts[0][0] == ((PI_ATOM, Fraction(1)),):
        k = c.parts[0][1]
        k -= 2 * (k // 2)
        exact = _sin_cos(k)
        if exact is not None:
            return tuple(_surd(*v) for v in exact)  # type: ignore[return-value]
        up = right = Fraction(1)
        if k > 1:
            k, up = 2 - k, -up
        if k > Fraction(1, 2):
            k, right = 1 - k, -right
        return _sine(PI.scaled(k)).scaled(up), _sine(PI.scaled(Fraction(1, 2) - k)).scaled(right)
    if c.sign() < 0:
        sine, cosine = sine_cosine(-c)
        return -sine, cosine
    with mpmath.workdps(DIGITS):
        return _sine(c), opaque(f"cos({c.name()})", mpmath.cos(c.value()))


def _sine(c: Num) -> Num:
    with mpmath.workdps(DIGITS):
        return opaque(f"sin({c.name()})", mpmath.sin(c.value()))


def _surd(q: Fraction, n: int) -> Num:
    return _rational_power(Fraction(n), Fraction(1, 2)).scaled(q)


_ARCTANGENTS: Final = {
    ZERO: Fraction(0),
    ONE: Fraction(1, 4),
    _surd(Fraction(1), 3): Fraction(1, 3),
    _surd(Fraction(1, 3), 3): Fraction(1, 6),
}


def arctangent(c: Num) -> Num:
    """``\\arctan c``."""
    for known, k in _ARCTANGENTS.items():
        if c == known:
            return PI.scaled(k)
        if c == -known:
            return PI.scaled(-k)
    with mpmath.workdps(DIGITS):
        return opaque(f"arctan({c.name()})", mpmath.atan(c.value()))


def special(name: str, c: Num, f: Any) -> Num:
    """``f(c)`` for another function, as a constant of its own."""
    with mpmath.workdps(DIGITS):
        return opaque(f"{name}({c.name()})", f(c.value()))


# -- numbers as expressions ----------------------------------------------------------------------
def number_expr(c: Num) -> Expr | None:
    """A sum of rational multiples of roots, powers of ``e`` and ``\\pi`` and
    logarithms of primes as an expression."""
    terms: list[Expr] = []
    for key, q in c.parts:
        factors: list[Expr] = [] if abs(q) == 1 and key else [num(abs(q))]
        for atom, k in key:
            base = _atom(atom.name) if atom.whole is None else number_expr(atom.whole)
            if base is None:
                return None
            factors.append(base if k == 1 else Pow(base, num(k)))
        term = mul(*factors)
        terms.append(neg(term) if q < 0 else term)
    return normalize(add(*terms), CANCEL) if terms else Int(0)


def _atom(name: str) -> Expr | None:
    if name.isdigit():
        return Int(int(name))
    if name in ("e", "pi"):
        return Const(ConstKind.E if name == "e" else ConstKind.PI)
    if name.startswith("ln ") and name[3:].isdigit():
        return Apply("ln", (Int(int(name[3:])),))
    return None


__all__ = [
    "ONE",
    "PI",
    "ZERO",
    "Num",
    "UndecidedError",
    "UnsupportedError",
    "arctangent",
    "exponential",
    "inverse",
    "logarithm",
    "number_expr",
    "of",
    "opaque",
    "power",
    "sine_cosine",
    "special",
]
