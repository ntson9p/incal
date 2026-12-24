r"""Exact proofs for powers whose exponents grow like powers (P5.7):
``(3^{2^n})^2 = 3^{2^{n+1}}``, and ``(t^{2^n} + t^{-2^n})^2 - 2 = t^{2^{n+1}} +
t^{-2^{n+1}}``.

A sum of terms ``c \cdot \prod_b b^{E_b(n)}`` is read with

* ``c`` an exact number,
* exponents that are sums ``\sum q\, n^k\rho^n``
  (:mod:`incal.verify.exponential_polynomials`),
* bases that are primes and letters (any exponent), or other numbers, which are
  kept for each ``n^k\rho^n`` on its own: ``t^{2^n}s^{2^n} = (ts)^{2^n}``.

``b^{x}b^{y} = b^{x+y}`` and ``(b^x)^y = b^{xy}`` hold for ``b > 0``. A number that is
not positive, a complex one and a letter only take exponents that are whole
for every ``n \ge 0``. When every coefficient is 0 the sum is 0 for all these
``n``.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from fractions import Fraction
from typing import Final

from incal.algebra.values import prime_exponents
from incal.ir.nodes import Add, Apply, Domain, Expr, Frac, Int, Mul, Neg, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.verify.constants import (
    ONE,
    ZERO,
    Num,
    UnsupportedError,
    of,
    power,
)
from incal.verify.exponential_polynomials import (
    UNIT,
    Complex,
    ExpPoly,
    Key,
    constant,
    on_circle,
    read,
    real,
)

MAX_TERMS: Final = 200
MAX_POWER: Final = 6

Base = int | Sym
"""A prime or a letter."""


@dataclass(frozen=True)
class _Term:
    """``c`` times primes and letters to their exponents, times other numbers
    to ``n^k\\rho^n``."""

    front: Complex
    atoms: Mapping[Base, ExpPoly]
    others: Mapping[Key, Complex]

    def times(self, other: _Term) -> _Term:
        atoms = dict(self.atoms)
        for b, e in other.atoms.items():
            atoms[b] = atoms[b] + e if b in atoms else e
        others = dict(self.others)
        for key, v in other.others.items():
            others[key] = others[key] * v if key in others else v
        return _tidy(_Term(self.front * other.front, atoms, others))

    def same_kind(self, other: _Term) -> bool:
        return (
            self.atoms.keys() == other.atoms.keys()
            and self.others.keys() == other.others.keys()
            and all((e + -other.atoms[b]).is_zero for b, e in self.atoms.items())
            and all((v + -other.others[key]).is_nothing for key, v in self.others.items())
        )


def _tidy(t: _Term) -> _Term:
    """Constant exponents of primes go to the coefficient; what is 1 is left
    out."""
    front, atoms = t.front, {}
    for b, e in t.atoms.items():
        parts = {key: c for key, c in e.parts.items() if not c.is_nothing}
        fixed = parts.get((UNIT, ()))
        q = None if fixed is None or fixed.im != ZERO else fixed.re.rational
        if isinstance(b, int) and q is not None:
            front *= Complex(power(of(b), q))
            del parts[UNIT, ()]
        if parts:
            atoms[b] = ExpPoly(parts)
    others = {key: v for key, v in t.others.items() if not (v + -UNIT).is_nothing}
    return _Term(front, atoms, others)


def _number(c: Complex) -> _Term:
    return _Term(c, {}, {})


def _is_whole(e: ExpPoly) -> bool:
    """A whole number for every whole ``n \\ge 0``."""
    for (rho, letters), c in e.parts.items():
        base, q = rho.re.rational, c.re.rational
        if rho.im != ZERO or c.im != ZERO or base is None or q is None:
            return False
        if base.denominator != 1 or q.denominator != 1 or any(k < 0 for _, k in letters):
            return False
    return True


def _raised(t: _Term, e: ExpPoly) -> _Term:
    """``t^{e}``"""
    whole = _is_whole(e)
    letters = [b for b in t.atoms if isinstance(b, Sym) and b.domain is not Domain.POSITIVE]
    positive = t.front.im == ZERO and t.front.re.sign() > 0
    if t.front.is_nothing or not (whole or (positive and not letters)):
        raise UnsupportedError("a power of a number that is not positive")
    if t.others and not whole:
        raise UnsupportedError("a root of a tower")
    atoms = {b: k * e for b, k in t.atoms.items()}
    others: dict[Key, Complex] = {}
    for (r1, l1), v in t.others.items():
        for key, q in _scaled(e, r1, l1):
            others[key] = others.get(key, UNIT) * _to(v, q)
    out = _Term(UNIT, atoms, others)
    front = t.front.re.rational if t.front.im == ZERO else None
    primes = prime_exponents(front) if front is not None and front > 0 else None
    if primes is not None:
        return out.times(_Term(UNIT, {p: real(of(k)) * e for p, k in primes.items()}, {}))
    return out.times(
        _tidy(_Term(UNIT, {}, {key: _to(t.front, q) for key, q in _scaled(e, UNIT, ())}))
    )


def _scaled(e: ExpPoly, rho: Complex, letters: object) -> list[tuple[Key, Fraction]]:
    """``e`` times ``n^k\\rho^n`` as its parts with rational coefficients."""
    assert isinstance(letters, tuple)
    whole = e * ExpPoly({(rho, letters): UNIT})
    out = []
    for key, c in whole.parts.items():
        q = c.re.rational
        if c.im != ZERO or q is None:
            raise UnsupportedError("a power with an irrational exponent")
        out.append((key, q))
    return out


def _to(v: Complex, q: Fraction) -> Complex:
    if q.denominator == 1:
        return v.power(int(q))
    if v.im != ZERO or v.re.sign() <= 0:
        raise UnsupportedError("a root of a number that is not positive")
    return Complex(power(v.re, q))


# -- reading ---------------------------------------------------------------------------------------
def _read(e: Expr, n: Sym) -> list[_Term]:
    if isinstance(e, Neg):
        return [_Term(-t.front, t.atoms, t.others) for t in _read(e.arg, n)]
    if isinstance(e, Add):
        return _merged([t for a in e.terms for t in _read(a, n)])
    if isinstance(e, Mul):
        out = [_number(UNIT)]
        for f in e.factors:
            out = _times(out, _read(f, n))
        return out
    if isinstance(e, Frac):
        below = _one(_read(e.den, n))
        return _times(_read(e.num, n), [_raised(below, constant(-UNIT))])
    if isinstance(e, Pow):
        return _power(_read(e.base, n), read(e.exp, n))
    if isinstance(e, Root):
        k = rational_value(e.index)
        if k is None or k < 2 or k.denominator != 1:
            raise UnsupportedError("a root with this index")
        return _power(_read(e.radicand, n), real(of(1 / k)))
    if isinstance(e, Apply) and e.fn in ("cos", "sin"):
        return _wave(e, n)
    if isinstance(e, Sym) and e != n:
        return [_Term(UNIT, {e: constant(UNIT)}, {})]
    value = read(e, n).number
    if value is None:
        raise UnsupportedError("not a sum of powers")
    return [_number(value)] if not value.is_nothing else []


def _power(terms: list[_Term], e: ExpPoly) -> list[_Term]:
    if len(terms) == 1:
        return [_raised(terms[0], e)]
    value = e.number
    k = None if value is None or value.im != ZERO else value.re.rational
    if k is None or k.denominator != 1 or not 1 <= k <= MAX_POWER:
        raise UnsupportedError("a power of a sum")
    out = terms
    for _ in range(int(k) - 1):
        out = _times(out, terms)
    return out


def _wave(e: Apply, n: Sym) -> list[_Term]:
    """``\\cos(2^n\\theta) = \\frac{1}{2}(z^{2^n} + z^{-2^n})`` with ``z =
    e^{i\\theta}``."""
    forward: dict[Key, Complex] = {}
    back: dict[Key, Complex] = {}
    for key, c in _angle(e.args[0], n).items():
        if not _is_whole(ExpPoly({key: UNIT})):
            raise UnsupportedError("an angle with parts of a turn")
        forward[key] = c
        back[key] = Complex(c.re, -c.im)
    half = of(Fraction(1, 2))
    one, two = Complex(half), Complex(half)
    if e.fn == "sin":
        one, two = Complex(ZERO, -half), Complex(ZERO, half)
    return _merged([_tidy(_Term(one, {}, forward)), _tidy(_Term(two, {}, back))])


def _angle(e: Expr, n: Sym) -> dict[Key, Complex]:
    """The point on the unit circle for each ``n^k\\rho^n`` in an angle."""
    cosine = _arccos_inside(e)
    if cosine is None:
        parts = read(e, n).parts
        if any(c.im != ZERO for c in parts.values()):
            raise UnsupportedError("an angle with a wave in it")
        return {key: on_circle(c.re) for key, c in parts.items()}
    inner, rest = cosine
    value = read(inner.args[0], n).number
    if value is None or value.im != ZERO:
        raise UnsupportedError("an angle that is not a number")
    point = _point_of(value.re)
    return {key: _to(point, q) for key, q in _scaled(read(rest, n), UNIT, ())}


def _arccos_inside(e: Expr) -> tuple[Apply, Expr] | None:
    """``\\arccos p`` and what it is multiplied by."""
    if isinstance(e, Apply) and e.fn == "arccos":
        return e, Int(1)
    if isinstance(e, Mul):
        found = [f for f in e.factors if isinstance(f, Apply) and f.fn == "arccos"]
        if len(found) == 1:
            rest = [f for f in e.factors if f is not found[0]]
            return found[0], Mul(tuple(rest)) if len(rest) > 1 else rest[0]
    return None


def _point_of(p: Num) -> Complex:
    """``e^{i\\arccos p} = p + i\\sqrt{1 - p^2}``"""
    rest = ONE - p * p
    if rest.sign() < 0:
        raise UnsupportedError("no arccosine")
    return Complex(p, ZERO if rest.sign() == 0 else power(rest, Fraction(1, 2)))


def _times(a: list[_Term], b: list[_Term]) -> list[_Term]:
    return _merged([s.times(t) for s in a for t in b])


def _one(terms: list[_Term]) -> _Term:
    if len(terms) != 1:
        raise UnsupportedError("a division by a sum")
    return terms[0]


def _merged(terms: list[_Term]) -> list[_Term]:
    out: list[_Term] = []
    if len(terms) > MAX_TERMS:
        raise UnsupportedError("a sum with too many terms")
    for t in terms:
        for i, s in enumerate(out):
            if s.same_kind(t):
                out[i] = _Term(s.front + t.front, s.atoms, s.others)
                break
        else:
            out.append(t)
    return [t for t in out if not t.front.is_nothing]


def tower_vanishes(e: Expr, n: Sym, positive: Iterable[Sym] = ()) -> bool:
    """``e = 0`` for every whole ``n \\ge 0`` is proven (for all values of the
    letters for which ``e`` has a value, where the letters in ``positive`` are not
    below 0)."""
    new: dict[Expr, Expr] = {s: Sym(s.name, Domain.POSITIVE) for s in positive if s != n}
    return not _read(substitute(e, new) if new else e, n)


__all__ = ["tower_vanishes"]
