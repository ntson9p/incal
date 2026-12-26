r"""Closed forms of sums, written the way a textbook writes them (P5.1).

The value of a finite sum is mostly a polynomial, a rational function or a
combination of exponentials with such coefficients:
``\frac{n(n+1)(2n+1)}{6}``, ``\frac{n}{n+1}``, ``(n-1)2^{n+1} + 2``. A
:class:`Form` holds such an expression exactly, as ``\sum_r c_r \cdot r^n``
with coefficients ``c_r`` that are quotients of polynomials in the letters,
so that equal expressions have equal forms. :func:`closed_form` writes one
with every coefficient factored over the rationals.

Everything else (roots, logarithms, factorials, ``x^n``) has no such form;
those terms of a sum are left as they are.
"""

from __future__ import annotations

import math
from collections.abc import Iterator, Mapping
from dataclasses import dataclass
from fractions import Fraction
from itertools import product as each_with_each
from typing import Final

from incal.algebra import poly
from incal.algebra.mpoly import (
    Monomial,
    MPoly,
    as_number,
    letter,
    plus,
    primitive,
    product,
    quotient,
)
from incal.algebra.simplify import tidy
from incal.algebra.terms import Options, normalize, place_of
from incal.ir.build import add, mul, num
from incal.ir.nodes import (
    Add,
    Domain,
    Expr,
    Frac,
    Int,
    Mul,
    Neg,
    Pow,
    Sym,
)
from incal.ir.normal import rational_value

MAX_POWER: Final = 60
"""The highest whole exponent that is multiplied out."""
MAX_MONOMIALS: Final = 400
MAX_SHIFT: Final = 200
"""``2^{n+200}`` is read, a larger shift is not."""
NEAR: Final = 3
"""``n - m + c`` and ``n + m + c`` are tried as factors for ``|c| \\le 3``."""


MAX_LINES: Final = 5_000
"""So many candidates for a linear factor in several letters are looked at."""


class NoFormError(Exception):
    """The expression is not of this kind."""


# -- polynomials in several letters ----------------------------------------------------------
def _product(p: MPoly, q: MPoly) -> MPoly:
    if len(p) * len(q) > MAX_MONOMIALS * 50:
        raise NoFormError
    out = product(p, q)
    if len(out) > MAX_MONOMIALS:
        raise NoFormError
    return out


# -- factors ----------------------------------------------------------------------------------
Key = tuple[tuple[Monomial, Fraction], ...]
"""A primitive polynomial, hashable, highest monomial first."""


def _key(p: MPoly) -> Key:
    return tuple(sorted(p.items(), reverse=True))


def factors_of(p: MPoly, whole: tuple[int, ...]) -> tuple[Fraction, dict[Key, int]]:
    """``p`` as a number times powers of polynomials: the letters, the
    linear factors over the rationals that contain one letter or only the
    letters ``whole`` (``n - 2k + 1``), and the rest."""
    content, p = primitive(p)
    size = len(next(iter(p)))
    out: dict[Key, int] = {}

    def take(q: MPoly) -> None:
        nonlocal p
        while (rest := quotient(p, q)) is not None:
            out[_key(q)] = out.get(_key(q), 0) + 1
            p = rest

    for i in range(size):
        if any(m[i] for m in p):
            take(letter(i, size))
    for i in range(size):
        if any(m[i] for m in p):
            for q in _in_one_letter(p, i):
                take(q)
    for q in _in_two_letters(p, whole, size):
        take(q)
    for q in _linear_in_many(p, whole):
        take(q)
    left = as_number(p)
    if left is None:
        c, p = primitive(p)
        content *= c
        out[_key(p)] = out.get(_key(p), 0) + 1
    else:
        content *= left
    return content, out


def _in_one_letter(p: MPoly, i: int) -> Iterator[MPoly]:
    """The factors of ``p`` that contain only the letter ``i``: those of
    the greatest common divisor of its coefficients."""
    groups: dict[Monomial, dict[int, Fraction]] = {}
    for m, v in p.items():
        others = (*m[:i], 0, *m[i + 1 :])
        groups.setdefault(others, {})[m[i]] = v
    common: poly.Poly = ()
    for g in groups.values():
        common = poly.gcd(common, tuple(g.get(d, Fraction(0)) for d in range(max(g) + 1)))
    if poly.degree(common) < 1:
        return
    size = len(next(iter(p)))
    for root in poly.rational_roots(common) or ():
        linear = (Fraction(-root.numerator), Fraction(root.denominator))
        yield _lifted(linear, size, i)
        while not poly.divide(common, linear)[1]:
            common = poly.divide(common, linear)[0]
    if poly.degree(common) >= 1:
        yield primitive(_lifted(poly.squarefree(common), size, i))[1]


def _lifted(p: poly.Poly, size: int, i: int) -> MPoly:
    return {tuple(d if j == i else 0 for j in range(size)): c for d, c in enumerate(p) if c}


def _in_two_letters(p: MPoly, whole: tuple[int, ...], size: int) -> Iterator[MPoly]:
    one = (0,) * size
    for a, b in ((a, b) for a in whole for b in whole if a < b):
        for s in (-1, 1):
            for c in sorted(range(-NEAR, NEAR + 1), key=abs):
                q = plus(letter(a, size), letter(b, size), Fraction(s))
                if c:
                    q[one] = Fraction(c)
                if quotient(p, q) is not None:
                    yield q


def _linear_in_many(p: MPoly, whole: tuple[int, ...]) -> Iterator[MPoly]:
    """The other linear factors in letters of ``whole``. The zero of such a
    factor in one letter changes linearly with the others, so it is found
    from the zeros of ``p`` at a few points."""
    if as_number(p) is not None or max(sum(m) for m in p) < 2:
        return
    size = len(next(iter(p)))
    for a in whole:
        rest = [b for b in whole if b > a and any(m[b] for m in p)]
        if not rest or not any(m[a] for m in p):
            continue
        base = [Fraction(5 + 3 * i, 7 if i not in whole else 1) for i in range(size)]
        corner = list(base)
        roots: list[tuple[Fraction, ...]] = [_zeros(p, a, base)]
        for b in rest:
            point = list(base)
            point[b] += 1
            corner[b] += 1
            roots.append(_zeros(p, a, point))
        last = set(_zeros(p, a, corner))
        if math.prod(len(x) for x in roots) > MAX_LINES:
            continue
        for first, *others in each_with_each(*roots):
            slopes = [x - first for x in others]
            if first + sum(slopes) not in last:
                continue
            q = plus({}, letter(a, size))
            for b, slope in zip(rest, slopes, strict=True):
                q = plus(q, letter(b, size), -slope)
            zero = first - sum(m * base[b] for b, m in zip(rest, slopes, strict=True))
            q = plus(q, {(0,) * size: -zero})
            yield primitive(q)[1]


def _zeros(p: MPoly, a: int, at: list[Fraction]) -> tuple[Fraction, ...]:
    """The rational zeros in the letter ``a`` for these values of the others."""
    out: dict[int, Fraction] = {}
    for m, v in p.items():
        c = v
        for i, e in enumerate(m):
            if i != a and e:
                c *= at[i] ** e
        out[m[a]] = out.get(m[a], Fraction(0)) + c
    found = poly.trim([out.get(d, Fraction(0)) for d in range(max(out) + 1)])
    return poly.rational_roots(found) or () if poly.degree(found) >= 1 else ()


# -- quotients and exponentials ----------------------------------------------------------------
@dataclass(frozen=True)
class Quotient:
    """``top / \\prod den^e``."""

    top: MPoly
    den: tuple[tuple[Key, int], ...] = ()

    def common(self, other: Quotient) -> dict[Key, int]:
        out = dict(self.den)
        for q, e in other.den:
            out[q] = max(e, out.get(q, 0))
        return out

    def over(self, den: Mapping[Key, int]) -> MPoly:
        """The numerator over the larger denominator ``den``."""
        top, own = self.top, dict(self.den)
        for q, e in den.items():
            for _ in range(e - own.get(q, 0)):
                top = _product(top, dict(q))
        return top

    def plus(self, other: Quotient) -> Quotient:
        den = self.common(other)
        return _cancelled(plus(self.over(den), other.over(den)), den)

    def times(self, other: Quotient) -> Quotient:
        den = dict(self.den)
        for q, e in other.den:
            den[q] = den.get(q, 0) + e
        return _cancelled(_product(self.top, other.top), den)


def _cancelled(top: MPoly, den: Mapping[Key, int]) -> Quotient:
    left: list[tuple[Key, int]] = []
    for q, power in den.items():
        e = power
        while e and top and (rest := quotient(top, dict(q))) is not None:
            top, e = rest, e - 1
        if e and top:
            left.append((q, e))
    return Quotient(top, tuple(sorted(left)))


Ratios = tuple[Fraction, ...]
"""``2^n \\cdot 3^m``: the factor from one whole number to the next, for each
letter (1 where the letter is in no exponent)."""


@dataclass(frozen=True)
class Form:
    """``\\sum_r c_r \\cdot \\prod_i r_i^{x_i}`` in the letters ``x_i``."""

    letters: tuple[Sym, ...]
    parts: dict[Ratios, Quotient]
    grouped: tuple[int, ...] = ()
    """Letters whose powers are kept together when a polynomial is written:
    ``1 - (n+1)X + nxX`` for ``x`` and ``X``."""

    @property
    def whole(self) -> tuple[int, ...]:
        """The places of the letters that stand for whole numbers."""
        return tuple(i for i, s in enumerate(self.letters) if s.domain is Domain.INTEGER)

    @property
    def plain(self) -> Ratios:
        """The key of the part without exponentials."""
        return (Fraction(1),) * len(self.letters)

    def plus(self, other: Form) -> Form:
        parts = dict(self.parts)
        for r, c in other.parts.items():
            new = parts[r].plus(c) if r in parts else c
            if new.top:
                parts[r] = new
            else:
                parts.pop(r, None)
        return Form(self.letters, parts)

    def times(self, other: Form) -> Form:
        out = Form(self.letters, {})
        for r, c in self.parts.items():
            for s, d in other.parts.items():
                ratios = tuple(a * b for a, b in zip(r, s, strict=True))
                out = out.plus(Form(self.letters, {ratios: c.times(d)}))
        return out

    def inverse(self) -> Form:
        if len(self.parts) != 1:
            raise NoFormError
        ((ratios, c),) = self.parts.items()
        content, factors = factors_of(c.top, self.whole)
        top: MPoly = {(0,) * len(self.letters): 1 / content}
        for q, e in c.den:
            for _ in range(e):
                top = _product(top, dict(q))
        new = _cancelled(top, factors)
        return Form(self.letters, {tuple(1 / r for r in ratios): new})

    def polynomial(self) -> poly.Poly | None:
        """The coefficients, when this is a polynomial in the one letter."""
        if len(self.letters) != 1 or set(self.parts) - {self.plain}:
            return None
        c = self.parts.get(self.plain)
        if c is None:
            return ()
        if c.den:
            return None
        top = max(m[0] for m in c.top)
        return tuple(c.top.get((d,), Fraction(0)) for d in range(top + 1))


def read_form(e: Expr, letters: tuple[Sym, ...] | None = None) -> Form | None:
    """``e`` as a :class:`Form`, or ``None`` when it is not of this kind."""
    if letters is None:
        letters = letters_of(e)
    try:
        return _read(e, letters)
    except (NoFormError, ZeroDivisionError):
        return None


def letters_of(e: Expr) -> tuple[Sym, ...]:
    """The letters of ``e`` in the order a product is written in:
    parameters, then whole numbers, then ``x`` (``anx``). The last whole
    number comes first (``n - m + 1``)."""

    def rank(s: Sym) -> tuple[int, int, str]:
        if s.domain is Domain.INTEGER:
            return 1, -ord(s.name[0]), s.name
        return (2 if s.name[0] in "tuvwxyz" else 0), 0, place_of(s.name)

    return tuple(sorted({s for _, s in e.walk() if isinstance(s, Sym)}, key=rank))


def _number(c: Fraction, letters: tuple[Sym, ...]) -> Form:
    size = len(letters)
    parts = {(Fraction(1),) * size: Quotient({(0,) * size: c})} if c else {}
    return Form(letters, parts)


def _read(e: Expr, letters: tuple[Sym, ...]) -> Form:
    if isinstance(e, Sym):
        if e not in letters:
            raise NoFormError
        size = len(letters)
        return Form(letters, {(Fraction(1),) * size: Quotient(letter(letters.index(e), size))})
    v = rational_value(e)
    if v is not None:
        return _number(v, letters)
    if isinstance(e, Neg):
        return _number(Fraction(-1), letters).times(_read(e.arg, letters))
    if isinstance(e, Add):
        out = _number(Fraction(0), letters)
        for t in e.terms:
            out = out.plus(_read(t, letters))
        return out
    if isinstance(e, Mul):
        out = _number(Fraction(1), letters)
        for f in e.factors:
            out = out.times(_read(f, letters))
        return out
    if isinstance(e, Frac):
        return _read(e.num, letters).times(_read(e.den, letters).inverse())
    if isinstance(e, Pow):
        return _read_power(e, letters)
    raise NoFormError


def _read_power(e: Pow, letters: tuple[Sym, ...]) -> Form:
    k = rational_value(e.exp)
    if k is not None:
        if k.denominator != 1 or abs(k) > MAX_POWER:
            raise NoFormError
        base = _read(e.base, letters)
        if k < 0:
            base = base.inverse()
        out = _number(Fraction(1), letters)
        for _ in range(abs(int(k))):
            out = out.times(base)
        return out
    b = rational_value(e.base)
    linear = _read(e.exp, letters)
    if not b or set(linear.parts) != {linear.plain} or linear.parts[linear.plain].den:
        raise NoFormError
    size = len(letters)
    slopes = [Fraction(0)] * size
    shift = Fraction(0)
    for m, c in linear.parts[linear.plain].top.items():
        if sum(m) > 1 or c.denominator != 1:
            raise NoFormError
        if any(m):
            i = m.index(1)
            if letters[i].domain is not Domain.INTEGER or abs(c) > MAX_POWER:
                raise NoFormError
            slopes[i] = c
        else:
            shift = c
    if abs(shift) > MAX_SHIFT:
        raise NoFormError
    ratios = tuple(b ** int(s) for s in slopes)
    return Form(letters, {ratios: Quotient({(0,) * size: b ** int(shift)})})


# -- writing ------------------------------------------------------------------------------------
def closed_form(e: Expr) -> Expr:
    """``e`` with the terms that have a :class:`Form` put together and
    factored: ``\\frac{n^3}{3} + \\frac{n^2}{2} + \\frac{n}{6}`` gives
    ``\\frac{n(n+1)(2n+1)}{6}``. Terms of another kind are only tidied, and
    stay in front."""
    letters = letters_of(e)
    whole = read_form(e, letters)
    if whole is not None:
        return write_form(whole)
    if not isinstance(e, Add):
        return tidy(e)
    total = _number(Fraction(0), letters)
    others: list[Expr] = []
    for t in e.terms:
        f = read_form(t, letters)
        if f is None:
            others.append(t)
        else:
            total = total.plus(f)
    rest = normalize(add(*others), Options(combine=True))
    if not total.parts:
        return rest
    value = write_form(total)
    terms = (*_terms(rest), *_terms(value))
    first = next((i for i, t in enumerate(terms) if not isinstance(t, Neg)), 0)
    return Add((terms[first], *terms[:first], *terms[first + 1 :]))


def _terms(e: Expr) -> tuple[Expr, ...]:
    return e.terms if isinstance(e, Add) else (e,)


def write_form(f: Form) -> Expr:
    """A :class:`Form`, factored: growing exponentials first, the part
    without exponentials, then those that tend to 0; over one denominator
    when that is a number (``\\frac{4^{n+1} - 4}{3}``)."""
    if not f.parts:
        return Int(0)
    order = sorted(f.parts, key=lambda r: (_growth(r), [-abs(v) for v in r], [-v for v in r]))
    if len(order) == 1:
        return _written(f, order[0], f.parts[order[0]], alone=True)
    den = _common_number(f)
    parts = [_scaled(f.parts[r], den) for r in order]
    terms = [
        _flat(f, c) or _written(f, r, c) if r == f.plain else _written(f, r, c)
        for r, c in zip(order, parts, strict=True)
    ]
    flat = [t for w in terms for t in _terms(w)]
    first = next((i for i, t in enumerate(flat) if not isinstance(t, Neg)), 0)
    top = Add((flat[first], *flat[:first], *flat[first + 1 :]))
    return top if den == 1 else Frac(top, Int(den))


def _flat(f: Form, c: Quotient) -> Expr | None:
    """``-5n - 6`` for a part that has no factors to show."""
    if c.den or len(c.top) == 1:
        return None
    content, factors = factors_of(c.top, f.whole)
    if abs(content) != 1 or sum(factors.values()) != 1:
        return None
    return _polynomial(f, c.top)


def _growth(r: Ratios) -> int:
    """0 for an exponential that does not tend to 0, 1 without one, 2 for
    ``(\\frac{1}{2})^n``."""
    if all(v == 1 for v in r):
        return 1
    return 2 if all(abs(v) <= 1 for v in r) and any(abs(v) < 1 for v in r) else 0


def _common_number(f: Form) -> int:
    """The common denominator, when every coefficient is a polynomial, no
    exponential tends to 0 and the part without exponentials has one term;
    else 1."""
    plain = f.parts.get(f.plain)
    if any(c.den for c in f.parts.values()) or any(_growth(r) == 2 for r in f.parts):
        return 1
    if plain is not None and len(plain.top) > 1:
        return 1
    return math.lcm(*(v.denominator for c in f.parts.values() for v in c.top.values()))


def _scaled(c: Quotient, k: int) -> Quotient:
    return Quotient({m: v * k for m, v in c.top.items()}, c.den)


def _written(f: Form, ratios: Ratios, c: Quotient, *, alone: bool = False) -> Expr:
    content, tops = factors_of(c.top, f.whole)
    top: list[Expr] = []
    bottom: list[Expr] = []
    turned = alone and content < 0 and -1 in ratios
    if turned:  # -(-1)^n is (-1)^{n+1}
        content = -content
    for x, r in zip(f.letters, ratios, strict=True):
        if r == -1 and turned:
            top.append(Pow(num(-1), add(x, Int(1))))
            turned = False
        elif r != 1:
            content, up, down = _exponential(content, r, x)
            top += up
            bottom += down
    p, q = abs(content.numerator), content.denominator
    # (-1)^n(2n+1), but (n-1)2^n
    signs = [t for t in top if isinstance(t, Pow) and isinstance(t.base, Neg)]
    powers = [t for t in top if t not in signs]
    up = [*([Int(p)] if p != 1 else []), *signs, *_polynomials(f, tops), *powers]
    down = [*([Int(q)] if q != 1 else []), *_polynomials(f, dict(c.den)), *bottom]
    body: Expr = mul(*up) if up else Int(1)
    if down:
        body = Frac(body, mul(*down))
    return Neg(body) if content < 0 else body


def _exponential(content: Fraction, r: Fraction, x: Sym) -> tuple[Fraction, list[Expr], list[Expr]]:
    """``content · r^x`` with the powers of ``r`` in ``content`` moved into
    the exponent: ``4 \\cdot 2^n`` is ``2^{n+2}``."""
    base, sign = (r, 1) if abs(r.numerator) != 1 or r == -1 else (1 / r, -1)
    if base.denominator != 1:
        return content, [Pow(num(base), x)], []
    b, shift = int(base), 0
    if abs(b) > 1:
        while content.numerator % b == 0:
            content, shift = content / b, shift + 1
        while content.denominator % b == 0:
            content, shift = content * b, shift - 1
    e = add(x, Int(sign * shift)) if sign * shift > 0 else x
    if sign * shift < 0:
        e = Add((x, Neg(Int(abs(shift)))))
    power = Pow(num(b), e)
    return (content, [power], []) if sign > 0 else (content, [], [power])


def _polynomials(f: Form, factors: Mapping[Key, int]) -> list[Expr]:
    """The factors in the usual order: letters, then ``n + 1``, ``2n + 1``,
    then those of higher degree."""

    def rank(q: Key) -> tuple[object, ...]:
        degree = sum(q[0][0])
        if len(q) == 1:  # a letter
            return 0, [-k for k in q[0][0]]
        return 1, degree, len(q), q[0][1], [abs(v) for _, v in q[1:]], q

    out: list[Expr] = []
    for q in sorted(factors, key=rank):
        body = _polynomial(f, dict(q))
        out.append(body if factors[q] == 1 else Pow(body, Int(factors[q])))
    return out


def _in_groups(f: Form, p: MPoly) -> Expr:
    """By the powers of the ``grouped`` letters, the lowest first, each
    coefficient factored."""
    groups: dict[tuple[int, ...], MPoly] = {}
    for m, c in p.items():
        own = tuple(m[i] for i in reversed(f.grouped))
        rest = tuple(0 if i in f.grouped else k for i, k in enumerate(m))
        groups.setdefault(own, {})[rest] = c
    terms: list[Expr] = []
    for own in sorted(groups):
        content, factors = factors_of(groups[own], f.whole)
        powers = [
            f.letters[i] if k == 1 else Pow(f.letters[i], Int(k))
            for i, k in zip(reversed(f.grouped), own, strict=True)
            if k
        ]
        size = abs(content)
        body = mul(
            *([num(size)] if size != 1 or not (factors or powers) else []),
            *_polynomials(f, factors),
            *powers,
        )
        terms.append(Neg(body) if content < 0 else body)
    first = next((i for i, t in enumerate(terms) if not isinstance(t, Neg)), 0)
    return add(terms[first], *terms[:first], *terms[first + 1 :])


def _polynomial(f: Form, p: MPoly) -> Expr:
    """In descending powers: ``3n^2 + 3n - 1``."""
    if any(m[i] for m in p for i in f.grouped):
        return _in_groups(f, p)
    terms: list[Expr] = []
    for m in sorted(p, key=lambda m: (-sum(m), tuple(-i for i in m))):
        letters = [x if k == 1 else Pow(x, Int(k)) for x, k in zip(f.letters, m, strict=True) if k]
        c = abs(p[m])
        body = mul(*letters) if letters and c == 1 else mul(num(c), *letters)
        terms.append(Neg(body) if p[m] < 0 else body)
    return add(*terms)


def expanded_form(f: Form) -> Expr | None:
    """The polynomial ``f`` multiplied out, as one sum of powers with
    fractions; ``None`` when it is no polynomial."""
    c = f.parts.get(f.plain)
    if c is None or c.den or len(f.parts) != 1:
        return None
    terms: list[Expr] = []
    for m in sorted(c.top, key=lambda m: (-sum(m), tuple(-i for i in m))):
        letters = [x if k == 1 else Pow(x, Int(k)) for x, k in zip(f.letters, m, strict=True) if k]
        v = abs(c.top[m])
        top = [*([Int(v.numerator)] if v.numerator != 1 or not letters else []), *letters]
        body = mul(*top) if v.denominator == 1 else Frac(mul(*top), Int(v.denominator))
        terms.append(Neg(body) if c.top[m] < 0 else body)
    return add(*terms)


__all__ = [
    "Form",
    "Quotient",
    "closed_form",
    "expanded_form",
    "factors_of",
    "read_form",
    "write_form",
]
