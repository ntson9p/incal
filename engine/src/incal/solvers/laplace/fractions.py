r"""Quotients of polynomials in ``s`` as sums of simple fractions.

The coefficients are numbers or have letters: ``\frac{1}{(s-a)(s^2+b^2)}``. Every
denominator is written with the factors

* ``(s - r)^m`` and
* ``((s - \alpha)^2 + \gamma)^m`` where ``\gamma`` is not the negative of a square of a
  rational number or a letter: the inverse transform has ``\sin``, ``\cos`` for
  ``\gamma > 0`` and ``\sinh``, ``\cosh`` for ``\gamma < 0``.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from math import gcd, isqrt, lcm
from typing import Final

from incal.algebra import poly
from incal.algebra.terms import expand
from incal.ir.build import num
from incal.ir.nodes import Add, Expr, Frac, Int, Mul, Ne, Neg, Pow, Sym
from incal.ir.normal import rational_value
from incal.solvers.integral.rational import biquadratic_splits, factor
from incal.solvers.laplace.common import (
    ONE,
    ZERO,
    Work,
    facing,
    is_letter_free,
    less,
    minus,
    neat,
    power,
    product,
    quotient,
    root,
    tidy,
    total,
)
from incal.solvers.laplace.forms import factors_of, first_positive
from incal.solvers.laplace.lowest_terms import has_pi, one_fraction
from incal.solvers.odes.common import over_one_line, shortest, size
from incal.verify.constants import UnsupportedError
from incal.verify.transform_terms import Reader, is_zero

MAX_DEGREE: Final = 12
HALF: Final = Fraction(1, 2)
SMALL: Final = 30


# -- coefficients ----------------------------------------------------------------------
def worked(e: Expr) -> Expr:
    """``e`` worked out. With ``\\pi`` it is one fraction, or it would get longer with every
    step."""
    short = one_fraction(e) if has_pi(e) else None
    if short is None:
        return neat(e)
    return shortest(neat(e), short) if size(e) <= SMALL else short


def plus(a: Expr, b: Expr) -> Expr:
    p, q = rational_value(a), rational_value(b)
    return num(p + q) if p is not None and q is not None else worked(total(a, b))


def times(a: Expr, b: Expr) -> Expr:
    p, q = rational_value(a), rational_value(b)
    return num(p * q) if p is not None and q is not None else worked(product(a, b))


def over(a: Expr, b: Expr) -> Expr:
    p, q = rational_value(a), rational_value(b)
    return num(p / q) if p is not None and q is not None and q else worked(quotient(a, b))


def negative(a: Expr) -> Expr:
    p = rational_value(a)
    return num(-p) if p is not None else worked(minus(a))


def gone(a: Expr) -> bool:
    p = rational_value(a)
    return p == 0 if p is not None else is_zero(a)


# -- polynomials: the coefficients of 1, s, s^2, … --------------------------------------
Coefficients = list[Expr]


def trimmed(p: Coefficients) -> Coefficients:
    while p and gone(p[-1]):
        p = p[:-1]
    return p


def polynomial(e: Expr, s: Sym, reader: Reader) -> Coefficients | None:
    """The coefficients of ``e``; ``None`` when it is not a polynomial in ``s``."""
    try:
        parts = reader.read(e)
    except UnsupportedError:
        return None
    if parts.spikes:
        return None
    out: Coefficients = []
    for x in parts.terms:
        n = rational_value(x.p)
        plain = not x.wave and x.start is None and rational_value(neat(x.rate)) == 0
        if n is None or n.denominator != 1 or not 0 <= n <= MAX_DEGREE or not plain:
            return None
        k = int(n)
        out += [ZERO] * (k + 1 - len(out))
        out[k] = plus(out[k], x.c)
    return trimmed(out)


def multiplied(a: Coefficients, b: Coefficients) -> Coefficients:
    out: Coefficients = [ZERO] * max(0, len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = plus(out[i + j], times(x, y))
    return out


def divided(a: Coefficients, b: Coefficients) -> tuple[Coefficients, Coefficients]:
    """The quotient and the remainder."""
    rest, out = list(a), [ZERO] * max(0, len(a) - len(b) + 1)
    while len(rest) >= len(b):
        k = len(rest) - len(b)
        c = over(rest[-1], b[-1])
        out[k] = c
        for i, y in enumerate(b):
            rest[k + i] = plus(rest[k + i], negative(times(c, y)))
        rest = trimmed(rest[:-1])
    return trimmed(out), rest


def written(p: Coefficients, s: Sym) -> Expr:
    """``s^2 + 3s + 2``"""
    terms = [
        tidy(product(c, power(s, Int(k)))) if k else c
        for k, c in reversed(list(enumerate(p)))
        if not gone(c)
    ]
    return total(*terms)


# -- factors ---------------------------------------------------------------------------
@dataclass(frozen=True)
class Factor:
    """``(s - at)^m``, or ``((s - at)^2 + gamma)^m``"""

    at: Expr
    gamma: Expr | None
    times: int

    @property
    def degree(self) -> int:
        return 1 if self.gamma is None else 2

    def base(self, s: Sym) -> Expr:
        line = less(s, self.at)
        if self.gamma is None:
            return line
        return tidy(total(Pow(line, Int(2)), self.gamma))

    def coefficients(self) -> Coefficients:
        if self.gamma is None:
            return [negative(self.at), ONE]
        c = plus(times(self.at, self.at), self.gamma)
        return [c, negative(times(Int(2), self.at)), ONE]


@dataclass
class Rational:
    """``\\frac{N}{D}`` with ``D = c \\prod f_i``"""

    top: Coefficients
    lead: Expr = ONE
    factors: list[Factor] = field(default_factory=list)
    below: Coefficients = field(default_factory=lambda: [ONE])

    def add(self, f: Factor) -> None:
        for i, g in enumerate(self.factors):
            if g.degree == f.degree and gone(plus(g.at, negative(f.at))):
                same = f.gamma is None or gone(plus(g.gamma or ZERO, negative(f.gamma)))
                if same:
                    self.factors[i] = Factor(g.at, g.gamma, g.times + f.times)
                    return
        self.factors.append(f)


def square_root(e: Expr) -> Expr | None:
    """``r`` with ``r^2 = e``, without a root: ``3a`` for ``9a^2``."""
    q = rational_value(e)
    if q is not None:
        if q < 0:
            return None
        a, b = isqrt(q.numerator), isqrt(q.denominator)
        return num(Fraction(a, b)) if a * a == q.numerator and b * b == q.denominator else None
    if isinstance(e, Frac):
        top, below = square_root(e.num), square_root(e.den)
        return None if top is None or below is None else quotient(top, below)
    if isinstance(e, Mul):
        parts = [square_root(x) for x in e.factors]
        found = [x for x in parts if x is not None]
        return product(*found) if len(found) == len(parts) else None
    if isinstance(e, Pow):
        n = rational_value(e.exp)
        if n is not None and n.denominator == 1 and n % 2 == 0:
            return tidy(Pow(e.base, num(n / 2)))
    return None


def squares_out(e: Expr) -> tuple[Expr, Expr]:
    """``c`` and ``r`` with ``e = c^2 r``: ``\\omega`` and ``1 - z^2`` for
    ``\\omega^2 - \\omega^2z^2``."""
    above, below = over_one_line(e)
    common, inner = _common_factor(tidy(expand(above)))
    out: list[list[Expr]] = [[], []]
    inside: list[list[Expr]] = [[inner], []]
    for i, side in enumerate((common, tidy(below))):
        for x in factors_of(side):
            r = None if isinstance(x, Add) else square_root(x)
            q = rational_value(x)
            n = rational_value(x.exp) if isinstance(x, Pow) else None
            if r is not None:
                out[i].append(r)
            elif q is not None and q.denominator == 1 and q > 0:
                a, b = _square_part(int(q))
                out[i].append(Int(a))
                inside[i].append(Int(b))
            elif isinstance(x, Pow) and n is not None and n.denominator == 1 and n > 2:
                out[i].append(tidy(Pow(x.base, num((n - 1) / 2))))
                inside[i].append(x.base)
            else:
                inside[i].append(x)
    c = tidy(quotient(product(*out[0]), product(*out[1])))
    if c == ONE:
        return ONE, e
    return c, tidy(expand(quotient(product(*inside[0]), product(*inside[1]))))


def _common_factor(e: Expr) -> tuple[Expr, Expr]:
    """``4a^2`` and ``1 - 2b`` for ``4a^2 - 8a^2b``"""
    if not isinstance(e, Add):
        return (e.arg, Int(-1)) if isinstance(e, Neg) else (e, ONE)
    parts: list[tuple[int, dict[Expr, int]]] = []
    for x in e.terms:
        number, powers = 1, {}
        for y in factors_of(x.arg if isinstance(x, Neg) else x):
            q = rational_value(y)
            base, n = (y.base, rational_value(y.exp)) if isinstance(y, Pow) else (y, Fraction(1))
            if q is not None and q.denominator == 1:
                number *= int(q)
            elif q is not None or n is None or n.denominator != 1:
                return ONE, e
            else:
                powers[base] = int(n)
        parts.append((number, powers))
    k = gcd(*(number for number, _ in parts))
    first = parts[0][1]
    shared = {b: min(p.get(b, 0) for _, p in parts) for b in first}
    common = product(num(Fraction(k)), *(power(b, Int(n)) for b, n in shared.items() if n > 0))
    if tidy(common) == ONE:
        return ONE, e
    return tidy(common), tidy(expand(quotient(e, common)))


def _square_part(n: int) -> tuple[int, int]:
    """``12 = 2^2 \\cdot 3``"""
    a, k = 1, 2
    while k * k <= n and k < 1000:
        while n % (k * k) == 0:
            n //= k * k
            a *= k
        k += 1
    return a, n


def quadratic(b: Expr, c: Expr) -> list[Factor]:
    """The factors of ``s^2 + bs + c``."""
    at = over(negative(b), Int(2))
    gamma = plus(c, negative(times(at, at)))
    if gone(gamma):
        return [Factor(at, None, 2)]
    r = square_root(negative(gamma))
    if r is None:
        r = _two_roots(b, c)
        if r is not None:
            return [Factor(r, None, 1), Factor(plus(negative(b), negative(r)), None, 1)]
        return [Factor(at, gamma, 1)]
    return [Factor(plus(at, r), None, 1), Factor(plus(at, negative(r)), None, 1)]


def _two_roots(b: Expr, c: Expr) -> Expr | None:
    """``-a`` for ``s^2 + (a+b)s + ab``: a root from the factors of the last coefficient."""
    if is_letter_free(b) and is_letter_free(c):
        return None
    factors = [x for x in (c.factors if isinstance(c, Mul) else (c,)) if x != ONE]
    for k in range(1, min(2 ** len(factors), 32)):
        part = product(*(x for i, x in enumerate(factors) if k >> i & 1))
        for r in (part, minus(part)):
            value = plus(plus(times(r, r), times(b, r)), c)
            if gone(value):
                return tidy(r)
    return None


def _factored(p: Coefficients) -> tuple[Expr, list[Factor]] | None:
    """``p = c \\prod f_i``"""
    lead = p[-1]
    monic = [over(c, lead) for c in p]
    if len(p) == 1:
        return lead, []
    if len(p) == 2:
        return lead, [Factor(negative(monic[0]), None, 1)]
    if len(p) == 3:
        return lead, quadratic(monic[1], monic[0])
    values = [rational_value(c) for c in monic]
    exact = [v for v in values if v is not None]
    rational = len(exact) == len(values)
    found = _over_numbers(tuple(exact)) if rational else _with_letters(monic)
    return None if found is None else (lead, found)


def _over_numbers(p: poly.Poly) -> list[Factor] | None:
    found = factor(p)
    out: list[Factor] = []
    if found is None:
        return _with_square_roots(p)
    for f in found[1]:
        c = [num(v / f.p[-1]) for v in f.p]
        parts = [Factor(negative(c[0]), None, 1)] if len(c) == 2 else quadratic(c[1], c[0])
        out += [Factor(x.at, x.gamma, x.times * f.multiplicity) for x in parts]
    return out


def _with_square_roots(p: poly.Poly) -> list[Factor] | None:
    """``s^4 + 1 = (s^2 - \\sqrt{2}s + 1)(s^2 + \\sqrt{2}s + 1)``"""
    even = len(p) == 5 and p[1] == p[3] == 0
    for m, k2 in biquadratic_splits(p) if even else []:
        if k2 >= 0:
            k = tidy(root(num(k2)))
            return [x for b in (minus(k), k) for x in quadratic(b, num(m))]
    if not even:
        return None
    # (s^2 + m)^2 = m^2 - q with a root in m
    half, inside = p[2] / 2, p[2] ** 2 / 4 - p[0]
    if inside < 0:
        return None
    r = root(num(inside))
    return [x for c in (total(num(half), r), total(num(half), minus(r))) for x in _pure(neat(c))]


def _pure(c: Expr) -> list[Factor]:
    return quadratic(ZERO, c)


def _with_letters(p: Coefficients) -> list[Factor] | None:
    """``s^4 - a^4``, ``s^4 + 4a^4``, ``s^3 + a^3``, a factor ``s^k``"""
    if gone(p[0]):
        rest = _factored(p[1:])
        return None if rest is None else [Factor(ZERO, None, 1), *rest[1]]
    if len(p) == 5 and gone(p[1]) and gone(p[3]):
        half = over(p[2], Int(2))
        inside = square_root(plus(times(half, half), negative(p[0])))
        if inside is not None:
            signs = (inside, negative(inside))
            return [x for r in signs for x in quadratic(ZERO, plus(half, r))]
        m = square_root(p[0])
        k = None if m is None else square_root(plus(times(Int(2), m), negative(p[2])))
        if m is not None and k is not None:
            return [x for b in (negative(k), k) for x in quadratic(b, m)]
    if len(p) == 4 and gone(p[1]) and gone(p[2]):  # s^3 + a^3
        a = _cube_root(p[0])
        if a is not None:
            return [Factor(negative(a), None, 1), *quadratic(negative(a), times(a, a))]
    for candidate in _candidates(p[0]):
        rest_, left = divided(p, [negative(candidate), ONE])
        if not left:
            more = _factored(rest_)
            return None if more is None else [Factor(candidate, None, 1), *more[1]]
    return None


def _candidates(c: Expr) -> list[Expr]:
    found = [x for x in (c.factors if isinstance(c, Mul) else (c,)) if not gone(x)]
    found = [x.base if isinstance(x, Pow) else x for x in found]
    found = [x.arg if isinstance(x, Neg) else x for x in found]
    return [y for x in dict.fromkeys(found) for y in (x, minus(x))]


def _cube_root(c: Expr) -> Expr | None:
    sign = isinstance(c, Neg)
    c = c.arg if isinstance(c, Neg) else c
    if isinstance(c, Pow) and rational_value(c.exp) == 3:
        return minus(c.base) if sign else c.base
    return None


# -- fractions -------------------------------------------------------------------------
def read_fraction(w: Work, f: Expr) -> Rational | None:
    """``f`` as a quotient of polynomials with a factored denominator."""
    s = w.s
    reader = Reader(s, (*w.conditions, *w.needs))
    if isinstance(f, Neg):
        inner = read_fraction(w, f.arg)
        if inner is not None:
            inner.top = [negative(c) for c in inner.top]
        return inner
    if any(isinstance(n, Add) and _has_fraction(n, s) for _, n in f.walk()):
        f = quotient(*over_one_line(f))
    above, below = _sides(f)
    top: Coefficients = [ONE]
    for x in above:
        p = polynomial(x, s, reader)
        if p is None:
            return None
        top = multiplied(top, p)
    out = Rational(trimmed(top))
    for x, n in below:
        p = polynomial(x, s, reader)
        found = None if not p else _factored(p)
        if p is None or found is None:
            return None
        lead, factors = found
        for _ in range(n):
            out.lead = times(out.lead, lead)
            out.below = multiplied(out.below, p)
            for y in factors:
                out.add(y)
    return out if len(out.below) - 1 <= MAX_DEGREE else None


def _has_fraction(e: Add, s: Sym) -> bool:
    return any(isinstance(x, Frac) and not x.den.free_of(s) for y in e.terms for _, x in y.walk())


def _sides(f: Expr) -> tuple[list[Expr], list[tuple[Expr, int]]]:
    """The factors above and those below with their powers."""
    if isinstance(f, Mul):
        parts = [_sides(x) for x in f.factors]
        return [x for a, _ in parts for x in a], [y for _, b in parts for y in b]
    if isinstance(f, Frac):
        a, b = _sides(f.num)
        c, d = _sides(f.den)
        return a + [_raised(x, n) for x, n in d], b + [_powered(x) for x in c]
    if isinstance(f, Neg):
        a, b = _sides(f.arg)
        return [Int(-1), *a], b
    if isinstance(f, Pow):
        n = rational_value(f.exp)
        if n is not None and n.denominator == 1 and n < 0:
            return [ONE], [(f.base, -int(n))]
    return [f], []


def _raised(x: Expr, n: int) -> Expr:
    return x if n == 1 else Pow(x, Int(n))


def _powered(x: Expr) -> tuple[Expr, int]:
    if isinstance(x, Pow):
        n = rational_value(x.exp)
        if n is not None and n.denominator == 1 and n > 0:
            return x.base, int(n)
    return x, 1


# -- simple fractions ------------------------------------------------------------------
@dataclass(frozen=True)
class Simple:
    """``\\frac{A}{(s-r)^j}`` or ``\\frac{Bs+C}{((s-\\alpha)^2+\\gamma)^j}``: the numerator
    as the coefficients of ``1`` and ``s``."""

    top: tuple[Expr, ...]
    factor: Factor
    j: int

    def expression(self, s: Sym) -> Expr:
        base = self.factor.base(s)
        if self.factor.gamma is not None:
            base = facing(tidy(written(self.factor.coefficients(), s)), s)
        return _over(list(self.top), power(base, Int(self.j)), s)


def _over(top: Coefficients, below: Expr, s: Sym) -> Expr:
    """``-\\frac{2s-1}{4(s^2+1)}``"""
    top = trimmed(top)
    values = [rational_value(c) for c in top]
    exact = [v for v in values if v is not None]
    if len(exact) == len(top):
        unit = lcm(*(v.denominator for v in exact))
        sign = exact[-1] < 0
        whole = written([num(v * unit * (-1 if sign else 1)) for v in exact], s)
        out = quotient(whole, below if unit == 1 else product(Int(unit), below))
        return minus(out) if sign else out
    whole, sign = first_positive(facing(neat(written(top, s)), s))
    if isinstance(whole, Frac):
        above, over_ = first_positive(whole.num)
        under, under_ = first_positive(whole.den)
        out = quotient(above, product(under, below))
        sign ^= over_ ^ under_
    else:
        out = quotient(whole, below)
    return minus(out) if sign else out


def simple_fractions(w: Work, f: Rational) -> list[Simple] | None:
    """The parts of ``f`` for a numerator of lower degree than the denominator."""
    if len(f.factors) > 1 and all(x.degree == 1 and x.times == 1 for x in f.factors):
        return _covered_up(w, f)
    shapes: list[tuple[Factor, int, int]] = []
    columns: list[Coefficients] = []
    whole = [ONE]
    for x in f.factors:
        for _ in range(x.times):
            whole = multiplied(whole, x.coefficients())
    for x in f.factors:
        cofactor = whole
        for j in range(1, x.times + 1):
            cofactor, rest = divided(cofactor, x.coefficients())
            if rest:
                return None
            for k in range(x.degree):
                columns.append([ZERO] * k + cofactor)
                shapes.append((x, j, k))
    size = len(whole) - 1
    top = [over(c, f.lead) for c in f.top]
    rows = [[c[i] if i < len(c) else ZERO for c in columns] for i in range(size)]
    values = solve_rows(rows, [top[i] if i < len(top) else ZERO for i in range(size)])
    if values is None:
        return None
    _different(w, f.factors)
    out: list[Simple] = []
    i = 0
    while i < len(shapes):
        x, j, _ = shapes[i]
        part = tuple(values[i : i + x.degree])
        i += x.degree
        if any(not gone(c) for c in part):
            out.append(Simple(part, x, j))
    return out


def _covered_up(w: Work, f: Rational) -> list[Simple]:
    """Different zeros: ``\\frac{N(a)}{(a-b)(a-c)}`` belongs to ``\\frac{1}{s-a}``."""
    _different(w, f.factors)
    out: list[Simple] = []
    for x in f.factors:
        value: Expr = ZERO
        for c in reversed(f.top):
            value = plus(times(value, x.at), c)
        if gone(value):
            continue
        gaps = [plus(x.at, negative(y.at)) for y in f.factors if y is not x]
        below = [g for g in gaps if not is_letter_free(g)]
        for g in (f.lead, *(g for g in gaps if is_letter_free(g))):
            value = over(value, g)
        out.append(Simple((over(value, product(*below)) if below else value,), x, 1))
    return out


def solve_rows(rows: list[Coefficients], rhs: Coefficients) -> Coefficients | None:
    """Gaussian elimination."""
    size = len(rows)
    m = [[*row, r] for row, r in zip(rows, rhs, strict=True)]
    for k in range(size):
        usable = [i for i in range(k, size) if not gone(m[i][k])]
        if not usable:
            return None
        best = min(usable, key=lambda i: (not is_letter_free(m[i][k]), i))
        m[k], m[best] = m[best], m[k]
        pivot = m[k][k]
        m[k] = [over(c, pivot) for c in m[k]]
        for i in range(size):
            if i != k and not gone(m[i][k]):
                c = m[i][k]
                pairs = zip(m[i], m[k], strict=True)
                m[i] = [plus(a, negative(times(c, b))) for a, b in pairs]
    return [row[-1] for row in m]


def _different(w: Work, factors: Sequence[Factor]) -> None:
    """The factors have different zeros: ``a \\neq b``."""
    for i, a in enumerate(factors):
        for b in factors[i + 1 :]:
            for left, right in _distances(a, b):
                gap = plus(left, negative(right))
                if is_letter_free(gap):
                    continue
                if w.is_known_nonzero(gap):
                    continue
                need = Ne(*_nice_sides(left, right))
                if need.rhs == ZERO:
                    w.need_nonzero(need.lhs)
                    continue
                if need not in (*w.needs, *w.conditions):
                    w.needs.append(need)


def _nice_sides(a: Expr, b: Expr) -> tuple[Expr, Expr]:
    """``a \\neq b`` for ``-a \\neq -b``; ``a \\neq 0`` for ``2a \\neq 0``"""
    if gone(b) or gone(a):
        return _nonzero_part(b if gone(a) else a), ZERO
    if isinstance(a, Neg) and isinstance(b, Neg):
        return a.arg, b.arg
    if isinstance(b, Neg) and a == b.arg:
        return a, ZERO
    if isinstance(a, Neg) and b == a.arg:
        return b, ZERO
    return a, b


def _nonzero_part(e: Expr) -> Expr:
    """``a`` for ``-2a^2``"""
    e = e.arg if isinstance(e, Neg) else e
    if isinstance(e, Mul):
        e = product(*(x for x in e.factors if rational_value(x) is None))
    if isinstance(e, Pow) and (rational_value(e.exp) or 0) > 0:
        return e.base
    return e


def _distances(a: Factor, b: Factor) -> list[tuple[Expr, Expr]]:
    """Two sides that have to be different."""
    if a.gamma is None and b.gamma is None:
        return [(a.at, b.at)]
    if a.gamma is not None and b.gamma is not None:
        same = gone(plus(a.at, negative(b.at)))
        return [(a.gamma, b.gamma)] if same else []
    line, square = (a, b) if a.gamma is None else (b, a)
    gap = plus(line.at, negative(square.at))
    assert square.gamma is not None
    return [(plus(times(gap, gap), square.gamma), ZERO)]


__all__ = [
    "Coefficients",
    "Factor",
    "Rational",
    "Simple",
    "divided",
    "gone",
    "negative",
    "over",
    "plus",
    "polynomial",
    "quadratic",
    "read_fraction",
    "simple_fractions",
    "solve_rows",
    "square_root",
    "squares_out",
    "times",
    "written",
]
