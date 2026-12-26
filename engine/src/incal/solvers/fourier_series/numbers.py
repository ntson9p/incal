r"""Exact coefficients: quotients of polynomials in ``n`` times waves of whole numbers.

A coefficient such as ``\frac{2(1-(-1)^n)}{\pi n}`` is a sum of a few *waves* of ``n`` (``1``,
``(-1)^n = \cos n\pi``, ``\sin\frac{n\pi}{2}``), each with a quotient of two polynomials in
``n``, in ``\pi`` and in the letters. Numbers such as ``e^{\pi}`` or ``\cos 1`` stand there as
letters of their own."""

from __future__ import annotations

from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from functools import cached_property
from math import gcd, lcm
from typing import Final

from incal.algebra import mpoly, poly
from incal.algebra.mpoly import MPoly, TooLongError
from incal.algebra.simplify import tidy
from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Expr,
    Frac,
    Int,
    Mul,
    Neg,
    Pow,
    Rat,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.laplace.lowest_terms import Field, Letters, NotRationalError, Quotient
from incal.solvers.odes.common import evaluated, factors_of, minus, neat, product, quotient, total

ZERO: Final[Expr] = Int(0)
ONE: Final[Expr] = Int(1)
E: Final = Const(ConstKind.E)
PI: Final = Const(ConstKind.PI)
I: Final = Const(ConstKind.I)  # noqa: E741 - its usual name
MAX_PERIOD: Final = 12


class NoFormulaError(Exception):
    """The coefficients are not of this kind."""


# -- waves of whole numbers --------------------------------------------------------------
@dataclass(frozen=True, slots=True)
class Wave:
    """``\\cos(n\\pi r)`` or ``\\sin(n\\pi r)`` for a rational number ``r``, else ``\\cos(nu)``."""

    fn: str
    at: Fraction | Expr

    @property
    def period(self) -> int | None:
        """The same value for ``n + N``."""
        if not isinstance(self.at, Fraction):
            return None
        return self.at.denominator * (1 if self.at.numerator % 2 == 0 else 2)

    def value(self, n: int) -> Expr:
        """The exact value for a whole number"""
        u = PI if isinstance(self.at, Fraction) else self.at
        r = self.at if isinstance(self.at, Fraction) else Fraction(1)
        return evaluated(Apply(self.fn, (product(num(n * r), u) if n else ZERO,)))

    def written(self, n: Expr) -> Expr:
        if isinstance(self.at, Fraction):
            if self.at == 0:
                return ONE
            if self.at == 1:
                return Pow(Neg(ONE), n)
            top = product(num(self.at.numerator), n, PI)
            return Apply(self.fn, (quotient(top, Int(self.at.denominator)),))
        top, below = (self.at.num, self.at.den) if isinstance(self.at, Frac) else (self.at, ONE)
        numbers = [f for f in factors_of(top) if isinstance(f, Int) and f != ONE]
        others = [f for f in factors_of(top) if not isinstance(f, Int)]
        return Apply(self.fn, (quotient(product(*numbers, n, *others), below),))

    @property
    def rank(self) -> tuple[int, Fraction, str]:
        """``1``, ``(-1)^n`` and then the others"""
        if not isinstance(self.at, Fraction):
            return 3, Fraction(0), self.fn + repr(self.at)
        return (0 if self.at == 0 else 1 if self.at == 1 else 2), self.at, self.fn


CONSTANT: Final = Wave("cos", Fraction(0))
TURNS: Final = Wave("cos", Fraction(1))
"""``(-1)^n``"""


def wave(fn: str, place: Expr, half: Expr) -> tuple[int, Wave] | None:
    """``\\cos(n\\pi a/L)`` for whole numbers ``n`` with its sign; ``None`` for 0."""
    r = rational_value(neat(quotient(place, half)))
    if r is None:
        u = neat(quotient(product(PI, place), half))
        sign = 1
        if isinstance(u, Neg):
            u, sign = u.arg, -1
        return (sign if fn == "sin" else 1), Wave(fn, u)
    r %= 2
    sign = 1
    if r > 1:
        r = 2 - r
        sign = -1 if fn == "sin" else 1
    if fn == "sin" and r.denominator == 1:
        return None
    return sign, Wave(fn, r)


type Lift = tuple[tuple[int, int], ...]
"""Powers of letters for ``e^u`` with which every term is multiplied"""


@dataclass(frozen=True)
class Apart:
    """``front · top · e^{\\dots} / below``: ``n`` is only in ``top`` and ``below``."""

    front: Quotient
    top: MPoly
    below: MPoly
    lift: Lift = ()


# -- numbers as letters ------------------------------------------------------------------------
class Numbers:
    """The field of the coefficients of one question."""

    def __init__(self, n: Sym, constants: Iterable[Expr]) -> None:
        self.n = n
        self.names: dict[Expr, Sym] = {}
        self.powers: dict[Expr, tuple[Fraction, Sym]] = {}
        """``u`` with ``q`` and a letter for ``e^{qu}``: the others are its powers"""
        self.roots_are_letters = False
        constants = tuple(constants)
        self._read_powers(constants)
        seen = [self.plain(c) for c in constants]
        if len({x for e in seen for _, x in e.walk() if isinstance(x, Root)}) > 1:
            self.roots_are_letters = True
            seen = [self.plain(c) for c in seen]
        found = [Letters.of(e) for e in seen]
        letters = dict.fromkeys(x for f in found for x in f.names if x != n)
        roots = [x for x in letters if isinstance(x, Root)]
        plain = sorted(
            (x for x in letters if not isinstance(x, Root)),
            key=lambda x: (x == PI, getattr(x, "name", "")),
        )
        radicand = max((f.radicand for f in found), default=0)
        self.field = Field(Letters((n, *plain, *roots), radicand))

    def _read_powers(self, constants: Iterable[Expr]) -> None:
        found: dict[Expr, Fraction] = {}
        for e in constants:
            for u in _exponents(e):
                q, v = _front(u)
                if q:
                    found[v] = _common(found.get(v, Fraction(0)), q)
        for v, q in found.items():
            s = Sym(f"@e{len(self.powers)}")
            self.powers[v] = q, s
            self.names[Pow(E, neat(product(num(q), v)))] = s

    def _power_of_e(self, u: Expr) -> Expr:
        q, v = _front(u)
        if not q:
            return ONE
        if v not in self.powers:
            raise NoFormulaError
        unit, s = self.powers[v]
        k = q / unit
        if k.denominator != 1:
            raise NoFormulaError
        return Pow(s, num(k))

    def plain(self, e: Expr) -> Expr:
        """``e`` with a letter for ``e^{\\pi}``"""
        if isinstance(e, (Int, Rat, Sym)) or e == PI:
            return e
        if e == E or (isinstance(e, Pow) and e.base == E):
            return self._power_of_e(e.exp if isinstance(e, Pow) else ONE)
        if isinstance(e, (Add, Mul, Neg, Frac)):
            return e.rebuild(tuple(self.plain(c) for c in e.children()))
        if isinstance(e, Pow) and e.base != E:
            q = rational_value(e.exp)
            if q is not None and q.denominator == 1:
                return Pow(self.plain(e.base), num(q))
        if isinstance(e, Root) and not self.roots_are_letters and rational_value(e.index) == 2:
            q = rational_value(e.radicand)
            if q is not None and q > 0:
                return e
        if e not in self.names:
            self.names[e] = Sym(f"~{len(self.names)}")
        return self.names[e]

    def read(self, e: Expr) -> Quotient:
        try:
            return self.field.read(self.plain(e))
        except (NotRationalError, TooLongError, ValueError):
            raise NoFormulaError from None

    def back(self, e: Expr) -> Expr:
        """``e^{\\pi}`` for its letter"""
        if not self.names:
            return e
        names: dict[Expr, Expr] = {s: x for x, s in self.names.items()}
        powers: dict[Expr, Expr] = {}
        for _, x in e.walk():
            if isinstance(x, Pow) and x.base in names and isinstance(names[x.base], Pow):
                inner = names[x.base]
                assert isinstance(inner, Pow)
                powers[x] = Pow(inner.base, neat(product(x.exp, inner.exp)))
        return substitute(substitute(e, powers), names)

    # -- arithmetic ------------------------------------------------------------------------
    def plus(self, a: Quotient, b: Quotient) -> Quotient:
        try:
            return self.field.plus(a, b)
        except (NotRationalError, TooLongError):
            raise NoFormulaError from None

    def times(self, a: Quotient, b: Quotient) -> Quotient:
        try:
            return self.field.times(a, b)
        except (NotRationalError, TooLongError):
            raise NoFormulaError from None

    def negative(self, a: Quotient) -> Quotient:
        return Quotient(mpoly.scaled(a.top, -1), a.below)

    @cached_property
    def size(self) -> int:
        return self.field.letters.size

    def moved(self, a: Quotient, step: int, first: int) -> Quotient:
        """``a`` for ``n = step · k + first``, with ``k`` in the place of ``n``"""
        put = mpoly.plus(
            mpoly.scaled(mpoly.letter(0, self.size), step), mpoly.constant(first, self.size)
        )
        return self.field.normal(mpoly.composed(a.top, 0, put), mpoly.composed(a.below, 0, put))

    def apart(self, a: Quotient) -> Apart:
        """``\\frac{4}{\\pi}``, ``1`` and ``n^2 - 1`` for ``\\frac{4}{\\pi(n^2-1)}``"""
        top_front, top = self._content(a.top)
        low_front, low = self._content(a.below)
        lift: Lift = ()
        if any(m[i] for m in top for i in self.towers) and _root_of(_taken_out(top)[1])[1] == 1:
            # e^{-\\pi} goes to the terms of the numerator
            under, _ = _taken_out(low_front)
            lift = tuple((i, -under[i]) for i in self.towers if under[i])
            down = tuple(k if i in self.towers else 0 for i, k in enumerate(under))
            low_front = {
                tuple(x - y for x, y in zip(m, down, strict=True)): v for m, v in low_front.items()
            }
        front = self.field.over(
            Quotient(top_front, self.field.one), Quotient(low_front, self.field.one)
        )
        return Apart(front, top, low, lift)

    def common(self, parts: Sequence[Quotient]) -> tuple[Quotient, list[Quotient]]:
        """A common factor of quotients without ``n``, and what is left of each: polynomials"""
        top = mpoly.gcd_of([a.top for a in parts], [200_000])
        numbers = [abs(v) for a in parts for v in a.top.values()]
        c = Fraction(gcd(*(v.numerator for v in numbers)), lcm(*(v.denominator for v in numbers)))
        top = mpoly.scaled(mpoly.primitive(top)[1], c)
        below = self.field.one
        for a in parts:  # the least common multiple
            both = mpoly.gcd_of([below, a.below], [200_000])
            rest = mpoly.quotient(a.below, both)
            assert rest is not None
            below = mpoly.product(below, rest)
        front = self.field.normal(top, below)
        return front, [self.field.over(a, front) for a in parts]

    def _content(self, p: MPoly) -> tuple[MPoly, MPoly]:
        common = mpoly.gcd_of([c for c in mpoly.by_powers(p, 0) if c], [200_000])
        rest = mpoly.quotient(p, common)
        assert rest is not None
        c, rest = mpoly.primitive(rest)
        return mpoly.scaled(common, c), rest

    # -- writing ---------------------------------------------------------------------------------
    @cached_property
    def towers(self) -> dict[int, tuple[Fraction, Expr]]:
        """The places of the letters that stand for ``e^{qu}``"""
        at = {s: i for i, s in enumerate(self.field.letters.names)}
        return {at[s]: (q, v) for v, (q, s) in self.powers.items() if s in at}

    def written(self, a: Quotient, lift: Lift = ()) -> Expr:
        """``\\frac{e^{\\pi a} - e^{-\\pi a}}{2\\pi a}``: no fraction with a power of e below"""
        if not a.top:
            return ZERO
        c, top = mpoly.primitive(a.top)
        if c < 0 and len(top) > 1 and sum(v > 0 for v in top.values()) < len(top) / 2:
            c, top = -c, mpoly.scaled(top, -1)
        low, below = _taken_out(a.below)
        over, top = _taken_out(top)
        more = dict(lift)
        lifts = {i: over[i] - low[i] + more.get(i, 0) for i in self.towers}
        over, low = (tuple(0 if i in lifts else k for i, k in enumerate(m)) for m in (over, low))
        up: dict[Expr, Expr] = {}

        def term(m: tuple[int, ...], v: Fraction) -> Expr:
            bare = tuple(0 if i in lifts else k for i, k in enumerate(m))
            body = [self.field._monomial(bare)] if any(bare) else []
            rise = [
                product(num((m[i] + k) * self.towers[i][0]), self.towers[i][1])
                for i, k in lifts.items()
                if m[i] + k
            ]
            if rise:
                exponent = neat(total(*rise))
                s = Sym(f"@t{len(up)}")
                up[s] = E if exponent == ONE else Pow(E, exponent)
                body.append(s)
            size = [num(abs(v))] if abs(v) != 1 or not body else []
            shown = product(*size, *body)
            return Neg(shown) if v < 0 else shown

        order = sorted(top, key=lambda m: (sum(m), m), reverse=True)
        inner = total(*(term(m, top[m]) for m in order))
        above = [self.field._monomial(over)] if any(over) else []
        above += [inner] if inner != ONE else []
        number = [num(abs(c.numerator))] if abs(c.numerator) != 1 or not above else []
        under = [num(c.denominator)] if c.denominator != 1 else []
        under += [self.field._monomial(low)] if any(low) else []
        under += [] if mpoly.as_number(below) == 1 else [self.field._with_power(below)]
        shown = substitute(tidy(quotient(product(*number, *above), product(*under))), up)
        shown = self.back(shown)
        return _minus(shown) if c < 0 else shown

    def without_powers_below(self, a: Quotient) -> tuple[Quotient, Lift]:
        """``2\\pi`` for ``2\\pi e^{-1}``, and the power that goes to the terms of a sum"""
        low, _ = _taken_out(a.below)
        lift = tuple((i, -low[i]) for i in self.towers if low[i])
        down = tuple(k if i in self.towers else 0 for i, k in enumerate(low))
        below = {tuple(x - y for x, y in zip(m, down, strict=True)): v for m, v in a.below.items()}
        return Quotient(a.top, below), lift

    def polynomial(self, p: MPoly, n: Expr, lift: Lift = ()) -> list[Expr]:
        """The factors of a polynomial, ``n`` first: ``n``, ``n^2 - 1``"""
        out: list[Expr] = []
        low = min(m[0] for m in p)
        if low:
            out.append(_power(n, low))
            p = {(m[0] - low, *m[1:]): v for m, v in p.items()}
        if mpoly.as_number(p) == 1:
            return out
        if all(not any(m[1:]) for m in p):
            return [*out, *_factors(p, n)]
        base, k = _root_of(p)
        terms = []
        parts = mpoly.by_powers(base, 0)
        for j in range(len(parts) - 1, -1, -1):
            if parts[j]:
                c = self.written(Quotient(parts[j], self.field.one), lift)
                terms.append(_times_power(c, _power(n, j) if j else ONE))
        return [*out, _power(total(*terms), k)]


def _minus(e: Expr) -> Expr:
    """``\\frac{1 - \\cos\\pi a}{\\pi a}`` for ``-\\frac{\\cos\\pi a - 1}{\\pi a}``"""
    top, below = (e.num, e.den) if isinstance(e, Frac) else (e, ONE)
    if isinstance(top, Add) and len(top.terms) == 2:
        first, second = top.terms
        if isinstance(first, Apply) and isinstance(second, Neg):
            return quotient(total(second.arg, Neg(first)), below)
    return minus(e)


def _times_power(c: Expr, power: Expr) -> Expr:
    """``4n^2\\pi^2``, ``(\\pi + 1)n^2``"""
    if power == ONE:
        return c
    if isinstance(c, Neg):
        return Neg(_times_power(c.arg, power))
    if any(isinstance(f, Add) for f in factors_of(c)):
        return product(c, power)
    numbers = [f for f in factors_of(c) if rational_value(f) is not None and f != ONE]
    others = [f for f in factors_of(c) if rational_value(f) is None]
    return product(*numbers, power, *others)


def _root_of(p: MPoly) -> tuple[MPoly, int]:
    """``n^2 + a^2`` and 2 for its square"""
    size = len(next(iter(p)))
    slope = {(m[0] - 1, *m[1:]): v * m[0] for m, v in p.items() if m[0]}
    if not slope:
        return p, 1
    base = mpoly.quotient(p, mpoly.gcd_of([p, slope], [200_000]))
    if base is None:
        return p, 1
    base = mpoly.primitive(base)[1]
    for k in range(2, 6):
        if mpoly.power(base, k, size) == p:
            return base, k
    return p, 1


def _taken_out(p: MPoly) -> tuple[tuple[int, ...], MPoly]:
    """The letters in every term, and what is left"""
    size = len(next(iter(p)))
    low = tuple(min(m[i] for m in p) for i in range(size))
    return low, {tuple(a - b for a, b in zip(m, low, strict=True)): v for m, v in p.items()}


def _exponents(e: Expr) -> list[Expr]:
    """``u`` for each ``e^u`` in ``e``"""
    out = [x.exp for _, x in e.walk() if isinstance(x, Pow) and x.base == E]
    bare = any(x == E for _, x in e.walk())
    return [*out, ONE] if bare else out


def _front(u: Expr) -> tuple[Fraction, Expr]:
    """``2`` and ``\\pi a`` for ``2\\pi a``"""
    u = neat(u)
    q, sign = rational_value(u), 1
    if q is not None:
        return q, ONE
    if isinstance(u, Neg):
        u, sign = u.arg, -1
    top, below = (u.num, u.den) if isinstance(u, Frac) else (u, ONE)
    front = Fraction(sign)
    rest: list[list[Expr]] = [[], []]
    for i, side in enumerate((top, below)):
        for f in factors_of(side):
            c = rational_value(f)
            if c is None:
                rest[i].append(f)
            else:
                front = front / c if i else front * c
    first = rest[0][0] if len(rest[0]) == 1 else None
    if isinstance(first, Add) and isinstance(first.terms[0], Neg):  # -(b - a) for a - b
        front, rest[0] = -front, [neat(Neg(first))]
    return front, quotient(product(*rest[0]), product(*rest[1]))


def _common(a: Fraction, b: Fraction) -> Fraction:
    """The largest number of which both are whole multiples"""
    return Fraction(
        gcd(a.numerator * b.denominator, b.numerator * a.denominator),
        a.denominator * b.denominator,
    )


def _power(e: Expr, k: int) -> Expr:
    return e if k == 1 else Pow(e, Int(k))


def _factors(p: MPoly, n: Expr) -> list[Expr]:
    """``4n^2 - 1`` and not two factors, but ``(2n - 1)(2n + 3)``"""
    top = max(m[0] for m in p)
    size = len(next(iter(p)))
    c = tuple(p.get((k, *(0,) * (size - 1)), Fraction(0)) for k in range(top + 1))
    roots: list[tuple[Fraction, int]] = []
    for r in poly.rational_roots(c) or ():
        count = 0
        while True:
            whole, left = poly.divide(c, (-r, Fraction(1)))
            if left:
                break
            c, count = whole, count + 1
        if count:
            roots.append((r, count))
    out: list[Expr] = []
    while roots:
        r, count = roots.pop()
        if (-r, count) in roots and r:
            roots.remove((-r, count))
            a, b = r.denominator**2, r.numerator**2
            square = Pow(n, Int(2)) if a == 1 else product(Int(a), Pow(n, Int(2)))
            out.append(_power(Add((square, Neg(Int(b)))), count))
            c = tuple(x / Fraction(a) ** count for x in c)
            continue
        line = n if r.denominator == 1 else product(Int(r.denominator), n)
        end = Int(abs(r.numerator))
        out.append(_power(Add((line, Neg(end) if r > 0 else end)), count))
        c = tuple(x / Fraction(r.denominator) ** count for x in c)
    if len(c) > 1:
        base, count = _root_of({(k, 0): v for k, v in enumerate(c) if v})
        line_c = tuple(base.get((k, 0), Fraction(0)) for k in range(max(m[0] for m in base) + 1))
        out.append(_power(_plain(line_c, n), count))
    elif c[0] != 1:
        out.insert(0, num(c[0]))
    return out


def _plain(c: tuple[Fraction, ...], n: Expr) -> Expr:
    terms = [
        product(num(v), _power(n, k)) if k else num(v) for k, v in reversed(list(enumerate(c))) if v
    ]
    return total(*terms)


# -- sums of waves with their quotients ------------------------------------------------
type Values = Mapping[Wave, Quotient]
"""A coefficient for all ``n``: each wave with its quotient."""


def add_to(numbers: Numbers, out: dict[Wave, Quotient], w: Wave, a: Quotient) -> None:
    whole = numbers.plus(out[w], a) if w in out else a
    if whole.top:
        out[w] = whole
    else:
        out.pop(w, None)


def period_of(values: Values) -> int | None:
    """The period of the waves; ``None`` when it is long or when there is none."""
    periods = [w.period for w in values]
    known = [p for p in periods if p is not None]
    if len(known) < len(periods):
        return None
    out = lcm(*known) if known else 1
    return out if out <= MAX_PERIOD else None


@dataclass(frozen=True)
class Family:
    """The coefficients with ``n = step · k + first`` for ``k = 0, 1, …``; all others are 0.
    ``sign`` is -1 for ``(-1)^k``."""

    step: int
    first: int
    sign: int
    value: Quotient
    """As a quotient of polynomials in ``n``"""


def family(numbers: Numbers, values: Values) -> Family | None:
    """The coefficients that are not 0, when they are one row of numbers ``n``."""
    period = period_of(values)
    if period is None:
        return None
    rows: list[Quotient] = []
    for j in range(1, period + 1):
        row = numbers.read(ZERO)
        for w, a in values.items():
            row = numbers.plus(row, numbers.times(numbers.read(w.value(j)), a))
        rows.append(row)
    for step in range(1, period + 1):
        if period % step:
            continue
        for sign in (1, -1):
            if sign == -1 and (period // step) % 2:
                continue
            moved = [r if sign == 1 else numbers.negative(r) for r in rows]
            if all(rows[(i + step) % period] == moved[i] for i in range(period)):
                kept = [i for i in range(step) if rows[i].top]
                if len(kept) == 1:
                    return Family(step, kept[0] + 1, sign, rows[kept[0]])
                return None
    return None


__all__ = [
    "CONSTANT",
    "ONE",
    "PI",
    "TURNS",
    "ZERO",
    "E",
    "Family",
    "I",
    "NoFormulaError",
    "Numbers",
    "Values",
    "Wave",
    "add_to",
    "family",
    "period_of",
    "wave",
]
