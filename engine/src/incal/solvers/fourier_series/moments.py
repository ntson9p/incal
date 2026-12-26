r"""The integrals of a function times ``\cos(nwx)`` and ``\sin(nwx)``, exactly.

On each part the function is a sum of terms ``c\,x^p e^{\lambda x}\cos(\omega x)``. With
``\kappa = nw \pm \omega`` and ``\mu = \lambda + i\kappa``

.. math:: \int x^p e^{\mu x}\,dx = e^{\mu x}\sum_{k=0}^{p} (-1)^{p-k} \frac{p!}{k!}
          \frac{x^k}{\mu^{p-k+1}},

and for whole numbers ``n`` the values of ``e^{inwx}`` at the ends of the parts are waves of
``n`` such as ``(-1)^n``. The steps of a solution show the same integrals by the usual
rules; both have to agree."""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import dataclass, field
from math import comb, factorial
from typing import Final

from incal.ir.nodes import Apply, Expr, Int, Neg, Pow, Sym
from incal.ir.normal import rational_value
from incal.solvers.fourier_series.numbers import (
    CONSTANT,
    ONE,
    PI,
    ZERO,
    E,
    NoFormulaError,
    Numbers,
    Wave,
    add_to,
    wave,
)
from incal.solvers.laplace.lowest_terms import Quotient
from incal.solvers.odes.common import evaluated, minus, neat, product, quotient, total
from incal.verify.constants import UnsupportedError
from incal.verify.fourier_series import Part
from incal.verify.transform_terms import Reader, Term

MAX_TERMS: Final = 200
MAX_POWER: Final = 10


@dataclass(frozen=True)
class Piece:
    """The terms of the function between two places."""

    low: Expr
    high: Expr
    terms: tuple[Term, ...]


@dataclass
class Moments:
    """The integrals over all parts for one speed ``w = \\pi/L``."""

    pieces: tuple[Piece, ...]
    half: Expr
    """``L``"""
    n: Sym
    numbers: Numbers = field(init=False)

    def __post_init__(self) -> None:
        constants = [self.half, self.speed, PI, *self._values_of_waves()]
        for p in self.pieces:
            for t in p.terms:
                constants += [t.c, t.rate, t.speed, p.low, p.high]
                for a in (p.low, p.high):
                    constants += [_growth(t, a), *_turned(t, a)]
        self.numbers = Numbers(self.n, dict.fromkeys(constants))

    @property
    def speed(self) -> Expr:
        return neat(quotient(PI, self.half))

    def _values_of_waves(self) -> Iterator[Expr]:
        places = dict.fromkeys(a for p in self.pieces for a in (p.low, p.high))
        for a in places:
            for fn in ("cos", "sin"):
                found = wave(fn, a, self.half)
                if found is not None and (period := found[1].period) is not None:
                    yield from (found[1].value(j) for j in range(1, min(period, 12) + 1))

    @property
    def special(self) -> tuple[Expr, ...]:
        """``\\omega / w`` for the waves in the function: a whole number ``n`` with this value
        has a coefficient of its own"""
        out = []
        for p in self.pieces:
            for t in p.terms:
                if t.wave and t.rate == ZERO:
                    r = neat(quotient(t.speed, self.speed))
                    r = r.arg if isinstance(r, Neg) else r
                    q = rational_value(r)
                    if (q is None or q.denominator == 1) and r not in out:
                        out.append(r)
        return tuple(out)

    def coefficient(self, fn: str, front: Expr) -> dict[Wave, Quotient]:
        """``front`` times the integral of ``f(x)\\cos(nwx)`` (or with a sine) for all whole
        numbers ``n`` that are not :attr:`special`"""
        out: dict[Wave, Quotient] = {}
        for p in self.pieces:
            for t in p.terms:
                for w, value in _between(t, fn, (p.low, p.high), self.half, self.n):
                    add_to(self.numbers, out, w, self.numbers.read(product(front, value)))
        return out

    def mean(self, front: Expr) -> Quotient:
        """``front`` times the integral of ``f(x)``"""
        return self.at("cos", front, 0)

    def at(self, fn: str, front: Expr, n: int) -> Quotient:
        """The same for one number ``n``"""
        out = self.numbers.read(ZERO)
        for p in self.pieces:
            for t in p.terms:
                values = _between(t, fn, (p.low, p.high), self.half, Int(n))
                for w, value in values:
                    whole = self.numbers.read(product(front, value, w.value(n)))
                    out = self.numbers.plus(out, whole)
        return out


def read_pieces(parts: Sequence[Part], x: Sym, given: tuple[Expr, ...]) -> tuple[Piece, ...]:
    """The parts as sums of terms."""
    out: list[Piece] = []
    for p in parts:
        try:
            got = Reader(x, given).read(p.f)
        except UnsupportedError:
            raise NoFormulaError from None
        terms = tuple(_tidied(t) for t in got.terms)
        if got.spikes or len(terms) > MAX_TERMS:
            raise NoFormulaError
        for t in terms:
            q = rational_value(t.p)
            if t.start is not None or q is None or q.denominator != 1 or not 0 <= q <= MAX_POWER:
                raise NoFormulaError
        out.append(Piece(p.low, p.high, terms))
    return tuple(out)


def as_sum(e: Expr, x: Sym) -> Expr | None:
    """``e`` as a sum of terms with one wave each: ``\\frac{\\sin((n+1)x) + \\dots}{2}``"""
    try:
        got = Reader(x).read(e)
    except UnsupportedError:
        return None
    if got.spikes or any(t.start is not None for t in got.terms):
        return None
    terms = []
    for t in map(_tidied, got.terms):
        body = [ONE if t.p == ZERO else x if t.p == ONE else Pow(x, t.p)]
        body += [Pow(E, neat(product(t.rate, x)))] if t.rate != ZERO else []
        body += [Apply(t.wave, (neat(product(t.speed, x)),))] if t.wave else []
        terms.append(product(t.c, *body))
    return total(*terms) if len(terms) > 1 else None


def _tidied(t: Term) -> Term:
    speed = neat(t.speed) if t.wave else ZERO
    c, shape = evaluated(t.c), t.wave
    if isinstance(speed, Neg):
        speed, c = speed.arg, (minus(c) if t.wave == "sin" else c)
    if t.wave and speed == ZERO:
        c, shape = (ZERO if t.wave == "sin" else c), ""
    return Term(neat(c), neat(t.p), neat(t.rate), shape, speed)


def _growth(t: Term, a: Expr) -> Expr:
    """``e^{\\lambda a}``"""
    u = neat(product(t.rate, a))
    return ONE if u == ZERO else Pow(E, u)


def _turned(t: Term, a: Expr) -> tuple[Expr, Expr]:
    """``\\cos\\omega a`` and ``\\sin\\omega a``"""
    if not t.wave:
        return ONE, ZERO
    u = neat(product(t.speed, a))
    out = [evaluated(Apply(fn, (u.arg if isinstance(u, Neg) else u,))) for fn in ("cos", "sin")]
    return out[0], minus(out[1]) if isinstance(u, Neg) else out[1]


def _between(
    t: Term, fn: str, ends: tuple[Expr, Expr], half: Expr, n: Expr
) -> Iterator[tuple[Wave, Expr]]:
    """The integral of one term between two places, as waves with their factors"""
    nu = quotient(product(n, PI), half)
    if t.c == ZERO:
        return
    if not t.wave:
        shares = [(0, fn, ONE)]
    elif t.wave == "cos":  # cos A cos B, cos A sin B
        shares = [(1, fn, ONE), (-1, fn, ONE)]
    elif fn == "cos":  # sin A cos B
        shares = [(1, "sin", ONE), (-1, "sin", Int(-1))]
    else:  # sin A sin B
        shares = [(-1, "cos", ONE), (1, "cos", Int(-1))]
    front = t.c if not t.wave else quotient(t.c, Int(2))
    for s, kind, sign in shares:
        kappa = neat(total(nu, product(Int(s), t.speed))) if s else neat(nu)
        for place, side in zip(ends, (-1, 1), strict=True):
            for w, value in _primitive(t, kind, s, kappa, (place, half)):
                yield w, product(Int(side), sign, front, value)


def _primitive(
    t: Term, kind: str, s: int, kappa: Expr, place: tuple[Expr, Expr]
) -> Iterator[tuple[Wave, Expr]]:
    """The antiderivative of ``x^p e^{\\lambda x}\\cos(\\kappa x)`` at a place."""
    a, half = place
    assert isinstance(t.p, Int)
    p = t.p.value
    if kappa == ZERO and t.rate == ZERO:
        if kind == "cos":
            yield CONSTANT, quotient(Pow(a, Int(p + 1)) if p else a, Int(p + 1))
        return
    growth = _growth(t, a)
    c0, s0 = _turned(t, a) if s else (ONE, ZERO)
    s0 = minus(s0) if s < 0 else s0
    real, other = _sum_over_powers(p, t.rate, kappa, a)
    if kind == "cos":  # real part of e^{i\kappa x}(real + i other)
        along, across = (
            total(product(real, c0), minus(product(other, s0))),
            total(minus(product(real, s0)), minus(product(other, c0))),
        )
    else:
        along, across = (
            total(product(real, s0), product(other, c0)),
            total(product(real, c0), minus(product(other, s0))),
        )
    for fn, value in (("cos", along), ("sin", across)):
        found = wave(fn, a, half)
        if found is not None and value != ZERO:
            yield found[1], product(Int(found[0]), growth, value)


def _sum_over_powers(p: int, rate: Expr, kappa: Expr, x: Expr) -> tuple[Expr, Expr]:
    """``\\sum_k (-1)^{p-k} \\frac{p!}{k!} \\frac{x^k}{\\mu^{p-k+1}}`` as real and imaginary part"""
    size = total(_square(rate), _square(kappa))
    real, other = ZERO, ZERO
    for k in range(p + 1):
        if x == ZERO and k:
            continue
        m = p - k + 1
        c = Int((-1) ** (p - k) * factorial(p) // factorial(k))
        front = product(c, _power(x, k)) if k else c
        re, im = _conjugate_power(rate, kappa, m)
        real = total(real, quotient(product(front, re), _power(size, m)))
        other = total(other, quotient(product(front, im), _power(size, m)))
    return real, other


def _conjugate_power(a: Expr, b: Expr, m: int) -> tuple[Expr, Expr]:
    """``(a - ib)^m``"""
    real, other = ZERO, ZERO
    for j in range(m + 1):  # a^{m-j} (-ib)^j
        if a == ZERO and j < m:
            continue
        c = comb(m, j)
        value = product(Int(c), _power(a, m - j), _power(b, j))
        turn = j % 4
        if turn % 2 == 0:
            real = total(real, value if turn == 0 else minus(value))
        else:
            other = total(other, minus(value) if turn == 1 else value)
    return real, other


def _power(e: Expr, k: int) -> Expr:
    return ONE if k == 0 else e if k == 1 else Pow(e, Int(k))


def _square(e: Expr) -> Expr:
    return ZERO if e == ZERO else Pow(e, Int(2))


__all__ = ["Moments", "Piece", "read_pieces"]
