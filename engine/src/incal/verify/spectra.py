r"""Fourier transforms of functions with numbers for their letters (ADR-0022 §3).

A function is cut at the places where a step function, an absolute value or a case
changes. On each part it is a sum of *atoms*

.. math:: \frac{P(x)}{Q(x)}\, |x|^p e^{\lambda x - \alpha x^2}

with complex numbers. The transform of an atom is known here in closed form, in the sense of
generalized functions. With ``\mu = \lambda - i\omega``:

* ``\int_a^b x^n e^{\mu x}\,dx`` by the antiderivative. An end at infinity gives nothing for
  ``e^{\lambda x} \to 0``. For ``\lambda = i\beta`` it gives the impulse
  ``\pi i^n \delta^{(n)}(\omega - \beta)``: this is ``\mathcal{F}\{u(t)\} = \pi\delta(\omega) +
  \frac{1}{i\omega}``.
* ``\int_{-\infty}^\infty \frac{e^{i\beta x}}{(x-r)^m} e^{-i\omega x}\,dx`` by the residue at
  ``r``: ``2\pi i`` times it for ``\omega < \beta`` and ``\operatorname{Im} r > 0``, ``-2\pi i``
  times it for ``\omega > \beta`` and ``\operatorname{Im} r < 0``, and for a real ``r`` one half
  of both (the principal value, and the finite part for ``m > 1``).
* ``\int_{-\infty}^\infty x^n e^{\mu x - \alpha x^2}\,dx`` by ``M_0 = \sqrt{\frac{\pi}{\alpha}}
  e^{\mu^2/(4\alpha)}`` and ``2\alpha M_{n+1} = \mu M_n + nM_{n-1}``.
* ``\int_0^\infty x^p e^{\mu x}\,dx = \Gamma(p+1)(-\mu)^{-p-1}``.

Every other function that falls fast is integrated numerically. Nothing here comes from the
solver.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import pairwise
from math import comb, factorial
from typing import Any, Final

import mpmath

from incal.ir.nodes import (
    SIGNALS,
    Add,
    And,
    Apply,
    At,
    Bounds,
    Claim,
    Const,
    ConstKind,
    Derivative,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Integral,
    Le,
    Lt,
    Mul,
    Ne,
    Neg,
    Piecewise,
    Pow,
    Rat,
    Root,
    Sym,
    Transform,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.ir.transforms import family, forward_kind, is_inverse
from incal.verify.constants import UnsupportedError
from incal.verify.evaluate import mp_value
from incal.verify.intervals import UnsupportedError as NoDerivativeError
from incal.verify.intervals import derivative

DIGITS: Final = 40
TINY: Final = mpmath.mpf(10) ** -28
"""Numbers that are computed exactly and are smaller than this are 0."""
NEAR: Final = mpmath.mpf(10) ** -14
"""The distance from a place at which a limit is taken."""
MAX_ATOMS: Final = 400
MAX_POWER: Final = 24
MAX_ORDER: Final = 12
MAX_WINDOWS: Final = 40

type Mpf = Any
type Mpc = Any
type Env = Mapping[Sym, Mpc]

_RELATIONS: Final = (Lt, Le, Gt, Ge, Eq, Ne)
MAX_PLACES: Final = 512
"""for the integral of a product of two transforms"""
_STRUCTURE: Final = (Transform, Derivative, Integral, Bounds, At)


class NoValueError(UnsupportedError):
    """A place at which no case of a function in pieces holds"""


class GrowsError(UnsupportedError):
    """The function grows too fast for a transform."""


# -- generalized functions of one variable -------------------------------------------------------
@dataclass(frozen=True)
class Spike:
    """``c\\,\\delta^{(n)}(x - a)``"""

    at: Mpf
    order: int
    c: Mpc


@dataclass(frozen=True)
class Signal:
    """A function of a real variable, and impulses."""

    value: Callable[[Mpf], Mpc]
    spikes: tuple[Spike, ...] = ()
    breaks: Callable[[], tuple[Mpf, ...]] = tuple
    """The places where the function or one of its derivatives can jump."""
    exact: bool = True
    """The values are not from a quadrature."""

    def plus(self, other: Signal) -> Signal:
        return Signal(
            lambda p: self.value(p) + other.value(p),
            merged((*self.spikes, *other.spikes)),
            lambda: tuple(sorted({*self.breaks(), *other.breaks()})),
            self.exact and other.exact,
        )

    def times(self, other: Signal) -> Signal:
        spikes: list[Spike] = []
        if self.spikes and other.spikes:
            raise UnsupportedError("a product of impulses")
        for x in self.spikes:
            spikes += beside(x, other)
        for x in other.spikes:
            spikes += beside(x, self)
        return Signal(
            lambda p: self.value(p) * other.value(p),
            merged(spikes),
            lambda: tuple(sorted({*self.breaks(), *other.breaks()})),
            self.exact and other.exact,
        )

    def scaled(self, c: Mpc) -> Signal:
        return Signal(
            lambda p: c * self.value(p),
            tuple(replace(x, c=c * x.c) for x in self.spikes),
            self.breaks,
            self.exact,
        )

    def moved(self, k: Mpf, b: Mpf) -> Signal:
        """``f(kx + b)``"""
        spikes = [Spike((x.at - b) / k, x.order, x.c / (abs(k) * k**x.order)) for x in self.spikes]
        return Signal(
            lambda p: self.value(k * p + b),
            tuple(spikes),
            lambda: tuple(sorted((p - b) / k for p in self.breaks())),
            self.exact,
        )

    def slope(self, order: int) -> Signal:
        """The derivative, with an impulse at every jump."""
        if not self.exact:
            raise UnsupportedError("a derivative of a function without a formula")
        spikes = [replace(x, order=x.order + order) for x in self.spikes]
        for p in self.breaks():
            for j in range(order):
                above, below = (self._near(p, side, j) for side in (1, -1))
                if above is None or below is None:
                    raise UnsupportedError("a derivative at a place without a value")
                if abs(above - below) > mpmath.mpf(10) ** -9:
                    spikes.append(Spike(p, order - 1 - j, above - below))
        return Signal(
            lambda p: mpmath.diff(self.value, p, order, h=mpmath.mpf(10) ** -11),
            merged(spikes),
            self.breaks,
        )

    def _near(self, p: Mpf, side: int, order: int) -> Mpc | None:
        at = p + side * NEAR
        value = self.value(at)
        if abs(value) > mpmath.mpf(10) ** 9:
            return None
        return value if not order else mpmath.diff(self.value, at, order, h=NEAR / 1000)


def beside(x: Spike, g: Signal) -> list[Spike]:
    """``g(x)\\,\\delta^{(n)}(x - a) = \\sum_k (-1)^k \\binom{n}{k} g^{(k)}(a)
    \\delta^{(n-k)}(x - a)``"""
    above, below = g.value(x.at + NEAR), g.value(x.at - NEAR)
    if abs(above - below) > mpmath.mpf(10) ** -9 * max(1, abs(above)):
        raise UnsupportedError("an impulse at a jump or at a pole")
    if x.order and not g.exact:
        raise UnsupportedError("a derivative of a function without a formula")
    out = [replace(x, c=x.c * (above + below) / 2)]
    for k in range(1, x.order + 1):
        slope = mpmath.diff(g.value, x.at, k, h=mpmath.mpf(10) ** -11)
        out.append(Spike(x.at, x.order - k, (-1) ** k * comb(x.order, k) * slope * x.c))
    return out


def merged(spikes: Iterable[Spike]) -> tuple[Spike, ...]:
    """One impulse for each place and order, without zeros"""
    out: list[Spike] = []
    for x in spikes:
        for i, y in enumerate(out):
            if y.order == x.order and abs(y.at - x.at) < mpmath.mpf(10) ** -15:
                out[i] = replace(y, c=y.c + x.c)
                break
        else:
            out.append(x)
    return tuple(x for x in out if abs(x.c) > mpmath.mpf(10) ** -9)


# -- places at which the formula changes ---------------------------------------------------------
def switches(f: Expr, x: Sym) -> list[Expr]:
    """The functions at whose zeros ``f`` can change its formula"""
    out: list[Expr] = []
    half = Rat(1, 2)
    for _, n in f.walk():
        if isinstance(n, Apply) and n.fn in ("abs", "step", "sgn"):
            out.append(n.args[0])
        elif isinstance(n, Apply) and n.fn in ("rect", "tri"):
            u, edge = n.args[0], half if n.fn == "rect" else Int(1)
            out += [Add((u, edge)), Add((u, Neg(edge)))] + ([u] if n.fn == "tri" else [])
        elif (bar := _bar(n)) is not None:
            out.append(bar[0])
        elif isinstance(n, Piecewise):
            for _, c in n.pieces:
                for _, r in c.walk():
                    if isinstance(r, _RELATIONS):
                        out.append(Add((r.lhs, Neg(r.rhs))))
                    elif isinstance(r, Apply) and r.fn == "abs":
                        out.append(r.args[0])
    return [g for g in dict.fromkeys(out) if not g.free_of(x)]


def places(f: Expr, x: Sym, env: Env) -> tuple[Mpf, ...]:
    """Where ``f`` can change its formula, from left to right"""
    found: list[Mpf] = []
    left = switches(f, x)
    while left:
        g = left.pop(0)
        inner = [n for _, n in g.walk() if isinstance(n, Apply) and n.fn == "abs"]
        if inner and not inner[0].free_of(x):  # |x| - 1: once for each sign
            u = inner[0]
            left += [_put(g, u, u.args[0]), _put(g, u, Neg(u.args[0]))]
            continue
        found += _zeros(g, x, env)
    out: list[Mpf] = []
    for p in sorted(found):
        if not out or p - out[-1] > mpmath.mpf(10) ** -20:
            out.append(p)
    return tuple(out)


def _put(e: Expr, old: Expr, new: Expr) -> Expr:
    if e == old:
        return new
    children = e.children()
    return e.rebuild(tuple(_put(c, old, new) for c in children)) if children else e


def _zeros(g: Expr, x: Sym, env: Env) -> list[Mpf]:
    values = [mp_value(g, {**env, x: mpmath.mpf(k)}) for k in (0, 1, 2, 5, -3)]
    if any(v is None or abs(mpmath.im(v)) > TINY for v in values):
        raise UnsupportedError("a place that is not known")
    a, b, c, d, left = (mpmath.re(v) for v in values)
    if abs(left - 10 * a + 15 * b - 6 * c) > TINY:  # not a polynomial of degree 2
        raise UnsupportedError("a place that is not known")
    if abs(c - 2 * b + a) < TINY and abs(d - 5 * b + 4 * a) < TINY:
        return [] if abs(b - a) < TINY else [-a / (b - a)]
    second = (c - 2 * b + a) / 2
    first = b - a - second
    if abs(a + 5 * first + 25 * second - d) > TINY:
        raise UnsupportedError("a place that is not known")
    inside = first**2 - 4 * second * a
    if inside < 0:
        return []
    return [(-first + s * mpmath.sqrt(inside)) / (2 * second) for s in (-1, 1)]


def _bar(n: Expr) -> tuple[Expr, int] | None:
    """``u`` and 3 for ``(u^2)^{3/2} = |u|^3``"""
    if isinstance(n, Root):
        base, below = n.radicand, rational_value(n.index)
        exp = None if not below else 1 / below
    elif isinstance(n, Pow):
        base, exp = n.base, rational_value(n.exp)
    else:
        return None
    if exp is None or exp.denominator == 1 or not isinstance(base, Pow):
        return None
    inner = rational_value(base.exp)
    if inner is None or inner.denominator != 1 or inner % 2 or (inner * exp).denominator != 1:
        return None
    return base.base, int(inner * exp)


def opened(f: Expr, at: Env) -> Expr:
    """The formula of ``f`` near ``at``, without cases"""
    bar = _bar(f)
    if bar is not None and bar[0].free_symbols():
        u, k = bar
        return Pow(opened(Apply("abs", (u,)), at), Int(k))
    if isinstance(f, Piecewise):
        for value, c in f.pieces:
            if _is_true(c, at):
                return opened(value, at)
        raise NoValueError("a function without a value")
    if isinstance(f, Apply) and f.fn in ("abs", "step", "sgn", "rect", "tri"):
        v = mp_value(f.args[0], at)
        if v is None or v == 0:
            raise UnsupportedError("a sign that is not known")
        size = mpmath.re(v)
        if f.fn == "step":
            return Int(int(size > 0))
        if f.fn == "sgn":
            return Int(1 if size > 0 else -1)
        if f.fn == "rect":
            return Int(int(2 * abs(size) < 1))
        u = opened(f.args[0], at)
        u = u if size > 0 else Neg(u)
        if f.fn == "abs":
            return u
        return Add((Int(1), Neg(u))) if abs(size) < 1 else Int(0)
    children = f.children()
    return f.rebuild(tuple(opened(c, at) for c in children)) if children else f


def _is_true(c: Expr, at: Env) -> bool:
    if isinstance(c, Claim) and c.kind == "otherwise":
        return True
    if isinstance(c, And):
        return all(_is_true(i, at) for i in c.items)
    if c.children() and not isinstance(c, _RELATIONS):  # or
        return any(_is_true(i, at) for i in c.children())
    if not isinstance(c, _RELATIONS):
        raise UnsupportedError("a condition of this form")
    a, b = mp_value(c.lhs, at), mp_value(c.rhs, at)
    if a is None or b is None or abs(mpmath.im(a - b)) > TINY:
        raise UnsupportedError("a condition without a value")
    d = mpmath.re(a - b)
    if isinstance(c, (Eq, Ne)):
        return bool((abs(d) < TINY) == isinstance(c, Eq))
    return bool(d < 0 if isinstance(c, (Lt, Le)) else d > 0)


# -- atoms ---------------------------------------------------------------------------------------
@dataclass(frozen=True)
class Atom:
    """``\\frac{P(x)}{Q(x)} |x|^p e^{\\lambda x - \\alpha x^2}``"""

    top: tuple[Mpc, ...]
    """The lowest power first"""
    below: tuple[tuple[tuple[Mpc, ...], int], ...] = ()
    rate: Mpc = 0
    bend: Mpc = 0
    power: Fraction = Fraction(0)

    @property
    def is_polynomial(self) -> bool:
        return not self.below and self.rate == 0 and self.bend == 0 and not self.power


def _shortened(p: Sequence[Mpc]) -> tuple[Mpc, ...]:
    out = list(p)
    while out and abs(out[-1]) < TINY:
        out.pop()
    return tuple(out)


def _product(a: Sequence[Mpc], b: Sequence[Mpc]) -> tuple[Mpc, ...]:
    if not a or not b:
        return ()
    out = [mpmath.mpc(0)] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i + j] += u * v
    return tuple(out)


def _sum(a: Sequence[Mpc], b: Sequence[Mpc]) -> tuple[Mpc, ...]:
    size = max(len(a), len(b))
    pad = [[*p, *[mpmath.mpc(0)] * (size - len(p))] for p in (a, b)]
    return _shortened([u + v for u, v in zip(*pad, strict=True)])


@dataclass
class Reader:
    """Reads a formula without cases as a sum of atoms, for ``x`` in an interval."""

    x: Sym
    env: Env
    inside: Mpf = 1
    """A number in the interval"""

    def read(self, e: Expr) -> list[Atom]:
        if e.free_of(self.x):
            v = mp_value(e, self.env)
            if v is None or mpmath.isinf(v):
                raise UnsupportedError("a number without a value")
            return [Atom((v,))] if v != 0 else []
        if e == self.x:
            return [Atom((mpmath.mpf(0), mpmath.mpf(1)))]
        if isinstance(e, Neg):
            return [replace(a, top=tuple(-c for c in a.top)) for a in self.read(e.arg)]
        if isinstance(e, Add):
            return self.joined([a for t in e.terms for a in self.read(t)])
        if isinstance(e, Mul):
            if any(rational_value(f) == 0 for f in e.factors):
                return []
            out = [Atom((mpmath.mpf(1),))]
            for f in e.factors:
                out = self.times(out, self.read(f))
            return out
        if isinstance(e, Frac):
            return self.times(self.read(e.num), self._one_over(e.den))
        if isinstance(e, Pow):
            return self._power(e.base, e.exp)
        if isinstance(e, Root):
            return self._power(e.radicand, Frac(Int(1), e.index))
        if isinstance(e, Apply):
            return self._apply(e)
        raise UnsupportedError(type(e).__name__)

    @staticmethod
    def joined(atoms: Iterable[Atom]) -> list[Atom]:
        """One atom for the polynomials with the same other factors"""
        out: dict[Any, Atom] = {}
        for a in atoms:
            key = (a.below, a.rate, a.bend, a.power)
            old = out.get(key)
            out[key] = a if old is None else replace(old, top=_sum(old.top, a.top))
        if len(out) > MAX_ATOMS:
            raise UnsupportedError("too many terms")
        return [a for a in out.values() if a.top]

    def times(self, left: Sequence[Atom], right: Sequence[Atom]) -> list[Atom]:
        return self.joined(
            Atom(
                _product(a.top, b.top),
                (*a.below, *b.below),
                a.rate + b.rate,
                a.bend + b.bend,
                a.power + b.power,
            )
            for a in left
            for b in right
        )

    def _one_over(self, e: Expr) -> list[Atom]:
        """``1/e``, with the factors that ``e`` is written with"""
        if isinstance(e, Mul):
            out = [Atom((mpmath.mpf(1),))]
            for f in e.factors:
                out = self.times(out, self._one_over(f))
            return out
        if isinstance(e, Pow) and not e.base.free_of(self.x) and e.exp.free_of(self.x):
            n = rational_value(e.exp)
            if n is not None and n.denominator == 1 and 0 < n <= MAX_POWER:
                out = [Atom((mpmath.mpf(1),))]
                for _ in range(int(n)):
                    out = self.times(out, self._one_over(e.base))
                return out
        return self.reciprocal(self.read(e))

    def reciprocal(self, atoms: list[Atom]) -> list[Atom]:
        if not atoms:
            raise UnsupportedError("a division by 0")
        one = (mpmath.mpf(1),)
        if len(atoms) == 1:
            (a,) = atoms
            top = one
            for p, n in a.below:
                for _ in range(n):
                    top = _product(top, p)
            below = () if len(a.top) == 1 else ((a.top, 1),)
            if len(a.top) == 1:
                top = tuple(c / a.top[0] for c in top)
            return [Atom(top, below, -a.rate, -a.bend, -a.power)]
        if all(a.is_polynomial for a in atoms):
            whole: tuple[Mpc, ...] = ()
            for a in atoms:
                whole = _sum(whole, a.top)
            return self.reciprocal([Atom(whole)])
        raise UnsupportedError("a denominator of this form")

    def _power(self, base: Expr, exp: Expr) -> list[Atom]:
        if base.free_of(self.x):
            value = mp_value(base, self.env)
            if value is None or mpmath.im(value) or mpmath.re(value) <= 0:
                raise UnsupportedError("a power of this number")
            return self._exponential(self.polynomial(exp), mpmath.log(value))
        q = rational_value(exp)
        if q is None:
            raise UnsupportedError("a power with a letter")
        inner = self.read(base)
        if q.denominator == 1:
            if abs(q) > MAX_POWER:
                raise UnsupportedError("a high power")
            factor = inner if q > 0 else self.reciprocal(inner)
            out = [Atom((mpmath.mpf(1),))]
            for _ in range(abs(int(q))):
                out = self.times(out, factor)
            return out
        return [self._broken_power(inner, q)]

    def _broken_power(self, inner: list[Atom], q: Fraction) -> Atom:
        """``\\sqrt{x}``, ``(3e^{-x})^{1/2}``: powers of one term that is positive"""
        if len(inner) != 1 or inner[0].below:
            raise UnsupportedError("a root of a sum")
        (a,) = inner
        used = [i for i, c in enumerate(a.top) if abs(c) > TINY]
        if len(used) != 1:
            raise UnsupportedError("a root of a sum")
        n, c = used[0], a.top[used[0]]
        size = c * self.inside**n
        if abs(mpmath.im(size)) > TINY or mpmath.re(size) < 0 or a.bend or mpmath.im(a.rate):
            raise UnsupportedError("a root of a negative number")
        return Atom(
            (abs(c) ** (mpmath.mpf(q.numerator) / q.denominator),),
            (),
            a.rate * q.numerator / q.denominator,
            0,
            (a.power + n) * q,
        )

    def polynomial(self, u: Expr) -> tuple[Mpc, ...]:
        whole: tuple[Mpc, ...] = ()
        for a in self.read(u):
            if not a.is_polynomial:
                raise UnsupportedError("not a polynomial")
            whole = _sum(whole, a.top)
        return whole

    def _exponential(self, u: tuple[Mpc, ...], k: Mpc) -> list[Atom]:
        """``e^{ku}`` for ``u = u_0 + u_1x + u_2x^2``"""
        if len(u) > 3:
            raise UnsupportedError("an exponent of a high degree")
        filled: list[Mpc] = [*u, *[mpmath.mpf(0)] * (3 - len(u))]
        a, b, c = filled
        return [Atom((mpmath.exp(k * a),), (), k * b, -k * c)]

    def _apply(self, e: Apply) -> list[Atom]:
        one, i = mpmath.mpf(1), mpmath.mpc(0, 1)
        if e.fn == "exp":
            return self._exponential(self.polynomial(e.args[0]), one)
        ways = {
            "cos": ((i, one / 2), (-i, one / 2)),
            "sin": ((i, one / (2 * i)), (-i, -one / (2 * i))),
            "cosh": ((one, one / 2), (-one, one / 2)),
            "sinh": ((one, one / 2), (-one, -one / 2)),
        }
        if e.fn in ways:
            u = self.polynomial(e.args[0])
            return self.joined(
                replace(a, top=tuple(c * front for c in a.top))
                for k, front in ways[e.fn]
                for a in self._exponential(u, k)
            )
        if e.fn == "sinc":
            angle = Mul((Const(ConstKind.PI), e.args[0]))
            return self.read(Frac(Apply("sin", (angle,)), angle))
        raise UnsupportedError(f"the function {e.fn}")


# -- transforms of atoms -------------------------------------------------------------------------
def _near_zero(v: Mpc) -> bool:
    return bool(abs(v) < mpmath.mpf(10) ** -20)


def _has_end(low: Mpf, high: Mpf) -> tuple[bool, bool]:
    return bool(mpmath.isfinite(low)), bool(mpmath.isfinite(high))


def of_atom(a: Atom, low: Mpf, high: Mpf) -> Signal:
    """``\\int_{low}^{high} a(x) e^{-i\\omega x}\\,dx`` as a function of ``\\omega``"""
    ends = _has_end(low, high)
    if a.bend:
        return _bell(a, low, high)
    if (not ends[1] and mpmath.re(a.rate) > TINY) or (not ends[0] and mpmath.re(a.rate) < -TINY):
        raise GrowsError("the function grows like an exponential function")
    if a.power:
        return _broken(a, low, high)
    if a.below:
        if any(ends) or not _near_zero(mpmath.re(a.rate)):
            raise UnsupportedError("a rational function on a part of the line")
        return _rational(a)
    return _polynomial(a, low, high)


def _polynomial(a: Atom, low: Mpf, high: Mpf) -> Signal:
    from_low, from_high = _has_end(low, high)

    def value(w: Mpf) -> Mpc:
        mu = a.rate - mpmath.mpc(0, 1) * w
        if not mu and not (from_low and from_high):
            raise UnsupportedError("no value at a place")
        out = mpmath.mpc(0)
        if from_low and from_high and abs(mu) * max(1, abs(low), abs(high)) < NEARLY:
            return _slow(a.top, mu, high) - _slow(a.top, mu, low)
        for end, there, sign in ((high, from_high, 1), (low, from_low, -1)):
            if there:
                out += sign * mpmath.exp(mu * end) * _primitive(a.top, mu, end)
        return out

    spikes: list[Spike] = []
    if _near_zero(mpmath.re(a.rate)):
        open_ends = (not from_low) + (not from_high)
        for n, c in enumerate(a.top):
            if open_ends and abs(c) > TINY:
                size = open_ends * mpmath.pi * mpmath.mpc(0, 1) ** n * c
                spikes.append(Spike(mpmath.im(a.rate), n, size))
    return Signal(value, tuple(spikes))


NEARLY: Final = mpmath.mpf(10) ** -4


def _slow(top: Sequence[Mpc], mu: Mpc, x: Mpf) -> Mpc:
    """The integral of ``P(x)e^{\\mu x}`` from 0 for a very small ``\\mu``, such as what is
    left of ``2\\pi\\cdot\\frac1\\pi - 2``: the first terms of the series, without a division
    by ``\\mu``"""
    out = mpmath.mpc(0)
    for k in range(12):  # (10^{-4})^{12} is below the last digit
        rows = (c * x ** (n + k + 1) / (n + k + 1) for n, c in enumerate(top))
        out += mu**k / factorial(k) * mpmath.fsum(rows)
    return out


def _primitive(top: Sequence[Mpc], mu: Mpc, x: Mpf) -> Mpc:
    """``p(x)`` for the antiderivative ``p(x)e^{\\mu x}`` of ``P(x)e^{\\mu x}``"""
    out = mpmath.mpc(0)
    if not mu:
        return sum((c * x ** (n + 1) / (n + 1) for n, c in enumerate(top)), out)
    for n, c in enumerate(top):
        term = mpmath.mpc(0)
        for k in range(n + 1):
            term += (
                (-1) ** (n - k) * mpmath.mpf(factorial(n)) / factorial(k) * x**k / mu ** (n - k + 1)
            )
        out += c * term
    return out


def _broken(a: Atom, low: Mpf, high: Mpf) -> Signal:
    """``|x|^p e^{\\lambda x}`` from 0 on, or up to 0"""
    from_low, from_high = _has_end(low, high)
    if a.below or from_low == from_high or abs(low if from_low else high) > TINY:
        raise UnsupportedError("a root on a part of the line")
    side = 1 if from_low else -1

    def value(w: Mpf) -> Mpc:
        mu = side * (mpmath.mpc(0, 1) * w - a.rate)
        out = mpmath.mpc(0)
        for n, c in enumerate(a.top):
            q = a.power + n
            p = mpmath.mpf(q.numerator) / q.denominator
            out += c * side**n * mpmath.gamma(p + 1) * mu ** (-p - 1)
        return out

    if a.power <= -1 or a.power.denominator == 1:
        raise UnsupportedError("a power that has no integral at 0")
    return Signal(value, (), lambda: (mpmath.im(a.rate),) if _near_zero(a.rate.real) else ())


def _bell(a: Atom, low: Mpf, high: Mpf) -> Signal:
    if a.below or a.power:
        raise UnsupportedError("a bell curve with a denominator")
    if mpmath.re(a.bend) < -TINY:
        raise GrowsError("the function grows faster than every exponential function")
    if _near_zero(mpmath.re(a.bend)) and not _near_zero(mpmath.re(a.rate)):
        raise GrowsError("the function grows like an exponential function")
    root = mpmath.sqrt(a.bend)
    ends = _has_end(low, high)

    def value(w: Mpf) -> Mpc:
        mu = a.rate - mpmath.mpc(0, 1) * w
        sides = [
            mpmath.erf(root * x - mu / (2 * root)) if there else side
            for x, there, side in ((high, ends[1], 1), (low, ends[0], -1))
        ]
        front = mpmath.sqrt(mpmath.pi) / (2 * root) * mpmath.exp(mu**2 / (4 * a.bend))
        moments = [front * (sides[0] - sides[1])]
        for n in range(len(a.top) - 1):
            edge = mpmath.mpc(0)
            for x, there, sign in ((high, ends[1], 1), (low, ends[0], -1)):
                if there:
                    edge += sign * x**n * mpmath.exp(mu * x - a.bend * x**2)
            last = n * moments[n - 1] if n else 0
            moments.append((mu * moments[n] + last - edge) / (2 * a.bend))
        return mpmath.fsum(c * m for c, m in zip(a.top, moments, strict=True))

    if _near_zero(mpmath.re(a.bend)) and len(a.top) > 1:
        raise UnsupportedError("a wave of this kind")
    return Signal(value)


# rational functions
def _roots(a: Atom) -> list[tuple[Mpc, int]]:
    """The zeros of the denominator, each with its order"""
    found: list[tuple[Mpc, int]] = []
    for p, n in a.below:
        found += [(r, n * m) for r, m in _zeros_of(p)]
    groups: list[list[tuple[Mpc, int]]] = []
    for r, n in found:
        for g in groups:
            if abs(g[0][0] - r) < mpmath.mpf(10) ** -9 * max(1, abs(r)):
                g.append((r, n))
                break
        else:
            groups.append([(r, n)])
    out = []
    for g in groups:
        middle = mpmath.fsum(r for r, _ in g) / len(g)
        if abs(mpmath.im(middle)) < mpmath.mpf(10) ** -20:
            middle = mpmath.mpc(mpmath.re(middle), 0)
        out.append((middle, sum(n for _, n in g)))
    return out


def _zeros_of(p: tuple[Mpc, ...]) -> list[tuple[Mpc, int]]:
    """The zeros of a polynomial with their orders: ``p/\\gcd(p, p')`` has them all once"""
    out: list[tuple[Mpc, int]] = []
    level = 1
    while len(p) > 1:
        slope = tuple(n * c for n, c in enumerate(p) if n)
        common = _gcd(p, slope)
        once = _whole_part(p, common)
        for r in _simple_zeros(once):
            for i, (z, _) in enumerate(out):
                if abs(z - r) < mpmath.mpf(10) ** -9 * max(1, abs(r)):
                    out[i] = (z, level)
                    break
            else:
                out.append((r, level))
        p, level = common, level + 1
    return out


def _simple_zeros(p: tuple[Mpc, ...]) -> list[Mpc]:
    if len(p) == 2:
        return [-p[0] / p[1]]
    with mpmath.workdps(2 * DIGITS):
        try:
            return list(mpmath.polyroots(list(reversed(p)), maxsteps=400, extraprec=400))
        except mpmath.libmp.libhyper.NoConvergence:
            raise UnsupportedError("the zeros of a denominator") from None


def _gcd(a: tuple[Mpc, ...], b: tuple[Mpc, ...]) -> tuple[Mpc, ...]:
    """The common divisor of two polynomials with numbers of many digits"""
    limit = mpmath.mpf(10) ** -20
    while b:
        top = max(abs(c) for c in b)
        b = tuple(c / top for c in b)
        rest = list(a)
        while len(rest) >= len(b):
            c = rest[-1] / b[-1]
            for j, v in enumerate(b):
                rest[len(rest) - len(b) + j] -= c * v
            rest.pop()
        size = max(abs(c) for c in a)
        while rest and abs(rest[-1]) < limit * size:
            rest.pop()
        a, b = b, tuple(rest)
    return a


def _taylor(p: Sequence[Mpc], at: Mpc, size: int) -> list[Mpc]:
    """The first coefficients of ``p`` in powers of ``x - at``"""
    return [
        mpmath.fsum(comb(n, k) * c * at ** (n - k) for n, c in enumerate(p) if n >= k)
        for k in range(size)
    ]


def _divided(a: Sequence[Mpc], b: Sequence[Mpc]) -> list[Mpc]:
    """The first coefficients of the quotient of two power series"""
    out: list[Mpc] = []
    for n in range(len(a)):
        rest = a[n] - mpmath.fsum(out[k] * b[n - k] for k in range(n) if n - k < len(b))
        out.append(rest / b[0])
    return out


def _whole_part(top: Sequence[Mpc], below: Sequence[Mpc]) -> tuple[Mpc, ...]:
    """The polynomial in ``P/Q``"""
    rest, out = list(top), [mpmath.mpc(0)] * max(len(top) - len(below) + 1, 0)
    for k in range(len(out) - 1, -1, -1):
        c = rest[k + len(below) - 1] / below[-1]
        out[k] = c
        for j, b in enumerate(below):
            rest[k + j] -= c * b
    return _shortened(out)


def _rational(a: Atom) -> Signal:
    roots = _roots(a)
    below: tuple[Mpc, ...] = (mpmath.mpc(1),)
    for p, n in a.below:
        for _ in range(n):
            below = _product(below, p)
    front = below[-1]
    parts: list[tuple[Mpc, int, Mpc]] = []  # c/(x - r)^m
    for r, m in roots:
        others: tuple[Mpc, ...] = (front,)
        for z, n in roots:
            if z != r:
                for _ in range(n):
                    others = _product(others, (-z, mpmath.mpc(1)))
        series = _divided(_taylor(a.top, r, m), _taylor(others, r, m))
        parts += [(r, m - k, c) for k, c in enumerate(series)]
    beta = mpmath.im(a.rate)

    def value(w: Mpf) -> Mpc:
        v = w - beta
        out = mpmath.mpc(0)
        i = mpmath.mpc(0, 1)
        for r, m, c in parts:
            height = mpmath.im(r)
            if height > 0:
                turns = 2 if v < 0 else 0
            elif height < 0:
                turns = -2 if v > 0 else 0
            else:
                turns = 1 if v < 0 else -1
            if turns:
                residue = c * (-i * v) ** (m - 1) / factorial(m - 1) * mpmath.exp(-i * v * r)
                out += turns * mpmath.pi * i * residue
        return out

    whole = _whole_part(a.top, below)
    out = Signal(value, (), lambda: (beta,))
    if whole:
        out = out.plus(_polynomial(Atom(whole, (), a.rate), mpmath.ninf, mpmath.inf))
    return out


# -- any function --------------------------------------------------------------------------------
def _by_area(f: Expr, x: Sym, env: Env, cuts: Sequence[Mpf]) -> Signal:
    """``\\int f(x)e^{-i\\omega x}\\,dx`` for a function that falls fast"""

    heights: dict[Mpf, Mpc] = {}  # the places are the same for every ω

    def height(p: Mpf) -> Mpc:
        v = heights.get(p)
        if v is None:
            v = mp_value(f, {**env, x: p})
            if v is None:
                raise UnsupportedError("a function without a value")
            heights[p] = v
        return v

    window = max([mpmath.mpf(4), *(abs(c) + 1 for c in cuts)])
    for _ in range(MAX_WINDOWS):
        far = [height(s * window * k) for s in (-1, 1) for k in (1, mpmath.mpf(5) / 4, 2)]
        if all(abs(v) < mpmath.mpf(10) ** -24 for v in far):
            break
        window *= mpmath.mpf(5) / 4
    else:
        raise UnsupportedError("a function that does not fall fast enough")
    if window > 400:
        raise UnsupportedError("a function that does not fall fast enough")
    grid = sorted({-window, mpmath.mpf(0), window, *cuts, *_grid(window)})
    known: dict[int, list[tuple[Mpf, Mpc]]] = {}

    def places(level: int) -> list[tuple[Mpf, Mpc]]:
        """Every 1/8, then the places in between, then those in between all of these"""
        if level not in known:
            width = mpmath.mpf(1) / 2 ** (3 + max(level - 1, 0))
            first = width / 2 if level else mpmath.mpf(0)
            count = int(window / width)
            at = [first + k * width for k in range(-count - 1, count + 1)]
            known[level] = [(p, height(p)) for p in at]
        return known[level]

    def smooth(w: Mpf) -> Mpc | None:
        """The trapezoidal rule, which is very good for a smooth function on the whole
        line; the same sum in between is the control"""
        if cuts:
            return None

        def rows(level: int) -> Mpc:
            return mpmath.fsum(h * mpmath.expj(-w * p) for p, h in places(level))

        width = mpmath.mpf(1) / 8
        so_far = rows(0)
        for level in range(1, 5):
            between = rows(level)
            if abs(so_far - between) * width < mpmath.mpf(10) ** -15:
                return (so_far + between) * width / 2
            so_far += between
            width /= 2
        return None

    def value(w: Mpf) -> Mpc:
        found = smooth(w)
        if found is not None:
            return found
        with mpmath.workdps(28):
            area, error = mpmath.quad(
                lambda p: height(p) * mpmath.exp(-mpmath.mpc(0, 1) * w * p), grid, error=True
            )
        if error > mpmath.mpf(10) ** -13:
            raise UnsupportedError("an integral that is not known well enough")
        return area

    return Signal(value, exact=False)


def meaning(f: Expr, x: Sym, env: Env) -> str:
    """Why ``\\int f(x)e^{-i\\omega x}\\,dx`` has no value: ``"poles"``, ``"far"`` for a
    function that does not fall to 0, or ``""`` when it has one"""
    if any(isinstance(n, Apply) and n.fn == "impulse" for _, n in f.walk()):
        f = _without_spikes(f)
        if f == Int(0):
            return ""

    def height(p: Mpf) -> Mpf:
        v = mp_value(f, {**env, x: p})
        return mpmath.mpf(0) if v is None else abs(v)

    near = mpmath.mpf(10) ** -10
    for p in (mpmath.mpf(0), *_poles(f, x, env)):
        if any(near * height(p + s * near) > mpmath.mpf(10) ** -4 for s in (-1, 1)):
            return "poles"
    far = [s * mpmath.mpf(10) ** 6 * (1 + mpmath.mpf(k) / 7) for s in (-1, 1) for k in range(12)]
    return "far" if any(height(p) > mpmath.mpf("0.02") for p in far) else ""


def _poles(f: Expr, x: Sym, env: Env) -> list[Mpf]:
    out: list[Mpf] = []
    for _, n in f.walk():
        if not isinstance(n, Frac) or n.den.free_of(x):
            continue
        try:
            atoms = Reader(x, env, mpmath.mpf("0.713")).read(Frac(Int(1), n.den))
            roots = [r for a in atoms for r, _ in _roots(a)]
        except UnsupportedError:
            continue
        out += [mpmath.re(r) for r in roots if abs(mpmath.im(r)) < TINY]
    return out


def _grid(window: Mpf) -> list[Mpf]:
    size = 1 + int(window / 3)
    return [s * window * k / size for s in (-1, 1) for k in range(1, size)]


def spectrum(f: Expr, x: Sym, env: Env) -> Signal:
    """``\\int_{-\\infty}^\\infty f(x)e^{-i\\omega x}\\,dx`` as a function of ``\\omega``"""
    if isinstance(f, Neg):
        return spectrum(f.arg, x, env).scaled(-1)
    if isinstance(f, Derivative) and f.var == x:
        order = f.order
        front = Signal(lambda w: (mpmath.mpc(0, 1) * w) ** order)
        return spectrum(f.expr, x, env).times(front)
    running = _running(f, x)
    if running is not None:
        half = Signal(
            lambda w: 1 / mpmath.mpc(0, w),
            (Spike(mpmath.mpf(0), 0, mpmath.pi),),
            lambda: (mpmath.mpf(0),),
        )
        return spectrum(running, x, env).times(half)
    pair = convolved(f, x)
    if pair is not None:
        return spectrum(pair[0], x, env).times(spectrum(pair[1], x, env))
    if isinstance(f, Add) and any(isinstance(n, (*_STRUCTURE,)) for _, n in f.walk()):
        out = spectrum(f.terms[0], x, env)
        for t in f.terms[1:]:
            out = out.plus(spectrum(t, x, env))
        return out
    if isinstance(f, (Mul, Frac)) and any(isinstance(n, _STRUCTURE) for _, n in f.walk()):
        front_part, rest = _with_constant(f, x)
        if front_part is not None and rest != f:
            c = mp_value(front_part, env)
            if c is None:
                raise UnsupportedError("a number without a value")
            return spectrum(rest, x, env).scaled(c)
        return spectrum(_worked_out(f, x), x, env)
    spiky = [n for _, n in f.walk() if isinstance(n, Apply) and n.fn == "impulse"]
    out = Signal(lambda _: mpmath.mpc(0))
    if spiky:
        for s in signal(f, x, env).spikes:
            out = out.plus(_of_spike(s))
        f = _without_spikes(f)
    return out.plus(_regular(f, x, env)) if f != Int(0) else out


def _of_spike(s: Spike) -> Signal:
    """``(i\\omega)^n e^{-i\\omega a}``"""
    i = mpmath.mpc(0, 1)
    return Signal(lambda w: s.c * (i * w) ** s.order * mpmath.exp(-i * w * s.at))


def _without_spikes(f: Expr) -> Expr:
    if isinstance(f, Apply) and f.fn == "impulse":
        return Int(0)
    if isinstance(f, Mul):
        return Int(0) if any(_without_spikes(c) == Int(0) for c in f.factors) else f
    if isinstance(f, Neg):
        inner = _without_spikes(f.arg)
        return inner if inner == Int(0) else Neg(inner)
    if isinstance(f, Frac):
        inner = _without_spikes(f.num)
        return inner if inner == Int(0) else Frac(inner, f.den)
    if isinstance(f, Add):
        kept = [c for c in map(_without_spikes, f.terms) if c != Int(0)]
        return Add(tuple(kept)) if len(kept) > 1 else (kept[0] if kept else Int(0))
    return f


def _with_constant(f: Expr, x: Sym) -> tuple[Expr | None, Expr]:
    """``c`` and ``g`` for ``f = c g``"""
    if isinstance(f, Frac):
        if f.den.free_of(x):
            return Frac(Int(1), f.den), f.num
        return None, f
    assert isinstance(f, Mul)
    front = [c for c in f.factors if c.free_of(x)]
    rest = [c for c in f.factors if not c.free_of(x)]
    if not front:
        return None, f
    whole = rest[0] if len(rest) == 1 else Mul(tuple(rest))
    return front[0] if len(front) == 1 else Mul(tuple(front)), whole


def _worked_out(f: Expr, x: Sym) -> Expr:
    """``f`` with its derivatives carried out"""
    if isinstance(f, Derivative):
        if switches(f.expr, x) or any(
            isinstance(n, Apply) and n.fn == "impulse" for _, n in f.expr.walk()
        ):
            raise UnsupportedError("a derivative of a function with jumps")
        g = _worked_out(f.expr, x)
        try:
            for _ in range(f.order):
                g = derivative(g, f.var)
        except NoDerivativeError as why:
            raise UnsupportedError(str(why)) from None
        return g
    if isinstance(f, _STRUCTURE):
        raise UnsupportedError("a part of this kind")
    children = f.children()
    return f.rebuild(tuple(_worked_out(c, x) for c in children)) if children else f


def _running(f: Expr, x: Sym) -> Expr | None:
    """``g(x)`` for ``\\int_{-\\infty}^x g(v)\\,dv``, the convolution of ``g`` with ``u``"""
    if not isinstance(f, Integral) or f.lower is None or f.upper != x or f.var == x:
        return None
    if mp_value(f.lower, {}) != mpmath.ninf or x in free_letters(f.expr):
        return None
    return substitute(f.expr, {f.var: x})


def convolved(f: Expr, x: Sym) -> tuple[Expr, Expr] | None:
    """``a`` and ``b`` for ``\\int_{-\\infty}^\\infty a(v)b(x - v)\\,dv``"""
    if not isinstance(f, Integral) or f.lower is None or f.upper is None:
        return None
    ends = [mp_value(e, {}) for e in (f.lower, f.upper)]
    if ends != [mpmath.ninf, mpmath.inf] or f.var == x:
        return None
    inside = f.expr.factors if isinstance(f.expr, Mul) else (f.expr,)
    left = [e for e in inside if x not in free_letters(e)]
    right = [e for e in inside if x in free_letters(e)]
    if not left or not right:
        return None
    whole = right[0] if len(right) == 1 else Mul(tuple(right))
    moved = substitute(whole, {f.var: Int(0)})
    if not all(_is_moved(e, x, f.var) for e in right):
        return None
    first = left[0] if len(left) == 1 else Mul(tuple(left))
    return substitute(first, {f.var: x}), moved


def _is_moved(e: Expr, x: Sym, v: Sym) -> bool:
    """``e`` depends on ``x - v`` only"""
    if isinstance(e, Transform):
        return {x, v}.isdisjoint(free_letters(e.expr) - {e.var}) and _is_moved(e.target, x, v)
    moved = substitute(e, {v: Int(0)})
    return _same(substitute(moved, {x: Add((x, Neg(v)))}), e)


def _same(a: Expr, b: Expr) -> bool:
    """Equal at several places"""
    letters = sorted(free_letters(a) | free_letters(b), key=lambda s: s.name)
    seen = 0
    for k in range(1, 9):
        env = {
            s: mpmath.mpf((-1) ** (k + j) * (3 * k + 7 * j + 1)) / 5 for j, s in enumerate(letters)
        }
        u, v = mp_value(a, env), mp_value(b, env)
        if u is None or v is None:
            continue
        if abs(u - v) > mpmath.mpf(10) ** -10 * max(1, abs(u)):
            return False
        seen += 1
    return seen > 2


def _regular(f: Expr, x: Sym, env: Env) -> Signal:
    cuts = places(f, x, env)
    try:
        return _by_atoms(f, x, env, cuts)
    except GrowsError:
        raise
    except UnsupportedError:
        if isinstance(f, Add):  # 1/(x^2 + 9) has no short values on x > 0 only
            try:
                out = Signal(lambda _: mpmath.mpc(0))
                for t in f.terms:
                    out = out.plus(_regular(t, x, env))
            except UnsupportedError:
                pass
            else:
                return out
        return _by_area(f, x, env, cuts)


def _by_atoms(f: Expr, x: Sym, env: Env, cuts: tuple[Mpf, ...]) -> Signal:
    ends = [mpmath.ninf, *cuts, mpmath.inf]
    out = Signal(lambda _: mpmath.mpc(0))
    for low, high in pairwise(ends):
        middle = _between(low, high)
        formula = opened(f, {**env, x: middle}) if cuts or switches(f, x) else f
        for a in Reader(x, env, middle).read(formula):
            out = out.plus(of_atom(a, low, high))
    return out


def _between(low: Mpf, high: Mpf) -> Mpf:
    if mpmath.isfinite(low) and mpmath.isfinite(high):
        return low + (high - low) * mpmath.mpf("0.4871")
    if mpmath.isfinite(low):
        return low + mpmath.mpf("1.377")
    if mpmath.isfinite(high):
        return high - mpmath.mpf("1.377")
    return mpmath.mpf("0.713")


# -- expressions with transforms in them ---------------------------------------------------------
def front_and_rate(kind: str) -> tuple[Mpf, Mpf]:
    """``A`` and ``b`` for the kind ``A\\int f(x)e^{-ib\\omega x}\\,dx``; the inverse transforms
    have ``b < 0``."""
    way = forward_kind(kind)
    if family(kind) != "fourier":
        raise UnsupportedError("another transform")
    front, rate = {
        "fourier": (mpmath.mpf(1), mpmath.mpf(1)),
        "fourier_unitary": (1 / mpmath.sqrt(2 * mpmath.pi), mpmath.mpf(1)),
        "fourier_frequency": (mpmath.mpf(1), 2 * mpmath.pi),
    }[way]
    return (rate / (2 * mpmath.pi * front), -rate) if is_inverse(kind) else (front, rate)


def signal(e: Expr, x: Sym, env: Env) -> Signal:
    """The expression ``e`` as a generalized function of ``x``"""
    if not any(
        isinstance(n, _STRUCTURE) or (isinstance(n, Apply) and n.fn == "impulse")
        for _, n in e.walk()
    ):
        return Signal(lambda p: _number(e, {**env, x: p}), (), lambda: places(e, x, env))
    if isinstance(e, Neg):
        return signal(e.arg, x, env).scaled(-1)
    if isinstance(e, Add):
        out = signal(e.terms[0], x, env)
        for t in e.terms[1:]:
            out = out.plus(signal(t, x, env))
        return out
    if isinstance(e, Mul):
        out = signal(e.factors[0], x, env)
        for t in e.factors[1:]:
            out = out.times(signal(t, x, env))
        return out
    if isinstance(e, Frac):
        below = signal(e.den, x, env)
        if below.spikes:
            raise UnsupportedError("an impulse in a denominator")
        return signal(e.num, x, env).times(
            Signal(lambda p: 1 / below.value(p), (), below.breaks, below.exact)
        )
    if isinstance(e, Apply) and e.fn == "impulse":
        return _impulse(e, x, env)
    if isinstance(e, Transform):
        return _transform(e, x, env)
    if isinstance(e, Derivative) and e.var == x:
        return signal(e.expr, x, env).slope(e.order)
    if isinstance(e, Integral):
        pair = convolved(e, x)
        if pair is not None and any(isinstance(n, Transform) for _, n in e.walk()):
            return _smooth_area(*(signal(f, x, env) for f in pair))
    if isinstance(e, (Integral, Bounds, At)):
        return Signal(lambda p: _inside(e, {**env, x: p}))
    return _composed(e, x, env)


def _smooth_area(a: Signal, b: Signal) -> Signal:
    r"""``\int A(v)B(y-v)\,dv`` for two smooth functions, of which ``A`` falls like a bell
    curve: the trapezoidal rule, with twice as many places until nothing changes"""
    if a.spikes or b.spikes or a.breaks() or b.breaks():
        raise UnsupportedError("an integral of functions with jumps")
    known: dict[Mpf, Mpc] = {}

    def first(v: Mpf) -> Mpc:
        if v not in known:
            known[v] = a.value(v)
        return known[v]

    def reach() -> Mpf:
        top = max(abs(first(mpmath.mpf(k) / 8)) for k in range(-4, 5))
        for k in range(24):
            r = mpmath.mpf(2) ** (mpmath.mpf(k) / 2 - 2)
            if all(abs(first(c * r)) < mpmath.mpf(10) ** -17 * top for c in (-1.1, -1, 1, 1.1)):
                return r
        raise UnsupportedError("an integral of functions that fall slowly")

    def value(y: Mpf) -> Mpc:
        r = reach()
        count = 16
        total = mpmath.fsum(
            first(r * k / count) * b.value(y - r * k / count) for k in range(-count, count + 1)
        )
        while count <= MAX_PLACES:
            between = mpmath.fsum(
                first(v) * b.value(y - v)
                for v in (r * (2 * k + 1) / (2 * count) for k in range(-count, count))
            )
            if abs(total - between) * r / count < mpmath.mpf(10) ** -12:
                return (total + between) * r / (2 * count)
            total, count = total + between, 2 * count
        raise UnsupportedError("an integral that is not known well enough")

    return Signal(value, (), tuple, False)


def _number(e: Expr, env: Env) -> Mpc:
    v = mp_value(e, env)
    if v is None and isinstance(e, Piecewise) and not any(_is_true(c, env) for _, c in e.pieces):
        raise NoValueError("no case holds at a place")
    if v is None or mpmath.isinf(v):
        raise UnsupportedError("no value at a place")
    return v


def _composed(e: Expr, x: Sym, env: Env) -> Signal:
    """A function of parts that have no impulses"""
    children = e.children()
    parts = [signal(c, x, env) for c in children]
    if any(p.spikes for p in parts):
        raise UnsupportedError("an impulse inside a function")
    names = [Sym(f"~{k}") for k in range(len(parts))]
    outer = e.rebuild(tuple(names))
    return Signal(
        lambda p: _number(outer, {n: s.value(p) for n, s in zip(names, parts, strict=True)}),
        (),
        lambda: tuple(sorted({b for s in parts for b in s.breaks()})),
        all(p.exact for p in parts),
    )


def _line(u: Expr, x: Sym, env: Env) -> tuple[Mpf, Mpf]:
    """``k`` and ``b`` for ``u = kx + b``"""
    a, b, c, d = (_number(u, {**env, x: mpmath.mpf(k)}) for k in (0, 1, 3, -2))
    if (
        abs(c - 3 * b + 2 * a) > TINY
        or abs(d + 2 * b - 3 * a) > TINY
        or abs(mpmath.im(a)) + abs(mpmath.im(b)) > TINY
    ):
        raise UnsupportedError("not a linear function")
    return mpmath.re(b - a), mpmath.re(a)


def _impulse(e: Apply, x: Sym, env: Env) -> Signal:
    k, b = _line(e.args[0], x, env)
    order = rational_value(e.args[1]) if len(e.args) > 1 else Fraction(0)
    if order is None or order.denominator != 1 or not 0 <= order <= MAX_ORDER or not k:
        raise UnsupportedError("an impulse of this kind")
    n = int(order)
    return Signal(lambda _: mpmath.mpc(0), (Spike(-b / k, n, 1 / (abs(k) * k**n)),))


def _transform(e: Transform, x: Sym, env: Env) -> Signal:
    front, rate = front_and_rate(e.kind)
    if x in free_letters(e.expr) and x != e.var:
        raise UnsupportedError("a transform with a parameter")
    inner = {s: v for s, v in env.items() if s != e.var}
    whole = spectrum(e.expr, e.var, inner).scaled(front)
    k, b = _line(e.target, x, env)
    if not k:
        value = whole.value(rate * b)
        return Signal(lambda _: value, (), tuple, whole.exact)
    return whole.moved(rate * k, rate * b)


def _inside(e: Expr, env: Env) -> Mpc:
    """The value of an integral, of ``[F(x)]_a^b`` or of ``F(a)``"""
    if isinstance(e, At):
        return _number(e.expr, {**env, e.var: _number(e.point, env)})
    assert isinstance(e, (Integral, Bounds))
    if e.lower is None or e.upper is None:
        raise UnsupportedError("an integral without bounds")
    ends = [mp_value(b, env) for b in (e.lower, e.upper)]
    if any(b is None or mpmath.im(b) for b in ends):
        raise UnsupportedError("a bound without a value")
    low, high = (mpmath.re(b) for b in ends)
    own = {s: v for s, v in env.items() if s != e.var}
    if isinstance(e, Bounds):
        return _limit(e.expr, e.var, own, high) - _limit(e.expr, e.var, own, low)
    sign = 1
    if high < low:
        low, high, sign = high, low, -1
    cuts = [p for p in places(e.expr, e.var, own) if low < p < high]
    edges = [low, *cuts, high]
    out = mpmath.mpc(0)
    for a, b in pairwise(edges):
        middle = _between(a, b)
        formula = opened(e.expr, {**own, e.var: middle})
        try:
            for atom in Reader(e.var, own, middle).read(formula):
                part = of_atom(atom, a, b)
                if part.spikes:
                    raise GrowsError("an integral that does not exist")
                out += part.value(mpmath.mpf(0))
        except GrowsError:
            raise
        except UnsupportedError:
            out += _area(formula, e.var, own, a, b)
    return sign * out


def _area(f: Expr, x: Sym, env: Env, a: Mpf, b: Mpf) -> Mpc:
    if not (mpmath.isfinite(a) and mpmath.isfinite(b)):
        raise UnsupportedError("an integral without a formula")
    size = 1 + int((b - a) / 2)
    grid = [a + (b - a) * k / size for k in range(size + 1)]
    with mpmath.workdps(28):
        area, error = mpmath.quad(lambda p: _number(f, {**env, x: p}), grid, error=True)
    if error > mpmath.mpf(10) ** -13:
        raise UnsupportedError("an integral that is not known well enough")
    return area


def _limit(f: Expr, x: Sym, env: Env, at: Mpf) -> Mpc:
    """The value of ``f`` at a place or its limit at infinity"""
    if mpmath.isfinite(at):
        return _number(f, {**env, x: at})
    out = mpmath.mpc(0)
    for a in Reader(x, env, mpmath.sign(at)).read(f):
        falls = mpmath.re(a.rate) * mpmath.sign(at) < -TINY or mpmath.re(a.bend) > TINY
        if falls:
            continue
        if a.is_polynomial and len(a.top) == 1:
            out += a.top[0]
        else:
            raise GrowsError("a limit that does not exist")
    return out


__all__ = [
    "DIGITS",
    "SIGNALS",
    "Atom",
    "GrowsError",
    "NoValueError",
    "Reader",
    "Signal",
    "Spike",
    "convolved",
    "front_and_rate",
    "meaning",
    "opened",
    "places",
    "signal",
    "spectrum",
]
