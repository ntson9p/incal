r"""Checks of Fourier series and of the steps to them (ADR-0022 §3).

The *true* coefficients are computed here again, without anything of the solver. The
function is cut at its jumps and corners. On each part it is a sum of terms
``c\,x^p e^{\lambda x}\cos(\omega x)``, whose integrals with ``e^{-imwx}`` are known, so
every coefficient is a number with :data:`DIGITS` digits. Letters get two sets of values.

A statement of a solution is compared with these numbers:

* ``b_n = \frac{2(-1)^{n+1}}{n}`` for all ``n`` up to :data:`LAST`. Both sides are a sum of
  few quotients of polynomials times powers of roots of unity, and two such functions that
  agree at so many whole numbers are the same;
* ``f(x) = \frac{\pi}{2} - \frac{4}{\pi}\sum_{k=0}^{\infty} \dots``: the coefficient of every
  wave up to :data:`LAST` is read off the series;
* where the series is equal to the function: at the places inside, where the limits from
  both sides are the value of the function (theorem of Dirichlet and Jordan).
"""

from __future__ import annotations

import random
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from functools import cached_property
from itertools import pairwise
from math import factorial
from typing import Any, Final

import mpmath

from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import num
from incal.ir.fourier import COMPLEX, COSINE, FULL, SINE
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Claim,
    Const,
    ConstKind,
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
    Root,
    Sum,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.sequences import is_element
from incal.ir.subst import free_letters, substitute
from incal.verify.check import seed_for, verify_step
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.draws import Draws
from incal.verify.evaluate import mp_value
from incal.verify.transform_terms import Reader, Term

DIGITS: Final = 40
AGREE: Final = mpmath.mpf(10) ** -22
CLOSE: Final = mpmath.mpf(10) ** -10
"""The same for a limit that is only known from places next to it."""
LAST: Final = 60
"""The waves ``\\cos(mwx)`` and ``\\sin(mwx)`` up to this ``m`` are compared."""
LAST_BY_AREA: Final = 9
"""The same for functions whose integrals are computed by quadrature."""
AREAS: Final = 3
"""The number of values of ``n`` for a statement with an integral in it."""
DRAWS: Final = 2
MAX_DRAWS: Final = 200
SAMPLES: Final = 400
"""Places at which a change of sign is looked for."""

type Mpf = Any
type Point = dict[Sym, Fraction]

_ORDER: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)
_I: Final = Const(ConstKind.I)
_E: Final = Const(ConstKind.E)
_RELATIONS: Final = (Lt, Le, Gt, Ge, Eq, Ne)


class DiffersError(Exception):
    """A statement is wrong; the text says where."""


@dataclass(frozen=True)
class Part:
    """The function on ``low < x < high``."""

    low: Expr
    high: Expr
    f: Expr


@dataclass(frozen=True)
class Question:
    """The series of ``f`` on ``low < x < high``."""

    f: Expr
    x: Sym
    low: Expr
    high: Expr
    form: str = FULL
    parts: tuple[Part, ...] = ()
    """The formulas of a function in pieces, from left to right."""
    name: Expr | None = None
    """``f(x)`` when the function has a name."""
    conditions: tuple[Expr, ...] = ()
    """``L > 0``: what is known of the letters."""

    @property
    def is_half(self) -> bool:
        return self.form in (SINE, COSINE)


# -- the function as a list of smooth parts ------------------------------------------------
@dataclass(frozen=True)
class Cell:
    """``f`` between two places next to each other, without bars and cases."""

    f: Expr
    low: Mpf
    high: Mpf


def cells(f: Expr, x: Sym, low: Mpf, high: Mpf) -> list[Cell]:
    """The parts of ``f``; its letters are numbers already."""
    places = {low, high}
    for g in _switches(f, x):
        places |= {p for p in _zeros(g, x, low, high) if low < p < high}
    order = sorted(places)
    kept = [order[0]]
    for p in order[1:]:
        if p - kept[-1] > mpmath.mpf(10) ** -25:
            kept.append(p)
    out = []
    for a, b in pairwise(kept):
        middle = {x: a + (b - a) * mpmath.mpf("0.4871")}
        out.append(Cell(_opened(f, middle), a, b))
    return out


def _switches(f: Expr, x: Sym) -> list[Expr]:
    """The functions at whose zeros ``f`` can change its formula."""
    out: list[Expr] = []
    for _, n in f.walk():
        if isinstance(n, Apply) and n.fn in ("abs", "step"):
            out.append(n.args[0])
        elif isinstance(n, (Root, Pow)):
            base = n.radicand if isinstance(n, Root) else n.base
            if isinstance(base, Pow) and _has_root(n, x):  # \\sqrt{(x-1)^2}
                out.append(base.base)
        elif isinstance(n, Piecewise):
            for _, c in n.pieces:
                for _, r in c.walk():
                    if isinstance(r, _RELATIONS):
                        out.append(Add((r.lhs, Neg(r.rhs))))
    return [g for g in dict.fromkeys(out) if not g.free_of(x)]


def _zeros(g: Expr, x: Sym, low: Mpf, high: Mpf) -> list[Mpf]:
    def value(p: Mpf) -> Mpf:
        v = mp_value(g, {x: p})
        if v is None or mpmath.im(v):
            raise UnsupportedError("a function without a value")
        return mpmath.re(v)

    if not any(isinstance(n, (Apply, Piecewise)) and not n.free_of(x) for _, n in g.walk()):
        # 1 - |x| has the values of a line at 0, 1 and 2, so its form counts too
        a, b, c = (value(mpmath.mpf(k)) for k in (0, 1, 2))
        if abs(c - 2 * b + a) < mpmath.mpf(10) ** -30 and abs(b - a) > mpmath.mpf(10) ** -30:
            other = value(mpmath.mpf("-1.7"))
            if abs(other - a + (b - a) * mpmath.mpf("1.7")) < mpmath.mpf(10) ** -30:
                return [-a / (b - a)]
    step = (high - low) / SAMPLES
    grid = [low + step * k for k in range(SAMPLES + 1)]
    values = [value(p) for p in grid]
    out = [p for p, v in zip(grid, values, strict=True) if v == 0]
    for p, q, u, v in zip(grid, grid[1:], values, values[1:], strict=False):
        if u * v < 0:
            out.append(mpmath.findroot(value, (p, q), solver="ridder", tol=mpmath.mpf(10) ** -70))
    return out


def _has_root(f: Expr, x: Sym) -> bool:
    """A power of a function of ``x`` that is not a whole number"""
    for _, n in f.walk():
        if isinstance(n, Root) and not n.radicand.free_of(x):
            return True
        if isinstance(n, Pow) and not n.base.free_of(x):
            q = rational_value(n.exp)
            if q is None or q.denominator != 1:
                return True
    return False


def _opened(f: Expr, at: Mapping[Sym, Mpf]) -> Expr:
    """The formula of ``f`` near ``at``"""
    if isinstance(f, Piecewise):
        for value, c in f.pieces:
            if _is_true(c, at):
                return _opened(value, at)
        raise UnsupportedError("a function without a value")
    if isinstance(f, Apply) and f.fn in ("abs", "step"):
        v = mp_value(f.args[0], dict(at))
        if v is None or v == 0:
            raise UnsupportedError("a sign that is not known")
        positive = mpmath.re(v) > 0
        if f.fn == "step":
            return Int(int(positive))
        u = _opened(f.args[0], at)
        return u if positive else Neg(u)
    children = f.children()
    return f.rebuild(tuple(_opened(c, at) for c in children)) if children else f


def _is_true(c: Expr, at: Mapping[Sym, Mpf]) -> bool:
    if isinstance(c, Claim) and c.kind == "otherwise":
        return True
    if isinstance(c, And):
        return all(_is_true(i, at) for i in c.items)
    if c.children() and not isinstance(c, _RELATIONS):  # or
        return any(_is_true(i, at) for i in c.children())
    if not isinstance(c, _RELATIONS):
        raise UnsupportedError("a condition of this form")
    a, b = (mp_value(e, dict(at)) for e in (c.lhs, c.rhs))
    if a is None or b is None:
        raise UnsupportedError("a condition without a value")
    d = mpmath.re(a - b)
    near = abs(d) < mpmath.mpf(10) ** -25
    if isinstance(c, (Eq, Ne)):
        return bool(near == isinstance(c, Eq))
    if near:
        return isinstance(c, (Le, Ge))
    return bool(d < 0 if isinstance(c, (Lt, Le)) else d > 0)


# -- the true coefficients --------------------------------------------------------------------
@dataclass
class Truth:
    """The coefficients for one choice of the letters."""

    q: Question
    point: Point
    _known: dict[int, tuple[Mpf, Mpf]] = field(default_factory=dict)

    def number(self, e: Expr, **more: Mpf) -> Mpf:
        """The value of ``e`` with these letters"""
        env = {k: mpmath.mpf(v.numerator) / v.denominator for k, v in self.point.items()}
        v = mp_value(e, {**env, **{Sym(k): x for k, x in more.items()}})
        if v is None or not mpmath.isfinite(v):
            raise UnsupportedError("an expression without a value")
        return v

    @cached_property
    def ends(self) -> tuple[Mpf, Mpf]:
        a, b = self.number(self.q.low), self.number(self.q.high)
        if not a < b:
            raise UnsupportedError("not an interval")
        if self.q.is_half and a != 0:
            raise UnsupportedError("half of a period begins at 0")
        return a, b

    @cached_property
    def half(self) -> Mpf:
        """``L``: half of the period"""
        a, b = self.ends
        return b if self.q.is_half else (b - a) / 2

    @property
    def speed(self) -> Mpf:
        """``w = \\pi / L``"""
        return mpmath.pi / self.half

    @cached_property
    def f(self) -> Expr:
        return substitute(self.q.f, {k: num(v) for k, v in self.point.items()})

    @cached_property
    def cells(self) -> list[Cell]:
        return cells(self.f, self.q.x, *self.ends)

    @cached_property
    def terms(self) -> list[tuple[Term, Mpf, Mpf]] | None:
        """All terms with their ends; ``None`` when a part is no sum of known terms."""
        out = []
        for c in self.cells:
            if c.low < 0 and _has_root(c.f, self.q.x):
                return None  # the reader is made for x >= 0, where \\sqrt{x^2} is x
            try:
                got = Reader(self.q.x).read(c.f)
            except UnsupportedError:
                return None
            if got.spikes or any(t.start is not None or not _is_whole(t.p) for t in got.terms):
                return None
            out += [(t, c.low, c.high) for t in got.terms]
        return out

    @property
    def last(self) -> int:
        return LAST if self.terms is not None else LAST_BY_AREA

    def pair(self, m: int) -> tuple[Mpf, Mpf]:
        """``a_m`` and ``b_m``"""
        found = self._known.get(m)
        if found is None:
            whole = self._area(m)
            front = (2 if self.q.is_half else 1) / self.half
            a, b = front * mpmath.re(whole), -front * mpmath.im(whole)
            if self.q.form == SINE:
                a = mpmath.mpf(0)
            if self.q.form == COSINE:
                b = mpmath.mpf(0)
            found = self._known[m] = (a, b)
        return found

    def _area(self, m: int) -> Mpf:
        """``\\int f(x) e^{-imwx}\\,dx``"""
        rate = mpmath.mpc(0, -m * self.speed)
        if self.terms is not None:
            return mpmath.fsum(_moment(t, a, b, rate, self.number) for t, a, b in self.terms)
        total = mpmath.mpc(0)
        for c in self.cells:

            def height(p: Mpf, c: Cell = c) -> Mpf:
                v = mp_value(c.f, {self.q.x: p})
                if v is None or mpmath.im(v):
                    raise UnsupportedError("a function without a value")
                return v * mpmath.exp(rate * p)

            n = max(1, m)
            cuts = [c.low + (c.high - c.low) * mpmath.mpf(k) / n for k in range(n + 1)]
            value, error = mpmath.quad(height, cuts, error=True)
            if error > mpmath.mpf(10) ** -24 * max(1, abs(value)):
                raise UnsupportedError("an integral that cannot be computed")
            total += value
        return total

    # -- the function next to a place --------------------------------------------------------
    def sides(self, p: Mpf) -> tuple[Mpf | None, Mpf | None]:
        """The limits of the periodic function from the left and from the right at a place of
        the interval; ``None`` without a limit."""
        a, b = self.ends
        tiny = mpmath.mpf(10) ** -24
        left = next((c for c in self.cells if c.low < p - tiny and p <= c.high + tiny), None)
        right = next((c for c in self.cells if c.low - tiny <= p < c.high - tiny), None)
        below = None if left is None else self._limit(left, p)
        above = None if right is None else self._limit(right, p)
        if left is None:  # p is the left end
            below = self._over_the_edge(b if not self.q.is_half else a, above)
        if right is None:
            above = self._over_the_edge(a if not self.q.is_half else b, below)
        return below, above

    def _over_the_edge(self, other: Mpf, inside: Mpf | None) -> Mpf | None:
        """The limit from outside of the interval"""
        if self.q.is_half:
            return None if inside is None else (-inside if self.q.form == SINE else inside)
        cell = self.cells[0] if other == self.ends[0] else self.cells[-1]
        return self._limit(cell, other)

    def _limit(self, c: Cell, p: Mpf) -> Mpf | None:
        v = mp_value(c.f, {self.q.x: p})
        if v is not None and mpmath.isfinite(v) and not mpmath.im(v):
            return mpmath.re(v)
        side = 1 if p < (c.low + c.high) / 2 else -1
        u, v = (mp_value(c.f, {self.q.x: p + side * mpmath.mpf(10) ** -k}) for k in (24, 28))
        if u is None or v is None or mpmath.im(u) or mpmath.im(v) or abs(u - v) > CLOSE:
            return None
        return mpmath.re(v)

    def value(self, p: Mpf) -> Mpf | None:
        """``f(p)`` itself"""
        v = mp_value(self.f, {self.q.x: p})
        return None if v is None or not mpmath.isfinite(v) or mpmath.im(v) else mpmath.re(v)

    @cached_property
    def places(self) -> list[Mpf]:
        """The ends of all parts"""
        return [self.cells[0].low, *(c.high for c in self.cells)]


def _is_whole(p: Expr) -> bool:
    return isinstance(p, Int) and p.value >= 0


def _moment(t: Term, a: Mpf, b: Mpf, rate: Mpf, number: Callable[[Expr], Mpf]) -> Mpf:
    """``\\int_a^b c x^p e^{\\lambda x}\\cos(\\omega x) e^{\\mu x}\\,dx``"""
    assert isinstance(t.p, Int)
    c, mu = number(t.c), number(t.rate) + rate
    if not t.wave:
        return c * _power_area(t.p.value, mu, a, b)
    w = mpmath.mpc(0, number(t.speed))
    up, down = (_power_area(t.p.value, mu + s, a, b) for s in (w, -w))
    return c * (up + down) / 2 if t.wave == "cos" else c * (up - down) / mpmath.mpc(0, 2)


def _power_area(p: int, mu: Mpf, a: Mpf, b: Mpf) -> Mpf:
    """``\\int_a^b x^p e^{\\mu x}\\,dx``"""
    if abs(mu) < mpmath.mpf(10) ** -30:
        return (b ** (p + 1) - a ** (p + 1)) / (p + 1)

    def upto(x: Mpf) -> Mpf:
        parts = (
            (-1) ** (p - k) * mpmath.mpf(factorial(p)) / factorial(k) * x**k / mu ** (p - k + 1)
            for k in range(p + 1)
        )
        return mpmath.exp(mu * x) * mpmath.fsum(parts)

    return upto(b) - upto(a)


# -- reading a series ----------------------------------------------------------------------------
@dataclass
class Waves:
    """The coefficients of a series that is written down: ``cos[m]``, ``sin[m]``"""

    truth: Truth
    letters: Letters | None = None
    """Other values for ``a_n``, ``b_n`` and ``c_n`` than the true ones"""
    cos: dict[int, Mpf] = field(default_factory=dict)
    sin: dict[int, Mpf] = field(default_factory=dict)

    def read(self, e: Expr, front: Mpf, env: dict[Sym, Mpf]) -> None:
        x = self.truth.q.x
        if e.free_of(x) and not isinstance(e, Sum):
            self._add(self.cos, 0, front * self._value(e, env))
        elif isinstance(e, Neg):
            self.read(e.arg, -front, env)
        elif isinstance(e, Add):
            for t in e.terms:
                self.read(t, front, env)
        elif isinstance(e, Mul):
            moving = [f for f in e.factors if not f.free_of(x) or isinstance(f, Sum)]
            if len(moving) != 1:
                raise UnsupportedError("a product of waves")
            for f in e.factors:
                if f is not moving[0]:
                    front = front * self._value(f, env)
            self.read(moving[0], front, env)
        elif isinstance(e, Frac) and e.den.free_of(x):
            self.read(e.num, front / self._value(e.den, env), env)
        elif isinstance(e, Sum):
            self._sum(e, front, env)
        elif isinstance(e, Apply) and e.fn in ("cos", "sin"):
            m = self._number_of(e.args[0], env)
            sign = -1 if m < 0 and e.fn == "sin" else 1
            self._add(self.cos if e.fn == "cos" else self.sin, abs(m), sign * front)
        elif isinstance(e, Pow) and e.base == _E:
            m = self._number_of(e.exp, env, turned=True)
            self._add(self.cos, abs(m), front)  # e^{imwx} = cos(mwx) + i sin(mwx)
            self._add(self.sin, abs(m), front * mpmath.mpc(0, 1 if m > 0 else -1 if m < 0 else 0))
        else:
            raise UnsupportedError("not a series of waves")

    @staticmethod
    def _add(where: dict[int, Mpf], m: int, value: Mpf) -> None:
        where[m] = where.get(m, mpmath.mpf(0)) + value

    def _value(self, e: Expr, env: dict[Sym, Mpf]) -> Mpf:
        v = mp_value(e, env, self.functions)
        if v is None or not mpmath.isfinite(v):
            raise UnsupportedError("a coefficient without a value")
        return v

    @cached_property
    def functions(self) -> dict[str, Callable[..., Mpf]]:
        """``a_n``, ``b_n`` and ``c_n`` in a statement are the true coefficients."""
        return coefficient_functions(self.truth) if self.letters is None else self.letters.of

    def _number_of(self, u: Expr, env: dict[Sym, Mpf], *, turned: bool = False) -> int:
        """``m`` for ``u = mwx``"""
        x = self.truth.q.x
        at = [self._value(u, {**env, x: mpmath.mpf(p)}) for p in (0, 1, 3, -2)]
        if max(abs(at[0]), abs(at[2] - 3 * at[1]), abs(at[3] + 2 * at[1])) > AGREE:
            raise UnsupportedError("a wave with a phase")
        m = at[1] / self.truth.speed
        if turned:
            m = m / mpmath.mpc(0, 1)
        whole = int(mpmath.nint(mpmath.re(m)))
        if abs(m - whole) > AGREE:
            raise DiffersError("a wave with another period")
        return whole

    def _sum(self, e: Sum, front: Mpf, env: dict[Sym, Mpf]) -> None:
        last = self.truth.last
        lower, upper = e.lower, e.upper
        infinite = isinstance(upper, Const)
        both = infinite and isinstance(lower, (Const, Neg)) and mp_value(lower, {}) == mpmath.ninf
        first = -last if both else int(mpmath.re(self._value(lower, env)))
        end = last + 1 if infinite else int(mpmath.re(self._value(upper, env)))
        if not infinite and end - first > last:
            raise UnsupportedError("a long sum")
        seen = self if infinite else Waves(self.truth, letters=self.letters)
        for k in range(first, end + 1):
            seen.read(e.expr, front, {**env, e.var: mpmath.mpf(k)})
        if not infinite:  # the waves after the last one are looked at too
            if max((0, *seen.cos, *seen.sin)) > last // 2:
                raise UnsupportedError("a long sum")
            for where, found in ((self.cos, seen.cos), (self.sin, seen.sin)):
                for m, v in found.items():
                    self._add(where, m, v)
        if infinite:  # the waves after this one are faster
            ahead = Waves(self.truth, letters=self.letters)
            for k in (end + 1, end + 2, end + 7):
                ahead.read(e.expr, front, {**env, e.var: mpmath.mpf(k)})
            if any(m <= last for m in (*ahead.cos, *ahead.sin)):
                raise UnsupportedError("the waves are not in order")


def with_areas(e: Expr, x: Sym, env: Mapping[Sym, Mpf]) -> tuple[Expr, dict[Sym, Mpf], bool]:
    """``e`` with a letter for each integral over a sum of known terms, the values of these
    letters, and whether an integral is left"""
    put: dict[Expr, Expr] = {}
    values: dict[Sym, Mpf] = {}
    left = False
    for _, i in e.walk():
        if not isinstance(i, Integral) or i in put:
            continue
        found = _area_of(i, env) if i.var == x else None
        if found is None:
            left = True
            continue
        s = Sym(f"@{len(put)}")
        put[i], values[s] = s, found
    return (_replaced(e, put) if put else e), values, left


def _replaced(e: Expr, put: Mapping[Expr, Expr]) -> Expr:
    if e in put:
        return put[e]
    children = e.children()
    return e.rebuild(tuple(_replaced(c, put) for c in children)) if children else e


def _area_of(i: Integral, env: Mapping[Sym, Mpf]) -> Mpf | None:
    """A definite integral whose function is a sum of known terms"""
    if i.lower is None or i.upper is None:
        return None
    try:
        got = Reader(i.var).read(i.expr)
    except UnsupportedError:
        return None
    if got.spikes or any(t.start is not None or not _is_whole(t.p) for t in got.terms):
        return None

    def number(e: Expr) -> Mpf:
        v = mp_value(e, dict(env))
        if v is None or not mpmath.isfinite(v):
            raise UnsupportedError("an expression without a value")
        return v

    a, b = number(i.lower), number(i.upper)
    return mpmath.fsum(_moment(t, a, b, mpmath.mpf(0), number) for t in got.terms)


class Letters:
    """Numbers for ``a_n``, ``b_n`` and ``c_n`` that belong to no function: with them the form
    ``\\frac{a_0}{2} + \\sum (a_n\\cos nx + b_n\\sin nx)`` is compared for all functions."""

    def __init__(self, names: Iterable[str]) -> None:
        self.names = frozenset(names)
        self.of: dict[str, Callable[..., Mpf]] = {n: self._named(n) for n in sorted(self.names)}

    def _named(self, name: str) -> Callable[..., Mpf]:
        def value(m: Mpf) -> Mpf:
            return self.number(name, int(mpmath.nint(mpmath.re(m))))

        return value

    @staticmethod
    def number(name: str, m: int) -> Mpf:
        rng = random.Random(f"{name} {m}")
        return mpmath.mpf(rng.randint(-9999, 9999)) / 5000

    def waves(self, m: int, truth: Truth) -> tuple[Mpf, Mpf]:
        """What stands before ``\\cos`` and ``\\sin`` in the form"""
        if "c" in self.names:
            u, v = self.number("c", m), self.number("c", -m)
            return (u, mpmath.mpf(0)) if m == 0 else (u + v, mpmath.mpc(0, 1) * (u - v))
        a, b = truth.pair(m)
        a = self.number("a", m) if "a" in self.names else a
        b = self.number("b", m) if "b" in self.names else b
        return (a / 2, mpmath.mpf(0)) if m == 0 else (a, b)


def coefficient_functions(truth: Truth) -> dict[str, Callable[..., Mpf]]:
    def of(part: int) -> Callable[..., Mpf]:
        def value(m: Mpf) -> Mpf:
            n = int(mpmath.nint(mpmath.re(m)))
            if abs(m - n) > AGREE:
                raise ValueError("not a whole number")
            a, b = truth.pair(abs(n))
            if part < 2:
                return (a, b)[part]
            return (a - mpmath.mpc(0, 1) * (b if n > 0 else -b if n < 0 else 0)) / 2

        return value

    return {"a": of(0), "b": of(1), "c": of(2)}


# -- statements -------------------------------------------------------------------------
@dataclass
class Checker:
    """Checks the statements and steps of one solution."""

    q: Question
    _truths: list[Truth] | None = None

    @property
    def truths(self) -> list[Truth]:
        if self._truths is None:
            self._truths = list(_draws(self.q))
            if not self._truths:
                raise UnsupportedError("no values for the letters")
        return self._truths

    def derivation(self, d: Derivation) -> Derivation:
        with mpmath.workdps(DIGITS):
            return replace(d, steps=tuple(self.step(s) for s in d.steps))

    def step(self, s: Step) -> Step:
        if not s.rule_id.startswith("fourier-series."):
            return verify_step(s, conditions=self.q.conditions)
        children = tuple(self.step(c) for c in s.children)
        return replace(s, children=children, verification=self.holds(s.before, s.after))

    def holds(self, before: Expr, after: Expr) -> Verification:
        """Both sides are true statements, or they have the same value for whole ``n``."""
        try:
            with mpmath.workdps(DIGITS):
                if _is_statement(before) or _is_statement(after):
                    found = [self._holds(e) for e in (before, after) if _is_statement(e)]
                    return min(found, key=lambda v: _ORDER.index(v.status))
                return self._same(before, after)
        except DiffersError as why:
            return Verification(VStatus.FAILED, str(why))
        except (UnsupportedError, UndecidedError) as why:
            return Verification(VStatus.UNKNOWN, str(why))

    def true(self, statement: Expr) -> Verification:
        """The statement holds for the function of the question."""
        return self.holds(statement, statement)

    def answer(self, statement: Expr) -> Verification:
        """The same for an answer: every term is a wave of the series, so ``f(x) = \\sin^3 x``
        is not one."""
        try:
            with mpmath.workdps(DIGITS):
                parts = statement.items if isinstance(statement, Tuple) else (statement,)
                for truth in self.truths:
                    for p in parts:
                        if isinstance(p, Eq) and p.lhs == self.q.name:
                            self.series(p.rhs, truth)
        except DiffersError as why:
            return Verification(VStatus.FAILED, str(why))
        except (UnsupportedError, UndecidedError) as why:
            return Verification(VStatus.UNKNOWN, str(why))
        return self.true(statement)

    def _holds(self, statement: Expr) -> Verification:
        parts = statement.items if isinstance(statement, Tuple) else (statement,)
        said = tuple(p for p in parts if isinstance(p, (Ne, Ge, Gt, Lt, Le, And)))
        if isinstance(statement, Claim) and statement.kind == "expansion":
            return self.first_terms(statement)
        main = [p for p in parts if p not in said]
        count = 0
        for truth in self.truths:
            for p in main:
                count += self._true(p, truth, said)
        if not count:
            return Verification(VStatus.UNKNOWN, "nothing was compared")
        return Verification(VStatus.NUMERIC, f"{count} coefficients agree")

    def _true(self, e: Expr, truth: Truth, said: tuple[Expr, ...]) -> int:
        if isinstance(e, Claim) and e.kind in ("even", "odd"):
            return self._parity(e.kind, truth)
        if not isinstance(e, Eq):
            raise UnsupportedError("not a statement")
        if is_element(e.lhs):
            assert isinstance(e.lhs, Apply)
            return self._coefficient(e.lhs, e.rhs, truth, said)
        if e.lhs not in (self.q.name, self.q.f):
            raise UnsupportedError("another function")
        if _is_no_series(e.rhs) and self._is_the_function(e.rhs, truth):
            return 1
        self.series(e.rhs, truth)
        names = {n.fn for _, n in e.rhs.walk() if isinstance(n, Apply) and is_element(n)}
        if names:
            self.series(e.rhs, truth, Letters(names))
        where = tuple(c for c in said if self.q.x in free_letters(c))
        if where:
            self.places(truth, where)
        return truth.last

    def _is_the_function(self, e: Expr, truth: Truth) -> bool:
        """The same function in another form: ``\\frac{e^x + e^{-x}}{2}``"""
        if e == self.q.f:
            return True
        a, b = truth.ends
        env = {k: mpmath.mpf(v.numerator) / v.denominator for k, v in truth.point.items()}
        rng = random.Random(5)
        for _ in range(12):
            p = a + (b - a) * mpmath.mpf(rng.randint(1, 9999)) / 10000
            u, v = truth.value(p), mp_value(e, {**env, self.q.x: p})
            if u is None or v is None or abs(u - v) > AGREE * max(1, abs(u)):
                return False
        return True

    @staticmethod
    def _parity(kind: str, truth: Truth) -> int:
        a, b = truth.ends
        if abs(a + b) > AGREE:
            raise DiffersError("the interval is not symmetric")
        for m in range(truth.last + 1):
            if abs(truth.pair(m)[kind == "even"]) > AGREE:
                raise DiffersError(f"the function is not {kind}")
        return truth.last

    def _coefficient(self, lhs: Apply, rhs: Expr, truth: Truth, said: tuple[Expr, ...]) -> int:
        """``b_n = \\frac{2}{n}`` for all whole numbers ``n`` for which it is said."""
        functions = coefficient_functions(truth)
        (index,) = lhs.args
        letters = [s for s in free_letters(index) if s not in truth.point]
        if len(letters) > 1:
            raise UnsupportedError("several indices")
        env = {k: mpmath.mpf(v.numerator) / v.denominator for k, v in truth.point.items()}
        if not letters:
            self._compare(functions[lhs.fn], index, rhs, env, functions)
            return 1
        (n,) = letters
        excluded = [c for c in said if isinstance(c, Ne) and self.q.x not in free_letters(c)]
        done, area = 0, False
        both = self.q.form == COMPLEX and lhs.fn == "c"
        for k in range(-3 if both else 0, truth.last + 1):
            here = {**env, n: mpmath.mpf(k)}
            m = mp_value(index, here)
            if m is None or (m < 1 and not both) or m > truth.last:
                continue
            if any(not _is_true(c, here) for c in excluded):
                continue
            area = self._compare(functions[lhs.fn], index, rhs, here, functions)
            done += 1
            if area and done == AREAS:
                break
        if done < (AREAS if area else 4):
            raise UnsupportedError("too few coefficients")
        return done

    def _compare(
        self,
        true: Callable[..., Mpf],
        index: Expr,
        rhs: Expr,
        env: dict[Sym, Mpf],
        functions: dict[str, Callable[..., Mpf]],
    ) -> bool:
        """Both values are the same; true when an integral had to be computed by quadrature"""
        plain, areas, left = with_areas(rhs, self.q.x, env)
        m, said = mp_value(index, env), mp_value(plain, {**env, **areas}, functions)
        if said is None or not mpmath.isfinite(said):
            raise DiffersError(f"no value for n = {mpmath.nstr(m)}")
        own = true(m)
        if abs(said - own) > AGREE * max(1, abs(own)):
            raise DiffersError(f"another coefficient for n = {mpmath.nstr(m)}")
        return left

    def series(self, e: Expr, truth: Truth, letters: Letters | None = None) -> None:
        """The series has the true coefficients, or ``a_n``, ``b_n`` stand in it as they do for
        every function."""
        found = Waves(truth, letters)
        env = {k: mpmath.mpf(v.numerator) / v.denominator for k, v in truth.point.items()}
        found.read(e, mpmath.mpf(1), env)
        for m in range(truth.last + 1):
            a, b = truth.pair(m) if letters is None else letters.waves(m, truth)
            if m == 0 and letters is None:
                a, b = a / 2, mpmath.mpf(0)
            for own, said in ((a, found.cos.get(m, 0)), (b, found.sin.get(m, 0))):
                if abs(own - said) > AGREE * max(1, abs(own)):
                    raise DiffersError(f"another coefficient for the wave {m}")

    def first_terms(self, e: Claim) -> Verification:
        """``f(x) = 2\\sin x - \\sin 2x + \\dots``: no wave before the last one is left out."""
        name, terms = e.items
        if name != self.q.name:
            raise UnsupportedError("another function")
        for truth in self.truths:
            found = Waves(truth)
            env = {k: mpmath.mpf(v.numerator) / v.denominator for k, v in truth.point.items()}
            found.read(terms, mpmath.mpf(1), env)
            for m in range(max((*found.cos, *found.sin)) + 1):
                a, b = truth.pair(m)
                a, b = (a / 2, mpmath.mpf(0)) if m == 0 else (a, b)
                for own, shown in ((a, found.cos.get(m, 0)), (b, found.sin.get(m, 0))):
                    if abs(own - shown) > AGREE * max(1, abs(own)):
                        raise DiffersError(f"another coefficient for the wave {m}")
        return Verification(VStatus.NUMERIC, "the first coefficients agree")

    def places(self, truth: Truth, said: tuple[Expr, ...]) -> None:
        """The series has the value of the function exactly where ``said`` says so."""
        x = self.q.x
        a, b = truth.ends
        rng = random.Random(3)
        inside = [a + (b - a) * mpmath.mpf(rng.randint(1, 999)) / 1000 for _ in range(12)]
        env = {k: mpmath.mpf(v.numerator) / v.denominator for k, v in truth.point.items()}
        for p in inside:
            near = min(abs(p - q) for q in truth.places)
            if near > AGREE and not all(_is_true(c, {**env, x: p}) for c in said):
                raise DiffersError("a place is left out")
        for p in truth.places:
            below, above = truth.sides(p)
            value = truth.value(p)
            fits = False
            if below is not None and above is not None:
                if value is None:  # the ranges leave this place out: continued from both sides
                    fits = abs(below - above) < CLOSE
                else:
                    fits = abs((below + above) / 2 - value) < CLOSE
            if all(_is_true(c, {**env, x: p}) for c in said) and not fits:
                raise DiffersError(f"the series has another value at {mpmath.nstr(p, 6)}")
        outside = [a - (b - a) / 7, b + (b - a) / 7]
        if any(all(_is_true(c, {**env, x: p}) for c in said) for p in outside):
            raise DiffersError("a place outside of the interval")

    def middle(self, place: Expr, value: Expr) -> Verification:
        """The series has this value at a jump."""
        try:
            with mpmath.workdps(DIGITS):
                for truth in self.truths:
                    below, above = truth.sides(truth.number(place))
                    if below is None or above is None:
                        raise UnsupportedError("no limit at this place")
                    if abs((below + above) / 2 - truth.number(value)) > AGREE:
                        return Verification(VStatus.FAILED, "another value at the jump")
        except (UnsupportedError, UndecidedError) as why:
            return Verification(VStatus.UNKNOWN, str(why))
        return Verification(VStatus.NUMERIC, "the middle of both limits")

    # -- values --------------------------------------------------------------------------------
    def _same(self, a: Expr, b: Expr) -> Verification:
        """The same value for all whole numbers ``n`` at which both have one."""
        count = 0
        (a, there), (b, more) = _with_letter(a), _with_letter(b)
        there = (*there, *more)
        for truth in self.truths:
            functions = coefficient_functions(truth)
            env = {k: mpmath.mpf(v.numerator) / v.denominator for k, v in truth.point.items()}
            letters = sorted(
                {s for e in (a, b) for s in free_letters(e) if s not in env and s != self.q.x},
                key=lambda s: s.name,
            )
            if len(letters) > 1 or any(self.q.x in free_letters(e) for e in (a, b)):
                raise UnsupportedError("an expression with other letters")
            done, area = 0, False
            for k in range(1, 40) if letters else (0,):
                here = {**env, **dict.fromkeys(letters, mpmath.mpf(k))}
                if not all(_is_true(c, here) for c in there):
                    continue
                read = [with_areas(e, self.q.x, here) for e in (a, b)]
                area = any(left for _, _, left in read)
                u, v = (mp_value(e, {**here, **areas}, functions) for e, areas, _ in read)
                if u is None or v is None:
                    continue
                if abs(u - v) > AGREE * max(1, abs(u)):
                    raise DiffersError(f"another value for n = {k}")
                done += 1
                if area and done == AREAS:
                    break
            if letters and done < (AREAS if area else 20):
                raise UnsupportedError("too few values")
            count += done
        if not count:
            raise UnsupportedError("no value")
        return Verification(VStatus.NUMERIC, f"the same value for {count} numbers")


def _with_letter(e: Expr) -> tuple[Expr, tuple[Expr, ...]]:
    """``F(in)`` for ``F(s), s = in``, and the numbers ``n`` that are left out"""
    if not isinstance(e, Tuple):
        return e, ()
    first, *rest = e.items
    put: dict[Expr, Expr] = {
        c.lhs: c.rhs for c in rest if isinstance(c, Eq) and isinstance(c.lhs, Sym)
    }
    left_out = tuple(c for c in rest if isinstance(c, Ne))
    if len(put) + len(left_out) < len(rest):
        raise UnsupportedError("an expression with other statements")
    return substitute(first, put), left_out


def _is_no_series(e: Expr) -> bool:
    return not any(isinstance(n, Sum) for _, n in e.walk())


def _is_statement(e: Expr) -> bool:
    if isinstance(e, Tuple) and not isinstance(e.items[0], (Eq, Claim)):
        return False  # an integral with s = in
    if isinstance(e, Tuple):
        return bool(e.items) and _is_statement(e.items[0])
    return isinstance(e, (Eq, Claim))


def _draws(q: Question) -> Iterable[Truth]:
    letters = sorted(
        {s for e in (q.f, q.low, q.high) for s in free_letters(e)} - {q.x}, key=lambda s: s.name
    )
    if not letters:
        yield Truth(q, {})
        return
    rng = random.Random(seed_for(q.f, q.high))
    draws = Draws(tuple(c for c in q.conditions if not isinstance(c, Claim)), rng)
    found = 0
    whole = [c.items[0] for c in q.conditions if isinstance(c, Claim) and c.kind == "not_whole"]

    def size(_: Sym) -> Fraction:
        while True:
            v = Fraction(rng.randint(3, 40), rng.randint(7, 11))
            if v.denominator > 1:
                return v  # a letter can be a number that is not whole

    for _ in range(MAX_DRAWS):
        point = draws.row(letters, size)
        if point is None:
            return
        if _is_a_whole_number(whole, point):
            draws.rows -= 1  # the same signs again
            continue
        yield Truth(q, point)
        found += 1
        if found == DRAWS:
            return


def _is_a_whole_number(ratios: Sequence[Expr], point: Mapping[Sym, Fraction]) -> bool:
    """A letter has a value for which a coefficient would have another formula."""
    at = {s: mpmath.mpf(v.numerator) / v.denominator for s, v in point.items()}
    values = [mp_value(r, at) for r in ratios]
    return any(v is None or abs(v - mpmath.nint(v)) < CLOSE for v in values)


def worst(found: Sequence[Verification]) -> Verification:
    return min(found, key=lambda v: _ORDER.index(v.status))


__all__ = ["Cell", "Checker", "Part", "Question", "Truth", "cells", "worst"]
