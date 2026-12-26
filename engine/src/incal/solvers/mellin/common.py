r"""Shared parts of the solver for Mellin transforms: the problem, strips, steps.

.. math:: F(s) = \int_0^\infty x^{s-1}f(x)\,dx \qquad (a < s < b)

A transform belongs to its strip: ``\Gamma(s)`` is the transform of ``e^{-x}`` for ``s > 0``
and of ``e^{-x} - 1`` for ``-1 < s < 0``. So every value is kept with the ends of its strip.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Final

from incal.core.steps import Level, Param, Step
from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Expr,
    Frac,
    Gt,
    Int,
    Lt,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
    Transform,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.analysis.common import fact
from incal.solvers.laplace.common import (
    INF,
    ONE,
    PI,
    ZERO,
    E,
    Found,
    LaplaceError,
    depends,
    less,
    minus,
    power,
    product,
    quotient,
    root,
    split_constant,
    tidy,
    total,
)
from incal.solvers.laplace.common import Work as LaplaceWork
from incal.solvers.odes.common import neat
from incal.verify.signs import number_sign

FORWARD: Final = "mellin"
INVERSE: Final = "inverse_mellin"
TWO: Final[Expr] = Int(2)
HALF: Final[Expr] = num(Fraction(1, 2))
MAX_DEPTH: Final = 12


class MellinError(LaplaceError):
    """There is no answer, or none that is known: ``key`` is the message."""


@dataclass
class Work(LaplaceWork):
    """One problem: ``t`` is the variable ``x`` of the function."""

    principal: Expr | None = None
    """A pole: the integral is a principal value there."""

    @property
    def x(self) -> Sym:
        return self.t

    def goal(self, f: Expr) -> Transform:
        return Transform(FORWARD, f, self.t, self.s)

    def back(self, f: Expr) -> Transform:
        return Transform(INVERSE, f, self.s, self.t)

    def side(self, e: Expr) -> int:
        """The sign of a number or of an expression with letters, 0 when it is not known"""
        e = neat(e)
        if e == ZERO:
            return 0
        if not free_letters(e):
            found = number_sign(e)
            return 0 if found is None else found[0]
        if self.is_positive_now(e):
            return 1
        return -1 if self.is_positive_now(minus(e)) else 0

    def same(self, a: Expr, b: Expr) -> bool:
        return a == b or neat(less(a, b)) == ZERO


# -- strips ----------------------------------------------------------------------------------
@dataclass(frozen=True)
class Strip:
    """``s`` is above all numbers in ``low`` and below all numbers in ``high``."""

    low: tuple[Expr, ...] = ()
    high: tuple[Expr, ...] = ()

    def moved(self, m: Expr) -> Strip:
        """For ``F(s + m)``: ``a - m < s < b - m``"""
        return Strip(tuple(less(e, m) for e in self.low), tuple(less(e, m) for e in self.high))

    def spread(self, p: Expr, *, up: bool) -> Strip:
        """For ``F(\\frac{s}{p})``"""
        low, high = (tuple(neat(product(p, e)) for e in ends) for ends in (self.low, self.high))
        return Strip(low, high) if up else Strip(high, low)

    def meet(self, other: Strip) -> Strip:
        return Strip((*self.low, *other.low), (*self.high, *other.high))


def shortened(w: Work, strip: Strip) -> Strip:
    """Only the ends that count: the largest one below and the smallest one above"""
    return Strip(_outermost(w, strip.low, 1), _outermost(w, strip.high, -1))


def _outermost(w: Work, ends: Sequence[Expr], way: int) -> tuple[Expr, ...]:
    out: list[Expr] = []
    for e in dict.fromkeys(neat(x) for x in ends):
        if any(w.same(e, k) or w.side(less(e, k)) == -way for k in out):
            continue
        out = [k for k in out if w.side(less(k, e)) != -way]
        out.append(e)
    return tuple(out)


def is_empty(w: Work, strip: Strip) -> bool:
    """No number is between the ends; letters get the conditions that they need."""
    for a in strip.low:
        for b in strip.high:
            gap = neat(less(b, a))
            if gap == ZERO or w.side(gap) < 0:
                return True
            if w.side(gap) == 0 and not w.is_positive(gap):
                return True
    return False


def conditions(w: Work, strip: Strip) -> tuple[Expr, ...]:
    """``0 < s < 1``"""
    strip = shortened(w, strip)
    s = w.s
    if len(strip.low) == len(strip.high) == 1:
        return (And((Lt(strip.low[0], s), Lt(s, strip.high[0]))),)
    return (*(Gt(s, a) for a in strip.low), *(Lt(s, b) for b in strip.high))


def as_text(w: Work, strip: Strip) -> Expr | None:
    """The strip in a sentence: ``0 < s < 1``"""
    found = conditions(w, strip)
    return found[0] if len(found) == 1 else None


@dataclass(frozen=True)
class Image:
    """A transform with its steps and its strip; ``strip`` is ``None`` for functions without
    a formula."""

    found: Found
    strip: Strip | None

    @property
    def value(self) -> Expr:
        return self.found.value

    @property
    def goal(self) -> Expr:
        return self.found.start


# -- steps ------------------------------------------------------------------------------------
def step(
    rule: str,
    before: Expr,
    after: Expr,
    params: Mapping[str, Param] | None = None,
    children: Iterable[Step] = (),
    *,
    level: Level = Level.MAJOR,
) -> Step:
    """The step ``mellin.<rule>`` with the message ``mellin-<rule>``."""
    return fact(
        f"mellin.{rule}",
        f"mellin-{rule}",
        before,
        after,
        params,
        children=tuple(children),
        level=level,
    )


def simplified(found: Found, value: Expr) -> Found:
    """``value`` is a shorter form of the last value."""
    return found.then(value, lambda a, b: step("simplify", a, b, {}, level=Level.MINOR))


# -- forms -------------------------------------------------------------------------------------
def factors(e: Expr) -> list[tuple[Expr, bool]]:
    """The factors above and below the line; a minus sign is the factor -1."""
    if isinstance(e, Neg):
        return [(Int(-1), False), *factors(e.arg)]
    if isinstance(e, Mul):
        return [y for x in e.factors for y in factors(x)]
    if isinstance(e, Frac):
        return [*factors(e.num), *((x, not b) for x, b in factors(e.den))]
    return [] if e == ONE else [(e, False)]


def monomial(e: Expr, x: Sym) -> tuple[Expr, Expr] | None:
    """``a`` and ``p`` for ``ax^p``"""
    front: list[Expr] = []
    below: list[Expr] = []
    p: list[Expr] = []
    for f, under in factors(e):
        if f.free_of(x):
            (below if under else front).append(f)
            continue
        n = exponent(f, x)
        if n is None:
            shared = _shared(f, x)
            if shared is None:
                return None
            c, n = shared
            (below if under else front).append(c)
        p.append(minus(n) if under else n)
    return tidy(quotient(product(*front), product(*below))), neat(total(*p)) if p else ZERO


def _shared(f: Expr, x: Sym) -> tuple[Expr, Expr] | None:
    """``a + b`` and 1 for ``ax + bx``"""
    if not isinstance(f, Add):
        return None
    parts = [monomial(t, x) for t in f.terms]
    known = [p for p in parts if p is not None]
    if len(known) != len(parts) or any(n != known[0][1] for _, n in known):
        return None
    c = neat(total(*(a for a, _ in known)))
    return None if c == ZERO or known[0][1] == ZERO else (c, known[0][1])


def exponent(f: Expr, x: Sym) -> Expr | None:
    """``n`` for ``x^n``, ``\\sqrt[m]{x}^k``, ``(x^2)^n``"""
    if f == x:
        return ONE
    if isinstance(f, Pow) and f.exp.free_of(x):
        inner = exponent(f.base, x)
        return None if inner is None else neat(product(inner, f.exp))
    if isinstance(f, Root) and f.index.free_of(x):
        inner = exponent(f.radicand, x)
        return None if inner is None else neat(quotient(inner, f.index))
    return None


def binomial(e: Expr, x: Sym) -> tuple[Expr, Expr, Expr] | None:
    """``b``, ``c`` and ``p`` for ``b + cx^p``"""
    if not isinstance(e, Add):
        return None
    free = [t for t in e.terms if t.free_of(x)]
    rest = [t for t in e.terms if not t.free_of(x)]
    if len(rest) != 1 or not free:
        return None
    found = monomial(rest[0], x)
    if found is None or found[1] == ZERO:
        return None
    return neat(total(*free)), found[0], found[1]


def at(e: Expr, x: Sym, value: Expr) -> Expr:
    return tidy(substitute(e, {x: value}))


def ln(e: Expr) -> Expr:
    return Apply("ln", (e,))


def gamma(e: Expr) -> Expr:
    return Apply("Gamma", (e,))


def q(e: Expr) -> Fraction | None:
    return rational_value(e)


def root_of(e: Expr) -> Expr:
    """``\\frac{\\sqrt 3}{2}`` for ``\\sqrt{\\frac 34}``"""
    q = rational_value(e)
    if q is None or q <= 0:
        return neat(root(e))
    free, square = q.numerator * q.denominator, 1
    k = 2
    while k * k <= free:
        while free % (k * k) == 0:
            free, square = free // (k * k), square * k
        k += 1
    front = Fraction(square, q.denominator)
    if free == 1:
        return num(front)
    top = product(Int(front.numerator), root(Int(free)))
    return quotient(top, Int(front.denominator))


__all__ = [
    "FORWARD",
    "HALF",
    "INF",
    "INVERSE",
    "MAX_DEPTH",
    "ONE",
    "PI",
    "TWO",
    "ZERO",
    "E",
    "Found",
    "Image",
    "MellinError",
    "Strip",
    "Work",
    "as_text",
    "at",
    "binomial",
    "conditions",
    "depends",
    "exponent",
    "factors",
    "gamma",
    "is_empty",
    "less",
    "ln",
    "minus",
    "monomial",
    "neat",
    "power",
    "product",
    "q",
    "quotient",
    "replace",
    "root",
    "root_of",
    "shortened",
    "simplified",
    "split_constant",
    "step",
    "tidy",
    "total",
]
