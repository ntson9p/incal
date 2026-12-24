r"""Shared pieces of the methods for differential equations (ADR-0020 §6): the
question in letters, names for constants, integrals with their steps, and what a
method returns.

A method works with ``y`` and ``y'`` as letters (:meth:`Question.read`); what it shows
has the function in it again (:meth:`Question.said`)."""

from __future__ import annotations

from collections.abc import Callable, Iterable, Iterator, Mapping
from dataclasses import dataclass, field, replace
from functools import cached_property
from itertools import islice
from typing import Final

from incal.algebra.closed_form import closed_form
from incal.algebra.simplify import simplified, tidy
from incal.algebra.terms import expand, is_positive
from incal.algebra.values import exact_values
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Step, VStatus
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Eq,
    Expr,
    Frac,
    Int,
    Integral,
    Meta,
    Mul,
    Neg,
    Or,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.analysis import common as analysis
from incal.solvers.integral import integrate
from incal.solvers.integral.common import subproblem
from incal.verify.check import equivalent
from incal.verify.odes import Ode, in_letters, jet

ZERO: Final = Int(0)
ONE: Final = Int(1)
SURE: Final = (VStatus.PASSED, VStatus.NUMERIC)
PM: Final = Meta(hints=("pm",))


class OdeError(Exception):
    """A differential equation without an answer: ``key`` is the message that says
    why."""

    def __init__(self, key: str, **params: Expr | str | int) -> None:
        super().__init__(key)
        self.key = key
        self.params = params


@dataclass(frozen=True)
class Solution:
    """The solutions, each a formula ``y = …`` or a relation, and the steps to them."""

    parts: tuple[Expr, ...]
    steps: tuple[Step, ...]
    constants: tuple[Sym, ...] = ()
    """The letters that stand for any number."""
    conditions: tuple[Expr, ...] = ()
    """What has to hold for letters, for ``x`` or for a constant: ``x > -C``."""
    general: Solution | None = None
    """The solutions with constants, when values are given: ``steps`` are those after it."""
    ode: Ode | None = None
    """The question that ``steps`` are about, when it is another one: without the given
    values, or with the value of a letter put in."""
    fixed: tuple[Eq, ...] = ()
    """Letters of the equation that the given values fix: ``k = \\frac{\\ln 2}{5}``."""

    @property
    def where(self) -> tuple[Expr, ...]:
        """The conditions one by one: ``-1 < x < 1`` is two."""
        return tuple(p for c in self.conditions for p in (c.items if isinstance(c, And) else (c,)))

    def after(self, steps: Iterable[Step]) -> Solution:
        """The same solutions, with steps in front."""
        return replace(self, steps=(*steps, *self.steps))


type Method = Callable[["Question"], Iterator[Solution]]


# -- letters ---------------------------------------------------------------------------------------
@dataclass
class Names:
    """The letters in use."""

    used: set[str] = field(default_factory=set)

    @staticmethod
    def of(ode: Ode) -> Names:
        found = {ode.x.name, *ode.names, *(s.name for s in ode.letters), "e"}
        return Names(found | {name.partition("_")[0] for name in found})

    def copy(self) -> Names:
        return Names(set(self.used))

    def new(self, wanted: str) -> Sym:
        """The first of the letters (separated by spaces) that is not in use."""
        letters = wanted.split()
        more = (f"{letters[0]}_{i}" for i in range(1, 100))
        name = next(w for w in (*letters, *more) if w not in self.used)
        self.used.add(name)
        return Sym(name)

    def constant(self) -> Sym:
        return self.new("C K D")


# -- the question ----------------------------------------------------------------------------------
@dataclass(frozen=True)
class Question:
    """One differential equation for one function."""

    ode: Ode
    names: Names
    ctx: Context
    edge: bool = False
    """The equation has no value at the starting place, ``y' = \\frac{1}{2\\sqrt x}`` with
    ``y(0) = 1``: a solution next to it can still have the given value there."""

    @property
    def x(self) -> Sym:
        return self.ode.x

    @cached_property
    def y(self) -> Sym:
        """The function as a letter."""
        return Sym(self.ode.names[0])

    @cached_property
    def slope(self) -> Sym:
        """``y'`` as a letter."""
        return jet(self.ode.names[0], 1)

    @cached_property
    def positive(self) -> bool:
        """The equation has values only for ``x > 0``: ``\\sqrt x`` or ``\\ln x`` is in it."""
        return any(_needs_positive(n, self.x) for _, n in self.ode.equations[0].walk())

    @cached_property
    def equation(self) -> Eq:
        """The equation in letters."""
        (eq,) = self.ode.equations
        return Eq(self.read(eq.lhs), self.read(eq.rhs))

    def read(self, e: Expr) -> Expr:
        return substitute(in_letters(e, self.ode), {jet(self.ode.names[0], 0): self.y})

    def said(self, e: Expr) -> Expr:
        """``e`` with the function and its derivative for their letters."""
        name = self.ode.names[0]
        back: dict[Expr, Expr] = {
            self.y: self.ode.function(name),
            self.slope: self.ode.derivative(name),
        }
        return substitute(e, back)

    def eq(self, lhs: Expr, rhs: Expr) -> Eq:
        return Eq(self.said(lhs), self.said(rhs))

    def fact(
        self,
        rule: str,
        before: Expr,
        after: Expr,
        params: Mapping[str, Expr | str | int] | None = None,
        children: tuple[Step, ...] = (),
        *,
        key: str | None = None,
        conditions: tuple[Expr, ...] = (),
        level: Level = Level.MAJOR,
    ) -> Step:
        """A step ``ode.rule`` with the message ``ode-rule`` (or ``ode-key``)."""
        said = {"y": self.y, "x": self.x, **(params or {})}
        step = analysis.fact(
            f"ode.{rule}", f"ode-{key or rule}", before, after, said, children=children, level=level
        )
        return replace(step, conditions_added=conditions) if conditions else step

    def antiderivative(self, f: Expr, v: Sym) -> tuple[Expr, tuple[Step, ...]] | None:
        """``\\int f\\,dv`` without its constants, and the steps to it."""
        if f == ZERO:
            return ZERO, ()
        goal = Integral(f, v)
        ctx = replace(self.ctx, variable=v)
        found = integrate(goal, ctx)
        if found is None and self.ctx.fallback is not None:
            found = self.ctx.fallback(goal, ctx)
        if found is None:
            return None
        value = _plain_logs(found.result)
        if self.positive and v == self.x:
            value = substitute(value, {Apply("abs", (v,)): v})
        value = shortest(value, expand(value))
        return without_constants(value, v), (subproblem(goal, found),)


def _needs_positive(n: Expr, x: Sym) -> bool:
    if isinstance(n, Root) and n.radicand == x:
        index = rational_value(n.index)
        return index is not None and index % 2 == 0
    if isinstance(n, Pow) and n.base == x:
        exponent = rational_value(n.exp)
        return exponent is not None and exponent.denominator % 2 == 0
    return isinstance(n, Apply) and n.fn == "ln" and n.args == (x,)


def _plain_logs(e: Expr) -> Expr:
    """``\\ln(1 + x^2)`` for ``\\ln|1 + x^2|``"""
    new: dict[Expr, Expr] = {
        n: n.args[0]
        for _, n in e.walk()
        if isinstance(n, Apply) and n.fn == "abs" and is_positive(n.args[0])
    }
    return substitute(e, new)


def without_constants(e: Expr, v: Sym) -> Expr:
    """``x^2`` for ``x^2 + 3``: the constant ``C`` takes up the number."""
    terms = terms_of(e)
    kept = [t for t in terms if not t.free_of(v)]
    return e if len(kept) == len(terms) else total(*kept)


# -- building --------------------------------------------------------------------------------------
def terms_of(e: Expr) -> tuple[Expr, ...]:
    return e.terms if isinstance(e, Add) else (e,)


def factors_of(e: Expr) -> tuple[Expr, ...]:
    return e.factors if isinstance(e, Mul) else (e,)


def total(*terms: Expr) -> Expr:
    """A sum without 0 and without brackets around sums."""
    kept = [t for e in terms for t in terms_of(e) if t != ZERO]
    if not kept:
        return ZERO
    return kept[0] if len(kept) == 1 else Add(tuple(kept))


def product(*factors: Expr) -> Expr:
    """A product without 1, signs in front."""
    minus = False
    kept: list[Expr] = []
    for e in factors:
        inner = e
        while isinstance(inner, Neg):
            minus, inner = not minus, inner.arg
        kept += [f for f in factors_of(inner) if f != ONE]
    if ZERO in kept:
        return ZERO
    out = ONE if not kept else kept[0] if len(kept) == 1 else Mul(tuple(kept))
    return Neg(out) if minus else out


def quotient(a: Expr, b: Expr) -> Expr:
    """``\\frac{a}{b}``; ``a`` for ``b = 1``."""
    if a == ZERO:
        return ZERO
    minus = False
    while isinstance(b, Neg):
        minus, b = not minus, b.arg
    while isinstance(a, Neg):
        minus, a = not minus, a.arg
    if isinstance(b, Frac):
        a, b = product(a, b.den), b.num
    out = a if b == ONE else Frac(a, b)
    return Neg(out) if minus else out


def minus(e: Expr) -> Expr:
    """``-e``, without two signs and with the sign in each term of a sum."""
    if isinstance(e, Neg):
        return e.arg
    if isinstance(e, Add):
        return Add(tuple(minus(t) for t in e.terms))
    return ZERO if e == ZERO else Neg(e)


def size(e: Expr) -> int:
    return sum(1 for _ in e.walk())


def shortest(*ways: Expr) -> Expr:
    """The shortest way to write an expression; the first of equal ones."""
    return min(ways, key=size)


def neat(e: Expr) -> Expr:
    """``e`` worked out, in the shortest of the usual forms. No new functions come in:
    ``\\frac{1}{\\cos x}`` does not become ``\\sec x``."""
    ways = [tidy(e), closed_form(e)]
    other = simplified(e)
    if functions(other) <= functions(e):
        ways.append(other)
    return shortest(*ways)


def one_fraction(e: Expr, v: Sym) -> Expr:
    """``-\\frac{u + 1}{u^2 + 2u - 1}`` for ``\\frac{1}{-u - \\frac{u - 1}{u + 1}}``: no
    fraction with ``v`` below stands inside a sum or below another one."""
    if not isinstance(e, (Frac, Add, Neg, Mul)) or not any(
        isinstance(n, Frac) and not n.den.free_of(v) for path, n in e.walk() if path
    ):
        return e
    other = simplified(e)
    return other if functions(other) <= functions(e) else e


def without_inner(e: Expr) -> Expr:
    """``\\frac{a}{1 - ax}`` for ``\\frac{1}{\\frac{1}{a} - x}``: no fraction with a letter below
    stands inside another one."""
    if isinstance(e, Neg):
        return minus(without_inner(e.arg))
    if isinstance(e, Add):
        return total(*(without_inner(t) for t in e.terms))
    if not isinstance(e, Frac) or not any(
        isinstance(n, Frac) and n.den.free_symbols() for path, n in e.walk() if path
    ):
        return e
    above, below = over_one_line(e)
    return neat(quotient(neat(above), neat(below)))


def over_one_line(e: Expr) -> tuple[Expr, Expr]:
    """The numerator and the denominator of ``e`` as one fraction."""
    if isinstance(e, Neg):
        a, b = over_one_line(e.arg)
        return minus(a), b
    if isinstance(e, Frac):
        (a, b), (c, d) = over_one_line(e.num), over_one_line(e.den)
        return neat(product(a, d)), neat(product(b, c))
    if isinstance(e, Mul):
        parts = [over_one_line(f) for f in e.factors]
        return neat(product(*(a for a, _ in parts))), neat(product(*(b for _, b in parts)))
    if isinstance(e, Add):
        parts = [over_one_line(t) for t in e.terms]
        whole: Expr = ONE
        for _, b in parts:
            whole = neat(product(whole, neat(quotient(b, _shared(whole, b)))))
        return total(*(neat(product(a, neat(quotient(whole, b)))) for a, b in parts)), whole
    return e, ONE


def _shared(a: Expr, b: Expr) -> Expr:
    """A common factor of two denominators: one that divides the other."""
    for small, large in ((a, b), (b, a)):
        rest = neat(quotient(large, small))
        if not isinstance(rest, Frac) or not rest.den.free_symbols():
            return small
    return ONE


def functions(e: Expr) -> set[str]:
    return {n.fn for _, n in e.walk() if isinstance(n, Apply)}


def plain_logarithms(e: Expr) -> Expr:
    """``\\frac{\\ln 2}{5}`` for ``-\\frac{\\ln\\frac{1}{2}}{5}``, ``-\\ln(-x)`` for
    ``\\ln(-\\frac{1}{x})``"""
    new: dict[Expr, Expr] = {}
    for _, n in e.walk():
        if isinstance(n, Apply) and n.fn == "ln":
            inner = n.args[0]
            sign, inner = (minus, inner.arg) if isinstance(inner, Neg) else (_unchanged, inner)
            if isinstance(inner, Frac) and inner.num == ONE:
                new[n] = Neg(Apply("ln", (sign(inner.den),)))
    return neat(substitute(e, new)) if new else e


def _unchanged(e: Expr) -> Expr:
    return e


def evaluated(e: Expr) -> Expr:
    """``e`` with values like ``\\cos 0 = 1`` put in."""
    found = [d.result for d in islice(exact_values.run(e, Context()), 1)]
    return found[0] if found else e


def same(a: Expr, b: Expr) -> bool:
    """``a = b`` wherever both have a value."""
    return a == b or equivalent(a, b).status in SURE


def is_number(e: Expr, *moving: Sym) -> bool:
    """Free of the letters that change: ``2k`` is a number for ``y' = 2ky``."""
    return all(e.free_of(s) for s in moving)


# -- reading ---------------------------------------------------------------------------------------
def coefficient(e: Expr, v: Sym) -> Expr | None:
    """What stands before ``v`` in ``e``, as it is written; ``None`` when ``v`` is not
    just a factor of terms."""
    if e.free_of(v):
        return ZERO
    if e == v:
        return ONE
    if isinstance(e, Neg):
        inner = coefficient(e.arg, v)
        return None if inner is None else minus(inner)
    if isinstance(e, Add):
        parts = [coefficient(t, v) for t in e.terms]
        known = [p for p in parts if p is not None]
        return total(*known) if len(known) == len(parts) else None
    if isinstance(e, Mul):
        with_v = [f for f in e.factors if not f.free_of(v)]
        inner = coefficient(with_v[0], v) if len(with_v) == 1 else None
        return None if inner is None else product(*(f for f in e.factors if f.free_of(v)), inner)
    if isinstance(e, Frac) and e.den.free_of(v):
        inner = coefficient(e.num, v)
        return None if inner is None else quotient(inner, e.den)
    return None


def linear_in(e: Expr, v: Sym) -> tuple[Expr, Expr] | None:
    """``(a, b)`` with ``e = av + b``."""
    rest = substitute(e, {v: ZERO})
    a = coefficient(e, v)
    if a is None or not a.free_of(v):
        a = neat(total(substitute(e, {v: ONE}), minus(rest)))
        if not same(e, total(product(a, v), rest)):
            return None
        return a, neat(rest)
    return a, _rest(e, v)


def _rest(e: Expr, v: Sym) -> Expr:
    """The terms without ``v``, as they are written."""
    if e.free_of(v):
        return e
    if isinstance(e, Neg):
        return minus(_rest(e.arg, v))
    if isinstance(e, Add):
        return total(*(_rest(t, v) for t in e.terms))
    if isinstance(e, Mul):
        ((i, f),) = [(i, f) for i, f in enumerate(e.factors) if not f.free_of(v)]
        return product(*e.factors[:i], _rest(f, v), *e.factors[i + 1 :])
    if isinstance(e, Frac):
        return quotient(_rest(e.num, v), e.den)
    return ZERO


# -- the answer ------------------------------------------------------------------------------------
def either(parts: Iterable[Expr]) -> Expr:
    """``y = … \\text{ or } y = …``"""
    found = tuple(dict.fromkeys(parts))
    return found[0] if len(found) == 1 else Or(found)


def both_signs(q: Question, value: Callable[[int], Expr]) -> Expr:
    """``y = \\pm …``; ``value`` makes the right side for the sign 1 or -1."""
    return Or((q.eq(q.y, value(1)), q.eq(q.y, value(-1))), PM)


def equations(part: Expr) -> tuple[Eq, ...]:
    """``y = \\pm\\sqrt{x}`` as two equations."""
    if isinstance(part, Or):
        return tuple(e for item in part.items for e in equations(item))
    assert isinstance(part, Eq)
    return (part,)


def letters_in(e: Expr) -> set[Sym]:
    return free_letters(e)


def whole_number(e: Expr) -> int | None:
    v = rational_value(e)
    return int(v) if v is not None and v.denominator == 1 else None


def solved(d: Derivation | None) -> tuple[Step, ...]:
    return () if d is None else d.steps


__all__ = [
    "ONE",
    "PM",
    "SURE",
    "ZERO",
    "Method",
    "Names",
    "OdeError",
    "Question",
    "Solution",
    "both_signs",
    "coefficient",
    "either",
    "equations",
    "evaluated",
    "factors_of",
    "functions",
    "is_number",
    "letters_in",
    "linear_in",
    "minus",
    "neat",
    "one_fraction",
    "over_one_line",
    "plain_logarithms",
    "product",
    "quotient",
    "same",
    "shortest",
    "size",
    "solved",
    "terms_of",
    "total",
    "whole_number",
    "without_constants",
    "without_inner",
]
