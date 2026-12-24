r"""Shared pieces of the methods for recurrences (P5.7): a relation read as
``\sum_j c_j(n)\, a_{n+j} = g(n)``, the letters for constants and helpers, and what a
method returns."""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass, field, replace
from fractions import Fraction
from itertools import chain, count
from math import gcd, lcm
from typing import Final

from incal.algebra.closed_form import closed_form
from incal.algebra.factorials import shifted
from incal.core.rules import Context
from incal.core.steps import Level, Step, VStatus
from incal.ir.build import add, mul, neg, num, sub
from incal.ir.nodes import (
    COMBINATORIAL,
    Add,
    And,
    Apply,
    Eq,
    Expr,
    Frac,
    Int,
    Meta,
    Mul,
    Neg,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.sequences import elements
from incal.ir.subst import substitute
from incal.solvers.analysis import common as analysis
from incal.solvers.recurrences.exact import constant_of, expression
from incal.solvers.sums import solve_sums
from incal.solvers.sums.forms import combined, size
from incal.verify.check import equivalent
from incal.verify.recurrences import Initial, Recurrence, product, shift

SYSTEM: Final = Meta(hints=("system",))
LIST: Final = Meta(hints=("bare",))


class RecurrenceError(Exception):
    """A recurrence without an answer: ``key`` is the message that says why."""

    def __init__(self, key: str, **params: Expr | str | int) -> None:
        super().__init__(key)
        self.key = key
        self.params = params


@dataclass(frozen=True)
class Solution:
    """The formulas of the sequences and the steps to them."""

    formulas: Mapping[str, Expr]
    steps: tuple[Step, ...]
    constants: tuple[Sym, ...] = ()
    """The letters that any number can be put in for."""
    conditions: tuple[Expr, ...] = ()
    """What has to hold for other letters: ``r \\ne 1``."""

    def after(self, steps: Iterable[Step]) -> Solution:
        """The same formulas, with steps in front."""
        return replace(self, steps=(*steps, *self.steps))


type Solve = Callable[[Recurrence, "Names", Context], Solution | None]
"""The solver for a recurrence that a method leads to."""


# -- letters ---------------------------------------------------------------------------------------
@dataclass
class Names:
    """The letters in use; new ones are taken from a list in order."""

    used: set[str] = field(default_factory=set)
    given: frozenset[str] = frozenset()
    numbered: int | None = None
    """How many of ``C_1``, ``C_2``, … are used, for several sequences."""

    @staticmethod
    def of(rec: Recurrence) -> Names:
        found = {rec.n.name, *rec.names}
        for e in (*rec.equations, *(i.value for i in rec.initial)):
            found |= {s.name for s in e.free_symbols()}
        found |= {name.partition("_")[0] for name in found}
        return Names(found, frozenset(found))

    def new(self, wanted: str) -> str:
        """The first name in ``wanted`` (separated by spaces) that is not in
        use."""
        letters = wanted.split()
        more = (f"{letters[0]}_{i}" for i in count(1))
        name = next(w for w in chain(letters, more) if w not in self.used)
        self.used.add(name)
        return name

    def free(self, wanted: str) -> str:
        """The first name that the problem does not use, for the index of a
        sum."""
        letters = wanted.split()
        return next((w for w in letters if w not in self.given), letters[-1])

    def constants(self, size: int) -> tuple[Sym, ...]:
        """``C``, or ``C_1``, ``C_2``, …"""
        if self.numbered is not None:
            first = self.numbered + 1
            self.numbered += size
            return tuple(Sym(f"C_{i}") for i in range(first, first + size))
        letter = self.new("C K D M")
        if size == 1:
            return (Sym(letter),)
        return tuple(Sym(f"{letter}_{i}") for i in range(1, size + 1))


# -- a linear relation -----------------------------------------------------------------------------
@dataclass(frozen=True)
class Linear:
    """``\\sum_j c_j(n)\\, a_{n+j} = g(n)`` for one sequence."""

    name: str
    coefficients: Mapping[int, Expr]
    right: Expr

    @property
    def low(self) -> int:
        return min(self.coefficients)

    @property
    def high(self) -> int:
        return max(self.coefficients)

    @property
    def order(self) -> int:
        return self.high - self.low

    @property
    def is_homogeneous(self) -> bool:
        return self.right == Int(0)

    def coefficient(self, j: int) -> Expr:
        return self.coefficients.get(j, Int(0))

    def rational(self) -> list[Fraction] | None:
        """The coefficients from the lowest element up, when they are
        rational numbers."""
        found = [rational_value(self.coefficient(self.low + i)) for i in range(self.order + 1)]
        known = [q for q in found if q is not None]
        return known if len(known) == len(found) else None

    def times(self, q: Fraction) -> Linear:
        return Linear(
            self.name,
            {j: worked(mul(num(q), c)) for j, c in self.coefficients.items()},
            worked(mul(num(q), self.right)),
        )

    def whole(self) -> Linear:
        """With whole coefficients without a common factor and a positive
        first one, when they are rational."""
        found = self.rational()
        if found is None:
            first = self.coefficients[self.high]
            return self.times(Fraction(-1)) if isinstance(first, Neg) else self
        below = lcm(*(q.denominator for q in found))
        tops = [int(q * below) for q in found]
        q = Fraction(below, gcd(*tops))
        return self.times(-q if tops[-1] < 0 else q) if q != 1 or tops[-1] < 0 else self

    def written(self, rec: Recurrence, name: str | None = None, right: Expr | None = None) -> Eq:
        """``a_{n+2} - 5a_{n+1} + 6a_n = g(n)``, with another name or right
        side when they are given."""
        terms = [
            times(self.coefficients[j], rec.element(name or self.name, shifted(rec.n, j)))
            for j in sorted(self.coefficients, reverse=True)
        ]
        return Eq(add(*terms), self.right if right is None else right)


def times(c: Expr, e: Expr) -> Expr:
    """``c \\cdot e``, with the sign of a number in front."""
    q = rational_value(c)
    if q is not None:
        if not q:
            return Int(0)
        if abs(q) == 1:
            return e if q > 0 else neg(e)
        top, below = (e.num, e.den) if isinstance(e, Frac) and q.denominator != 1 else (e, Int(1))
        factors = top.factors if isinstance(top, Mul) else (top,)
        top = product(num(Fraction(abs(q.numerator))), *factors)
        below = product(num(Fraction(q.denominator)), below)
        size_ = top if below == Int(1) else Frac(top, below)
        return size_ if q > 0 else neg(size_)
    if isinstance(c, Neg):
        return neg(times(c.arg, e))
    if isinstance(c, Add) and all(isinstance(t, Neg) for t in c.terms):
        return neg(mul(add(*(t.arg for t in c.terms if isinstance(t, Neg))), e))
    return mul(*(c.factors if isinstance(c, Mul) else (c,)), e)


def read_linear(rec: Recurrence, eq: Eq) -> Linear | None:
    """``eq`` as a linear relation of one sequence, or ``None``."""
    names = {e.fn for e in elements(eq)}
    if len(names) != 1:
        return None
    parts = linear_parts(rec, eq)
    if parts is None:
        return None
    found, rest = parts
    kept = {j: c for (_, j), c in found.items() if c != Int(0)}
    if not kept:
        return None
    return Linear(next(iter(names)), kept, worked(neg(rest)))


def linear_parts(rec: Recurrence, eq: Eq) -> tuple[dict[tuple[str, int], Expr], Expr] | None:
    """The coefficient of each element in ``lhs - rhs``, and the part
    without elements."""
    d, letters = lettered(rec, eq)
    nothing: dict[Expr, Expr] = dict.fromkeys(letters.values(), Int(0))
    rest = worked(substitute(d, nothing))
    out: dict[tuple[str, int], Expr] = {}
    again: list[Expr] = [rest]
    for place, v in letters.items():
        front = _front(d, v)
        if front is None or not all(front.free_of(w) for w in letters.values()):
            front = sub(substitute(d, {**nothing, v: Int(1)}), rest)
        c = worked(front)
        out[place] = c
        again.append(mul(c, v))
    if equivalent(d, add(*again)).status not in (VStatus.PASSED, VStatus.NUMERIC):
        return None
    return out, rest


def _front(e: Expr, v: Sym) -> Expr | None:
    """What stands before ``v`` in ``e``, read from how ``e`` is written, or
    ``None`` when ``v`` is not just a factor of terms."""
    if e.free_of(v):
        return Int(0)
    if e == v:
        return Int(1)
    if isinstance(e, Neg):
        inner = _front(e.arg, v)
        return None if inner is None else neg(inner)
    if isinstance(e, Add):
        parts = [_front(t, v) for t in e.terms]
        kept = [p for p in parts if p is not None and p != Int(0)]
        return None if None in parts else add(*kept) if kept else Int(0)
    if isinstance(e, Mul):
        with_v = [f for f in e.factors if not f.free_of(v)]
        inner = _front(with_v[0], v) if len(with_v) == 1 else None
        return None if inner is None else product(*(f for f in e.factors if f.free_of(v)), inner)
    if isinstance(e, Frac) and e.den.free_of(v):
        inner = _front(e.num, v)
        return None if inner is None else Frac(inner, e.den)
    return None


def lettered(rec: Recurrence, eq: Eq) -> tuple[Expr, dict[tuple[str, int], Sym]]:
    """``lhs - rhs`` with a letter for each element."""
    letters: dict[tuple[str, int], Sym] = {}
    new: dict[Expr, Expr] = {}
    for e in elements(eq):
        place = (e.fn, shift(e, rec.n))
        letters.setdefault(place, Sym(f"{e.fn}#{place[1]}"))
        new[e] = letters[place]
    return sub(substitute(eq.lhs, new), substitute(eq.rhs, new)), letters


def worked(e: Expr) -> Expr:
    """``e`` worked out: numbers put together, polynomials in factors."""
    return closed_form(e)


def inner_problem(rec: Recurrence, equations: Iterable[Eq], given: Iterable[Initial]) -> Recurrence:
    """The recurrence that a substitution leads to, for the same ``n``."""
    eqs, values = tuple(equations), tuple(given)
    names = tuple(dict.fromkeys(e.fn for eq in eqs for e in elements(eq)))
    return replace(rec, names=names, equations=eqs, initial=values, base=1)


def substituted(  # noqa: PLR0917 - the parts of the method
    rec: Recurrence,
    key: str,
    new: tuple[str, Expr],
    inner: Recurrence,
    solved: Solution,
    back: Expr,
    params: Mapping[str, Expr | str | int] | None = None,
) -> Solution:
    """The steps of a method that solves a simpler recurrence first: the new
    sequence (``b_n = a_n + 1``), its recurrence, its formula, and back."""
    name, meaning = new
    (old,) = rec.names
    problem = problem_of(inner)
    said = {"new": formula(rec, name, meaning), **(params or {})}
    first = fact("rec.substitution", f"rec-{key}", problem_of(rec), problem, said)
    value = formula(rec, name, solved.formulas[name])
    second = fact("rec.inner", "rec-inner", problem, value, children=solved.steps)
    third = fact(
        "rec.back",
        "rec-back",
        value,
        formula(rec, old, back),
        {"new": formula(rec, name, meaning)},
    )
    named = replace(first, bindings=((name, meaning),))
    steps = (named, second, replace(third, bindings=((name, meaning),)))
    return Solution({old: back}, steps, solved.constants, solved.conditions)


def value_of(e: Expr, n: Sym) -> Expr:
    """A constant as a textbook writes it: ``1 + \\sqrt{2}``."""
    c = constant_of(e, n)
    return worked(e) if c is None or c.rational is not None else expression(c)


def moved(e: Expr, n: Sym, by: int) -> Expr:
    """``e`` with ``n + by`` for ``n``: ``\\frac{1}{k}`` for ``\\frac{1}{(k - 1) +
    1}``."""
    return cancelled(substitute(e, {n: shifted(n, by)})) if by else e


def cancelled(e: Expr) -> Expr:
    """``e`` with its sums worked out and its factorials cancelled:
    ``\\frac{n!}{(n + 1)!} = \\frac{1}{n + 1}``."""
    out = _sums_worked(e)
    if any(isinstance(x, Apply) and x.fn in COMBINATORIAL for _, x in out.walk()):
        found = solve_sums(out, Context())
        return out if found is None else found.result
    return worked(out)


def _sums_worked(e: Expr) -> Expr:
    kids = e.children()
    new = tuple(_sums_worked(c) for c in kids)
    out = e if new == kids else e.rebuild(new)
    return combined(out) if isinstance(out, Add) else out


def flat(*parts: Expr) -> Expr:
    """``a + b`` without brackets around sums, and without 0."""
    terms = [t for e in parts for t in (e.terms if isinstance(e, Add) else (e,))]
    kept = [t for t in terms if t != Int(0)]
    return add(*kept) if kept else Int(0)


def shortest(*parts: Expr) -> Expr:
    """The sum of the parts worked out as a whole, or each part alone when
    that is shorter: ``2 \\cdot 3^{n-1} - 1`` for ``\\frac{2 \\cdot 3^n - 3}{3}``."""
    terms = flat(*parts)
    alone = flat(*(worked(t) for t in (terms.terms if isinstance(terms, Add) else (terms,))))
    ways = [worked(terms), positive_first(alone)]
    return min(ways, key=lambda e: (any(isinstance(x, Frac) for _, x in e.walk()), size(e)))


def positive_first(e: Expr) -> Expr:
    if not isinstance(e, Add) or not isinstance(e.terms[0], Neg):
        return e
    first = next((i for i, t in enumerate(e.terms) if not isinstance(t, Neg)), 0)
    return Add((e.terms[first], *e.terms[:first], *e.terms[first + 1 :]))


def fact(
    rule_id: str,
    message: str,
    before: Expr,
    after: Expr,
    params: Mapping[str, Expr | str | int] | None = None,
    *,
    children: tuple[Step, ...] = (),
    level: Level = Level.MAJOR,
) -> Step:
    """A step, with the letter of the indices as ``n`` for its text."""
    letters = [s for e in (before, after) for x in elements(e) for s in x.args[0].free_symbols()]
    whole = {**({"n": letters[0]} if letters else {}), **(params or {})}
    return analysis.fact(rule_id, message, before, after, whole, children=children, level=level)


def listed(items: Iterable[Expr]) -> Expr:
    """``a_{n+1} = …,\\ a_0 = …``"""
    found = tuple(items)
    return found[0] if len(found) == 1 else Tuple(found, LIST)


def system(items: Iterable[Expr]) -> Expr:
    found = tuple(items)
    return found[0] if len(found) == 1 else And(found, SYSTEM)


def formula(rec: Recurrence, name: str, value: Expr) -> Eq:
    """``a_n = …``"""
    return Eq(rec.element(name, rec.n), value)


def whole_answer(rec: Recurrence, formulas: Mapping[str, Expr]) -> Expr:
    """``a_n = …``, or a list of these for several sequences."""
    return listed(formula(rec, name, formulas[name]) for name in rec.names)


def problem_of(rec: Recurrence) -> Expr:
    """The recurrences with their first values."""
    given = [Eq(rec.element(i.name, Int(i.place)), i.value) for i in rec.initial]
    return listed([*rec.equations, *given])


__all__ = [
    "Linear",
    "Names",
    "RecurrenceError",
    "Solution",
    "Solve",
    "cancelled",
    "fact",
    "flat",
    "formula",
    "inner_problem",
    "lettered",
    "linear_parts",
    "listed",
    "moved",
    "positive_first",
    "problem_of",
    "read_linear",
    "shortest",
    "substituted",
    "system",
    "times",
    "value_of",
    "whole_answer",
    "worked",
]
