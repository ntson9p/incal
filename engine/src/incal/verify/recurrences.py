r"""Certificates for recurrences (ADR-0019 §6, P5.7).

**The closed form** ``a_n = F(n)`` of a recurrence with first values:

1. ``F`` has the given values (compared exactly), and
2. put in for ``a_n``, ``a_{n+1}``, … it makes the recurrence an equality for
   every whole ``n``: as a sum of terms ``c n^k \rho^n`` whose coefficients are
   all 0 (:mod:`incal.verify.exponential_polynomials`), or by the checks of
   :func:`incal.verify.equivalent` (factorials, products, sums), and it has a
   value at the first ``n``.

The first values and the recurrence give every later element, so the sequence
is ``F``.

**The general solution** ``a_n = F(n, C_1, …, C_k)`` also has to reach every
sequence that satisfies the recurrence. The recurrence can be solved for its
highest element at every ``n``, so a solution is given by its first ``k``
elements, and every choice of these comes from some ``C_1, …, C_k``: they are
linear in the constants with a determinant that is not 0. For a recurrence that
is not linear, ``C`` is the first element itself.

**Steps from one recurrence to another** (``b_n = \frac{1}{a_n}`` satisfies
``b_{n+1} = b_n + 1``) are checked on solutions: random first elements, the
next ones worked out from the recurrence as exact fractions, and the new
relation tested on them (:class:`Orbit`).
"""

from __future__ import annotations

import random
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Final

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.build import add, mul, neg, num, sub
from incal.ir.nodes import (
    Add,
    Apply,
    BigOperator,
    Domain,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Mul,
    Ne,
    Neg,
    Pow,
    Root,
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.sequences import element, elements
from incal.ir.subst import free_letters, substitute
from incal.verify.check import SymbolicCheck, equivalent, seed_for
from incal.verify.constants import ZERO, UndecidedError, UnsupportedError
from incal.verify.denominators import Denominator, defined, denominators, never_zero_from, zero_from
from incal.verify.evaluate import exact_value, mp_value
from incal.verify.exponential_polynomials import UNIT, read, vanishes
from incal.verify.towers import tower_vanishes

DIGITS: Final = 50
CLOSE: Final = mpmath.mpf(10) ** -30
FIRST: Final = 8
"""The recurrence is also compared at this many first ``n``."""
_INDEX: Final = Sym("k#", Domain.INTEGER)
ORBITS: Final = 3
LENGTH: Final = 12
"""Elements worked out after the first ones to test another relation."""
MAX_SHOWN: Final = 10**12
"""The longest numerator and denominator of an element that is shown."""

_ORDER: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)
_UNDECIDED: Final = (UndecidedError, UnsupportedError)
Number = Any
"""A :class:`~fractions.Fraction` or an mpmath number."""


@dataclass(frozen=True)
class Initial:
    """``a_0 = 1``: the element of ``name`` at ``place``."""

    name: str
    place: int
    value: Expr


@dataclass(frozen=True)
class Recurrence:
    """Relations between the elements of one or more sequences.

    They hold for every whole ``n`` for which no index is below ``start``.
    With a ``base`` ``b`` above 1 the indices are ``n`` and ``\\frac{n}{b}``,
    and ``n`` runs through ``start \\cdot b^m``.
    """

    names: tuple[str, ...]
    n: Sym
    equations: tuple[Eq, ...]
    initial: tuple[Initial, ...] = ()
    start: int = 0
    base: int = 1
    call: bool = False
    """The elements are written ``T(n)``."""
    positive: bool = False
    """The elements are not negative (``a_n > 0`` is given)."""
    square: bool = False
    """The elements are written ``y[n]``."""
    inputs: tuple[str, ...] = ()
    """Sequences without a formula that the solution may contain: ``x`` in ``y[n] - y[n-1] =
    x[n]``. Only the Z transform solves such a recurrence."""

    def element(self, name: str, index: Expr) -> Apply:
        return element(name, index, call=self.call, square=self.square)

    @property
    def terms(self) -> tuple[Apply, ...]:
        """``a_n`` (and ``b_n``, …)."""
        return tuple(self.element(name, self.n) for name in self.names)

    def first(self, eq: Eq) -> int:
        """The smallest ``n`` for which ``eq`` is stated."""
        lowest = min((shift(e, self.n) for e in elements(eq)), default=0)
        return self.start - lowest


def shift(e: Apply, n: Sym) -> int:
    """``j`` for ``a_{n+j}``."""
    j = _apart(e.args[0], n, n)
    if j is None:
        raise UnsupportedError("an index that is not n plus a whole number")
    return j


def _apart(a: Expr, b: Expr, n: Sym) -> int | None:
    """``a - b`` when it is the same whole number for every ``n``."""
    gap = sub(a, b)
    if any(s != n for s in gap.free_symbols()):
        return None
    found = {exact_value(gap, {n: Fraction(k)}) for k in (1, 2, 7)}
    (q, *others) = found
    return int(q) if q is not None and not others and q.denominator == 1 else None


# -- the closed form -------------------------------------------------------------------------------
type Formulas = Mapping[str, Expr]
"""The closed form of each sequence, in ``n``."""


def verify_formulas(
    rec: Recurrence,
    formulas: Formulas,
    constants: tuple[Sym, ...] = (),
    conditions: tuple[Expr, ...] = (),
    symbolic: SymbolicCheck | None = None,
) -> Verification:
    """The formulas are the solution of ``rec`` (with ``constants``: all the
    solutions), where the ``conditions`` on other letters hold."""
    found = [_initial(rec, formulas, i, conditions, symbolic) for i in rec.initial]
    found += [satisfied(rec, eq, formulas, conditions, symbolic) for eq in rec.equations]
    if rec.base == 1:
        found += [defined(f, rec.n, rec.start) for f in formulas.values()]
    if rec.positive:
        found += [_not_negative(rec, f) for f in formulas.values()]
    found.append(_complete(rec, formulas, constants, conditions))
    return worst(found)


def ends_at(rec: Recurrence, formulas: Formulas) -> tuple[str, int] | None:
    """The first element that the recurrence has no value for, when the
    formulas show one: ``a_{100}`` for ``a_n = \\frac{1}{n - 100}``."""
    if rec.base > 1:
        return None
    found = []
    for name, f in formulas.items():
        for d in denominators(f, rec.n, rec.start):
            at = zero_from(d) if set(d.e.free_symbols()) == {rec.n} else None
            if at is not None:
                found.append((at, name))
    if not found:
        return None
    place, name = min(found)
    for eq in rec.equations:
        at_place: dict[Expr, Expr] = {rec.n: Int(place - _highest(eq, rec.n))}
        known: dict[Expr, Expr] = {
            x: element_value(rec, formulas[x.fn], int(rational_value(x.args[0]) or 0))
            for x in elements(substitute(eq, at_place))
        }
        for side in (eq.lhs, eq.rhs):
            here = substitute(side, at_place)
            if any(x == rec.element(name, Int(place)) for x in elements(here)):
                continue
            if value_at(substitute(here, known), {}) is None:
                return name, place
    return None


def _not_negative(rec: Recurrence, f: Expr) -> Verification:
    """``a_n \\ge 0``: a root, or compared for the first ``n``."""
    if isinstance(f, Root):
        return Verification(VStatus.PASSED, "a root is not negative")
    letters = {s: Fraction(3) for s in f.free_symbols() if s != rec.n}
    for i in range(FIRST):
        v = value_at(f, {**letters, rec.n: Fraction(rec.start + i)})
        if v is None or v < 0:
            return Verification(VStatus.FAILED, f"not positive at n = {rec.start + i}")
    return Verification(VStatus.NUMERIC, "positive for the first n")


def worst(found: Iterable[Verification]) -> Verification:
    """The least certain of several checks, all of which have to hold."""
    all_ = list(found)
    status = min((v.status for v in all_), key=_ORDER.index)
    said = dict.fromkeys(v.method for v in all_ if v.status is status or v.status in _ORDER[2:])
    return Verification(status, "; ".join(said))


def _initial(
    rec: Recurrence,
    formulas: Formulas,
    given: Initial,
    conditions: tuple[Expr, ...],
    symbolic: SymbolicCheck | None,
) -> Verification:
    at = element_value(rec, formulas[given.name], given.place)
    return same_value(at, given.value, rec.n, conditions, symbolic)


def element_value(rec: Recurrence, formula: Expr, place: int) -> Expr:
    """The formula at ``n = place``."""
    return substitute(formula, {rec.n: Int(place)})


def same_value(
    a: Expr,
    b: Expr,
    n: Sym,
    conditions: tuple[Expr, ...] = (),
    symbolic: SymbolicCheck | None = None,
) -> Verification:
    """Two values without ``n`` are equal."""
    v = identical(a, b, n, conditions=conditions, symbolic=symbolic)
    return Verification(v.status, f"the first values ({v.method})")


def identical(  # noqa: PLR0917 - the parts of the question
    a: Expr,
    b: Expr,
    n: Sym,
    first: int = 0,
    conditions: tuple[Expr, ...] = (),
    symbolic: SymbolicCheck | None = None,
) -> Verification:
    """``a = b`` for every whole ``n`` from ``first`` on, by a proof when there is
    one."""
    proof = _proof(a, b, n, first, conditions)
    if proof is not None:
        return Verification(VStatus.PASSED, proof)
    return equivalent(a, b, symbolic, conditions=(*conditions, Ge(n, Int(first))))


def _proof(a: Expr, b: Expr, n: Sym, first: int, conditions: tuple[Expr, ...]) -> str | None:
    sides = [(a, b)]
    if (other := _without_roots(a, b)) != (a, b):
        sides.append(other)
    for lhs, rhs in sides:
        d = sub(lhs, rhs)
        top, below = one_fraction(d)
        for e, method in ((d, "all coefficients are 0"), (top, "over one denominator")):
            if e is top and below == Int(1):
                continue
            try:
                if vanishes(e, n):
                    return method
            except _UNDECIDED:
                pass
        if _is_tower(lhs, rhs, n, first, conditions):
            return "the exponents are equal"
    return None


def put_in(rec: Recurrence, e: Expr, formulas: Formulas) -> Expr:
    """``e`` with each element replaced by its formula."""
    known: dict[Expr, Expr] = {
        x: substitute(formulas[x.fn], {rec.n: x.args[0]}) for x in elements(e) if x.fn in formulas
    }
    return substitute(e, known)


def satisfied(
    rec: Recurrence,
    eq: Eq,
    formulas: Formulas,
    conditions: tuple[Expr, ...] = (),
    symbolic: SymbolicCheck | None = None,
) -> Verification:
    """``eq`` holds for every whole ``n`` when the elements are the values of
    the formulas."""
    lhs, rhs = put_in(rec, eq.lhs, formulas), put_in(rec, eq.rhs, formulas)
    n = rec.n
    first = 1 if rec.base > 1 else rec.first(eq)
    if rec.base > 1:
        lhs, rhs = (on_powers(e, n, rec.base, rec.start) for e in (lhs, rhs))
    wrong = _at_first(lhs, rhs, n, first)
    if wrong is not None:
        return wrong
    lhs, rhs = _sums_apart(n, lhs, rhs)
    v = identical(lhs, rhs, n, first, conditions, symbolic)
    return Verification(v.status, f"the recurrence for every n ({v.method})")


def _is_tower(lhs: Expr, rhs: Expr, n: Sym, first: int, conditions: tuple[Expr, ...] = ()) -> bool:
    """``(3^{2^n})^2 = 3^{2^{n+1}}``: counted from the first ``n``, so that
    ``2^{n-1}`` is a whole number."""
    here: dict[Expr, Expr] = {n: add(n, Int(first))} if first else {}
    d = sub(*(substitute(e, here) for e in (lhs, rhs)))
    positive = [
        c.lhs
        for c in conditions
        if isinstance(c, (Gt, Ge)) and isinstance(c.lhs, Sym) and c.rhs == Int(0)
    ]
    for e in (d, one_fraction(d)[0]):
        try:
            if tower_vanishes(e, n, positive):
                return True
        except _UNDECIDED:
            pass
    return False


def _without_roots(lhs: Expr, rhs: Expr) -> tuple[Expr, Expr]:
    """``n + 2 = (n + 1) + 1`` for ``\\sqrt{n+2} = \\sqrt{\\sqrt{n+1}^2 + 1}``."""
    sides = [_squares(e) for e in (lhs, rhs)]
    a, b = sides
    if isinstance(a, Root) and isinstance(b, Root) and a.index == b.index:
        return a.radicand, b.radicand
    return a, b


def _squares(e: Expr) -> Expr:
    kids = tuple(_squares(c) for c in e.children())
    out = e.rebuild(kids) if kids else e
    if isinstance(out, Pow) and isinstance(out.base, Root) and out.exp == out.base.index:
        return out.base.radicand
    return out


def one_fraction(e: Expr) -> tuple[Expr, Expr]:
    """``e`` as a numerator and a denominator, not multiplied out."""
    if isinstance(e, Frac):
        a, b = one_fraction(e.num)
        c, d = one_fraction(e.den)
        return product(a, d), product(b, c)
    if isinstance(e, Neg):
        a, b = one_fraction(e.arg)
        return neg(a), b
    if isinstance(e, Add):
        parts = [one_fraction(t) for t in e.terms]
        below = tuple(dict.fromkeys(d for _, d in parts if d != Int(1)))
        tops = [product(t, *(d for d in below if d != own)) for t, own in parts]
        return add(*tops), product(*below)
    if isinstance(e, Mul):
        pairs = [one_fraction(t) for t in e.factors]
        return product(*(a for a, _ in pairs)), product(*(b for _, b in pairs))
    if isinstance(e, Pow) and isinstance(e.exp, Int) and e.exp.value > 0:
        a, b = one_fraction(e.base)
        return Pow(a, e.exp), Int(1) if b == Int(1) else Pow(b, e.exp)
    return e, Int(1)


def product(*factors: Expr) -> Expr:
    """The product without factors 1."""
    kept = [f for f in factors if f != Int(1)]
    return mul(*kept) if len(kept) > 1 else kept[0] if kept else Int(1)


def _sums_apart(n: Sym, *sides: Expr) -> tuple[Expr, ...]:
    """The sides with one letter for a sum (or product) up to ``n`` and up to
    ``n + 1``: the longer one is the letter and its last terms. The bounds are
    such that the sums have no negative length from the first ``n`` on, because
    each side has a value there (:func:`_at_first`)."""
    found: dict[tuple[type[BigOperator], Expr, Expr], list[BigOperator]] = {}
    for e in sides:
        for _, x in e.walk():
            if isinstance(x, BigOperator) and x.lower.free_symbols() == ():
                term = substitute(x.expr, {x.var: _INDEX})
                kept = found.setdefault((type(x), term, x.lower), [])
                if x not in kept:
                    kept.append(x)
    new: dict[Expr, Expr] = {}
    for i, ((kind, term, _), sums) in enumerate(found.items()):
        lengths = [_apart(x.upper, sums[0].upper, n) for x in sums]
        known = [j for j in lengths if j is not None]
        if len(known) != len(sums) or max(known) - min(known) > FIRST:
            continue
        shortest = sums[known.index(min(known))]
        letter = Sym(f"sum#{i}")
        for x, more in zip(sums, known, strict=True):
            tail = [
                substitute(term, {_INDEX: add(shortest.upper, Int(j + 1))})
                for j in range(more - min(known))
            ]
            together = add if kind is Sum else mul
            new[x] = together(letter, *tail) if tail else letter
    return tuple(substitute(e, new) if new else e for e in sides)


def on_powers(e: Expr, n: Sym, base: int, start: int) -> Expr:
    """``e`` for ``n = s b^m``, with ``n`` for the exponent ``m``: ``\\ln n`` is
    ``m \\ln b + \\ln s``, and ``n^p`` is ``s^p (b^p)^m``."""
    b, s = Int(base), Int(start)
    whole_start = next((j for j in range(20) if base**j == start), None)

    def view(x: Expr) -> Expr:
        if x == n:
            return mul(s, Pow(b, n))
        if isinstance(x, Apply) and x.fn in ("ln", "log"):
            of = _over_power(x.args[-1], n, base)
            if of is not None and x.args[0] == b and whole_start is not None:
                return add(n, Int(whole_start - of)) if whole_start != of else n
            if of is not None:
                whole = add(mul(add(n, Int(-of)), Apply("ln", (b,))), Apply("ln", (s,)))
                return (
                    whole if x.fn == "ln" else mul(whole, Pow(Apply("ln", (x.args[0],)), Int(-1)))
                )
        if isinstance(x, Pow) and x.exp.free_of(n):
            of = _over_power(x.base, n, base)
            if of is not None:
                return mul(Pow(s, x.exp), Pow(Pow(b, x.exp), add(n, Int(-of))))
        kids = x.children()
        new = tuple(view(c) for c in kids)
        return x if new == kids else x.rebuild(new)

    return view(e)


def _over_power(e: Expr, n: Sym, base: int) -> int | None:
    """``j`` for ``\\frac{n}{b^j}``."""
    q = exact_value(e, {n: Fraction(1)})
    if q is None or e.free_of(n) or exact_value(e, {n: Fraction(3)}) != 3 * q:
        return None
    for j in range(4):
        if q * base**j == 1:
            return j
    return None


def _at_first(lhs: Expr, rhs: Expr, n: Sym, first: int) -> Verification | None:
    """What is wrong at the first ``n``: a side without a value there, or
    different values."""
    letters = sorted({s for e in (lhs, rhs) for s in e.free_symbols()} - {n}, key=lambda s: s.name)
    rng = random.Random(seed_for(lhs, rhs))
    draws = {s: Fraction(rng.randint(2, 30), rng.randint(1, 4)) for s in letters}
    for i in range(FIRST):
        at = {**draws, n: Fraction(first + i)}
        u, v = (value_at(e, at) for e in (lhs, rhs))
        if u is None or v is None:
            if letters and not any(_part_without_value(e, n, first + i) for e in (lhs, rhs)):
                return None  # a condition on a letter may not hold
            return Verification(VStatus.FAILED, f"no value at n = {first + i}")
        if not _same(u, v):
            return Verification(VStatus.FAILED, f"the recurrence fails at n = {first + i}")
    return None


def _part_without_value(e: Expr, n: Sym, place: int) -> bool:
    """A part with no letter but ``n`` that has no value: ``0^n`` at 0."""
    if e.free_symbols() == (n,) and value_at(e, {n: Fraction(place)}) is None:
        return True
    return any(_part_without_value(c, n, place) for c in e.children())


def value_at(e: Expr, at: Mapping[Sym, Number]) -> Number | None:
    if all(isinstance(v, Fraction) for v in at.values()):
        q = exact_value(e, at)
        if q is not None:
            return q
    with mpmath.workdps(DIGITS):
        v = mp_value(e, {s: _mp(x) for s, x in at.items()})
        real = isinstance(v, mpmath.mpf) and mpmath.isfinite(v)
        return v if real else None


def _mp(v: Number) -> Number:
    return mpmath.mpf(v.numerator) / v.denominator if isinstance(v, Fraction) else v


def _same(u: Number, v: Number) -> bool:
    if isinstance(u, Fraction) and isinstance(v, Fraction):
        return u == v
    with mpmath.workdps(DIGITS):
        u, v = _mp(u), _mp(v)
        return bool(abs(u - v) <= CLOSE * max(1, abs(u), abs(v)))


def same_number(known: Number, value: Expr) -> bool:
    """``value`` is the number ``known``."""
    v = value_at(value, {})
    return v is not None and _same(known, v)


# -- all the solutions -----------------------------------------------------------------------------
def order(rec: Recurrence, name: str) -> int:
    """How many elements of ``name`` in a row the relations need to go on:
    2 for ``a_{n+2}``, ``a_{n+1}``, ``a_n``."""
    if rec.base > 1:
        return 1
    found = [shift(e, rec.n) for eq in rec.equations for e in elements(eq) if e.fn == name]
    lowest = min(shift(e, rec.n) for eq in rec.equations for e in elements(eq))
    return max(found) - lowest if len(rec.names) > 1 else max(found) - min(found)


def places(rec: Recurrence) -> tuple[tuple[str, int], ...]:
    """The elements that every other one follows from: ``a_0``, ``a_1``."""
    return tuple((name, rec.start + i) for name in rec.names for i in range(order(rec, name)))


def _complete(
    rec: Recurrence, formulas: Formulas, constants: tuple[Sym, ...], conditions: tuple[Expr, ...]
) -> Verification:
    """The formulas, for all values of the constants, are every solution: a
    solution is given by its first elements, and the formulas reach as many of
    these as the given values leave open."""
    if not all(_goes_on(rec, eq, formulas, conditions) for eq in rec.equations):
        return Verification(VStatus.UNKNOWN, "an element may not follow from the ones before")
    first = places(rec)
    if not constants and set(first) <= {(i.name, i.place) for i in rec.initial}:
        return Verification(VStatus.PASSED, "the first values give every element")
    at = [element_value(rec, formulas[name], place) for name, place in first]
    if len(constants) == len(first) == 1 and not rec.initial:
        v = same_value(at[0], constants[0], rec.n, conditions)
        if v.status in _ORDER[2:]:
            return Verification(v.status, "every first element")
    try:
        rows = [_linear_in(v, constants, rec.n, conditions) for v in at]
        fixed = _rank_of_given(rec, first)
    except _UNDECIDED as unknown:
        return Verification(VStatus.UNKNOWN, str(unknown))
    if constants and _rank(rows) < len(constants):
        return Verification(VStatus.FAILED, "the constants are not independent")
    if len(first) - fixed != len(constants):
        return Verification(VStatus.FAILED, f"{len(first) - fixed} constants are needed")
    return Verification(VStatus.PASSED, "every solution: independent constants")


def _goes_on(rec: Recurrence, eq: Eq, formulas: Formulas, conditions: tuple[Expr, ...]) -> bool:
    """``eq`` gives its highest element from the others at every ``n``: it is
    ``c \\cdot a_{n+k} = …`` with ``c \\neq 0``, where ``c`` may depend on
    ``n`` and on the other elements, which are the formulas."""
    found = elements(eq)
    if rec.base > 1:
        tops = [e for e in found if e.args[0] == rec.n]
    else:
        highest = max(shift(e, rec.n) for e in found)
        tops = [e for e in found if shift(e, rec.n) == highest]
    if len(tops) != 1:
        return False
    top = tops[0]
    for one, other in ((eq.lhs, eq.rhs), (eq.rhs, eq.lhs)):
        if one == top and other.free_of(top):
            return True
    if rec.positive and _top_square(eq, top):
        return True
    u = Sym("u#")
    others = [e for e in found if e != top]
    letters: dict[Expr, Expr] = {e: Sym(f"v#{i}") for i, e in enumerate(others)}
    sides = [substitute(side, {**letters, top: u}) for side in (eq.lhs, eq.rhs)]
    first = 1 if rec.base > 1 else rec.first(eq)
    ways = (sub(*(_with(side, u) for side in sides)), one_fraction(sub(*sides))[0])
    for d in ways:
        slope, change, left = (sub(_at(d, u, k + 1), _at(d, u, k)) for k in (0, 1, -1))
        alone = substitute(slope, {v: Int(i + 2) for i, v in enumerate(letters.values())})
        if equivalent(slope, change).status is not VStatus.PASSED:
            continue
        if equivalent(slope, left).status is not VStatus.PASSED:
            continue  # |u| is a line for u > 0 only
        if equivalent(slope, alone).status is VStatus.PASSED:
            return never_zero(alone, rec.n, first)
        if rec.base > 1:
            return False
        back: dict[Expr, Expr] = {v: e for e, v in letters.items()}
        known = [put_in(rec, c.lhs, formulas) for c in conditions if isinstance(c, Ne)]
        return never_zero(put_in(rec, substitute(slope, back), formulas), rec.n, first, known)
    return False


def _top_square(eq: Eq, top: Apply) -> bool:
    """``a_{n+1}^2 = …``, which gives a number that is not negative."""
    square = Pow(top, Int(2))
    return any(
        one == square and other.free_of(top) for one, other in ((eq.lhs, eq.rhs), (eq.rhs, eq.lhs))
    )


def _with(e: Expr, u: Sym) -> Expr:
    """The terms of ``e`` with ``u`` in them."""
    terms = e.terms if isinstance(e, Add) else (e,)
    kept = [t for t in terms if not t.free_of(u)]
    return add(*kept) if kept else Int(0)


def _at(e: Expr, u: Sym, value: int) -> Expr:
    return substitute(e, {u: Int(value)})


def never_zero(c: Expr, n: Sym, first: int, known: Sequence[Expr] = ()) -> bool:
    """``c(n) \\neq 0`` for every whole ``n`` from ``first`` on: one term
    ``c \\rho^n``, a polynomial without such a root, one term that is larger than
    the others together, or what is ``known`` not to be 0 (or 1 over one)."""
    return all(
        _never_zero(part, n, first)
        or any(identical(part, k, n, first).status is VStatus.PASSED for k in known)
        for part in one_fraction(c)
    )


def _never_zero(c: Expr, n: Sym, first: int) -> bool:
    if _is_one_term(c, n):
        return True
    if any(s != n for s in c.free_symbols()):
        return False
    return never_zero_from(Denominator(c, n, first))


def _is_one_term(e: Expr, n: Sym) -> bool:
    """``c \\rho^n`` with other letters, which has no root ``n``."""
    try:
        parts = read(e, n).parts
    except _UNDECIDED:
        return False
    return len(parts) == 1 and all(n not in dict(letters) for _, letters in parts)


def _linear_in(
    e: Expr, constants: tuple[Sym, ...], n: Sym, conditions: tuple[Expr, ...]
) -> list[Number]:
    """The coefficients of the constants in a value."""
    try:
        parts = read(e, n).parts
    except _UNDECIDED:
        return _linear_by_values(e, constants, conditions)
    out = [Fraction(0)] * len(constants)
    for (rho, letters), c in parts.items():
        found = [(s, k) for s, k in letters if s in constants]
        if not found:
            continue
        if rho != UNIT or len(letters) != 1 or found[0][1] != 1 or c.im != ZERO:
            return _linear_by_values(e, constants, conditions)
        q = c.re.rational
        out[constants.index(found[0][0])] = c.re.value() if q is None else q
    return out


def _linear_by_values(
    e: Expr, constants: tuple[Sym, ...], conditions: tuple[Expr, ...]
) -> list[Number]:
    """The same for a value with other letters, which get numbers."""
    none: dict[Expr, Expr] = dict.fromkeys(constants, Int(0))
    rest = substitute(e, none)
    slopes = [sub(substitute(e, {**none, c: Int(1)}), rest) for c in constants]
    whole = add(rest, *(mul(k, c) for k, c in zip(slopes, constants, strict=True)))
    if equivalent(e, whole, conditions=conditions).status not in _ORDER[2:]:
        raise UnsupportedError("a value that is not linear in the constants")
    letters = sorted({s for k in slopes for s in k.free_symbols()}, key=lambda s: s.name)
    rng = random.Random(7)
    at = {s: Fraction(rng.randint(2, 40), 7) for s in letters}
    out = [value_at(k, at) for k in slopes]
    if any(v is None for v in out):
        raise UnsupportedError("a value that is not a number")
    return out


def _rank(rows: Sequence[Sequence[Number]]) -> int:
    """The rank of a matrix, by elimination with the largest pivot."""
    left = [list(r) for r in rows]
    rank = 0
    with mpmath.workdps(DIGITS):
        for col in range(len(left[0]) if left else 0):
            below = range(rank, len(left))
            pivot = max(below, key=lambda i: abs(_mp(left[i][col])), default=None)
            if pivot is None or abs(_mp(left[pivot][col])) <= CLOSE:
                continue
            left[rank], left[pivot] = left[pivot], left[rank]
            head = left[rank]
            for row in left[rank + 1 :]:
                q = _over(row[col], head[col])
                for j in range(col, len(row)):
                    row[j] = _minus(row[j], _times(q, head[j]))
            rank += 1
    return rank


def _over(a: Number, b: Number) -> Number:
    exact = isinstance(a, Fraction) and isinstance(b, Fraction)
    return a / b if exact else _mp(a) / _mp(b)


def _times(a: Number, b: Number) -> Number:
    exact = isinstance(a, Fraction) and isinstance(b, Fraction)
    return a * b if exact else _mp(a) * _mp(b)


def _minus(a: Number, b: Number) -> Number:
    exact = isinstance(a, Fraction) and isinstance(b, Fraction)
    return a - b if exact else _mp(a) - _mp(b)


def _rank_of_given(rec: Recurrence, first: Sequence[tuple[str, int]]) -> int:
    """How many of the first elements the given values fix: ``a_0`` and
    ``a_2`` fix two when ``a_2`` depends on ``a_1``."""
    given = {(i.name, i.place) for i in rec.initial}
    if given <= set(first):
        return len(given)
    last = max(place for _, place in given)
    zero = Orbit(rec, dict.fromkeys(first, Fraction(0)))
    zero.run(last)
    rows: list[list[Number]] = []
    for one in first:
        unit = Orbit(rec, {p: Fraction(int(p == one)) for p in first})
        unit.run(last)
        rows.append([_minus(unit.values[p], zero.values[p]) for p in sorted(given)])
    return _rank(rows)


# -- solutions worked out --------------------------------------------------------------------------
type Values = Mapping[tuple[str, int], Number]


@dataclass
class Orbit:
    """A solution of a recurrence as numbers, from its first elements."""

    rec: Recurrence
    values: dict[tuple[str, int], Number]
    letters: Mapping[Sym, Fraction] = field(default_factory=dict)
    done: set[tuple[Eq, int]] = field(default_factory=set)
    """The relations that are worked out."""

    def run(self, last: int) -> None:
        """Works out the elements up to the place ``last``."""
        if self.rec.base > 1:
            raise UnsupportedError("an orbit along powers")
        with mpmath.workdps(DIGITS):
            self._run(last)

    def _run(self, last: int) -> None:
        pending = [
            (eq, n)
            for n in range(self.rec.start, last + 1)
            for eq in self.rec.equations
            if n >= self.rec.first(eq)
            and n + _highest(eq, self.rec.n) <= last
            and (eq, n) not in self.done
        ]
        while pending:
            left = [(eq, n) for eq, n in pending if not self._step(eq, n)]
            if len(left) == len(pending):
                raise UnsupportedError("an element that does not follow from the ones before")
            pending = left

    def _step(self, eq: Eq, n: int) -> bool:
        """The one unknown element of ``eq`` at ``n``, when there is one."""
        at = {e: (e.fn, n + shift(e, self.rec.n)) for e in elements(eq)}
        unknown = dict.fromkeys(p for p in at.values() if p not in self.values)
        if not unknown:
            self.done.add((eq, n))
            return True
        if len(unknown) > 1:
            return False
        (new,) = unknown
        points = []
        for u in (Fraction(1), Fraction(2), Fraction(3)):
            d = self._difference(eq, n, at, {new: u})
            if d is None:
                raise NoValueError(*new)
            points.append(d)
        slope = _minus(points[1], points[0])
        if not _same(_minus(points[2], points[1]), slope) or _same(slope, Fraction(0)):
            raise UnsupportedError("a relation that is not linear in its highest element")
        self.values[new] = _minus(Fraction(1), _over(points[0], slope))
        self.done.add((eq, n))
        return True

    def _difference(
        self, eq: Eq, n: int, at: Mapping[Apply, tuple[str, int]], more: Values
    ) -> Number | None:
        u, v = self._sides(eq, n, at, {**self.values, **more})
        return None if u is None or v is None else _minus(u, v)

    def _sides(
        self, eq: Eq, n: int, at: Mapping[Apply, tuple[str, int]], known: Values
    ) -> tuple[Number | None, Number | None]:
        names: dict[Expr, Expr] = {}
        env: dict[Sym, Number] = {self.rec.n: Fraction(n), **self.letters}
        for i, (e, p) in enumerate(at.items()):
            names[e] = u = Sym(f"{e.fn}#{i}")
            env[u] = known[p]
        return value_at(substitute(eq.lhs, names), env), value_at(substitute(eq.rhs, names), env)

    def holds(self, eq: Eq, n: int) -> bool | None:
        """``eq`` for the known elements at ``n``."""
        at = {e: (e.fn, n + shift(e, self.rec.n)) for e in elements(eq)}
        if any(p not in self.values for p in at.values()):
            return None
        u, v = self._sides(eq, n, at, self.values)
        return None if u is None or v is None else _same(u, v)


class NoValueError(UnsupportedError):
    """An element without a real value, as ``\\frac{1}{0}``."""

    def __init__(self, name: str, place: int) -> None:
        super().__init__("an element without a value")
        self.name = name
        self.place = place


def orbit_of(rec: Recurrence) -> Orbit | None:
    """The elements from the first values on, when these are numbers and all
    given."""
    values: dict[tuple[str, int], Number] = {}
    for i in rec.initial:
        v = value_at(i.value, {})
        if v is None:
            return None
        values[i.name, i.place] = v
    first = places(rec)
    if any(p not in values for p in first) or _has_letters(rec):
        return None
    return Orbit(rec, {p: values[p] for p in first})


def _has_letters(rec: Recurrence) -> bool:
    return any(s != rec.n for eq in rec.equations for s in free_letters(eq))


def period_of(rec: Recurrence, most: int) -> tuple[int, tuple[Expr, ...]] | None:
    """The smallest ``p`` with ``a_{n+p} = a_n``, and the elements up to where
    they repeat. This is exact: ``n`` stands in the indices only, and the same
    elements in a row are followed by the same element."""
    if rec.base > 1 or len(rec.names) > 1 or rec.positive:
        return None
    eq = rec.equations[0]
    if not substitute(eq, {e: Int(1) for e in elements(eq)}).free_of(rec.n):
        return None
    orbit = orbit_of(rec)
    if orbit is None:
        return None
    (name,), size = rec.names, order(rec, rec.names[0])
    row: list[Fraction] = []
    for i in range(most + size):
        try:
            orbit.run(rec.start + i)
        except UnsupportedError:
            return None
        v = orbit.values[name, rec.start + i]
        if not isinstance(v, Fraction) or max(abs(v.numerator), v.denominator) > MAX_SHOWN:
            return None
        row.append(v)
        p = i + 1 - size
        if p > 0 and row[p:] == row[:size]:
            return p, tuple(num(v) for v in row)
    return None


def _highest(eq: Eq, n: Sym) -> int:
    return max(shift(e, n) for e in elements(eq))


__all__ = [
    "MAX_SHOWN",
    "Initial",
    "NoValueError",
    "Number",
    "Orbit",
    "Recurrence",
    "element_value",
    "ends_at",
    "identical",
    "never_zero",
    "one_fraction",
    "orbit_of",
    "order",
    "period_of",
    "places",
    "product",
    "put_in",
    "same_number",
    "same_value",
    "satisfied",
    "shift",
    "value_at",
    "verify_formulas",
    "worst",
]
