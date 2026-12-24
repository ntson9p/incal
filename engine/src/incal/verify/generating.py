r"""The certificate for generating functions (ADR-0019 §6, P5.7).

``G(x) = \sum_{n \ge s} a_n x^n`` is a power series whose coefficients follow
from the recurrence, so they can be worked out one after the other, exactly.
Every step of a solution is an equation between such series, and it is checked
by comparing the coefficients of both sides.

Comparing the first coefficients is a proof when both sides are quotients of
polynomials: two of them, ``\frac{P_1}{Q_1}`` and ``\frac{P_2}{Q_2}``, are
equal when their series agree up to the degree of ``P_1 Q_2 - P_2 Q_1``. The
bounds for these degrees (:class:`Size`) come from the way the steps are
written, and for ``G(x)`` itself from the recurrence: with constant
coefficients ``\sum_j c_j a_{n+j} = g(n)`` and ``g(n)`` a sum of terms ``c\,n^k
\rho^n``, the sequence solves a recurrence of order ``K`` with 0 on the right,
so that ``G`` is a quotient of polynomials with a denominator of degree ``K``.
Otherwise (``\ln(1-x)``) the first coefficients agree, which is no proof, and the
status is ``numeric``.

Letters (``a_0``, ``r``) get a few numbers each; a step has to hold for all of
them.
"""

from __future__ import annotations

import random
from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass, field, replace
from fractions import Fraction
from typing import Any, Final

import mpmath

from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import add, mul, num, sub
from incal.ir.nodes import (
    REALS,
    Add,
    And,
    Apply,
    Const,
    ConstKind,
    Eq,
    Expr,
    Frac,
    In,
    Int,
    Le,
    Lt,
    Mul,
    Neg,
    Pow,
    Sum,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.sequences import elements
from incal.ir.subst import free_letters, substitute
from incal.verify.check import SymbolicCheck, equivalent
from incal.verify.constants import ONE, ZERO, Num, UndecidedError, UnsupportedError, inverse
from incal.verify.convergence import constant_value
from incal.verify.exponential_polynomials import Complex, ExpPoly, Letters, read
from incal.verify.local import Expansion, Local, TooShortError
from incal.verify.power_series import line_in, powers_of
from incal.verify.recurrence_steps import verify_recurrence
from incal.verify.recurrences import (
    Initial,
    Recurrence,
    identical,
    shift,
    verify_formulas,
    worst,
)
from incal.verify.series_functions import Domain
from incal.verify.taylor import same_number

CHOICES: Final = 3
"""So many sets of numbers for the letters."""
ENOUGH: Final = 12
"""So many coefficients are compared when this is no proof."""
MOST: Final = 60
_RANK: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)
_OK: Final = (VStatus.PASSED, VStatus.NUMERIC)
_UNDECIDED: Final = (UndecidedError, UnsupportedError)
_INF: Final = Const(ConstKind.INF)
NOTHING: Final = Int(0)
type Place = Mapping[Expr, Expr]


@dataclass(frozen=True)
class Size:
    """A quotient of polynomials with at most these degrees."""

    top: int
    below: int

    def plus(self, other: Size) -> Size:
        return Size(max(self.top + other.below, other.top + self.below), self.below + other.below)

    def times(self, other: Size) -> Size:
        return Size(self.top + other.top, self.below + other.below)

    def over(self, other: Size) -> Size:
        return Size(self.top + other.below, self.below + other.top)


@dataclass(frozen=True)
class Question:
    """``G(x) = \\sum_{n \\ge s} a_n x^n`` for the sequence ``name``: from its
    recurrence, or from its formula when this is known."""

    call: Apply
    """``G(x)``"""
    rec: Recurrence
    name: str
    formula: Expr | None = None

    @property
    def x(self) -> Sym:
        (x,) = self.call.args
        assert isinstance(x, Sym)
        return x


# -- the sequence ----------------------------------------------------------------------------------
@dataclass
class Elements:
    """The elements ``a_s``, ``a_{s+1}``, … exactly, for numbers in the place of
    the letters."""

    q: Question
    place: Place
    values: dict[int, Num] = field(default_factory=dict)
    shifts: tuple[int, ...] = ()
    fronts: tuple[Expr, ...] = ()
    rest: Expr = NOTHING

    def __post_init__(self) -> None:
        q = self.q
        if q.formula is not None:
            return
        (eq,) = q.rec.equations
        n = q.rec.n
        letters = {x: Sym(f"{x.fn}#{shift(x, n)}") for x in elements(eq)}
        new: dict[Expr, Expr] = dict(letters.items())
        d = substitute(sub(substitute(eq.lhs, new), substitute(eq.rhs, new)), self.place)
        nothing: dict[Expr, Expr] = dict.fromkeys(letters.values(), Int(0))
        self.rest = substitute(d, nothing)
        self.shifts = tuple(sorted({shift(x, n) for x in letters}))
        self.fronts = tuple(
            sub(substitute(d, {**nothing, Sym(f"{q.name}#{j}"): Int(1)}), self.rest)
            for j in self.shifts
        )
        whole = Add(
            (
                self.rest,
                *(
                    Mul((c, Sym(f"{q.name}#{j}")))
                    for j, c in zip(self.shifts, self.fronts, strict=True)
                ),
            )
        )
        if equivalent(d, whole).status not in (VStatus.PASSED, VStatus.NUMERIC):
            raise UnsupportedError("a recurrence that is not linear")
        for i in q.rec.initial:
            self.values[i.place] = _number(substitute(i.value, self.place))
        for m in range(q.rec.start, q.rec.start + self.shifts[-1] - self.shifts[0]):
            if m not in self.values:
                self.values[m] = _number(self.place[q.rec.element(q.name, Int(m))])

    def at(self, m: int) -> Num:
        """``a_m``"""
        q, n = self.q, self.q.rec.n
        if m < q.rec.start:
            raise UnsupportedError("an element before the first one")
        if m not in self.values:
            if q.formula is not None:
                self.values[m] = _number(substitute(substitute(q.formula, self.place), {n: Int(m)}))
                return self.values[m]
            by = m - self.shifts[-1]
            here: dict[Expr, Expr] = {n: Int(by)}
            total = _number(substitute(self.rest, here))
            for j, c in zip(self.shifts[:-1], self.fronts[:-1], strict=True):
                total = total + _number(substitute(c, here)) * self.at(by + j)
            front = _number(substitute(self.fronts[-1], here))
            if front.is_nothing:
                raise UnsupportedError("an element without a value")
            self.values[m] = -(total * inverse(front))
        return self.values[m]


def _number(e: Expr) -> Num:
    found = constant_value(e)
    if found is None or found[0]:
        raise UnsupportedError("not a number")
    return found[1]


# -- series ----------------------------------------------------------------------------------------
@dataclass(frozen=True)
class Term:
    """``c(n)\\, a_{n+j}\\, x^{n+h}`` (or without an element)."""

    c: Expr
    element: Apply | None
    h: int


def read_term(s: Sum, x: Sym) -> Term:
    """The term of ``\\sum a_{n+1} x^{n+2}``."""
    n = s.var
    front: list[Expr] = []
    found: list[Apply] = []
    slope, rest = Fraction(0), Fraction(0)
    for b, k in powers_of(s.expr, n):
        if b in elements(s.expr) and not b.free_of(n) and k == Int(1):
            assert isinstance(b, Apply)
            found.append(b)
            continue
        if b != x:
            moving = [e for c in (b, k) for e in elements(c) if not e.free_of(n)]
            if not b.free_of(x) or not k.free_of(x) or moving:
                raise UnsupportedError("not a power series")
            front.append(b if k == Int(1) else Pow(b, k))
            continue
        line = line_in(k, n)
        parts = [None, None] if line is None else [rational_value(e) for e in line]
        if parts[0] is None or parts[1] is None:
            raise UnsupportedError("not a power series")
        slope, rest = slope + parts[0], rest + parts[1]
    if slope != 1 or rest.denominator != 1 or len(found) > 1:
        raise UnsupportedError("not a power series with every power once")
    c = Int(1) if not front else front[0] if len(front) == 1 else Mul(tuple(front))
    return Term(c, found[0] if found else None, int(rest))


class Reader(Expansion):
    """Reads ``G(x)``, its elements and sums with them as series in ``x``."""

    def __init__(self, q: Question, own: Elements, size: int) -> None:
        super().__init__(q.x, ZERO, size)
        self.q = q
        self.own = own

    def _read(self, e: Expr) -> Local:
        q = self.q
        if e == q.call:
            return self._from(q.rec.start, self.own.at)
        if isinstance(e, Apply) and elements(e) == (e,):
            place = rational_value(e.args[0])
            if e.fn != q.name or place is None or place.denominator != 1:
                raise UnsupportedError("an element of another sequence")
            return self.number(self.own.at(int(place)))
        if isinstance(e, Sum) and e.is_infinite:
            return self._of_sum(e)
        return super()._read(e)

    def _from(self, first: int, value: Callable[[int], Num]) -> Local:
        """``\\sum_{m \\ge first} value(m)\\, x^m``"""
        if first < 0:
            raise UnsupportedError("a negative power")
        parts = [Local(m, self._padded(value(m), m)) for m in range(first, self.size)]
        kept = [p for p in parts if not all(c.is_nothing for c in p.c)]
        return self.add(*kept, Local(self.size, ()))

    def _padded(self, c: Num, m: int) -> tuple[Num, ...]:
        return (c, *[ZERO] * (self.size - 1 - m))

    def _of_sum(self, s: Sum) -> Local:
        term = read_term(s, self.x)
        first = rational_value(s.lower)
        if first is None or first.denominator != 1 or s.upper != _INF:
            raise UnsupportedError("not a power series")
        n = s.var

        def value(m: int) -> Num:
            here: dict[Expr, Expr] = {n: Int(m - term.h)}
            c = _number(substitute(term.c, here))
            if term.element is None:
                return c
            at = rational_value(substitute(term.element.args[0], here))
            assert at is not None
            return c * self.own.at(int(at))

        return self._from(int(first) + term.h, value)


# -- degrees ---------------------------------------------------------------------------------------
@dataclass
class Sizes:
    """The degrees of expressions that are quotients of polynomials in ``x``;
    ``None`` for all others."""

    q: Question
    order: int | None = None
    """``K``: the sequence solves a recurrence of this order with constant
    coefficients and 0 on the right side."""

    def __post_init__(self) -> None:
        try:
            self.order = self._order()
        except _UNDECIDED:
            self.order = None

    def _order(self) -> int | None:
        q = self.q
        n = q.rec.n
        if q.formula is not None:
            return _span(read(q.formula, n), n)
        (eq,) = q.rec.equations
        letters: dict[Expr, Expr] = {x: Sym(f"{x.fn}#{shift(x, n)}") for x in elements(eq)}
        names = set(letters.values())
        whole = read(sub(substitute(eq.lhs, letters), substitute(eq.rhs, letters)), n)
        rest: dict[tuple[Complex, Letters], Complex] = {}
        for (rho, powers), c in whole.parts.items():
            known = dict(powers)
            if not names & set(known):
                rest[rho, powers] = c
            elif not _is_one(rho) or n in known:
                return None  # a coefficient that changes with n
        right = _span(ExpPoly(rest), n)
        shifts = [shift(x, n) for x in elements(eq)]
        return None if right is None else right + max(shifts) - min(shifts)

    def of(self, e: Expr) -> Size | None:
        q = self.q
        if e == q.call and q.formula is not None:
            last = last_index(q.formula, q.rec.n)
            if last is not None:
                return Size(last, 0)
        if e == q.call:
            k = self.order
            return None if k is None else Size(q.rec.start + max(k - 1, 0), k)
        if isinstance(e, Sum) and e.is_infinite:
            return self._sum(e)
        if e == q.x:
            return Size(1, 0)
        if e.free_of(q.x):
            return Size(0, 0)
        if isinstance(e, Neg):
            return self.of(e.arg)
        if isinstance(e, (Add, Mul)):
            found = [self.of(c) for c in e.children()]
            known = [s for s in found if s is not None]
            if len(known) != len(found):
                return None
            out = known[0]
            for s in known[1:]:
                out = out.plus(s) if isinstance(e, Add) else out.times(s)
            return out
        if isinstance(e, Frac):
            top, below = self.of(e.num), self.of(e.den)
            return None if top is None or below is None else top.over(below)
        if isinstance(e, Pow):
            power = rational_value(e.exp)
            base = self.of(e.base)
            if power is None or power.denominator != 1 or base is None:
                return None
            size = Size(base.top * abs(int(power)), base.below * abs(int(power)))
            return size if power >= 0 else Size(size.below, size.top)
        return None

    def _sum(self, s: Sum) -> Size | None:
        try:
            term = read_term(s, self.q.x)
            first = rational_value(s.lower)
            last = last_index(term.c, s.var)
            if last is not None and term.element is None:
                return Size(max(last + term.h, 0), 0)
            own = _span(read(term.c, s.var), s.var)
        except _UNDECIDED:
            return None
        k = own
        if term.element is not None:
            if not term.c.free_of(s.var) or self.order is None:
                return None
            k = self.order
        if k is None or first is None:
            return None
        return Size(int(first) + term.h + max(k - 1, 0), k)


def last_index(f: Expr, n: Sym) -> int | None:
    """``N`` for a formula with the factor ``\\binom{N}{n}``, which is 0 for
    ``n > N``."""
    for b, k in powers_of(f, n):
        if isinstance(b, Apply) and b.fn == "binomial" and b.args[1] == n and k == Int(1):
            top = rational_value(b.args[0])
            if top is not None and top.denominator == 1 and top >= 0:
                return int(top)
    return None


def _span(p: ExpPoly, n: Sym) -> int | None:
    """The order of the recurrence that ``p`` solves: each ``\\rho`` counts one
    more than the highest power of ``n`` with it."""
    most: dict[Complex, int] = {}
    for rho, powers in p.parts:
        k = dict(powers).get(n, 0)
        if k < 0:
            return None
        most[rho] = max(most.get(rho, 0), k + 1)
    return sum(most.values())


def _is_one(rho: Complex) -> bool:
    return rho.re.rational == 1 and rho.im == ZERO


# -- the checks ------------------------------------------------------------------------------------
@dataclass
class _Checker:
    q: Question
    conditions: tuple[Expr, ...] = ()
    symbolic: SymbolicCheck | None = None
    places: list[dict[Expr, Expr]] = field(default_factory=list)
    own: list[Elements] = field(default_factory=list)
    sizes: Sizes = field(init=False)

    def __post_init__(self) -> None:
        self.sizes = Sizes(self.q)

    def ready(self, said: Iterable[Expr]) -> None:
        """Numbers for all letters of the problem and its steps."""
        q = self.q
        letters: dict[Expr, None] = {}
        for e in said:
            firsts = [x for x in elements(e) if rational_value(x.args[0]) is not None]
            letters |= dict.fromkeys(firsts)
            letters |= dict.fromkeys(sorted(free_letters(e), key=lambda s: s.name))
        given = {q.rec.element(i.name, Int(i.place)) for i in q.rec.initial}
        spare = [x for x in letters if x not in (q.x, q.rec.n) and x not in given]
        shifts = [shift(x, q.rec.n) for eq in q.rec.equations for x in elements(eq)]
        for m in range(q.rec.start, q.rec.start + max(shifts) - min(shifts)):
            first = q.rec.element(q.name, Int(m))
            if first not in given and first not in spare:
                spare.append(first)
        rng = random.Random(11)
        for _ in range(CHOICES if spare else 1):
            place: dict[Expr, Expr] = {
                x: num(Fraction(rng.randint(2, 60), rng.choice((1, 7)))) for x in spare
            }
            self.places.append(place)
            self.own.append(Elements(q, place))

    # -- equations between series
    def equal(self, a: Expr, b: Expr) -> Verification:
        """``a = b`` as power series in ``x``."""
        one, two = self.sizes.of(a), self.sizes.of(b)
        last, proof = ENOUGH, False
        if one is not None and two is not None:
            need = max(one.top + two.below, two.top + one.below)
            if need <= MOST:
                last, proof = need, True
        worst_ = VStatus.PASSED if proof else VStatus.NUMERIC
        for place, own in zip(self.places, self.own, strict=True):
            for extra in (2, 8, 20):
                try:
                    reader = Reader(self.q, own, last + 1 + extra)
                    u, v = (reader.of(substitute(e, place)) for e in (a, b))
                except TooShortError:
                    continue
                if min(u.end, v.end) > last or (u.is_nothing and v.is_nothing):
                    break
            else:
                return Verification(VStatus.UNKNOWN, "too few coefficients")
            if min(u.v, v.v) < 0:
                return Verification(VStatus.UNKNOWN, "negative powers")
            for k in range(last + 1):
                found = same_number(u.at(k), v.at(k))
                worst_ = min(worst_, found, key=_RANK.index)
                if worst_ is VStatus.FAILED:
                    return Verification(worst_, f"the coefficients of the power {k} differ")
        method = f"exact coefficients up to the power {last}"
        return Verification(worst_, f"{method}, which decide" if proof else method)

    def statement(self, e: Expr) -> Verification:
        assert isinstance(e, Eq)
        return self.equal(e.lhs, e.rhs)

    # -- the steps
    def steps(self, found: Iterable[Step]) -> tuple[Step, ...]:
        return tuple(self.guarded(s) for s in found)

    def guarded(self, step: Step) -> Step:
        try:
            return self.verified(step)
        except _UNDECIDED as unknown:
            reason = str(unknown)
        except (AssertionError, AttributeError, KeyError, StopIteration, ValueError):
            reason = "a step of another form"
        return step.with_verification(Verification(VStatus.UNKNOWN, reason))

    def verified(self, step: Step) -> Step:
        family, _, name = step.rule_id.partition(".")
        if family == "rec":
            return self._of_recurrence((step,))[0]
        check: Callable[[Step], Step | Verification]
        check = getattr(self, f"_{name.replace('-', '_')}")
        found = check(step)
        return found if isinstance(found, Step) else step.with_verification(found)

    def _of_recurrence(self, steps: tuple[Step, ...]) -> tuple[Step, ...]:
        """Steps about the recurrence itself."""
        d = Derivation(steps[0].before, steps[-1].after, steps, 0.0)
        return verify_recurrence(d, self.recurrence()[0], self.conditions, self.symbolic).steps

    def _define(self, s: Step) -> Verification:
        """The definition itself."""
        q = self.q
        assert isinstance(s.after, Eq) and isinstance(s.after.rhs, Sum)
        series = s.after.rhs
        term = read_term(series, q.x)
        fine = (
            s.after.lhs == q.call
            and term.h == 0
            and series.upper == _INF
            and rational_value(series.lower) == q.rec.start
        )
        status = VStatus.PASSED if fine else VStatus.FAILED
        if term.element is not None:
            fine = term.c == Int(1) and term.element == q.rec.element(q.name, series.var)
            status = status if fine else VStatus.FAILED
        elif q.formula is None:
            return Verification(VStatus.UNKNOWN, "a formula that is not known yet")
        else:
            own = substitute(q.formula, {q.rec.n: series.var})
            v = identical(term.c, own, series.var, q.rec.start, self.conditions, self.symbolic)
            return worst([Verification(status, "the definition"), v])
        return Verification(status, "the definition")

    def _stated(self, s: Step) -> Step:
        return replace(s, children=self.steps(s.children), verification=self.statement(s.after))

    _first_terms = _stated
    _add = _with_g = _collect = _divide = _expand = _apart = _known_series = _binomial = (
        _together
    ) = _stated

    def _same(self, s: Step) -> Verification:
        return self.equal(s.before, s.after)

    _part = _known = _factor = _form = _table = _same

    def _sum(self, s: Step) -> Step:
        """The steps inside have been verified before (a sum as a function)."""
        return self._with_own(s, self.equal(s.before, s.after))

    def _function(self, s: Step) -> Step:
        """The steps inside lead from the series to the function. When this is
        a power series in ``x`` (not in ``\\sqrt{x}``), its coefficients are
        compared too."""
        assert isinstance(s.before, Eq) and isinstance(s.after, Eq)
        linked = (
            bool(s.children)
            and s.after.lhs == s.before.lhs == self.q.call
            and s.children[0].before == s.before.rhs
            and any(c.after == s.after.rhs for c in s.children)
        )
        try:
            found = self.statement(s.after)
        except _UNDECIDED as unknown:
            found = Verification(VStatus.UNKNOWN, str(unknown))
        if found.status is VStatus.UNKNOWN and linked:
            found = Verification(VStatus.PASSED, "the steps from the series to the function")
        return self._with_own(s, found)

    def _worked_out(self, s: Step) -> Step:
        """``a_n`` without the sum in its formula."""
        q = self.q
        assert isinstance(s.before, Eq) and isinstance(s.after, Eq) and q.formula is not None
        name = q.rec.element(q.name, q.rec.n)
        (own,) = q.rec.equations
        if s.before.lhs != name or s.after != Eq(name, q.formula) or s.before not in _both(own):
            return s.with_verification(Verification(VStatus.UNKNOWN, "another formula"))
        same = identical(
            s.before.rhs, q.formula, q.rec.n, q.rec.start, self.conditions, self.symbolic
        )
        return self._with_own(s, same)

    def _formula(self, s: Step) -> Step:
        """The recurrence solved, with steps that have been verified before."""
        q = self.q
        assert isinstance(s.after, Eq) and q.formula is not None
        same = s.after == Eq(q.rec.element(q.name, q.rec.n), q.formula)
        status = VStatus.PASSED if same else VStatus.FAILED
        return self._with_own(s, Verification(status, "the formula of the recurrence"))

    def _partial_sums(self, s: Step) -> Verification:
        """``a_n = \\sum_{k=s}^{n} f(k)`` is ``a_{n+1} = a_n + f(n+1)`` with ``a_s =
        f(s)``."""
        q, n = self.q, self.q.rec.n
        assert isinstance(s.before, Eq)
        (whole,) = (e for e in (s.before.lhs, s.before.rhs) if isinstance(e, Sum))
        (eq,), (first,) = q.rec.equations, q.rec.initial
        low = rational_value(whole.lower)
        assert isinstance(eq.rhs, Add) and whole.upper == n and whole.expr.free_of(n)
        places = [q.rec.element(q.name, n), q.rec.element(q.name, add(n, Int(1)))]
        fine = (
            elements(s.before) == (places[0],)
            and elements(eq) == (places[1], places[0])
            and eq.lhs == places[1]
            and first.place == q.rec.start
            and low in {first.place, first.place + 1}
            and _items(s.after) == (eq, Eq(q.rec.element(q.name, Int(first.place)), first.value))
        )
        if not fine:
            return Verification(VStatus.FAILED, "not the sums of these numbers")
        more = substitute(whole.expr, {whole.var: add(n, Int(1))})
        one = identical(
            sub(eq.rhs, places[0]), more, n, first.place, self.conditions, self.symbolic
        )
        start = substitute(whole.expr, {whole.var: whole.lower}) if low == first.place else Int(0)
        two = equivalent(first.value, start)
        return worst([one, two])

    @staticmethod
    def _with_own(s: Step, found: Verification) -> Step:
        own = [c.verification or Verification(VStatus.UNKNOWN, "not checked") for c in s.children]
        if own and found.status in (VStatus.PASSED, VStatus.NUMERIC):
            inner = worst(own)
            found = Verification(inner.status, f"{inner.method}; {found.method}")
        return s.with_verification(found)

    # -- partial fractions
    def _fractions(self, s: Step) -> Step:
        """The numbers in the fractions come from the last step inside."""
        found = self.statement(s.after)
        if not s.children:
            return s.with_verification(found)
        values: dict[Expr, Expr] = {
            eq.lhs: eq.rhs
            for eq in _items(s.children[-1].after)
            if isinstance(eq, Eq) and isinstance(eq.lhs, Sym)
        }
        inner = replace(self, places=[], own=self.own)
        inner.places = [
            {**p, **{k: substitute(v, p) for k, v in values.items()}} for p in self.places
        ]
        return replace(s, children=inner.steps(s.children), verification=found)

    def _clear(self, s: Step) -> Verification:
        return self.statement(s.after)

    def _values(self, s: Step) -> Verification:
        return self.statement(s.before)

    def _compare(self, s: Step) -> Verification:
        """For any numbers in the place of the letters, the equations say that
        the coefficients of the two polynomials are equal."""
        assert isinstance(s.before, Eq)
        equations = _items(s.after)
        rng = random.Random(13)
        for place, own in zip(self.places, self.own, strict=True):
            letters = {k for eq in equations for k in free_letters(eq)}
            here = dict(place)
            for k in sorted(letters, key=lambda s: s.name):
                if not self._is_given(k):
                    here[k] = num(Fraction(rng.randint(2, 90), 7))
            reader = Reader(self.q, own, len(equations) + 4)
            gap = reader.of(substitute(sub(s.before.lhs, s.before.rhs), here))
            for i, eq in enumerate(equations):
                assert isinstance(eq, Eq)
                side = _number(substitute(sub(eq.lhs, eq.rhs), here))
                if not (gap.at(i) + side).is_nothing:
                    return Verification(VStatus.FAILED, f"the coefficients of the power {i} differ")
            size = self.sizes.of(sub(s.before.lhs, s.before.rhs))
            if size is None or size.below or size.top > len(equations) - 1:
                return Verification(VStatus.UNKNOWN, "an equation is missing")
        return Verification(VStatus.PASSED, "the coefficients of every power")

    def _is_given(self, k: Sym) -> bool:
        rec = self.q.rec
        return any(k in free_letters(e) for e in (*rec.equations, *(i.value for i in rec.initial)))

    # -- the elements
    def recurrence(self) -> tuple[Recurrence, dict[Expr, Expr]]:
        """The recurrence with letters for the first elements that are not
        given."""
        rec, name = self.q.rec, self.q.name
        shifts = [shift(x, rec.n) for eq in rec.equations for x in elements(eq)]
        given = {i.place for i in rec.initial}
        new = [
            Initial(name, m, Sym(f"{name}_{m}"))
            for m in range(rec.start, rec.start + max(shifts) - min(shifts))
            if m not in given
        ]
        letters: dict[Expr, Expr] = {rec.element(name, Int(i.place)): i.value for i in new}
        if not new:
            return rec, {}
        initial = tuple(sorted((*rec.initial, *new), key=lambda i: i.place))
        return replace(rec, initial=initial), letters

    def elements_are(self, formula: Expr) -> Verification:
        """``a_n = …`` for the sequence with these first elements."""
        rec, letters = self.recurrence()
        found = {self.q.name: substitute(formula, letters)}
        return verify_formulas(rec, found, (), self.conditions, self.symbolic)

    def _read(self, s: Step) -> Verification:
        q = self.q
        assert isinstance(s.before, Eq) and isinstance(s.after, Eq)
        assert isinstance(s.before.rhs, Sum) and s.after.lhs == q.rec.element(q.name, q.rec.n)
        term = read_term(s.before.rhs, q.x)
        assert term.element is None and term.h == 0
        letters = self.recurrence()[1]
        same = identical(
            substitute(term.c, letters),
            substitute(s.after.rhs, letters),
            q.rec.n,
            q.rec.start,
            self.conditions,
            self.symbolic,
        )
        return worst([same, self.elements_are(s.after.rhs)])

    def _elements(self, s: Step) -> Step:
        assert isinstance(s.after, Eq) and s.after.lhs == self.q.rec.element(
            self.q.name, self.q.rec.n
        )
        children = self._of_recurrence(s.children) if s.children else ()
        return replace(s, children=children, verification=self.elements_are(s.after.rhs))

    # -- where the series is the function
    def region(self, where: Expr, formula: Expr | None, sums: Iterable[Sum]) -> Verification:
        """``-R < x < R`` for the elements ``a_n``: when they are sums of ``c\\,n^k
        \\rho^n``, the series converges if and only if ``|\\rho x| < 1`` for each of
        them. For another formula the convergence of the series is decided. Without a
        formula the denominator has no zero with ``|x| < R``, and the series on the
        right side converges."""
        q = self.q
        formula = q.formula if formula is None else formula
        letters = self.recurrence()[1]
        parts = None
        if formula is not None:
            parts = _parts(_main_part(substitute(formula, letters), q.rec.n), q.rec.n)
        r = radius_of(where, q.x)
        if parts is not None and not parts:
            return Verification(VStatus.PASSED, "every element is 0")
        if parts is not None:
            if r is None or r.is_nothing or not _is_open(where):
                raise UnsupportedError("not an interval around 0")
            size = r * r
            fine = all(
                (size * (rho.re * rho.re + rho.im * rho.im) - ONE).sign() <= 0 for rho, _ in parts
            )
            status = VStatus.PASSED if fine else VStatus.FAILED
            return Verification(status, "the growth of the elements")
        if q.formula is not None and last_index(q.formula, q.rec.n) is not None:
            return Verification(VStatus.PASSED, "a finite sum")
        domain = Domain(q.x, where)
        if q.formula is not None:
            sums = [Sum(mul(q.formula, Pow(q.x, q.rec.n)), q.rec.n, Int(q.rec.start), _INF)]
        if not all(domain.converges(s) for s in sums):
            return Verification(VStatus.UNKNOWN, "where the right side converges")
        if q.formula is not None:
            return Verification(VStatus.PASSED, "the growth of the coefficients")
        if r is None or r.is_nothing or not _is_open(where):
            raise UnsupportedError("not an interval around 0")
        return self._roots_outside(r)

    def _roots_outside(self, r: Num) -> Verification:
        own = self.own[0]
        numbers = [constant_part(c, self.q.rec.n) for c in own.fronts]
        with mpmath.workdps(50):
            found: list[Any] = [mpmath.mpf(0)] * (own.shifts[-1] - own.shifts[0] + 1)
            for j, c in zip(own.shifts, numbers, strict=True):
                found[j - own.shifts[0]] = c.value()
            zeros = mpmath.polyroots(list(reversed(found)), maxsteps=200, extraprec=200)
            most = max(abs(z) for z in zeros)
            fine = most * r.value() <= 1 + mpmath.mpf(10) ** -30
        status = VStatus.NUMERIC if fine else VStatus.FAILED
        return Verification(status, "the zeros of the denominator to 50 digits")


def _both(e: Expr) -> tuple[Expr, ...]:
    """An equation, read from both sides."""
    return (e, Eq(e.rhs, e.lhs)) if isinstance(e, Eq) else (e,)


def constant_part(c: Expr, n: Sym) -> Num:
    """A coefficient that does not change with ``n``."""
    one, two, three = (_number(substitute(c, {n: Int(k)})) for k in (0, 1, 5))
    same = (one - two).is_nothing and (one - three).is_nothing
    if not same or equivalent(c, substitute(c, {n: Int(1)})).status not in _OK:
        raise UnsupportedError("a coefficient that changes")
    return one


def _parts(f: Expr, n: Sym) -> Mapping[tuple[Complex, Letters], Complex] | None:
    try:
        return read(f, n).parts
    except _UNDECIDED:
        return None


def _main_part(f: Expr, n: Sym) -> Expr:
    """``r^n`` for ``r^n \\sin(n\\theta)``, which is not larger, and for ``r^n
    \\binom{m}{n}``: the binomial coefficient grows at most like a power of
    ``n``."""
    factors = f.factors if isinstance(f, Mul) else (f,)
    kept = [e for e in factors if not _is_tame(e, n)]
    if len(kept) == len(factors):
        return f
    return mul(*kept) if kept else Int(1)


def _is_tame(e: Expr, n: Sym) -> bool:
    if not isinstance(e, Apply) or not free_letters(e) - {n}:
        return False
    if e.fn == "binomial":
        return e.args[1] == n and e.args[0].free_of(n)
    return e.fn in {"sin", "cos"}


def _items(e: Expr) -> tuple[Expr, ...]:
    if isinstance(e, And) or (isinstance(e, Tuple) and "bare" in e.hints()):
        return e.children()
    return (e,)


def radius_of(where: Expr, x: Sym) -> Num | None:
    """``R`` for ``-R < x < R``, also with one of the ends; 0 for all numbers."""
    if where == In(x, REALS):
        return ZERO
    if not isinstance(where, And) or len(where.items) != 2:
        return None
    low, high = where.items
    if not isinstance(low, (Lt, Le)) or not isinstance(high, (Lt, Le)):
        return None
    if low.rhs != x or high.lhs != x:
        return None
    a, b = (constant_value(e) for e in (low.lhs, high.rhs))
    if a is None or b is None or a[0] or b[0] or not (a[1] + b[1]).is_nothing:
        return None
    return b[1] if b[1].sign() > 0 else None


def _is_open(where: Expr) -> bool:
    return isinstance(where, And) and all(isinstance(i, Lt) for i in where.items)


# -- a whole solution ------------------------------------------------------------------------------
@dataclass(frozen=True)
class Answer:
    """``G(x) = …`` and ``a_n = …``, and where the series is the function."""

    function: Expr
    formula: Expr | None = None
    where: Expr | None = None


def verify_generating(
    d: Derivation,
    q: Question,
    answer: Answer,
    conditions: tuple[Expr, ...] = (),
    symbolic: SymbolicCheck | None = None,
) -> tuple[Derivation, Verification]:
    """Every step and the answer verified."""
    checker = _Checker(q, conditions, symbolic)
    checker.ready([s.after for s in d.steps] + [e for e in (q.formula, answer.function) if e])
    steps = checker.steps(d.steps)
    try:
        said = [s for s in steps if s.after == Eq(q.call, answer.function)]
        found = [s.verification for s in said[-1:] if s.verification is not None]
        found = found or [checker.equal(q.call, answer.function)]
        if answer.formula is not None and q.formula is None:
            found.append(checker.elements_are(answer.formula))
        if answer.where is not None:
            sums = [
                c.before
                for s in d.steps
                for c in s.children
                if c.rule_id == "gen.sum" and isinstance(c.before, Sum)
            ]
            found.append(checker.region(answer.where, answer.formula, sums))
        own = worst(found)
    except _UNDECIDED as unknown:
        own = Verification(VStatus.UNKNOWN, str(unknown))
    return replace(d, steps=steps), own


__all__ = ["Answer", "Question", "last_index", "radius_of", "verify_generating"]
