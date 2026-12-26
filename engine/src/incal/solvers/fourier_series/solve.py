r"""The Fourier series of a function with its steps (ADR-0022 §4).

1. The form of the series with ``L``, half of the period.
2. An even or odd function has only cosines or only sines, and half of the interval is
   enough.
3. ``a_0``, ``a_n`` and ``b_n``: the integrals by the usual rules, then ``\sin n\pi = 0`` and
   ``\cos n\pi = (-1)^n``; a number ``n`` with a zero denominator by itself.
4. Only the terms that are there: ``n = 2k + 1`` when the even ones are 0.
5. The series, and where it has the value of the function.

A sum of waves such as ``\sin^3 x`` is its own Fourier series after a trigonometric
formula."""

from __future__ import annotations

from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass, field, replace
from functools import cached_property
from itertools import chain, pairwise
from typing import Final

from incal.algebra.simplify import tidy
from incal.core.steps import Derivation, Level, Param, Step
from incal.ir.fourier import COMPLEX, COSINE, SINE
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Claim,
    Const,
    ConstKind,
    Domain,
    Eq,
    Expr,
    Frac,
    Int,
    Integral,
    Le,
    Lt,
    Meta,
    Ne,
    Neg,
    Piecewise,
    Pow,
    Sum,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.fourier_series.common import (
    FourierError,
    Integrate,
    Row,
    angle,
    formula,
    groups,
    joined,
    middle_of,
    named,
    one_fraction,
    over,
    row,
    split,
    step,
    times_wave,
    wave_of,
    with_sign,
)
from incal.solvers.fourier_series.complex_form import ComplexForm
from incal.solvers.fourier_series.moments import Moments, Piece, as_sum, read_pieces
from incal.solvers.fourier_series.numbers import (
    ONE,
    ZERO,
    Family,
    NoFormulaError,
    Values,
    family,
)
from incal.solvers.fourier_series.places import is_nothing, order, without_bars
from incal.solvers.laplace.lowest_terms import NotRationalError, Quotient
from incal.solvers.odes.common import (
    evaluated,
    factors_of,
    minus,
    neat,
    product,
    quotient,
    size,
    terms_of,
    total,
)
from incal.verify.constants import UnsupportedError
from incal.verify.fourier_series import Part, Question
from incal.verify.given import sign_given
from incal.verify.transform_terms import is_zero

INF: Final = Const(ConstKind.INF)
MAX_SPECIAL: Final = 12
FIRST_TERMS: Final = 4
"""The waves in the note with the first terms"""
LONG: Final = 80
"""Longer first terms are cut"""


@dataclass(frozen=True)
class Solution:
    """A series with its steps."""

    d: Derivation
    series: Eq
    where: tuple[Expr, ...]
    """Where the series has the value of the function: ``-\\pi < x < \\pi``, ``x \\ne 0``"""
    needs: tuple[Expr, ...] = ()
    """``a`` is not a whole number"""
    first: Expr | None = None
    """The first terms with their numbers"""
    jumps: tuple[tuple[Expr, Expr], ...] = ()
    """The places at which the series has another value, with this value"""
    said: tuple[Expr, ...] = ()
    """The coefficients of a complex series: ``c_n = \\frac{i(-1)^n}{n}``, ``n \\ne 0``"""


def solve_series(q: Question, integrate: Integrate) -> Solution:
    """The Fourier series of ``q.f``"""
    try:
        return Work(q, without_bars(q.parts, q.x, q.conditions), integrate).solved()
    except (NoFormulaError, UnsupportedError):
        raise FourierError("fourier-series-unknown") from None


@dataclass(frozen=True)
class _Coefficient:
    """``a_n`` or ``b_n`` for all ``n``"""

    fn: str
    values: Values
    special: tuple[tuple[int, Quotient], ...] = ()
    """The values for the numbers ``n`` at which the formula does not hold"""
    family: Family | None = None
    row: Row | None = None

    @property
    def is_zero(self) -> bool:
        return not self.values and all(not v.top for _, v in self.special)


@dataclass
class Work:
    q: Question
    parts: tuple[Part, ...]
    integrate: Integrate
    steps: list[Step] = field(default_factory=list)

    # -- names ---------------------------------------------------------------------------------
    @property
    def x(self) -> Sym:
        return self.q.x

    @cached_property
    def used(self) -> set[str]:
        return {s.name for e in (self.q.f, self.q.low, self.q.high) for s in free_letters(e)} | {
            self.x.name
        }

    def letter(self, choices: str, domain: Domain = Domain.INTEGER) -> Sym:
        name = next(c for c in choices.split() if c not in self.used)
        self.used.add(name)
        return Sym(name, domain)

    @cached_property
    def n(self) -> Sym:
        return self.letter("n m j p")

    @cached_property
    def k(self) -> Sym:
        return self.letter("k m j p r")

    @property
    def name(self) -> Expr:
        assert self.q.name is not None
        return self.q.name

    @cached_property
    def half(self) -> Expr:
        """``L``"""
        if self.q.is_half:
            return self.q.high
        return neat(quotient(total(self.q.high, minus(self.q.low)), Int(2)))

    def wave(self, fn: str, index: Expr) -> Expr:
        """``\\cos\\frac{n\\pi x}{L}``"""
        return Apply(fn, (angle(index, self.half, self.x),))

    # -- even and odd ----------------------------------------------------------------------------
    @cached_property
    def parity(self) -> str:
        """``even`` or ``odd`` for a function on ``-L < x < L`` whose real series is asked for"""
        return "" if self.q.is_half or self.q.form == COMPLEX else self.symmetry

    @cached_property
    def symmetry(self) -> str:
        if not is_nothing(total(self.q.low, self.q.high)):
            return ""
        for kind in ("even", "odd"):
            if all(self._is_mirrored(p, kind) for p in self.right_parts):
                return kind
        return ""

    @cached_property
    def right_parts(self) -> tuple[Part, ...]:
        """The parts on ``0 < x < L``"""
        out: list[Part] = []
        known = self.q.conditions
        for p in self.parts:
            if order(ZERO, p.high, known) <= 0:
                continue
            low = p.low if order(p.low, ZERO, known) <= 0 else ZERO
            out.append(Part(low, p.high, p.f))
        return tuple(out)

    def _is_mirrored(self, p: Part, kind: str) -> bool:
        known, other = self.q.conditions, None
        low, high = minus(p.high), minus(p.low)
        for o in self.parts:
            starts = is_nothing(total(o.low, minus(low))) or order(o.low, low, known) > 0
            ends = is_nothing(total(o.high, minus(high))) or order(high, o.high, known) > 0
            if starts and ends:
                other = o
        if other is None:
            return False
        turned = substitute(other.f, {self.x: minus(self.x)})
        return is_zero(total(p.f, minus(turned) if kind == "even" else turned))

    @cached_property
    def shown_parts(self) -> tuple[Part, ...]:
        """The parts that the integrals run over"""
        return self.right_parts if self.parity else self.parts

    @cached_property
    def front(self) -> Expr:
        """``\\frac{1}{L}``, or ``\\frac{2}{L}`` for integrals from 0 on"""
        whole = not (self.parity or self.q.is_half)
        return neat(quotient(ONE if whole else Int(2), self.half))

    @cached_property
    def kinds(self) -> tuple[str, ...]:
        if self.q.form == SINE or self.parity == "odd":
            return ("sin",)
        if self.q.form == COSINE or self.parity == "even":
            return ("cos",)
        return ("cos", "sin")

    @cached_property
    def moments(self) -> Moments:
        pieces: tuple[Piece, ...] = read_pieces(self.shown_parts, self.x, self.q.conditions)
        return Moments(pieces, self.half, self.n)

    # -- the solution ----------------------------------------------------------------------
    def solved(self) -> Solution:
        start = Eq(self.name, self.q.f)
        if (found := self._own_series()) is not None:
            return found
        if self.q.form == COMPLEX:
            return self._complex(start)
        self._form(start)
        self.in_exponentials()
        if self.parity:
            self._symmetry()
        mean = self._mean() if "cos" in self.kinds else self.moments.numbers.read(ZERO)
        found_ones = [self._coefficient(fn) for fn in self.kinds]
        series = Eq(self.name, self._series(mean, found_ones))
        self.steps.append(step("together", self._general(), series, {"f": self.name}))
        where, jumps = self._where()
        self._convergence(series, where, jumps)
        return Solution(
            Derivation(start, series, tuple(self.steps), 0.0),
            series,
            where,
            self.needs,
            self._first(mean, found_ones),
            jumps,
        )

    def _complex(self, start: Eq) -> Solution:
        """``\\sum c_n e^{inx}``"""
        rhs, said = ComplexForm(self).solved()
        series = Eq(self.name, rhs)
        where, jumps = self._where()
        self._convergence(series, where, jumps)
        result = Tuple((series, *said), Meta(hints=("bare",))) if said else series
        d = Derivation(start, result, tuple(self.steps), 0.0)
        return Solution(d, series, where, self.needs, None, jumps, said)

    @cached_property
    def needs(self) -> tuple[Expr, ...]:
        whole = [
            Claim("not_whole", (r,))
            for r in self.moments.special
            if not isinstance(r, Int) and not _is_between_whole_numbers(r, self.q.conditions)
        ]
        return (*self._rates, *whole)

    @cached_property
    def _rates(self) -> tuple[Expr, ...]:
        """``a \\ne 0`` for ``e^{ax}``: the integrals divide by ``a``"""
        out: list[Expr] = []
        for p in self.moments.pieces:
            for t in p.terms:
                known = sign_given(t.rate, self.q.conditions)
                if t.rate == ZERO or not free_letters(t.rate) or known:
                    continue
                top = t.rate.num if isinstance(t.rate, Frac) else t.rate
                for f in factors_of(top.arg if isinstance(top, Neg) else top):
                    if free_letters(f) and not sign_given(f, self.q.conditions):
                        out.append(Ne(f, ZERO))
        return tuple(dict.fromkeys(out))

    # a sum of waves is its own series
    def waves(self) -> dict[tuple[str, int], Expr] | None:
        """``{(sin, 1): 3/4, (sin, 3): -1/4}`` for ``\\sin^3 x``; ``None`` for another function"""
        if len(self.parts) != 1:
            return None
        (piece,) = read_pieces(self.parts, self.x, self.q.conditions)
        waves: dict[tuple[str, int], Expr] = {}
        for t in piece.terms:
            m = rational_value(neat(quotient(product(t.speed, self.half), Const(ConstKind.PI))))
            if t.p != ZERO or t.rate != ZERO or m is None or m.denominator != 1:
                return None
            which = (t.wave or "cos", int(m))
            waves[which] = total(waves.get(which, ZERO), t.c)
        return {w: c for w, v in waves.items() if not is_nothing(c := neat(v))} or None

    def sum_of_waves(self, kept: Mapping[tuple[str, int], Expr]) -> Expr:
        """``\\frac{3}{4}\\sin x - \\frac{1}{4}\\sin 3x``"""
        order = sorted(kept, key=lambda w: (w[1], w[0]))
        return total(
            *(product(kept[fn, m], self.wave(fn, Int(m)) if m else ONE) for fn, m in order)
        )

    def _own_series(self) -> Solution | None:
        """``\\sin^3 x = \\frac{3}{4}\\sin x - \\frac{1}{4}\\sin 3x``"""
        kept = None if self.q.form == COMPLEX else self.waves()
        if kept is None:
            return None
        if (self.q.form == SINE and any(fn == "cos" for fn, _ in kept)) or (
            self.q.form == COSINE and any(fn == "sin" for fn, _ in kept)
        ):
            return None
        terms = terms_of(self.sum_of_waves(kept))
        start, series = Eq(self.name, self.q.f), Eq(self.name, total(*terms))
        steps: list[Step] = []
        if series != start and not _same_terms(self.q.f, series.rhs):
            steps.append(step("waves", start, series, {"f": self.name}))
        params = {"f": self.name, "period": self.period}
        key = "own-constant" if all(m == 0 for _, m in kept) else "own"
        steps.append(step(key, series, series, params))
        where = (self._interval(closed=True),)
        return Solution(Derivation(start, series, tuple(steps), 0.0), series, where)

    @property
    def period(self) -> Expr:
        return neat(product(Int(2), self.half))

    # 1, 2: the form
    def _general(self) -> Eq:
        """``f(x) = \\frac{a_0}{2} + \\sum_{n=1}^{\\infty} (a_n\\cos nx + b_n\\sin nx)``"""
        n = self.n
        waves = [product(named(fn, n), self.wave(fn, n)) for fn in self.kinds]
        body = Sum(total(*waves), n, ONE, INF)
        front = [quotient(named("cos", ZERO), Int(2))] if "cos" in self.kinds else []
        return Eq(self.name, total(*front, body))

    def _form(self, start: Eq) -> None:
        n = self.n
        q = self.q
        both = ("cos", "sin")
        kinds = {SINE: both[1:], COSINE: both[:1]}.get(q.form, both)
        waves = [product(named(fn, n), self.wave(fn, n)) for fn in kinds]
        front = [quotient(named("cos", ZERO), Int(2))] if "cos" in kinds else []
        after = Eq(self.name, total(*front, Sum(total(*waves), n, ONE, INF)))
        params: dict[str, Param] = {
            "f": self.name,
            "period": self.period,
            "half": self.half,
            "series": after,
        }
        scale = neat(quotient(Int(2) if q.is_half else ONE, self.half))
        for fn in kinds:
            params[named(fn, n).fn] = Eq(named(fn, n), self._symbolic(fn, scale, (q.low, q.high)))
        key = {SINE: "form-sine", COSINE: "form-cosine"}.get(q.form, "form")
        self.steps.append(step(key, start, after, params))

    def _symbolic(self, fn: str, scale: Expr, ends: tuple[Expr, Expr]) -> Expr:
        """``\\frac{1}{\\pi}\\int_{-\\pi}^{\\pi} f(x)\\cos nx\\,dx``"""
        wave = self.wave(fn, self.n)
        return product(scale, Integral(product(self.name, wave), self.x, *ends))

    def in_exponentials(self) -> None:
        """``\\frac{e^x + e^{-x}}{2}`` for ``\\cosh x``"""
        if not any(isinstance(e, Apply) and e.fn in ("cosh", "sinh") for _, e in self.q.f.walk()):
            return
        self.parts = tuple(replace(p, f=in_exponentials(p.f)) for p in self.parts)
        start = Eq(self.name, self.q.f)
        after = Eq(self.name, in_exponentials(self.q.f))
        self.steps.append(step("exponentials", start, after, {}, level=Level.MINOR))

    def _symmetry(self) -> None:
        kind = self.parity
        (fn,) = self.kinds
        value = Eq(named(fn, self.n), self._symbolic(fn, self.front, (ZERO, self.half)))
        params = {"f": self.name, "coefficient": value, "x": self.x}
        before = self.steps[0].after
        self.steps.append(step(kind, before, self._general(), params))

    # 3: the coefficients
    def integrals(self, wave: Expr | None, parts: Sequence[Part] | None = None) -> list[Integral]:
        out = []
        for p in self.shown_parts if parts is None else parts:
            if p.f == ZERO:
                continue
            f = p.f if wave is None else product(p.f, wave)
            out.append(Integral(f, self.x, p.low, p.high))
        return out

    def worked(
        self,
        name: Expr,
        wave: Expr | None,
        value: Expr,
        front: Expr,
        *,
        extra: tuple[Expr, ...] = (),
    ) -> tuple[Expr, Expr, tuple[Step, ...]]:
        """``a_n = \\frac{1}{\\pi}\\int \\dots``, ``a_n = \\dots`` and the steps between"""
        integrals = self.integrals(wave)
        before: Expr = Eq(name, product(front, total(*integrals)) if integrals else ZERO)
        after: Expr = Eq(name, value)
        if extra:
            before = Tuple((before, *extra), Meta(hints=("bare",)))
            after = Tuple((after, *extra), Meta(hints=("bare",)))
        return before, after, self.steps_between(integrals, front, value)

    def steps_between(
        self, integrals: Sequence[Integral], front: Expr, value: Expr
    ) -> tuple[Step, ...]:
        """The integrals by the usual rules, and their values put together"""
        children: list[Step] = []
        results: list[Expr] = []
        for i in integrals:
            area, steps = self._area(i)
            results.append(area)
            if len(integrals) == 1:
                children += steps
            else:
                children.append(
                    step("integral", i, area, {"integral": i}, steps, level=Level.MINOR)
                )
        whole = product(front, total(*results)) if results else ZERO
        if whole != value:
            general = any(self.n in free_letters(r) for r in results)
            key = "whole" if general else "tidy"
            children.append(step(key, whole, value, {"n": self.n}, level=Level.MINOR))
        return tuple(children)

    def _area(self, i: Integral) -> tuple[Expr, tuple[Step, ...]]:
        d = self.integrate(i)
        if d is not None:
            return d.result, d.steps
        shown = as_sum(i.expr, self.x)
        other = None if shown is None else Integral(shown, self.x, i.lower, i.upper)
        d = None if other is None else self.integrate(other)
        if d is None or other is None:
            raise NoFormulaError
        return d.result, (step("products", i, other, {}, level=Level.MINOR), *d.steps)

    def _mean(self) -> Quotient:
        value = self.moments.mean(self.front)
        shown = self._shown(value)
        name = named("cos", ZERO)
        before, after, children = self.worked(name, None, shown, self.front)
        self.steps.append(step("mean", before, after, {"a": name}, children))
        return value

    def _shown(self, a: Quotient) -> Expr:
        return self.moments.numbers.written(a)

    def _coefficient(self, fn: str) -> _Coefficient:
        numbers = self.moments.numbers
        values = self.moments.coefficient(fn, self.front)
        special = []
        for r in self.moments.special:
            if isinstance(r, Int) and r.value > 0:
                if r.value > MAX_SPECIAL:
                    raise NoFormulaError
                value = self.moments.at(fn, self.front, r.value)
                if self.at(values, r.value) != value:
                    special.append((r.value, value))
        special.sort()
        name = named(fn, self.n)
        wave = self.wave(fn, self.n)
        shown = formula(numbers, values)
        extra = tuple(Ne(self.n, Int(m)) for m, _ in special)
        before, after, children = self.worked(name, wave, shown, self.front, extra=extra)
        found_it = step("coefficient", before, after, {"a": name}, children)
        self.steps.append(replace(found_it, conditions_added=self.needs))
        for m, value in special:
            self._special(fn, m, value)
        found = family(numbers, values) if values else None
        shown_row = None if found is None else row(numbers, found, self.k)
        if found is not None and shown_row is not None and found.step > 1:
            self._only(name, shown, shown_row, found, extra)
        return _Coefficient(fn, values, tuple(special), found, shown_row)

    def at(self, values: Values, n: int) -> Quotient | None:
        """The value of the formula, ``None`` where it divides by 0"""
        numbers = self.moments.numbers
        out = numbers.read(ZERO)
        for w, a in values.items():
            try:
                out = numbers.plus(
                    out, numbers.times(numbers.read(w.value(n)), numbers.moved(a, 0, n))
                )
            except NotRationalError:
                return None
        return out

    def _special(self, fn: str, m: int, value: Quotient) -> None:
        name = named(fn, Int(m))
        wave = self.wave(fn, Int(m))
        before, after, children = self.worked(name, wave, self._shown(value), self.front)
        params = {"n": Eq(self.n, Int(m)), "a": name}
        self.steps.append(step("special", before, after, params, children))

    def _only(self, name: Apply, shown: Expr, r: Row, f: Family, extra: tuple[Expr, ...]) -> None:
        """Only the terms that are not 0: ``n = 2k + 1``"""
        before: Expr = Eq(name, shown)
        first = r.start
        after: Expr = Eq(Apply(name.fn, (r.index,), name.meta), r.coefficient())
        if extra:
            before = Tuple((before, *extra), Meta(hints=("bare",)))
            inside = [
                Ne(r.letter, Int((e.rhs.value - f.first % f.step) // f.step))
                for e in extra
                if isinstance(e, Ne) and isinstance(e.rhs, Int)
                if e.rhs.value % f.step == f.first % f.step
            ]
            if inside:
                after = Tuple((after, *inside), Meta(hints=("bare",)))
        params = {
            "a": name,
            "n": self.n,
            "index": Eq(self.n, r.index),
            "k": r.letter,
            "first": Int(first),
        }
        key = {(2, 1): "only-odd", (2, 2): "only-even"}.get((f.step, f.first), "only")
        self.steps.append(step(key, before, after, params))

    # 4: the series
    def _series(self, mean: Quotient, found: Sequence[_Coefficient]) -> Expr:
        numbers = self.moments.numbers
        out: list[Expr] = []
        if mean.top:
            out.append(numbers.written(numbers.times(mean, numbers.read(quotient(ONE, Int(2))))))
        both = self._in_one_sum(found)
        for c in found:
            early, start = self._explicit(c)
            out += early
            if both is None and c.values:
                out.append(self._sum(c, start))
        if both is not None:
            out.append(both)
        return total(*out) if out else ZERO

    def _explicit(self, c: _Coefficient) -> tuple[list[Expr], int]:
        """The terms outside of the sum, and the first number in it"""
        f = c.family
        start = 1 if c.row is None or f is None else c.row.start
        special = dict(c.special)
        inside = [m for m in special if f is None or m % f.step == f.first % f.step]
        if not c.values:
            inside = []
        kept = {m: v for m, v in special.items() if v.top}
        if inside:
            for m in range(1, max(inside) + 1):
                if m not in special and (value := self.at(c.values, m)) is not None and value.top:
                    kept[m] = value
            last = max(inside)
            start = last + 1 if f is None else (last - f.first % f.step) // f.step + 1
        return [self._term(c.fn, m, kept[m]) for m in sorted(kept)], start

    def _term(self, fn: str, m: int, value: Quotient) -> Expr:
        shown = self._shown(value)
        wave = self.wave(fn, Int(m))
        return product(shown, wave)

    def _sum(self, c: _Coefficient, start: int) -> Expr:
        numbers = self.moments.numbers
        if c.row is not None and c.family is not None:
            wave = wave_of(c.row, c.fn, c.family, self.half, self.x)
            body = Sum(c.row.body(wave), c.row.letter, Int(start), INF)
            return with_sign(c.row.sign, product(c.row.front, body))
        wave = self.wave(c.fn, self.n)
        found = groups(numbers, c.values)
        if len(found) == 1:
            sign, front, top, below = split(numbers, found[0].value, self.n)
            sign, middle = middle_of(found[0].waves, sign, self.n)
            inner = product(over(ONE, [*top, middle], below), wave)
            return with_sign(sign, product(front, Sum(inner, self.n, Int(start), INF)))
        one = one_fraction(numbers, c.values)
        if one is not None:
            sign, factor, top, below = one
            terms = Sum(product(over(ONE, top, below), wave), self.n, Int(start), INF)
            return with_sign(sign, product(numbers.written(factor), terms))
        shown = formula(numbers, c.values)
        return Sum(product(shown, wave), self.n, Int(start), INF)

    def _in_one_sum(self, found: Sequence[_Coefficient]) -> Expr | None:
        """``\\sum \\frac{(-1)^n}{n^2+1}(\\cos nx - n\\sin nx)`` for equal denominators"""
        if len(found) != 2:
            return None
        a, b = found
        if a.row is None or b.row is None or a.family is None or b.family is None:
            return None
        same = (
            a.family.step == b.family.step == 1
            and a.family.sign == b.family.sign
            and not a.special
            and not b.special
            and a.row.below == b.row.below
        )
        if not same or not (a.row.top or b.row.top):
            return None
        joint = joined(self.moments.numbers, a.values, b.values)
        if joint is None:
            return None
        front, turn, below, inner = joint
        waves = [self.wave(c.fn, self.n) for c in found]
        terms = Add(tuple(times_wave(e, w) for e, w in zip(inner, waves, strict=True)))
        body = product(over(ONE, turn, below), terms)
        return product(front, Sum(body, self.n, ONE, INF))

    # 5: where the series is equal to the function
    def _limits(self) -> Iterator[tuple[Expr, Expr | None, Expr | None]]:
        """The places between the parts with the limits from the left and from the right"""

        def at(p: Part, place: Expr) -> Expr:
            value = neat(substitute(p.f, {self.x: place}))
            return neat(evaluated(value))

        parts = self.parts
        first, last = at(parts[0], self.q.low), at(parts[-1], self.q.high)
        if self.q.form == SINE:
            yield self.q.low, minus(first), first
        elif not self.q.is_half:
            yield self.q.low, last, first
        for p, r in pairwise(parts):
            yield p.high, at(p, p.high), at(r, r.low)
        if self.q.form == SINE:
            yield self.q.high, last, minus(last)
        elif not self.q.is_half:
            yield self.q.high, last, first

    def _where(self) -> tuple[tuple[Expr, ...], tuple[tuple[Expr, Expr], ...]]:
        jumps: list[tuple[Expr, Expr]] = []
        for place, below, above in self._limits():
            assert below is not None
            assert above is not None
            if not is_nothing(total(below, minus(above))):
                jumps.append((place, neat(quotient(total(below, above), Int(2)))))
        at = [p for p, _ in jumps]
        ends = (self.q.low not in at, self.q.high not in at)
        interval = self._interval(closed=ends)
        inside = tuple(Ne(self.x, p) for p in at if p not in (self.q.low, self.q.high))
        return (interval, *inside), tuple(jumps)

    def _interval(self, *, closed: bool | tuple[bool, bool]) -> Expr:
        left, right = (closed, closed) if isinstance(closed, bool) else closed
        a = (Le if left else Lt)(self.q.low, self.x)
        b = (Le if right else Lt)(self.x, self.q.high)
        return And((a, b))

    def _convergence(
        self, series: Eq, where: tuple[Expr, ...], jumps: tuple[tuple[Expr, Expr], ...]
    ) -> None:
        after = Tuple((series, *where), Meta(hints=("bare",)))
        key = "jumps" if jumps else "continuous"
        params: dict[str, Param] = {"f": self.name}
        if jumps:
            places = [Eq(self.x, p) for p, _ in jumps]
            params["places"] = (
                places[0] if len(places) == 1 else Tuple(tuple(places), Meta(hints=("bare",)))
            )
        self.steps.append(step(key, series, after, params))

    # the first terms
    def _first(self, mean: Quotient, found: Sequence[_Coefficient]) -> Expr | None:
        numbers = self.moments.numbers
        rows: list[list[Expr]] = []  # the terms with one wave length
        front: list[Expr] = []
        try:
            for m in range(1, 40):
                row: list[Expr] = []
                for c in found:
                    special = dict(c.special)
                    value = special[m] if m in special else self.at(c.values, m)
                    if value is None:
                        return None
                    if value.top:
                        row.append(self._term(c.fn, m, value))
                rows += [row] if row else []
                if sum(map(len, rows)) >= FIRST_TERMS - (1 if len(found) == 1 else 0):
                    break
        except NoFormulaError:
            return None
        if sum(map(len, rows)) < 2:
            return None
        if mean.top:
            half = numbers.times(mean, numbers.read(quotient(ONE, Int(2))))
            front.append(numbers.written(half))
        while len(rows) > 1 and size(total(*front, *chain(*rows))) > LONG:
            if len(rows) == 2 and len(rows[0]) == 1:
                break
            rows.pop()
        terms = [*front, *chain(*rows)]
        return Claim("expansion", (self.name, total(*terms)))


def _is_between_whole_numbers(e: Expr, given: Sequence[Expr]) -> bool:
    """``a`` for ``0 < a < 1``"""
    return any(
        sign_given(total(e, Int(-m)), given) > 0 and sign_given(total(e, Int(-m - 1)), given) < 0
        for m in range(-3, 3)
    )


def in_exponentials(e: Expr) -> Expr:
    if isinstance(e, Apply) and e.fn in ("cosh", "sinh"):
        u = in_exponentials(e.args[0])
        other = Pow(Const(ConstKind.E), minus(u))
        up = Pow(Const(ConstKind.E), u)
        return quotient(total(up, other if e.fn == "cosh" else minus(other)), Int(2))
    children = e.children()
    return e.rebuild(tuple(in_exponentials(c) for c in children)) if children else e


def _same_terms(a: Expr, b: Expr) -> bool:
    """The same sum in another order"""
    return set(terms_of(tidy(a))) == set(terms_of(tidy(b)))


def as_pieces(q: Question) -> Expr:
    """The function as it is shown at the start"""
    return q.f if not isinstance(q.f, Piecewise) or len(q.f.pieces) > 1 else q.f.pieces[0][0]


__all__ = ["Solution", "as_pieces", "solve_series"]
