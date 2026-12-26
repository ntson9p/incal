r"""The complex Fourier series ``f(x) = \sum_{n=-\infty}^{\infty} c_n e^{inx}`` (ADR-0022 §4).

``c_n = \frac{1}{2L}\int f(x)e^{-in\pi x/L}\,dx`` is found with one integral when the function
has only powers and exponentials: with the letter ``s`` for ``\frac{in\pi}{L}`` it is an
integral like any other. With sines and cosines in the function, ``e^{-iu} = \cos u -
i\sin u`` gives two real integrals: ``c_n = \frac{a_n - ib_n}{2}``."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import replace
from typing import TYPE_CHECKING, Final

from incal.algebra.simplify import tidy
from incal.core.steps import Level, Param, Step
from incal.ir.nodes import (
    Add,
    Const,
    ConstKind,
    Domain,
    Eq,
    Expr,
    Frac,
    Int,
    Integral,
    Meta,
    Ne,
    Neg,
    Pow,
    Sum,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.sequences import element
from incal.ir.subst import substitute
from incal.solvers.fourier_series.common import (
    angle,
    angle_of,
    formula,
    joined,
    row,
    step,
    together,
    with_sign,
)
from incal.solvers.fourier_series.numbers import (
    ONE,
    PI,
    ZERO,
    E,
    I,
    NoFormulaError,
    Numbers,
    Values,
    family,
)
from incal.solvers.laplace.lowest_terms import Quotient
from incal.solvers.odes.common import factors_of, minus, neat, product, quotient, terms_of, total

if TYPE_CHECKING:
    from incal.solvers.fourier_series.solve import Work

INF: Final = Const(ConstKind.INF)


def c(index: Expr) -> Expr:
    """``c_n``"""
    return element("c", index)


def times_i(e: Expr) -> Expr:
    """``\\frac{i(-1)^n}{n}``, ``2\\pi i``"""
    if e == ZERO:
        return ZERO
    if isinstance(e, Neg):
        return Neg(times_i(e.arg))
    if isinstance(e, Frac):
        return quotient(product(I, e.num) if isinstance(e.num, Add) else times_i(e.num), e.den)
    if isinstance(e, Add):
        return total(*(times_i(t) for t in e.terms))
    known = [f for f in factors_of(e) if f == PI or (rational_value(f) is not None and f != ONE)]
    others = [f for f in factors_of(e) if f not in known and f != ONE]
    if any(isinstance(f, Sym) for f in others):  # in\\pi, and 2\\pi i
        return product(*(f for f in known if f != PI), I, *others, *(f for f in known if f == PI))
    return product(*known, I, *others)


def turned_angle(u: Expr) -> Expr:
    """``\\frac{in\\pi x}{L}``"""
    if isinstance(u, Frac):
        return quotient(turned_angle(u.num), u.den)
    numbers = [f for f in factors_of(u) if isinstance(f, Int) and f != ONE]
    return product(*numbers, I, *(f for f in factors_of(u) if not isinstance(f, Int)))


def without_constants(e: Expr, n: Sym) -> tuple[Expr, Expr]:
    """``-\\frac{2}{\\pi}`` and ``\\frac{1}{4n^2-1}`` for ``-\\frac{2}{\\pi(4n^2-1)}``"""
    sign = isinstance(e, Neg)
    e = e.arg if isinstance(e, Neg) else e
    top, below = (e.num, e.den) if isinstance(e, Frac) else (e, ONE)
    (front, rest), (low, rest_low) = (
        [product(*(f for f in factors_of(x) if f.free_of(n) == free)) for free in (True, False)]
        for x in (top, below)
    )
    c = quotient(front, low)
    return minus(c) if sign else c, quotient(rest, rest_low)


def with_conditions(e: Expr, there: tuple[Expr, ...]) -> Expr:
    return Tuple((e, *there), Meta(hints=("bare",))) if there else e


class ComplexForm:
    """The steps of one complex series"""

    def __init__(self, work: Work) -> None:
        self.work = work
        self.n = work.n
        self.front = neat(quotient(ONE, product(Int(2), work.half)))
        self.numbers = work.moments.numbers

    def power(self, index: Expr, *, turned: bool = False) -> Expr:
        """``e^{inx}``, or ``e^{-inx}``"""
        if index == ZERO:
            return ONE
        if isinstance(index, Int) and index.value < 0:
            index, turned = Int(-index.value), not turned
        u = turned_angle(angle(index, self.work.half, self.work.x))
        return Pow(E, Neg(u) if turned else u)

    # -- the steps -------------------------------------------------------------------------------
    def solved(self) -> tuple[Expr, tuple[Expr, ...]]:
        """The right side of the answer, and what is said of its coefficients."""
        w = self.work
        x, name = w.x, w.name
        general = Eq(name, Sum(product(c(self.n), self.power(self.n)), self.n, Neg(INF), INF))
        inner = Integral(product(name, self.power(self.n, turned=True)), x, w.q.low, w.q.high)
        params: dict[str, Param] = {
            "period": w.period,
            "half": w.half,
            "series": general,
            "c": Eq(c(self.n), product(self.front, inner)),
        }
        w.steps.append(step("form-complex", Eq(name, w.q.f), general, params))
        if (own := self._own()) is not None:
            return own, ()
        w.in_exponentials()
        mean = w.moments.mean(self.front)
        self._mean(self.numbers.written(mean))
        cosines = w.moments.coefficient("cos", self.front)
        sines = w.moments.coefficient("sin", self.front)
        special = self._special_numbers(cosines, sines)
        shown = self.written(cosines, sines)
        not_there = tuple(Ne(self.n, Int(m)) for m in (0, *special))
        self._coefficient(shown, not_there)
        extra: list[Expr] = []
        for m, (a, b) in special.items():
            value = self._number(a, b)
            if m > 0:
                self._one(m, value)
            else:  # c_{-1} from c_1
                first = Eq(c(Int(-m)), self._number(a, self.numbers.negative(b)))
                params = {"n": c(Int(m)), "a": c(Int(-m))}
                w.steps.append(step("conjugate", first, Eq(c(Int(m)), value), params))
            extra.append(Eq(c(Int(m)), value))
        at_zero = w.at(cosines, 0), w.at(sines, 0)
        everywhere = (
            not special and at_zero[0] == mean and at_zero[1] is not None and not at_zero[1].top
        )
        if everywhere:
            front, rest = without_constants(shown, self.n)
            body = Sum(product(rest, self.power(self.n)), self.n, Neg(INF), INF)
            series: Expr = product(front, body)
            w.steps.append(step("together-all", general, Eq(name, series), {"n": self.n}))
            return series, ()
        if (one := self._kept(general, cosines, sines, mean, special)) is not None:
            return one, ()
        said = (
            Eq(c(self.n), shown),
            *not_there,
            Eq(c(ZERO), self.numbers.written(mean)),
            *extra,
        )
        after = Tuple((general, *said), Meta(hints=("bare",)))
        w.steps.append(step("together-complex", general, after, {"f": name}))
        return general.rhs, said

    def _kept(
        self,
        general: Eq,
        cosines: Values,
        sines: Values,
        mean: Quotient,
        special: Mapping[int, tuple[Quotient, Quotient]],
    ) -> Expr | None:
        """``\\sum_{k} \\frac{e^{2ikx}}{4k^2-1}`` when ``c_n`` is 0 for odd numbers ``n``"""
        w, numbers = self.work, self.numbers
        if bool(cosines) == bool(sines):
            return None
        values = cosines or sines
        f = family(numbers, values)
        if f is None or f.step == 1:
            return None
        known = {0: (mean, numbers.read(ZERO)), **special}
        if any((m - f.first) % f.step == 0 for m in special):
            return None
        if f.first == f.step and w.at(cosines, 0) != mean:
            return None
        r = row(numbers, f, w.k)
        value = r.coefficient() if cosines else minus(times_i(r.coefficient()))
        name = c(self.n)
        before = Tuple(
            (Eq(name, self.written(cosines, sines)), *(Ne(self.n, Int(m)) for m in known)),
            Meta(hints=("bare",)),
        )
        kind = {(2, 1): "only-odd-complex", (2, 2): "only-even-complex"}
        params = {"a": name, "n": self.n, "index": Eq(self.n, r.index), "k": r.letter}
        key = kind.get((f.step, f.first), "only-complex")
        w.steps.append(step(key, before, Eq(c(r.index), value), params))
        wave = Pow(E, turned_angle(angle_of(r, f, w.half, w.x)))
        front = r.front if cosines else times_i(r.front)
        sign = r.sign if cosines else -r.sign
        body = Sum(r.body(wave), r.letter, Neg(INF), INF)
        early = [
            product(self._number(a, b), self.power(Int(m)))
            for m, (a, b) in known.items()
            if (m - f.first) % f.step and (a.top or b.top)
        ]
        rhs = total(*early, with_sign(sign, product(front, body)))
        w.steps.append(step("together", general, Eq(w.name, rhs), {"f": w.name}))
        return rhs

    def _own(self) -> Expr | None:
        """``\\sin^3 x`` is a sum of waves: Euler's formulas give its series."""
        w = self.work
        kept = w.waves()
        if kept is None:
            return None
        start = Eq(w.name, w.q.f)
        shown = w.sum_of_waves(kept)
        if shown != w.q.f:
            w.steps.append(step("waves", start, Eq(w.name, shown), {"f": w.name}))
        numbers = Numbers(self.n, kept.values())
        terms: list[tuple[int, Expr]] = []
        for m in range(max(m for _, m in kept) + 1):
            a, b = (numbers.read(kept.get((fn, m), ZERO)) for fn in ("cos", "sin"))
            if m == 0:
                if a.top:
                    terms.append((0, numbers.written(a)))
                continue
            half = numbers.read(quotient(ONE, Int(2)))
            real, other = (numbers.written(numbers.times(e, half)) for e in (a, b))
            for sign in (1, -1):
                value = total(real, times_i(minus(other) if sign > 0 else other))
                if value != ZERO:
                    terms.append((sign * m, product(value, self.power(Int(sign * m)))))
        terms.sort(key=lambda t: t[0])
        series = Eq(w.name, total(*(e for _, e in terms)))
        w.steps.append(step("euler", Eq(w.name, shown), series, {"f": w.name}))
        return series.rhs

    def _special_numbers(
        self, cosines: Values, sines: Values
    ) -> dict[int, tuple[Quotient, Quotient]]:
        w = self.work
        out: dict[int, tuple[Quotient, Quotient]] = {}
        for r in w.moments.special:
            if not isinstance(r, Int) or r.value <= 0:
                continue
            for m in (r.value, -r.value):
                a = w.moments.at("cos", self.front, abs(m))
                b = w.moments.at("sin", self.front, abs(m))
                b = b if m > 0 else self.numbers.negative(b)
                if (w.at(cosines, m), w.at(sines, m)) != (a, b):
                    out[m] = a, b
        return dict(sorted(out.items(), key=lambda item: (abs(item[0]), -item[0])))

    # -- writing ---------------------------------------------------------------------------------
    def written(self, cosines: Values, sines: Values) -> Expr:
        """``c_n = A - iB``: ``\\frac{(-1)^n(1 + in)}{\\pi(n^2 + 1)}``"""
        numbers = self.numbers
        turned = {w: numbers.negative(a) for w, a in sines.items()}
        if cosines and turned:
            found = joined(numbers, cosines, turned) or together(numbers, cosines, turned)
            if found is not None:
                front, turn, below, (a, b) = found
                inner = Add((a, times_i(b)))
                top = product(front.num if isinstance(front, Frac) else front, *turn, inner)
                low = product(front.den if isinstance(front, Frac) else ONE, *below)
                return quotient(top, low)
        parts = [formula(numbers, cosines)] if cosines else []
        parts += [times_i(formula(numbers, turned))] if turned else []
        return total(*parts) if parts else ZERO

    def _number(self, a: Quotient, b: Quotient) -> Expr:
        shown = times_i(self.numbers.written(self.numbers.negative(b)))
        return total(self.numbers.written(a), shown)

    # -- c_n ------------------------------------------------------------------------------
    def _coefficient(self, shown: Expr, not_there: Sequence[Expr]) -> None:
        w = self.work
        waves = any(t.wave for p in w.moments.pieces for t in p.terms)
        before, integrals = self._integrals(self.n)
        there = tuple(not_there[1:])
        if self._is_shorter():
            children = self._by_half(self.n, shown, there)
        elif waves:
            children = self._by_two(self.n, shown, there)
        else:
            children = self._by_one(integrals, shown)
        after = Tuple((Eq(c(self.n), shown), *not_there), Meta(hints=("bare",)))
        start = Tuple((Eq(c(self.n), before), *not_there), Meta(hints=("bare",)))
        found = step("coefficient", start, after, {"a": c(self.n)}, children)
        w.steps.append(replace(found, conditions_added=w.needs))

    def _one(self, m: int, value: Expr) -> None:
        w = self.work
        before, _ = self._integrals(Int(m))
        by = self._by_half if self._is_shorter() else self._by_two
        children = by(Int(m), value)
        params = {"n": Eq(self.n, Int(m)), "a": c(Int(m))}
        after = Eq(c(Int(m)), value)
        w.steps.append(step("special", Eq(c(Int(m)), before), after, params, children))

    def _mean(self, value: Expr) -> None:
        w = self.work
        before, after, children = w.worked(c(ZERO), None, value, self.front)
        if self._is_shorter() and w.symmetry == "even":
            children = self._by_half(ZERO, value)
        w.steps.append(step("mean-complex", before, after, {"a": c(ZERO)}, children))

    # an even or an odd function
    def _is_shorter(self) -> bool:
        """The right half is enough for ``|x|`` and ``x\\sin x``; ``x^2`` has a short way too"""
        w = self.work
        waves = any(t.wave for p in w.moments.pieces for t in p.terms)
        return bool(w.symmetry) and (waves or len(w.parts) > 1)

    def _by_half(self, index: Expr, shown: Expr, there: tuple[Expr, ...] = ()) -> tuple[Step, ...]:
        """``c_n = \\frac{1}{L}\\int_0^L f(x)\\cos\\frac{n\\pi x}{L}\\,dx`` for an even function"""
        w = self.work
        fn = {"even": "cos", "odd": "sin"}[w.symmetry]
        wave = None if index == ZERO else w.wave(fn, index)
        integrals = w.integrals(wave, w.right_parts)
        front = neat(quotient(ONE, w.half))
        inner = product(front, total(*integrals))
        start = self._integrals(index)[0]
        numbers = self.numbers
        if isinstance(index, Int):
            part = numbers.written(w.moments.at(fn, self.front, index.value))
        else:
            part = formula(numbers, w.moments.coefficient(fn, self.front))
        after = inner if fn == "cos" else minus(times_i(inner))
        key = "even-complex" if fn == "cos" else "odd-complex"
        params = {"f": w.name, "x": w.x}
        steps = [step(key, start, after, params, level=Level.MINOR)]
        between = w.steps_between(integrals, front, part)
        if fn == "cos":
            return (*steps, *between)
        first, last = with_conditions(inner, there), with_conditions(part, there)
        steps.append(step("one-integral", first, last, {}, between, level=Level.MINOR))
        whole = minus(times_i(part))
        if whole != shown:
            steps.append(step("both-parts", whole, shown, {}, level=Level.MINOR))
        return tuple(steps)

    def _integrals(self, index: Expr) -> tuple[Expr, list[Integral]]:
        integrals = self.work.integrals(self.power(index, turned=True))
        return product(self.front, total(*integrals)), integrals

    def _by_one(self, integrals: Sequence[Integral], shown: Expr) -> tuple[Step, ...]:
        """With ``s`` for ``in``: an integral like any other"""
        w = self.work
        s = w.letter("s r q w", Domain.REAL)
        value = turned_angle(substitute(angle(self.n, w.half, w.x), {w.x: ONE}))
        decay = Pow(E, minus(product(s, w.x)))
        put: Mapping[Expr, Expr] = {s: value}
        children: list[Step] = []
        results: list[Expr] = []
        rule = Eq(s, value)
        for i, new in zip(integrals, w.integrals(decay), strict=True):
            d = w.integrate(new)
            if d is None:
                raise NoFormulaError
            first = Tuple((new, rule), Meta(hints=("bare",)))
            steps = [step("letter", i, first, {"s": rule}, level=Level.MINOR), *d.steps]
            last = tidy(substitute(d.result, put))
            results.append(last)
            back = Tuple((d.result, rule), Meta(hints=("bare",)))
            steps.append(step("letter-back", back, last, {"s": rule}, level=Level.MINOR))
            if len(integrals) == 1:
                children += steps
            else:
                params = {"integral": i}
                children.append(step("integral", i, last, params, steps, level=Level.MINOR))
        whole = product(self.front, total(*results))
        if whole != shown:
            children.append(step("whole-complex", whole, shown, {"n": self.n}, level=Level.MINOR))
        return tuple(children)

    def _by_two(self, index: Expr, shown: Expr, there: tuple[Expr, ...] = ()) -> tuple[Step, ...]:
        """``c_n = \\frac{a_n - ib_n}{2}`` with two real integrals"""
        w = self.work
        children: list[Step] = []
        parts: list[Expr] = []
        numbers = self.numbers
        for fn in ("cos", "sin"):
            if isinstance(index, Int):
                value = w.moments.at(fn, self.front, abs(index.value))
                part = numbers.written(
                    numbers.negative(value) if fn == "sin" and index.value < 0 else value
                )
            else:
                part = formula(numbers, w.moments.coefficient(fn, self.front))
            integrals = w.integrals(w.wave(fn, index))
            before = product(self.front, total(*integrals))
            steps = w.steps_between(integrals, self.front, part)
            key = {"cos": "real-part", "sin": "imaginary-part"}[fn]
            start, end = with_conditions(before, there), with_conditions(part, there)
            children.append(step(key, start, end, {}, steps, level=Level.MINOR))
            parts.append(part)
        whole = total(parts[0], minus(times_i(parts[1])))
        split = [
            step(
                "real-and-imaginary",
                self._integrals(index)[0],
                Add(
                    (
                        product(self.front, total(*w.integrals(w.wave("cos", index)))),
                        Neg(
                            times_i(product(self.front, total(*w.integrals(w.wave("sin", index)))))
                        ),
                    )
                ),
                {},
                level=Level.MINOR,
            )
        ]
        if whole != shown:
            children.append(step("both-parts", whole, shown, {}, level=Level.MINOR))
        return (*split, *children)


__all__ = ["ComplexForm", "terms_of", "times_i"]
