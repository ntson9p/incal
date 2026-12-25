r"""Solutions next to a place where the factor of ``y''`` is 0: the method of Frobenius
(ADR-0020 §4, P5.13).

For ``4xy'' + 2y' + y = 0`` not every solution is a power series about 0. But there are
solutions ``y = x^r\sum a_k x^k`` with ``a_0 \ne 0``. The lowest power gives an equation for
``r``, here ``2r(2r - 1) = 0``, and the others give the coefficients:

* the two roots differ by no whole number: each of them has a solution;
* there is one root, or the coefficients for the smaller one do not exist: then

  .. math:: y_2 = c\,y_1\ln x + x^{r_2}\sum b_k x^k.

  Put into the equation, the terms with ``\ln x`` drop out, and ``c, b_0, b_1, …`` follow one
  after the other. In powers, with ``L[x^e\ln x] = L[x^e]\ln x + \sum_s Q_s'(e)\,x^{e+s}``."""

from __future__ import annotations

from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from math import ceil
from typing import Final

from incal.algebra import poly
from incal.algebra.poly import Poly
from incal.core.steps import Level, Step
from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Eq,
    Expr,
    Frac,
    Gt,
    Int,
    Lt,
    Meta,
    Mul,
    Neg,
    Or,
    Pow,
    Root,
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.sequences import element
from incal.solvers.equation.solver import solve_equation
from incal.solvers.odes.common import (
    ONE,
    ZERO,
    Question,
    Solution,
    minus,
    product,
    quotient,
    same,
    total,
)
from incal.solvers.odes.higher_form import left_side
from incal.solvers.odes.series_linear import (
    INF,
    LAST_END,
    MAX_LIST,
    TERMS,
    Chain,
    Form,
    Letters,
    NoSeriesError,
    Telling,
    Walk,
    added,
    chains_of,
    expression,
    form_of,
    in_one_sum,
    letters_for,
    lines_of,
    listed_letters,
    power_of,
    power_or_one,
    radius_of,
    solution_parts,
    starts_of,
    times,
    whole_polynomial,
)
from incal.solvers.odes.undetermined import listed
from incal.solvers.odes.variation import numbered

MANY: Final = LAST_END + 3
"""So many coefficients are worked out."""


# -- the numbers -----------------------------------------------------------------------------------
@dataclass(frozen=True)
class Part:
    """One solution: ``x^r \\sum a_k x^k``, or with ``c\\,y_1\\ln x`` in front"""

    r: Fraction
    numbers: tuple[Fraction, ...]
    c: Fraction = Fraction(0)
    walk: Walk | None = None
    chains: tuple[Chain, ...] = ()

    def powers(self) -> list[Fraction]:
        """The exponents of its terms"""
        return [k + self.r for k, v in enumerate(self.numbers) if v]

    def at(self, power: Fraction) -> Fraction:
        """The factor of this power"""
        k = power - self.r
        return self.numbers[int(k)] if k.denominator == 1 and 0 <= k < MANY else Fraction(0)


def exponents(form: Form) -> tuple[Fraction, Fraction] | None:
    """The two roots of the equation for ``r``, the larger one first, when they are rational"""
    out, rest = [], form.powers[min(form.powers)]
    for v in poly.rational_roots(rest) or ():
        while len(rest) > 1 and not poly.value(rest, v):
            rest = poly.divide(rest, (-v, Fraction(1)))[0]
            out.append(v)
    return (max(out), min(out)) if len(out) == 2 and len(rest) == 1 else None


def plain_part(form: Form, r: Fraction, chosen: dict[int, Fraction]) -> Part:
    """The solution without a logarithm. :class:`NoSeriesError` when there is none."""
    w = Walk(form, r, chosen)
    numbers = tuple(w.row(k)[-1] for k in range(MANY))
    return Part(r, numbers, walk=w, chains=tuple(chains_of(w) or ()))


def part_with_log(form: Form, first: Part, r: Fraction) -> Part:
    """``c`` and ``b_0, b_1, …`` in ``c\\,y_1\\ln x + x^r\\sum b_k x^k``"""
    gap, low = int(first.r - r), min(form.powers)
    shifts = [(s - low, q, poly.derivative(q)) for s, q in form.powers.items()]
    c = Fraction(0) if gap else Fraction(1)
    b = [Fraction(1) if gap else Fraction(0)]
    for m in range(1, MANY):
        rest, log = Fraction(0), Fraction(0)
        for t, q, rate in shifts:
            if 0 < t <= m:
                rest += poly.value(q, r + m - t) * b[m - t]
            i = m - gap - t
            if i >= 0:
                log += poly.value(rate, first.r + i) * first.numbers[i]
        if m == gap:  # here b_m has the factor 0, and c is found
            c = -rest / log
            b.append(Fraction(0))
        else:
            b.append(-(rest + c * log) / poly.value(shifts[0][1], r + m))
    return Part(r, tuple(b), c)


def end_for(parts: Sequence[Part], needed: int = TERMS) -> Fraction:
    """The first power that is not shown: each solution has enough terms before it"""
    lists = [p.powers() for p in parts]
    enough = max(one[min(needed, len(one)) - 1] for one in lists if one)
    return min((e for one in lists for e in one if e > enough), default=enough + 1)


# -- the method ------------------------------------------------------------------------------------
def frobenius(q: Question) -> Iterator[Solution]:
    """The solutions about 0 when the factor of ``y''`` is 0 there"""
    starts: dict[int, Expr] = {}
    if q.ode.given:
        known = starts_of(q)
        if known is None or rational_value(known[0]) != 0:
            return
        starts = known[1]
    form = form_of(q, Fraction(0))
    if q.order != 2 or form is None or form.g or not form.p[-1] or form.p[-1][0]:
        return
    roots = exponents(form)
    if roots is None:
        return
    large, small = roots
    first = plain_part(form, large, {0: Fraction(1)})
    if starts:
        v = _factor(first, small, starts)
        if v is not None:
            yield Story(q, form, (first, first)).with_values(v, small)
        return
    second, gap = None, large - small
    if gap:
        chosen = {0: Fraction(1)}
        if gap.denominator == 1:
            chosen[int(gap)] = Fraction(0)
        try:
            second = plain_part(form, small, chosen)
        except NoSeriesError:
            second = None
    yield Story(q, form, (first, second or part_with_log(form, first, small))).told()


def _factor(first: Part, small: Fraction, starts: Mapping[int, Expr]) -> Expr | None:
    """The ``C`` of ``y = Cy_1`` with the values at 0, when no other solution has values
    there"""
    k = first.r
    if k.denominator != 1 or int(k) not in starts or not (small < 0 or small == k):
        return None
    v = starts[int(k)]
    fine = all(same(e, times(first.at(Fraction(i)), v)) for i, e in starts.items())
    return v if fine and not same(v, ZERO) else None


@dataclass(frozen=True)
class Shown:
    """A solution as it is written: ``\\sqrt x\\left(1 - \\frac{x}{6}\\right)``, all of it or its
    first terms. ``top`` and ``below`` are the factor in front."""

    terms: tuple[Expr, ...]
    is_full: bool
    top: Expr = ONE
    below: Expr = ONE

    @property
    def value(self) -> Expr:
        return self.times(ONE)

    def times(self, c: Expr) -> Expr:
        """``\\frac{C_2}{x}\\left(1 - \\frac{x^2}{2}\\right)``"""
        front = product(c, self.top)
        front = front if self.below == ONE else Frac(front, self.below)
        whole = added(self.terms)
        return whole if front == ONE else front if whole == ONE else product(front, whole)


@dataclass
class Story:
    """The steps and the answer for two solutions"""

    q: Question
    form: Form
    parts: tuple[Part, Part]
    said: Letters = field(init=False)
    t: Telling = field(init=False)
    r: Sym = field(init=False)

    def __post_init__(self) -> None:
        self.said = letters_for(self.q)
        self.names = self.q.names.copy()
        self.names.used |= {self.said.a, self.said.k.name, self.said.j.name}
        self.r = self.names.new("r s p m")
        first = self.parts[0].walk
        assert first is not None
        self.t = Telling(self.q, self.form, first, self.said, list(self.form.linear.steps))
        self.y: tuple[Apply, Apply] = (numbered("y", 1, self.q), numbered("y", 2, self.q))
        plain = [p for p in self.parts if p.walk is not None]
        self.end = end_for(self.parts, TERMS if all(p.chains for p in plain) else TERMS + 1)

    @property
    def u(self) -> Expr:
        return self.form.u

    @property
    def low(self) -> int:
        return min(self.form.powers)

    @property
    def longest(self) -> int:
        return max(self.form.powers) - self.low

    @property
    def is_right_only(self) -> bool:
        """The formulas have values for ``x > 0`` only."""
        return any(p.c or p.r < 0 or p.r.denominator > 1 for p in self.parts)

    def told(self) -> Solution:
        self.try_powers()
        self.put_in()
        self.compare()
        self.indicial()
        first, second = self.parts
        one = self.plain(first, 0)
        two = self.with_log(second, one) if second.c else self.plain(second, 1)
        return self.answer(one, two)

    def with_values(self, v: Expr, small: Fraction) -> Solution:
        """The solution with the values ``y(0) = 1, y'(0) = 0``"""
        self.try_powers()
        self.put_in()
        self.compare()
        self.indicial(small)
        first, q = self.plain(self.parts[0], 0), self.q
        y = q.ode.function(q.ode.names[0])
        order = Apply("O", (power_of(self.u, self.end),))
        brief = Eq(y, in_one_sum([self.first_terms(self.parts[0]).times(v), order]))
        after = Eq(y, first.times(v)) if first.is_full else brief
        key = "frobenius-start-" + ("power" if small < 0 else "log")
        self.t.fact("frobenius-start", after, {"first": self.y[0], "x": q.x}, key=key)
        where = self.where(after, self.parts[0].chains if first.is_full else (), ())
        short = brief if _has_sum(after) else None
        return Solution((after,), tuple(self.t.steps), conditions=where, short=short)

    def where(
        self, after: Expr, chains: Sequence[Chain], known: tuple[Expr, ...]
    ) -> tuple[Expr, ...]:
        """Where the series converge, with a step about it"""
        r, x = radius_of(chains), self.q.x
        if r is not None:
            known = (And((Lt(ZERO if known else minus(r), x), Lt(x, r))),)
            self.t.fact("series-where", after, {"where": known[0]}, conditions=known)
        elif _has_sum(after):
            self.t.fact("series-where", after, {}, key="series-everywhere")
        return known

    # -- the equations for all r ---------------------------------------------------
    def place(self, m: int, at: Expr | int, n: int) -> Expr:
        """``2k + 2r - 1`` for ``m = 2`` and ``n = -1``"""
        r = product(num(m), self.r)
        if isinstance(at, int):
            return total(r, num(m * at + n))
        return total(product(num(m), at), r, num(n))

    def index(self, at: Expr | int, back: int) -> Expr:
        """``k - 2``"""
        return num(at - back) if isinstance(at, int) else total(at, num(-back))

    def try_powers(self) -> None:
        """``y = \\sum a_k x^{k+r}`` and its derivatives"""
        q, k = self.q, self.said.k
        name, a = q.ode.names[0], self.said.of(k)
        after = Eq(q.ode.function(name), self.series(a, self.place(1, k, 0)))
        said: dict[str, Expr | str | int] = {
            "place": num(self.form.at),
            "r": self.r,
            "a": self.said.of(0),
            "top": q.ode.derivative(name, 2),
        }
        self.t.fact("frobenius-try", after, said, about=("place", "r"))
        rates: list[Expr] = []
        for i in (1, 2):
            if self.form.p[i]:
                factors = [self.place(1, k, -j) for j in range(i)]
                own = self.series(product(*factors, a), self.place(1, k, -i))
                rates.append(Eq(q.ode.derivative(name, i), own))
        self.t.fact("frobenius-rates", listed(rates), {}, level=Level.MINOR)

    def series(self, a: Expr, power: Expr, start: int = 0) -> Expr:
        return Sum(product(a, Pow(self.u, power)), self.said.k, num(start), INF)

    def term(self, p: Poly, at: Expr | int, back: int) -> Expr:
        """``Q(k - t + r)\\,a_{k-t}``"""
        c, lines, rest = lines_of(p)
        factors = [power_or_one(self.place(m, at, n - m * back), i) for m, n, i in lines]
        if rest:
            factors.append(whole_polynomial(rest, self.place(1, at, -back)))
        e = product(num(abs(c)), *factors, self.said.of(self.index(at, back)))
        return minus(e) if c < 0 else e

    def put_in(self) -> None:
        """Every sum with the power ``x^{k+r-1}``"""
        k, terms = self.said.k, []
        power = self.place(1, k, self.low)
        for s, p in self.form.powers.items():
            e = self.term(p, k, s - self.low)
            own = self.series(e.arg if isinstance(e, Neg) else e, power, s - self.low)
            terms.append(Neg(own) if isinstance(e, Neg) else own)
        after = Eq(total(*terms), ZERO)
        self.t.fact("frobenius-put", after, {"power": Pow(self.u, power)}, about=())

    def equation(self, at: Expr | int) -> Expr:
        """What the factors of one power say"""
        found = ((s - self.low, p) for s, p in self.form.powers.items())
        return total(*(self.term(p, at, t) for t, p in found if not isinstance(at, int) or at >= t))

    def compare(self) -> None:
        k, first = self.said.k, self.longest
        found = [Eq(self.equation(i), ZERO) for i in range(first)]
        found.append(Eq(self.equation(k), ZERO))
        said: dict[str, Expr | str | int] = {
            "k": k,
            "first": num(first),
            "power": Pow(self.u, self.place(1, k, self.low)),
            "lowest": Pow(self.u, self.place(1, 0, self.low)) if self.low else self.power_r,
        }
        self.t.fact("frobenius-compare", listed(found), said, about=("k", "first"))

    @property
    def power_r(self) -> Expr:
        return Pow(self.u, self.r)

    def indicial(self, small: Fraction | None = None) -> None:
        """``r(2r - 1) = 0`` and its roots"""
        _, lines, _ = lines_of(self.form.powers[self.low])
        eq = Eq(product(*(power_or_one(self.place(m, 0, n), i) for m, n, i in lines)), ZERO)
        said: dict[str, Expr | str | int] = {"a": self.said.of(0), "r": self.r}
        self.t.fact("frobenius-indicial", eq, said)
        solved = solve_equation(eq, self.r, self.q.ctx)
        found = [self.parts[0].r, self.parts[1].r if small is None else small]
        one, two = (Eq(self.r, num(v)) for v in found)
        after: Expr = Or((one, two)) if one != two else one
        children: tuple[Step, ...] = ()
        if solved is not None:
            named = solved.result.items if isinstance(solved.result, Or) else (solved.result,)
            if {*named} == {one, two}:
                after, children = solved.result, solved.steps
        key = "frobenius-roots" if one != two else "frobenius-root"
        self.t.steps.append(self.q.fact("roots", eq, after, {"r": self.r}, children, key=key))

    # -- one solution --------------------------------------------------------------
    def plain(self, p: Part, i: int) -> Shown:
        """The steps to ``y_1`` or ``y_2``: all terms if there is a formula for them, else the
        first ones"""
        w, t = p.walk, self.t
        assert w is not None
        t.w = w
        after, said = t.rule()
        said |= {"r": self.r, "root": num(p.r), "a0": self.said.of(0)}
        key, gap = "frobenius-recurrence", max(w.chosen)
        if gap:
            said["free"] = self.said.of(gap)
            key += "-free"
        about = ("k", "first", "root")
        t.fact("frobenius-recurrence", after, said, key=key, about=about)
        before, full = [*t.steps], self.formula(p)
        if full is not None:
            t.first_ones(min(MAX_LIST, w.start + 3 * w.longest - 1), {})
            if not t.general(p.chains, {}):
                t.steps, full = before, None
        if full is None:
            last = ceil(self.end - p.r) - 1
            t.first_ones(max(last, w.start + w.longest), {})
        shown = full or self.first_terms(p)
        self.say(i, [shown.value], shown.is_full)
        return shown

    def say(self, i: int, terms: Sequence[Expr], is_full: bool) -> None:
        """``y_1 = \\ldots``"""
        rest = [] if is_full else [Apply("O", (power_of(self.u, self.end),))]
        key = "frobenius-solution" if is_full else "frobenius-first"
        after = Eq(self.y[i], in_one_sum([*terms, *rest]))
        self.t.fact("frobenius-solution", after, {"solution": self.y[i]}, key=key)

    def terms(self, p: Part, shift: Fraction = Fraction(0)) -> tuple[Expr, ...]:
        """``1, -\\frac{x}{2}, …``, without the front ``x^r``"""
        return tuple(
            one_term(v, self.u, k + shift)
            for k, v in enumerate(p.numbers)
            if v and k + p.r < self.end
        )

    def first_terms(self, p: Part) -> Shown:
        """``\\sqrt x\\left(1 - \\frac{x}{6} + \\frac{x^2}{120}\\right)``"""
        if p.r >= 0 and p.r.denominator == 1:
            return Shown(self.terms(p, p.r), False)
        return Shown(self.terms(p), False, *front_of(self.u, p.r))

    def formula(self, p: Part) -> Shown | None:
        """``\\sqrt x\\sum …`` with all terms"""
        if not p.chains or p.walk is None:
            return None
        inside = p.r.denominator == 1 and p.r >= 0
        found = solution_parts(p.walk, p.chains, self.said, self.u, None if inside else Fraction(0))
        if found is None:
            return None
        front = (ONE, ONE) if inside else front_of(self.u, p.r)
        return Shown(tuple(found[-1]), True, *front)

    # -- the solution with a logarithm ---------------------------------------------
    def with_log(self, p: Part, first: Shown) -> Shown:
        """``y_2 = c\\,y_1\\ln x + z`` with a series ``z``"""
        t, x, k = self.t, self.q.x, self.said.k
        gap = self.parts[0].r - p.r
        b, c = self.names.new("b d g h").name, self.names.new("c K M N")
        z = Apply(self.names.new("z w v u").name, (x,), Meta(hints=("dependent",)))
        log, y1, y2 = Apply("ln", (x,)), *self.y
        front = product(c, y1) if gap else y1
        power = Pow(self.u, total(k, num(p.r)))
        series = Sum(Mul((element(b, k), power)), k, ZERO, INF)
        after = And((Eq(y2, total(product(front, log), z)), Eq(z, series)))
        said: dict[str, Expr | str | int] = {
            "solution": y2,
            "root": num(p.r),
            "r": self.r,
            "a": self.said.of(int(gap)),
            "series": z,
        }
        key = "frobenius-log-try" + ("" if gap else "-double")
        t.fact("frobenius-log-try", after, said, key=key, about=("root",))
        about_z = replace(self.q, ode=replace(self.q.ode, names=(z.fn,), called=False))
        left = left_side(about_z, [expression(e, x) for e in self.form.p])
        right = self.beside(c if gap else ONE)
        t.fact("frobenius-log-put", Eq(left, right), {"series": z, "first": y1})
        last = max(ceil(self.end - p.r) - 1, int(gap) + 1)
        found = [Eq(element(b, num(i)), num(p.numbers[i])) for i in range(last + 1)]
        if gap:
            found.insert(int(gap) + 1, Eq(c, num(p.c)))
        said = {"b0": element(b, ZERO), "free": element(b, num(int(gap))), "c": c, "first": y1}
        key = "frobenius-log-first" + ("" if gap else "-double")
        t.fact("frobenius-log-first", listed(found), said, key=key)
        is_full = first.is_full and self.is_all(p)
        own = self.with_front(p)
        rest = [own] if own != ZERO else []
        self.say(1, [times(p.c, product(y1, log)), *rest], is_full)
        return self.joined(p, first, is_full)

    def with_front(self, p: Part) -> Expr:
        """``\\frac{1}{x} - \\frac{3x^3}{64}``, and ``\\sqrt x\\left(1 - x\\right)``"""
        if p.r.denominator == 1:
            return added(self.terms(p, p.r))
        return self.first_terms(p).value if self.terms(p) else ZERO

    def is_all(self, p: Part) -> bool:
        """There are no more terms than those that are shown."""
        return not any(v for k, v in enumerate(p.numbers) if k + p.r >= self.end)

    def joined(self, p: Part, first: Shown, is_full: bool) -> Shown:
        """``c\\,y_1\\ln x + z``, with ``y_1`` as it is written"""
        log = times(p.c, Apply("ln", (self.q.x,)))
        if first.top != ONE and p.r == self.parts[0].r:  # both have the front \\sqrt x
            inner = product(log, added(first.terms))
            return Shown((inner, *self.terms(p)), is_full, first.top, first.below)
        rest, own = self.with_front(p), first.times(log)
        if len(first.terms) == 1 and not _has_sum(first.value):  # x ln x
            own = times(p.c, product(first.value, Apply("ln", (self.q.x,))))
        whole = in_one_sum([own, *([rest] if rest != ZERO else [])])
        return Shown(whole.terms if isinstance(whole, Add) else (whole,), is_full)

    def beside(self, c: Expr) -> Expr:
        """``-c\\left(2\\frac{p_2}{x}y_1' + \\frac{p_1x - p_2}{x^2}y_1\\right)``, what the
        terms with ``\\ln x`` leave behind"""
        _, p1, p2 = self.form.p
        x, y1 = self.q.x, self.y[0]
        over = poly.trim(p2[1:])
        rate = replace(self.q.ode, called=False).derivative(y1.fn, 1)
        rest = poly.add(poly.scale(over, Fraction(-1)), p1)
        parts = [
            _product(poly.scale(over, Fraction(-2)), c, rate, x),
            _product(poly.scale(rest, Fraction(-1)), c, quotient(y1, x), x),
        ]
        return total(*(e for e in parts if e is not None))

    # -- the answer ----------------------------------------------------------------
    def answer(self, first: Shown, second: Shown) -> Solution:
        q, t, x = self.q, self.t, self.q.x
        names = replace(q.names.copy(), several=True)
        c1, c2 = names.constants(2)
        y = q.ode.function(q.ode.names[0])
        pairs = zip(self.parts, (first, second), strict=True)
        chains = [c for p, s in pairs if s.is_full for c in p.chains]
        where: tuple[Expr, ...] = (Gt(x, ZERO),) if self.is_right_only else ()

        def whole(a: Shown, b: Shown, *rest: Expr) -> Expr:
            return Eq(y, in_one_sum([a.times(c1), b.times(c2), *rest]))

        one, two = (self.first_terms(p) for p in self.parts)
        if self.parts[1].c:
            two = self.joined(self.parts[1], one, False)
        after = brief = whole(one, two, self.order())
        if first.is_full and second.is_full:
            after = whole(first, second)
        elif first.is_full or second.is_full:
            after = whole(first, second, Apply("O", (power_of(self.u, self.end),)))
        said: dict[str, Expr | str | int] = {
            "first": self.y[0],
            "second": self.y[1],
            "constants": listed_letters([c1, c2]),
            "x": x,
        }
        key = "frobenius-answer" + ("" if self.is_right_only else "-both")
        t.fact("frobenius-answer", after, said, key=key, conditions=where)
        where = self.where(after, chains, where)
        endless = _has_sum(after)
        short = brief if endless else None
        return Solution((after,), tuple(t.steps), (c1, c2), conditions=where, short=short)

    def order(self) -> Expr:
        """``O(x^6)``, or ``O(x^6\\ln x)`` when a term ``x^6\\ln x`` is left out"""
        power = power_of(self.u, self.end)
        if self.parts[1].c and self.parts[0].at(self.end):
            return Apply("O", (product(power, Apply("ln", (self.q.x,))),))
        return Apply("O", (power,))


def _has_sum(e: Expr) -> bool:
    return any(isinstance(n, Sum) for _, n in e.walk())


def _product(p: Poly, c: Expr, e: Expr, x: Sym) -> Expr | None:
    """``-2xc\\,y_1'``; a factor ``x`` of the polynomial cancels in ``\\frac{y_1}{x}``"""
    if not p:
        return None
    if isinstance(e, Frac) and not p[0]:
        p, e = p[1:], e.num
    out = product(expression(p if p[-1] > 0 else poly.scale(p, Fraction(-1)), x), c, e)
    return out if p[-1] > 0 else minus(out)


def one_term(c: Fraction, u: Expr, e: Fraction) -> Expr:
    """``\\frac{3x^2}{4}``, ``\\frac{1}{2x}``"""
    if e >= 0:
        return times(c, power_of(u, e)) if e else num(c)
    out = quotient(num(abs(c.numerator)), product(num(c.denominator), power_of(u, -e)))
    return minus(out) if c < 0 else out


def front_of(u: Expr, r: Fraction) -> tuple[Expr, Expr]:
    """``\\sqrt x``, ``x^{1/3}``, ``\\frac{1}{x^2}``: what stands above and below"""
    size = abs(r)
    e = Root(u, Int(2)) if size == Fraction(1, 2) else power_of(u, size)
    if r > 0:
        return e, ONE
    return (ONE, e) if size.denominator < 3 else (Pow(u, num(r)), ONE)


__all__ = ["Part", "end_for", "exponents", "frobenius", "part_with_log", "plain_part"]
