r"""Linear equations with polynomials as factors: solutions as power series (ADR-0020 §4,
P5.13).

``y'' = xy``: with ``y = \sum a_k x^k`` the factors of ``x^k`` on both sides give
``(k+1)(k+2)a_{k+2} = a_{k-1}``. Such a **recurrence** leads from the first coefficients to all
others. When it has two terms, there is a formula for them
(:mod:`incal.solvers.odes.series_general`), and the answer is a series with all its terms. Else
the answer has the first terms, with ``O(x^6)``.

The factor of the highest derivative must not be 0 at the place; then every solution is a power
series there. The place is the one of the given values, or 0. In ``u = x - a`` the equation is
``\sum_i p_i(u)y^{(i)} = g(u)``, and in powers

.. math:: L[u^e] = \sum_{t \ge 0} Q_t(e)\,u^{e - n + t}, \qquad
   \sum_t Q_t(k - t)\,a_{k-t} = g_{k-n}."""

from __future__ import annotations

from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from functools import cached_property, reduce
from math import factorial, lcm
from typing import Final

from incal.algebra import poly
from incal.algebra.poly import Poly
from incal.core.steps import Level, Step
from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Const,
    ConstKind,
    Domain,
    Eq,
    Expr,
    Frac,
    Int,
    Lt,
    Mul,
    Neg,
    Pow,
    Root,
    Sum,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.sequences import element
from incal.solvers.odes.common import (
    ONE,
    ZERO,
    Question,
    Solution,
    minus,
    neat,
    product,
    quotient,
    total,
)
from incal.solvers.odes.higher_form import Linear, left_side, linear_form
from incal.solvers.odes.series_general import Quotient, line, product_term, quotient_of
from incal.solvers.odes.undetermined import listed
from incal.verify.intervals import UnsupportedError
from incal.verify.series_strands import Rational, moved, rational_of

INF: Final = Const(ConstKind.INF)
TERMS: Final = 3
"""Each solution shows at least so many terms."""
FIRST_END: Final = 6
"""First terms are shown up to ``O(x^6)``, and further when these are too few."""
LAST_END: Final = 13
MAX_LIST: Final = 9
"""The last index of the coefficients that are worked out one by one."""
LONG_POLYNOMIAL: Final = 8


class NoSeriesError(Exception):
    """There is no series of the form that is tried."""


type Row = tuple[Fraction, ...]
"""A coefficient in terms of the free ones, and a number: ``\\frac{a_0}{6} + 1``."""


# -- the equation about a place --------------------------------------------------------------------
@dataclass(frozen=True)
class Form:
    """``\\sum_i p_i(u) y^{(i)} = g(u)`` with ``u = x - at``"""

    linear: Linear
    at: Fraction
    p: tuple[Poly, ...]
    g: Poly

    @property
    def order(self) -> int:
        return len(self.p) - 1

    @property
    def u(self) -> Expr:
        return line_at(self.linear.q.x, self.at)

    @cached_property
    def powers(self) -> dict[int, Poly]:
        """``L[u^e] = \\sum_s Q_s(e)\\,u^{e+s}``"""
        out: dict[int, Poly] = {}
        for i, p in enumerate(self.p):
            falling = reduce(poly.mul, ((Fraction(-j), Fraction(1)) for j in range(i)), _ONE)
            for d, c in enumerate(p):
                out[d - i] = poly.add(out.get(d - i, ()), poly.scale(falling, c))
        return {s: q for s, q in sorted(out.items()) if q}


_ONE: Final[Poly] = (Fraction(1),)
_MINUS: Final = Fraction(-1)


def line_at(x: Sym, at: Fraction) -> Expr:
    """``x - 1``; ``x`` for 0"""
    if not at:
        return x
    return Add((x, Neg(num(at)))) if at > 0 else Add((x, num(-at)))


def form_of(q: Question, at: Fraction) -> Form | None:
    """The equation without fractions and without a common factor, in powers of ``x - at``"""
    f = linear_form(q)
    if f is None or q.ode.letters:
        return None
    x = q.x
    try:
        parts = [rational_of(e, x) for e in (*f.a, f.g)]
    except UnsupportedError:
        return None
    parts = [_cancelled(r) for r in parts]
    below = reduce(_multiple, (r.below for r in parts))
    tops = [poly.divide(poly.mul(r.top, below), r.below)[0] for r in parts]
    if len(below) > 1:
        lead = poly.value(tops[f.order], at)
        if lead < 0:
            below, tops = poly.scale(below, _MINUS), [poly.scale(t, _MINUS) for t in tops]
        f = f.times(expression(below, x), "arrange-clear")
    shared = reduce(poly.gcd, (t for t in tops if t))
    if len(shared) > 1:
        tops = [poly.divide(t, shared)[0] for t in tops]
        f = f.times(neat(quotient(ONE, expression(shared, x))), "arrange-over")
    if at:
        tops = [moved(t, at) for t in tops]
        f = _shifted(f, tops, at)
    return Form(f, at, tuple(tops[:-1]), tops[-1])


def _cancelled(r: Rational) -> Rational:
    shared = poly.gcd(r.top, r.below) if r.top else r.below
    top, below = poly.divide(r.top, shared)[0], poly.divide(r.below, shared)[0]
    c = below[-1]
    return Rational(poly.scale(top, 1 / c), poly.scale(below, 1 / c))


def _multiple(a: Poly, b: Poly) -> Poly:
    return poly.divide(poly.mul(a, b), poly.gcd(a, b))[0]


def _shifted(f: Linear, tops: Sequence[Poly], at: Fraction) -> Linear:
    """``y'' - (1 + (x - 1))y = 0``"""
    u = line_at(f.q.x, at)
    if all(len(t) < 2 for t in tops):
        return f
    a = tuple(_in_powers(t, u) for t in tops)
    lhs = left_side(f.q, a[:-1])
    after = Eq(lhs, a[-1])
    step = f.q.fact("series-shift", f.last, after, {"u": u, "place": num(at)})
    return Linear(f.q, a[:-1], a[-1], lhs, (*f.steps, step))


def _in_powers(p: Poly, u: Expr) -> Expr:
    """``1 + (x - 1) + \\frac{(x - 1)^2}{2}``"""
    return added([times(c, _power(u, k)) for k, c in enumerate(p) if c])


def times(c: Fraction, e: Expr) -> Expr:
    """``\\frac{3x^5}{40}``"""
    out = quotient(product(num(abs(c.numerator)), e), num(c.denominator))
    return with_minus(out) if c < 0 else out


def with_minus(e: Expr) -> Expr:
    """``-e``, and ``-(x - 1)``: as a power of ``x - 1`` it keeps its brackets."""
    is_power = isinstance(e, Add) and len(e.terms) == 2 and isinstance(e.terms[0], Sym)
    return Neg(e) if is_power else minus(e)


def in_one_sum(parts: Sequence[Expr]) -> Expr:
    """The sum of sums, without brackets around them"""
    return added([t for e in parts for t in (e.terms if isinstance(e, Add) else (e,))])


def added(terms: Sequence[Expr]) -> Expr:
    """The sum. A power of ``x - 1`` that is a sum itself keeps its brackets."""
    terms = [t for t in terms if t != ZERO]
    if len(terms) < 2:
        return terms[0] if terms else ZERO
    return Add(tuple(terms))


def expression(p: Poly, x: Sym) -> Expr:
    """``x^2(x + 1)``, and ``1 - x^2`` as it is"""
    if sum(c != 0 for c in p) < 3:
        return _in_powers(p, x)
    c, factors = factored(p, x)
    return product(num(c), *factors)


def _power(u: Expr, k: int) -> Expr:
    return ONE if not k else u if k == 1 else Pow(u, Int(k))


def lines_of(p: Poly) -> tuple[Fraction, list[tuple[int, int, int]], tuple[int, ...]]:
    """A number, the factors ``(mk + n)^i`` with whole numbers, and what is left, with whole
    numbers too: ``6`` and ``k, k + 1`` for ``6k^2 + 6k``"""
    c, rest = Fraction(1), p
    lines: list[tuple[Fraction, bool, int, int]] = []
    for r in poly.rational_roots(p) or ():
        while len(rest) > 1 and not poly.value(rest, r):
            rest = poly.divide(rest, (-r, Fraction(1)))[0]
            lines.append((abs(r), r > 0, r.denominator, -r.numerator))
            c /= r.denominator
    if len(rest) == 1:
        c, rest = c * rest[0], ()
    own = [(*one[2:], lines.count(one)) for one in sorted(set(lines))]
    whole = tuple(poly.integer_coefficients(rest)) if rest else ()
    if whole:
        c *= rest[-1] / whole[-1]
    return c, own, whole


def factored(p: Poly, k: Sym) -> tuple[Fraction, list[Expr]]:
    """``6`` and ``k, (k + 1)`` for ``6k^2 + 6k``: numbers and factors with whole numbers"""
    if not p:
        return Fraction(0), []
    c, lines, rest = lines_of(p)
    out = [power_or_one(line(m, n, k), i) for m, n, i in lines]
    if rest:
        out.append(whole_polynomial(rest, k))
    return c, out


def whole_polynomial(p: Sequence[int], u: Expr) -> Expr:
    """``2k^2 + 3k + 5``"""
    return total(*(product(num(v), _power(u, i)) for i, v in reversed(list(enumerate(p))) if v))


def power_or_one(e: Expr, n: int) -> Expr:
    return e if n == 1 else Pow(e, Int(n))


# -- the recurrence --------------------------------------------------------------------------------
@dataclass(frozen=True)
class Letters:
    """``a`` for the coefficients, ``k`` for their index, ``j`` behind a product sign"""

    a: str
    k: Sym
    j: Sym

    def of(self, index: Expr | int) -> Apply:
        return element(self.a, num(index) if isinstance(index, int) else index)


def letters_for(q: Question) -> Letters:
    names = q.names.copy()
    a, k, j = names.new("a b c d"), names.new("k n m l"), names.new("j i l s")
    whole = Domain.INTEGER
    return Letters(a.name, Sym(k.name, whole), Sym(j.name, whole))


@dataclass
class Walk:
    """The coefficients ``a_k`` of ``\\sum a_k u^{k+r}``, one after the other.

    ``\\sum_t B_t(k)\\,a_{k-t} = g_k`` with ``B_t(k) = Q_{t-m}(k - t + r)``, where ``-m`` is the
    lowest of the shifts. Where ``B_0`` is 0 the coefficient is free; ``chosen`` has numbers
    for such ones."""

    form: Form
    r: Fraction = Fraction(0)
    chosen: Mapping[int, Fraction] = field(default_factory=dict)

    def __post_init__(self) -> None:
        low = min(self.form.powers)
        self.low = low
        self.b = {
            s - low: moved(q, self.r - (s - low)) for s, q in sorted(self.form.powers.items())
        }
        found = poly.rational_roots(self.b[0]) or ()
        self.zeros = sorted({int(v) for v in found if v.denominator == 1 and v >= 0})
        self.free = [k for k in self.zeros if k not in self.chosen]
        self.rows: list[Row] = []

    @property
    def longest(self) -> int:
        """How far back the recurrence reaches."""
        return max(self.b)

    def right(self, k: int) -> Fraction:
        """The factor of the power on the right side that belongs to ``a_k``."""
        i = k + self.r + self.low
        g = self.form.g
        return g[int(i)] if i.denominator == 1 and 0 <= i < len(g) else Fraction(0)

    def row(self, k: int) -> Row:
        """``a_k`` in terms of the free coefficients. :class:`NoSeriesError` when there is no
        such number."""
        while len(self.rows) <= k:
            self.rows.append(self._next(len(self.rows)))
        return self.rows[k]

    def _next(self, k: int) -> Row:
        size = len(self.free) + 1
        if k in self.free:
            i = self.free.index(k)
            return tuple(Fraction(int(i == j)) for j in range(size))
        out = [Fraction(0)] * size
        out[-1] = self.right(k)
        for t, b in self.b.items():
            if 0 < t <= k:
                c = poly.value(b, Fraction(k))
                out = [v - c * w for v, w in zip(out, self.row(k - t), strict=True)]
        lead = poly.value(self.b[0], Fraction(k))
        if not lead:
            if any(out):
                raise NoSeriesError(f"an equation for a_{k} without a solution")
            return (*(Fraction(0) for _ in self.free), self.chosen[k])
        return tuple(v / lead for v in out)

    @property
    def start(self) -> int:
        """The first ``j`` for which ``a_{j+T}`` follows from those before it by the general
        rule: from there on the right side has no part in it."""
        last = len(self.form.g) - 1 - self.r - self.low if self.form.g else Fraction(-1)
        behind = int(last) + 1 if last >= 0 else 0
        return max(0, max(self.zeros, default=-1) + 1 - self.longest, behind - self.longest)

    def quotient(self) -> Rational | None:
        """``\\frac{a_{j+T}}{a_j}`` when the recurrence has two terms"""
        if len(self.b) != 2:
            return None
        t = self.longest
        return _cancelled(
            Rational(poly.scale(moved(self.b[t], t), Fraction(-1)), moved(self.b[0], t))
        )


# -- formulas for the coefficients -----------------------------------------------------------------
@dataclass(frozen=True)
class Chain:
    """``a_{sk+first} = row \\cdot t(k)``, all of them, or the first ``count``"""

    first: int
    step: int
    row: Row
    quotient: Quotient | None
    count: int | None = None


def chains_of(w: Walk) -> list[Chain] | None:
    """The coefficients in groups, each with a formula; ``None`` when one has none."""
    ratio, t = w.quotient(), w.longest
    if ratio is None:
        return None
    out = []
    for rest in range(t):
        first = w.start + (rest - w.start) % t
        while first - t >= 0 and first not in w.zeros and _follows(w, ratio, first):
            first -= t
        row = w.row(first)
        if not any(row):
            out.append(Chain(first, t, row, None))
            continue
        top, below = (moved(p, first, t) for p in (ratio.top, ratio.below))
        found = quotient_of(top, below)
        if found is None:
            return None
        ends = found.ends
        if ends is not None and ends >= LONG_POLYNOMIAL:
            return None
        out.append(Chain(first, t, row, found, None if ends is None else ends + 1))
    return sorted(out, key=lambda c: c.first)


def _follows(w: Walk, ratio: Rational, k: int) -> bool:
    """``a_k`` follows from ``a_{k-T}`` by the general rule."""
    j = Fraction(k - w.longest)
    below = poly.value(ratio.below, j)
    if not below:
        return False
    c = poly.value(ratio.top, j) / below
    return tuple(c * v for v in w.row(k - w.longest)) == w.row(k)


# -- the parts of the answer -----------------------------------------------------------------------
def solution_parts(
    w: Walk, chains: Sequence[Chain], said: Letters, u: Expr, r: Fraction | None = None
) -> list[list[Expr]] | None:
    """The terms and series of each solution: one list for every free coefficient, and one for
    the part without them. ``r`` is another first power than the one of ``w``."""
    r = w.r if r is None else r
    size = len(w.free) + 1
    covered = {c.first % c.step: c.first for c in chains}
    step = chains[0].step
    parts: list[dict[int, list[Expr]]] = [{} for _ in range(size)]

    def put(i: int, k: int, e: Expr) -> None:
        parts[i].setdefault(k, []).append(e)

    for k in range(max(covered.values())):
        if k < covered[k % step]:
            for i, v in enumerate(w.row(k)):
                if v:
                    put(i, k, times(v, power_of(u, k + r)))
    for c in chains:
        if c.count is not None:
            for m in range(c.count):
                k = c.first + m * c.step
                for i, v in enumerate(w.row(k)):
                    if v:
                        put(i, k, times(v, power_of(u, k + r)))
        elif c.quotient is not None:
            for i, v in enumerate(c.row):
                if v:
                    x = power_line(u, c.step, c.first + r, said.k)
                    inner = product_term(c.quotient, said.k, said.j, x, v)
                    if inner is None:
                        return None
                    whole = Sum(inner.arg if isinstance(inner, Neg) else inner, said.k, ZERO, INF)
                    put(i, c.first, Neg(whole) if isinstance(inner, Neg) else whole)
    return [[e for _, es in sorted(p.items()) for e in es] for p in parts]


def power_of(u: Expr, e: Fraction | int) -> Expr:
    """``u^e``"""
    e = Fraction(e)
    if e.denominator == 1 and e >= 0:
        return _power(u, int(e))
    return Pow(u, num(e))


def power_line(u: Expr, step: int, first: Fraction, k: Sym) -> Expr:
    """``u^{3k+1}``"""
    if first.denominator == 1:
        return Pow(u, line(step, int(first), k))
    inner = line(step, 0, k)
    return Pow(u, Add((inner, num(first))))


def radius_of(chains: Sequence[Chain]) -> Expr | None:
    """``R`` when the series converge for ``|u| < R`` only"""
    limits = [
        (c.quotient.limit, c.step) for c in chains if c.quotient is not None and c.count is None
    ]
    found = next(((v, s) for v, s in limits if v), None)
    if found is None:
        return None
    v, s = found
    if s == 1:
        return num(1 / v)
    return neat(Root(num(1 / v), Int(s)))


def within(x: Sym, at: Fraction, r: Expr) -> Expr:
    """``-R < x < R``, about the place"""
    if not at:
        return And((Lt(minus(r), x), Lt(x, r)))
    a = num(at)
    return And((Lt(neat(total(a, minus(r))), x), Lt(x, neat(total(a, r)))))


# -- the steps -------------------------------------------------------------------------------------
@dataclass
class Telling:
    """The steps for one equation. ``said`` are the letters, ``w`` the coefficients."""

    q: Question
    form: Form
    w: Walk
    said: Letters
    steps: list[Step]
    begin: int = 0
    """The first coefficient that does not stand in the equations as a letter."""

    @property
    def u(self) -> Expr:
        return self.form.u

    @property
    def last(self) -> Expr:
        return self.steps[-1].after if self.steps else self.q.ode.equations[0]

    def fact(
        self,
        rule: str,
        after: Expr,
        params: Mapping[str, Expr | str | int],
        *,
        key: str | None = None,
        conditions: tuple[Expr, ...] = (),
        level: Level = Level.MAJOR,
        about: Sequence[str] = (),
    ) -> None:
        """The next step. ``about`` are the parameters that its check needs."""
        step = self.q.fact(
            rule, self.last, after, params, key=key, conditions=conditions, level=level
        )
        found = tuple((name, e) for name in about if isinstance(e := params[name], Expr))
        self.steps.append(replace(step, bindings=found) if found else step)

    def try_series(self, key: str) -> None:
        """``y = \\sum a_k x^k`` and its derivatives"""
        q, k = self.q, self.said.k
        y = q.ode.function(q.ode.names[0])
        series = Eq(y, Sum(Mul((self.said.of(k), Pow(self.u, k))), k, ZERO, INF))
        top = q.ode.derivative(q.ode.names[0], self.form.order)
        said = {"place": num(self.form.at), "a": self.said.of(k), "top": top}
        self.fact("series-try", series, said, key=key, about=("place",))
        rates: list[Expr] = []
        for i in range(1, self.form.order + 1):
            if self.form.p[i]:
                factors: list[Expr] = [line(1, -j, k) for j in range(i)]
                inside = product(*factors, self.said.of(k), _down(self.u, k, i))
                own = Eq(q.ode.derivative(q.ode.names[0], i), Sum(inside, k, num(i), INF))
                rates.append(own)
        self.fact("series-rates", listed(rates), {}, level=Level.MINOR)

    def put_in(self) -> None:
        """Every sum with the power ``x^k``"""
        k = self.said.k
        terms: list[Expr] = []
        for s, q_s in self.form.powers.items():
            # the term of a_i has the power u^{i+s}: for u^k it is a_{k-s}
            c, factors = factored(moved(q_s, -s), k)
            inside = product(num(abs(c)), *factors, self.said.of(line(1, -s, k)), Pow(self.u, k))
            whole = Sum(inside, k, num(max(0, s)), INF)
            terms.append(whole if c > 0 else Neg(whole))
        after = Eq(total(*terms), _in_powers(self.form.g, self.u))
        self.fact("series-put", after, {"power": Pow(self.u, k)})

    def equation(self, k: int | Sym) -> Expr:
        """What the factors of ``u^k`` say, on the left side"""
        terms: list[Expr] = []
        for s, q_s in self.form.powers.items():
            if isinstance(k, int):
                if k - s < 0:
                    continue
                c = poly.value(q_s, Fraction(k - s))
                if c:
                    terms.append(product(num(c), self.said.of(k - s)))
                continue
            c, factors = factored(moved(q_s, -s), k)
            e = product(num(abs(c)), *factors, self.said.of(line(1, -s, k)))
            terms.append(e if c > 0 else Neg(e))
        return total(*terms)

    def compare(self) -> None:
        """``2a_2 = 0`` and ``(k+1)(k+2)a_{k+2} - a_{k-1} = 0``"""
        first = max(0, *self.form.powers, len(self.form.g))
        own: list[Expr] = []
        for i in range(first):
            right = self.form.g[i] if i < len(self.form.g) else Fraction(0)
            left = self.equation(i)
            if left != ZERO:
                own.append(Eq(left, num(right)))
        general = Eq(self.equation(self.said.k), ZERO)
        said = {"power": Pow(self.u, self.said.k), "k": self.said.k, "first": num(first)}
        key = "series-compare-from" if first else "series-compare"
        self.fact("series-compare", listed([*own, general]), said, key=key, about=("k", "first"))

    def recurrence(self) -> None:
        """``a_2 = 0`` and ``a_{k+3} = \\frac{a_k}{(k+2)(k+3)}``"""
        after, said = self.rule()
        self.fact("series-recurrence", after, said, about=("k", "first"))

    def rule(self) -> tuple[Expr, dict[str, Expr | str | int]]:
        w, k, t = self.w, self.said.k, self.w.longest
        own: list[Expr] = []
        for i in range(self.begin, w.start + t):
            chosen = w.chosen.get(i)
            own.append(Eq(self.said.of(i), self.one(i) if chosen is None else num(chosen)))
        below = moved(w.b[0], t)
        parts = [(i, moved(b, t)) for i, b in w.b.items() if i]
        shared = reduce(poly.gcd, (p for _, p in parts), below)
        (c, under), signs = factored(poly.divide(below, shared)[0], k), []
        tops = []
        for i, p in sorted(parts):
            d, factors = factored(poly.scale(poly.divide(p, shared)[0], -1 / c), k)
            signs.append((d, factors, self.said.of(line(1, t - i, k))))
        many = lcm(*(d.denominator for d, _, _ in signs))
        for d, factors, a in signs:
            v = d * many
            tops.append((v > 0, product(num(abs(v)), *factors, a)))
        plus = [e for positive, e in tops if positive]
        rest = [e for positive, e in tops if not positive]
        top = added([*plus, *map(minus, rest)]) if plus else minus(added(rest))
        right = quotient(top, product(num(many), *under))
        general = Eq(self.said.of(line(1, t, k)), right)
        said: dict[str, Expr | str | int] = {
            "k": k,
            "first": num(w.start),
            "a": self.said.of(line(1, t, k)),
        }
        return listed([*own, general]), said

    def one(self, i: int) -> Expr:
        """``a_i`` by its own equation, in terms of the coefficients before it"""
        w = self.w
        lead = poly.value(w.b[0], Fraction(i))
        terms = [num(w.right(i) / lead)] if w.right(i) else []
        for t, b in sorted(w.b.items()):
            c = poly.value(b, Fraction(i)) if 0 < t <= i else Fraction(0)
            if c:
                terms.append(times(-c / lead, self.said.of(i - t)))
        return total(*terms)

    def values(self, starts: Mapping[int, Expr]) -> None:
        """``a_0 = 1`` and ``a_1 = 0``, from the given values"""
        found = [Eq(self.said.of(i), e) for i, e in sorted(starts.items())]
        self.fact("series-start", listed(found), {"place": num(self.form.at)})

    def first_ones(self, last: int, known: Mapping[int, Fraction]) -> None:
        """``a_3 = \\frac{a_0}{6}, a_4 = \\frac{a_1}{12}, …``"""
        found = [
            Eq(self.said.of(i), self.in_free(self.w.row(i), known))
            for i in range(self.begin or self.w.start + self.w.longest, last + 1)
        ]
        self.fact("series-first", listed(found), {})

    def in_free(self, row: Row, known: Mapping[int, Fraction]) -> Expr:
        """``\\frac{a_0}{6} + 1``"""
        number, terms = row[-1], []
        for i, v in zip(self.w.free, row, strict=False):
            if i in known:
                number += v * known[i]
            elif v:
                terms.append(times(v, self.said.of(i)))
        return total(*terms, *([num(number)] if number else []))

    def general(self, chains: Sequence[Chain], known: Mapping[int, Fraction]) -> bool:
        """``a_{3k} = \\frac{a_0}{3^k k! \\prod(3j-1)}``; no message when a formula is long"""
        found: list[Expr] = []
        k = self.said.k
        for c in chains:
            row = self.in_free(c.row, known)
            left = self.said.of(line(c.step, c.first, k))
            if c.quotient is None or row == ZERO:
                found.append(Eq(left, ZERO))
                continue
            if c.count is not None:
                after = c.first + c.count * c.step
                found.append(Eq(self.said.of(line(c.step, after, k)), ZERO))
                continue
            value, front = _single(row)
            inner = product_term(c.quotient, k, self.said.j, front, value)
            if inner is None:
                return False
            found.append(Eq(left, inner))
        said = {"k": k, "step": num(chains[0].step)}
        self.fact("series-general", listed(found), said, about=("k",))
        return True


def _single(row: Expr) -> tuple[Fraction, Expr | None]:
    """``\\frac{1}{6}`` and ``a_0`` for ``\\frac{a_0}{6}``"""
    v = rational_value(row)
    if v is not None:
        return v, None
    if isinstance(row, Neg):
        c, e = _single(row.arg)
        return -c, e
    if isinstance(row, Frac) and isinstance(row.den, Int):
        c, e = _single(row.num)
        return c / row.den.value, e
    if isinstance(row, Mul) and isinstance(row.factors[0], Int):
        return Fraction(row.factors[0].value), product(*row.factors[1:])
    return Fraction(1), row


def _down(u: Expr, k: Sym, i: int) -> Expr:
    return Pow(u, line(1, -i, k))


# -- the method ------------------------------------------------------------------------------------
def power_series(q: Question) -> Iterator[Solution]:
    """The solutions as power series about the place of the given values, or about 0"""
    at, starts = Fraction(0), dict[int, Expr]()
    if q.ode.given:
        found = starts_of(q)
        if found is None:
            return
        place, starts = found
        exact = rational_value(place)
        if exact is None:
            return
        at = exact
    form = form_of(q, at)
    if form is not None and _is_ordinary(form):
        yield from told(q, form, starts)


def about_another_place(q: Question) -> Iterator[Solution]:
    """The solutions about 1, 2 or 3, when no series about 0 is found"""
    if q.ode.given:
        return
    for k in (1, 2, 3):
        form = form_of(q, Fraction(k))
        if form is None:
            return
        if _is_ordinary(form):
            yield from told(q, form, {}, "series-try-elsewhere")
            return


def _is_ordinary(form: Form) -> bool:
    """The factor of the highest derivative is not 0 at the place."""
    return bool(form.p[-1] and form.p[-1][0])


def starts_of(q: Question) -> tuple[Expr, dict[int, Expr]] | None:
    """The place and ``a_i = \\frac{y^{(i)}(a)}{i!}``, when all values are given at one
    place."""
    given = q.ode.given
    orders = [g.order for g in given]
    if len({g.at for g in given}) != 1 or len({*orders}) < len(orders) or max(orders) >= q.order:
        return None
    values = {g.order: neat(quotient(g.value, num(factorial(g.order)))) for g in given}
    return given[0].at, values


def told(
    q: Question, form: Form, starts: Mapping[int, Expr], key: str = "series-try"
) -> Iterator[Solution]:
    """The answer with its steps"""
    t = Telling(q, form, Walk(form), letters_for(q), list(form.linear.steps), form.order)
    t.try_series(key)
    t.put_in()
    t.compare()
    t.recurrence()
    if starts:
        t.values(starts)
    ending = Ending(t, starts)
    chains = chains_of(t.w)
    parts = None if chains is None else solution_parts(t.w, chains, t.said, form.u)
    if chains is not None and parts is not None:
        whole = replace(t, steps=[*t.steps])
        last = min(MAX_LIST, max(form.order + 1, chains[-1].first + 2 * t.w.longest))
        whole.first_ones(last, ending.known)
        if whole.general(chains, ending.known):
            yield from replace(ending, t=whole).full(parts, chains)
            return
    end = ending.enough
    t.first_ones(end - 1, ending.known)
    yield from ending.first(end)


@dataclass(frozen=True)
class Ending:
    """The coefficients put into the series. ``starts`` are the known ones of the free
    coefficients; the others are called ``C_1, C_2, …``."""

    t: Telling
    starts: Mapping[int, Expr]

    @cached_property
    def known(self) -> dict[int, Fraction]:
        found = ((i, rational_value(e)) for i, e in self.starts.items())
        return {i: v for i, v in found if v is not None}

    @cached_property
    def constants(self) -> dict[int, Sym]:
        """The letters for the free coefficients that are not known"""
        left = [i for i in self.t.w.free if i not in self.starts]
        names = self.t.q.names.copy()
        names.several = len(left) > 1
        return dict(zip(left, names.constants(len(left)), strict=True))

    def front(self, i: int) -> Expr:
        return self.starts[i] if i in self.starts else self.constants[i]

    # -- the first terms -----------------------------------------------------------
    @cached_property
    def lines(self) -> list[tuple[Expr, tuple[Fraction, ...]]]:
        """Factors and the numbers in the ``a_k``, up to :data:`LAST_END`"""
        w = self.t.w
        rows = [w.row(k) for k in range(LAST_END)]
        put = [*(self.known.get(i, Fraction(0)) for i in w.free), Fraction(1)]
        fixed = tuple(sum((a * b for a, b in zip(r, put, strict=True)), Fraction(0)) for r in rows)
        own = [(ONE, fixed)] if any(fixed) else []
        others = [
            (self.front(i), tuple(r[n] for r in rows))
            for n, i in enumerate(w.free)
            if i not in self.known
        ]
        return [*own, *others] if self.starts else [*others, *own]

    @cached_property
    def enough(self) -> int:
        """The first power that is not worked out: each solution has at least 3 terms before
        it, if it has so many."""
        seen = [[v != 0 for v in row] for _, row in self.lines]
        end = max(FIRST_END, self.t.form.order + 1)
        while end < LAST_END and any(sum(one[:end]) < min(TERMS, sum(one)) for one in seen):
            end += 1
        while end < LAST_END and not any(one[end] for one in seen):
            end += 1
        return end

    def terms(self, end: int) -> Expr:
        """``C_1\\left(1 + \\frac{x^3}{6}\\right) + C_2x + O(x^6)``"""
        u, r = self.t.form.u, self.t.w.r
        out = []
        for front, row in self.lines:
            own = added([times(v, power_of(u, k + r)) for k, v in enumerate(row[:end]) if v])
            out.append(own if front == ONE else product(front, own))
        return in_one_sum([*out, Apply("O", (power_of(u, end + r),))])

    def first(self, end: int) -> Iterator[Solution]:
        if self.lines:
            yield self.answered(self.terms(end), "-first")

    # -- all terms -----------------------------------------------------------------
    def full(self, parts: Sequence[Sequence[Expr]], chains: Sequence[Chain]) -> Iterator[Solution]:
        fronts = [*(self.front(i) for i in self.t.w.free), ONE]
        terms = [
            product(front, added(own)) if front != ONE else added(own)
            for front, own in zip(fronts, parts, strict=True)
            if front != ZERO and own
        ]
        if not terms:
            return
        found = self.answered(in_one_sum(terms), "")
        (after,), t, q = found.parts, self.t, self.t.q
        r = radius_of(chains)
        where: tuple[Expr, ...] = ()
        endless = any(isinstance(n, Sum) for _, n in after.walk())
        if endless and r is None:
            t.fact("series-where", after, {}, key="series-everywhere")
        elif endless and r is not None:
            where = (within(q.x, t.form.at, r),)
            t.fact("series-where", after, {"where": where[0]}, conditions=where)
        y = q.ode.function(q.ode.names[0])
        short = Eq(y, self.terms(self.enough)) if endless else None
        yield replace(found, steps=tuple(t.steps), conditions=where, short=short)

    def answered(self, value: Expr, kind: str) -> Solution:
        q, t = self.t.q, self.t
        after = Eq(q.ode.function(q.ode.names[0]), value)
        params: dict[str, Expr | str | int] = {}
        key, constants = "series-answer", tuple(self.constants.values())
        if constants:
            free = listed_letters([t.said.of(i) for i in self.constants])
            params = {"constants": listed_letters(constants), "free": free}
            key += "-constant" if len(constants) == 1 else "-constants"
        t.fact("series-answer", after, params, key=key + kind)
        return Solution((after,), tuple(t.steps), constants)


def listed_letters(items: Sequence[Expr]) -> Expr:
    return items[0] if len(items) == 1 else Tuple(tuple(items))


__all__ = [
    "INF",
    "LAST_END",
    "MAX_LIST",
    "TERMS",
    "Chain",
    "Form",
    "Letters",
    "NoSeriesError",
    "Telling",
    "Walk",
    "about_another_place",
    "added",
    "chains_of",
    "expression",
    "factored",
    "form_of",
    "in_one_sum",
    "letters_for",
    "lines_of",
    "listed_letters",
    "power_of",
    "power_or_one",
    "power_series",
    "radius_of",
    "solution_parts",
    "starts_of",
    "times",
    "whole_polynomial",
    "within",
]
