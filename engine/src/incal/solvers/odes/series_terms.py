r"""First terms of a solution, for equations that are not linear or have other factors than
polynomials, and for systems with starting values (ADR-0020 §4, P5.13).

``y' = \sin(xy)`` with ``y(0) = 1``: the equation at the starting place gives ``y'(0) = 0``.
With ``y = 1 + a_2x^2 + a_3x^3 + \ldots`` both sides are series,

.. math:: 2a_2x + 3a_3x^2 + 4a_4x^3 + \ldots = x + a_2x^3 - \frac{x^3}{6} + \ldots,

and the powers give one coefficient after the other. The ``k``-th equation has only
coefficients before ``a_k`` on its right side, so there is always exactly one solution.

Without starting values ``C`` stands for ``y(0)``. In a linear equation ``a_0, a_1`` stay
letters, and the answer is ``C_1(\ldots) + C_2(\ldots)``."""

from __future__ import annotations

from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from math import factorial, perm
from typing import Final

from incal.core.steps import Level, Step
from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    Dec,
    Eq,
    Expr,
    Frac,
    Gt,
    Int,
    Lt,
    Mul,
    Ne,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.sequences import element
from incal.ir.subst import free_letters, substitute
from incal.solvers.odes.common import (
    ONE,
    ZERO,
    Question,
    Solution,
    linear_in,
    minus,
    neat,
    product,
    quotient,
    size,
    total,
)
from incal.solvers.odes.higher_form import linear_form
from incal.solvers.odes.series_letters import (
    Factor,
    Letter,
    Monomial,
    Row,
    Series,
    Taylor,
    TooLongError,
    by,
    constant_of,
    expr_of,
    in_front,
    number_of,
    shown,
)
from incal.solvers.odes.series_linear import (
    LAST_END,
    TERMS,
    NoSeriesError,
    added,
    in_one_sum,
    listed_letters,
    power_of,
)
from incal.solvers.odes.starting import given_statement
from incal.solvers.odes.undetermined import listed
from incal.verify.odes import Given, jet, sides
from incal.verify.real_values import needs, signs

FIRST_END: Final = 6
MAX_LINE: Final = 170
"""The longest statement about the coefficients."""
EXTRA: Final = (0, 1, 2, 4)
"""How many more terms are needed when a factor ``x`` cancels: ``\\frac{\\sin x}{x}``."""
PLACES: Final = (ZERO, ONE)


def first_coefficients(q: Question) -> Iterator[Solution]:
    """The first terms about the place of the given values, or about 0 or 1"""
    try:
        tops = _solved(q)
    except NoSeriesError:
        return
    for at, values in _starts(q):
        try:
            yield Plan(q, tops, at, values).solution()
        except NoSeriesError:
            continue
        return


# -- the question ----------------------------------------------------------------------------------
@dataclass(frozen=True)
class Tops:
    """``y^{(n)} = F(x, y, …)`` for each function, in letters"""

    rates: Mapping[str, Expr]
    is_linear: bool
    steps: tuple[Step, ...]


def _solved(q: Question) -> Tops:
    """The equations solved for the highest derivatives"""
    ode, rates, written = q.ode, dict[str, Expr](), True
    left = [*sides(ode)]
    tops = {jet(name, n): name for name, n in zip(ode.names, ode.orders, strict=True)}
    for top, name in tops.items():
        own = next((s for s in left if s[0] == top and not free_letters(s[1]) & {*tops}), None)
        if own is None:
            own = next((s for s in left if not all(e.free_of(top) for e in s)), None)
            if own is None:
                raise NoSeriesError
            found = linear_in(total(own[0], minus(own[1])), top)
            if found is None or not found[0].free_of(top):
                raise NoSeriesError
            rates[name] = neat(minus(quotient(found[1], found[0])))
            written = False
        else:
            rates[name] = own[1]
        left.remove(own)
        # y'' = x + 3y' and y' = 3x' - x: the one is put into the other
        value: dict[Expr, Expr] = {top: rates[name]}
        left = [(substitute(a, value), substitute(b, value)) for a, b in left]
        rates |= {f: neat(substitute(e, value)) for f, e in rates.items() if not e.free_of(top)}
    if any(free_letters(e) & {*tops} for e in rates.values()):
        raise NoSeriesError
    linear = len(ode.names) == 1 and linear_form(q) is not None
    if written:
        return Tops(rates, linear, ())
    after = listed([Eq(said(q, t), said(q, rates[name])) for t, name in tops.items()])
    before = q.ode.equations[0] if len(q.ode.equations) == 1 else listed(q.ode.equations)
    names = listed_letters([said(q, t) for t in tops])
    return Tops(rates, linear, (q.fact("terms-solve", before, after, {"top": names}),))


def said(q: Question, e: Expr) -> Expr:
    """``e`` with the functions for their letters"""
    back: dict[Expr, Expr] = {
        jet(name, k): q.ode.derivative(name, k)
        for name, n in zip(q.ode.names, q.ode.orders, strict=True)
        for k in range(n + 1)
    }
    return substitute(e, back)


type Values = dict[tuple[str, int], Expr | None]
"""``y(a)`` and ``y'(a)``; ``None`` for one that is not given"""


def _starts(q: Question) -> Iterator[tuple[Expr, Values]]:
    wanted = [(f, k) for f, n in zip(q.ode.names, q.ode.orders, strict=True) for k in range(n)]
    given = {(g.name, g.order): g.value for g in q.ode.given}
    if not given:
        if len(q.ode.names) == 1:
            for at in PLACES:
                yield at, dict.fromkeys(wanted)
        return
    if len({g.at for g in q.ode.given}) != 1 or len(given) != len(q.ode.given):
        return
    if not {*given} <= {*wanted} or (len(q.ode.names) > 1 and {*given} != {*wanted}):
        return
    yield q.ode.given[0].at, {w: given.get(w) for w in wanted}


# -- the coefficients ------------------------------------------------------------------------------
@dataclass
class Plan:
    """The equations, the place, and the values there. ``starts`` has the constants for the
    values that are not given."""

    q: Question
    tops: Tops
    at: Expr
    values: Values
    constants: dict[tuple[str, int], Sym] = field(default_factory=dict)
    coefficients: dict[str, str] = field(default_factory=dict)
    known: dict[str, list[Factor]] = field(default_factory=dict)
    """The coefficients, for a linear equation in terms of ``a_0, a_1``"""

    def __post_init__(self) -> None:
        names = self.q.names.copy()
        for f in self.q.ode.names:
            self.coefficients[f] = names.new("a b c d").name
        missing = [w for w, v in self.values.items() if v is None]
        names.several = len(missing) > 1
        self.constants = dict(zip(missing, names.constants(len(missing)), strict=True))
        for (f, k), v in self.values.items():
            row = self.known.setdefault(f, [])
            if v is None and self.tops.is_linear:
                row.append({((f, k),): Fraction(1)})
                continue
            c = by(number_of(self.constants[f, k] if v is None else v), Fraction(1, factorial(k)))
            row.append({(): c} if c != 0 else {})

    @property
    def orders(self) -> dict[str, int]:
        return dict(zip(self.q.ode.names, self.q.ode.orders, strict=True))

    @property
    def u(self) -> Expr:
        return self.q.x if self.at == ZERO else total(self.q.x, minus(self.at))

    def name(self, one: Letter) -> Expr:
        return element(self.coefficients[one[0]], num(one[1]))

    def rates(self, rows: Mapping[str, Sequence[Factor]], many: int) -> dict[str, Row]:
        """The right sides as series, ``many`` terms of them"""
        for extra in EXTRA:
            found = {f: self.reader(rows, many + extra).of(e) for f, e in self.tops.rates.items()}
            if any(r.v < 0 and any(r.c) for r in found.values()):
                raise NoSeriesError
            if all(r.end >= many for r in found.values()):
                return found
        raise NoSeriesError

    def reader(self, rows: Mapping[str, Sequence[Factor]], many: int) -> Series:
        out = Series(self.q.x, self.at, max(many, 2), {})
        for f, row in rows.items():
            for j in range(self.orders[f]):
                kept = rate_of(row, j)
                v = next((i for i, e in enumerate(kept) if e), len(kept))
                out.known[jet(f, j)] = Row(v, tuple(kept[v:]))
        return out

    def work_out(self, last: int) -> None:
        """All coefficients before ``a_{last}``"""
        while True:
            t = min(len(self.known[f]) - n for f, n in self.orders.items())
            left = [f for f, n in self.orders.items() if len(self.known[f]) == n + t < last]
            if not left:
                return
            found = self.rates(self.known, t + 1)
            for f in left:
                c = Fraction(1, perm(self.orders[f] + t, self.orders[f]))
                self.known[f].append({m: by(v, c) for m, v in found[f].at(t).items()})

    def enough(self) -> int:
        """The first power that is not worked out: each part of the answer has at least 3
        terms before it, if it has so many."""
        end = max(FIRST_END, max(self.orders.values()) + 2)
        while True:
            try:
                self.work_out(end + 1)
            except TooLongError:
                return min(end, *map(len, self.known.values()))
            every = [c for row in self.known.values() for e in row for c in e.values()]
            plain = all(isinstance(c, Fraction) for c in every)
            seen = [[bool(e) for e in row] for row in self.lines()]
            if not plain or end >= LAST_END:
                return end
            few = any(sum(one[:end]) < TERMS for one in seen)
            if not few and any(one[end] for one in seen):
                return end
            end += 1

    def lines(self) -> list[list[Factor]]:
        """The coefficients of each function, or of each letter ``a_0, a_1``"""
        out: list[list[Factor]] = []
        for row in self.known.values():
            fronts = sorted({m for e in row for m in e})
            out += [[{m: e[m]} if m in e else {} for e in row] for m in fronts] or [row]
        return out

    # -- the steps ---------------------------------------------------------------------
    def solution(self) -> Solution:
        last = self.enough()
        low = max(self.orders.values()) + 2
        for end in range(last, low - 1, -1):
            try:
                return self.told(end)
            except NoSeriesError:
                if end == low:
                    raise
        raise NoSeriesError

    def told(self, end: int) -> Solution:
        q, steps = self.q, [*self.tops.steps]
        free = self.tops.is_linear and bool(self.constants)
        first = {f: n if free else n + 1 for f, n in self.orders.items()}
        rows: dict[str, list[Factor]] = {}
        for f, row in self.known.items():
            unknown: list[Factor] = [{((f, k),): Fraction(1)} for k in range(first[f], end)]
            rows[f] = [*row[: first[f]], *unknown]
        many = {f: end - n for f, n in self.orders.items()}
        right = self.rates(rows, max(many.values()))
        if not free:
            steps.append(self._start(steps))
        tried = listed([Eq(q.ode.function(f), self.series(row, end)) for f, row in rows.items()])
        params: dict[str, Expr | str | int] = {"place": self.at}
        steps.append(
            replace(
                q.fact("terms-try", self._last(steps), tried, params),
                bindings=(("place", self.at),),
            )
        )
        both: list[Expr] = []
        equal: list[Expr] = []
        for f, n in self.orders.items():
            left = rate_of(rows[f], n)
            both.append(Eq(q.ode.derivative(f, n), self.series(left, many[f])))
            own = [right[f].at(k) for k in range(many[f])]
            both.append(Eq(said(q, self.tops.rates[f]), self.series(own, many[f])))
            equal += [
                Eq(shown(left[k], self.name), shown(own[k], self.name))
                for k in range(first[f] - n, many[f])
            ]
        if size(listed(both)) > MAX_LINE * len(rows) or size(listed(equal)) > MAX_LINE * len(rows):
            raise NoSeriesError
        children = self._inside(rows, max(many.values()))
        steps.append(q.fact("terms-put", tried, listed(both), {}, children))
        steps.append(q.fact("terms-compare", steps[-1].after, listed(equal), {}))
        found = [
            Eq(self.name((f, k)), shown(self.known[f][k], self.name))
            for f in rows
            for k in range(first[f], end)
        ]
        if [*found] != equal:
            steps.append(q.fact("terms-values", steps[-1].after, listed(found), {}))
        return self._answered(steps, end)

    def _last(self, steps: Sequence[Step]) -> Expr:
        if steps:
            return steps[-1].after
        ode = self.q.ode
        return ode.equations[0] if len(ode.equations) == 1 else listed(ode.equations)

    def _start(self, steps: Sequence[Step]) -> Step:
        """``y(0) = 1`` and ``y'(0) = \\sin 0 = 0``"""
        q, out = self.q, list[Expr]()
        for f, n in self.orders.items():
            for k in range(n + 1):
                out.append(given_statement(q, Given(f, k, self.at, self.start(f, k))))
        key, params = "terms-start", dict[str, Expr | str | int](place=self.at)
        if self.constants:
            key += "-constant" if len(self.constants) == 1 else "-constants"
            params["constants"] = listed_letters([*self.constants.values()])
        tops = [said(q, jet(f, n)) for f, n in self.orders.items()]
        params["top"] = listed_letters(tops)
        return q.fact("terms-start", self._last(steps), listed(out), params, key=key)

    def start(self, f: str, k: int) -> Expr:
        """``y^{(k)}`` at the place"""
        return expr_of(by(self.known[f][k].get((), Fraction(0)), Fraction(factorial(k))))

    def series(self, row: Sequence[Factor], end: int) -> Expr:
        """``1 + a_2x^2 + O(x^3)``"""
        out = [self.term(e, k) for k, e in enumerate(row[:end]) if e]
        return _by_powers([*out, Apply("O", (power_of(self.u, end),))], row[0])

    def term(self, f: Factor, k: int) -> Expr:
        c = constant_of(f)
        c = shown(f, self.name) if c is None else c
        return in_front(c, power_of(self.u, k)) if k else expr_of(c)

    def _inside(self, rows: Mapping[str, Sequence[Factor]], many: int) -> tuple[Step, ...]:
        """The series of the parts of the right side, one after the other"""
        q, out = self.q, list[Step]()
        reader = self.reader(rows, many)
        letter = q.names.copy().new("u v w s z")
        for e in self.tops.rates.values():
            reader.of(e)
        nodes = [n for e in self.tops.rates.values() for n in parts_of(e, reader)]
        for n in dict.fromkeys(nodes):
            row = reader.of(n)
            if not row.c or row.v < 0:
                continue
            own = [row.at(k) for k in range(row.end)]
            after = Eq(said(q, n), self.series(own, min(many, row.end)))
            key, params = "terms-inside", dict[str, Expr | str | int]()
            if n in reader.used:
                key += "-function"
                known = reader.used[n]
                params = {"known": formula_of(known, letter), "u": letter}
            out.append(
                q.fact("terms-inside", said(q, n), after, params, key=key, level=Level.MINOR)
            )
        return tuple(out)

    def _answered(self, steps: list[Step], end: int) -> Solution:
        q, key = self.q, "terms-answer"
        constants = tuple(self.constants.values())
        params: dict[str, Expr | str | int] = {}
        if self.tops.is_linear and constants:
            letters = {(f, k): c for (f, k), c in self.constants.items()}
            free = listed_letters([self.name(w) for w in letters])
            params = {"constants": listed_letters(constants), "free": free}
            key = f"series-answer-constant{'' if len(constants) == 1 else 's'}-first"
            ((f, row),) = self.known.items()
            parts: list[Expr] = []
            fronts: list[tuple[Monomial, Expr]] = [((w,), c) for w, c in letters.items()]
            for m, front in [*fronts, ((), ONE)]:
                terms = [self.term({(): e[m]}, k) for k, e in enumerate(row[:end]) if m in e]
                if terms:
                    inside = in_one_sum(terms)
                    parts.append(inside if front == ONE else product(front, inside))
            value = in_one_sum([*parts, Apply("O", (power_of(self.u, end),))])
            after: Expr = Eq(q.ode.function(f), value)
            meaning: tuple[Expr, ...] = ()
        else:
            after = listed(
                [Eq(q.ode.function(f), self.series(row, end)) for f, row in self.known.items()]
            )
            meaning = tuple(
                Eq(c, given_statement(q, Given(f, k, self.at, ZERO)).lhs)
                for (f, k), c in self.constants.items()
            )
        steps.append(q.fact("series-answer", steps[-1].after, after, params, key=key))
        where = self._conditions() if meaning else ()
        return Solution((after,), tuple(steps), constants, where, meaning=meaning)

    def _conditions(self) -> tuple[Expr, ...]:
        """What ``C`` must be, so that the right side has a value there"""
        put_in: dict[Expr, Expr] = {self.q.x: self.at}
        for f, n in self.orders.items():
            put_in |= {jet(f, k): self.start(f, k) for k in range(n)}
        out: dict[Expr, None] = {}
        everywhere = frozenset({1})
        for e in self.tops.rates.values():
            for _, part in e.walk():
                for need in needs(part):
                    v = neat(substitute(need.expr, put_in))
                    if not free_letters(v) & {*self.constants.values()}:
                        continue
                    if need.kind == "not zero" and 0 in signs(v):
                        out[_alone(Ne(v, ZERO))] = None
                    elif need.kind in {"positive", "not negative"} and signs(v) != everywhere:
                        out[_alone(Gt(v, ZERO))] = None
        # C > 0 also says that C is not 0
        positive = [c for c in out if isinstance(c, (Gt, Lt))]
        return tuple(c for c in out if not (isinstance(c, Ne) and _is_said(c, positive)))


def _is_said(c: Ne, others: Sequence[Gt | Lt]) -> bool:
    return any((c.lhs, c.rhs) == (o.lhs, o.rhs) for o in others)


def _alone(c: Gt | Ne) -> Expr:
    """``C > 1`` for ``C - 1 > 0``, and ``C < 1`` for ``1 - C > 0``"""
    if isinstance(c.lhs, Pow) and signs(c.lhs) <= {0, 1}:  # C^2 > 0
        return Ne(c.lhs.base, ZERO)
    if isinstance(c, Ne) and isinstance(c.lhs, Pow) and isinstance(c.lhs.exp, Int):  # C^3 is not 0
        return _alone(Ne(c.lhs.base, ZERO))
    if isinstance(c.lhs, Frac) and rational_value(c.lhs.num):  # 1/C > 0
        return _alone(type(c)(product(c.lhs.num, c.lhs.den), ZERO))
    if isinstance(c.lhs, Root):
        return _alone(type(c)(c.lhs.radicand, ZERO))
    if isinstance(c, Ne) and isinstance(c.lhs, Apply) and c.lhs.fn == "ln":
        return _alone(Ne(neat(total(c.lhs.args[0], minus(ONE))), ZERO))
    letters = sorted(free_letters(c.lhs), key=lambda s: s.name)
    found = linear_in(c.lhs, letters[0]) if len(letters) == 1 else None
    front = None if found is None else rational_value(found[0])
    if found is None or not front:
        return c
    right = neat(minus(quotient(found[1], found[0])))
    if isinstance(c, Ne):
        return Ne(letters[0], right)
    return Gt(letters[0], right) if front > 0 else Lt(letters[0], right)


def rate_of(row: Sequence[Factor], n: int) -> list[Factor]:
    """The coefficients of the ``n``-th derivative"""
    own = [(perm(k, n), e) for k, e in enumerate(row)]
    return [{m: by(c, Fraction(times)) for m, c in e.items()} for times, e in own[n:]]


def parts_of(e: Expr, reader: Series, inside: bool = False) -> Iterator[Expr]:
    """What is worked out on the way: ``xy`` and ``\\sin(xy)`` for ``x + \\sin(xy)``. The whole
    right side and simple terms such as ``x^2`` are not among them."""
    if not reader.moves(e) or isinstance(e, Sym) or _is_polynomial(e, reader.x):
        return
    top = e.arg if isinstance(e, Neg) else e
    below = top.children()
    if isinstance(top, Pow):
        below = (top.base, top.exp)
    is_function = e in reader.used
    for child in below:
        yield from parts_of(child, reader, inside or is_function or not isinstance(top, Add))
    if is_function or (inside and not isinstance(e, Neg)):
        yield e


def _is_polynomial(e: Expr, x: Sym) -> bool:
    plain = (Sym, Int, Dec, Const, Neg, Add, Mul)
    return free_letters(e) <= {x} and all(
        isinstance(n, plain) or (isinstance(n, Pow) and isinstance(n.exp, Int)) for _, n in e.walk()
    )


def _by_powers(terms: Sequence[Expr], first: Factor) -> Expr:
    """``1 - (x - 1) + (x - 1)^2``: only the term without a power is no bracket."""
    if not terms or not first:
        return added(terms)
    front = terms[0]
    return added([*(front.terms if isinstance(front, Add) else (front,)), *terms[1:]])


def formula_of(known: Taylor, u: Sym) -> Expr:
    """``\\sin u = u - \\frac{u^3}{6} + O(u^5)``"""
    w = u if known.start == ZERO else total(u, minus(known.start))
    terms = [
        in_front(c, power_of(w, k)) if k else expr_of(c)
        for k, c in enumerate(known.numbers)
        if c != 0
    ]
    last = Apply("O", (power_of(w, len(known.numbers)),))
    return Eq(substitute(known.f, {known.t: u}), added([*terms, last]))


__all__ = ["first_coefficients"]
