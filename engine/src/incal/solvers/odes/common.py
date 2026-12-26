r"""Shared pieces of the methods for differential equations (ADR-0020 §6): the
question in letters, names for constants, integrals with their steps, and what a
method returns.

A method works with ``y`` and ``y'`` as letters (:meth:`Question.read`); what it shows
has the function in it again (:meth:`Question.said`)."""

from __future__ import annotations

from collections.abc import Callable, Iterable, Iterator, Mapping
from dataclasses import dataclass, field, replace
from fractions import Fraction
from functools import cached_property
from itertools import islice
from math import gcd, lcm, prod
from typing import Any, Final

from incal.algebra.closed_form import closed_form
from incal.algebra.simplify import simplified, tidy
from incal.algebra.terms import expand, is_positive
from incal.algebra.values import Surd, exact_values, surd_expr, surd_of, times_sqrt
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Step, VStatus
from incal.ir.build import num, power
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Const,
    ConstKind,
    Eq,
    Expr,
    Frac,
    Gt,
    Int,
    Integral,
    Lt,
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
from incal.present.latex import to_latex
from incal.solvers.analysis import common as analysis
from incal.solvers.given import under
from incal.solvers.integral import integrate
from incal.solvers.integral.common import (
    constant_coefficients,
    derivative,
    split_constant,
    subproblem,
)
from incal.solvers.integral.rational import is_beyond_roots
from incal.verify.check import equivalent
from incal.verify.given import one_by_one
from incal.verify.intervals import UnsupportedError
from incal.verify.intervals import derivative as rate_of
from incal.verify.odes import Ode, in_letters, jet
from incal.verify.open_integrals import open_integrals
from incal.verify.real_values import is_complex, undefined_at, undefined_part

ZERO: Final = Int(0)
ONE: Final = Int(1)
E: Final = Const(ConstKind.E)
SURE: Final = (VStatus.PASSED, VStatus.NUMERIC)
PM: Final = Meta(hints=("pm",))
MAX_OPEN: Final = 60
"""Longer functions do not stay in an answer as an integral."""
MAX_FORMULA: Final = 300
"""Antiderivatives of an engine with more parts are not readable: an answer without a formula
is better. (The longest ones in the textbook problems have about 130, those with the root of a
cubic in them some 7,000.)"""

type Found = tuple[Expr, tuple[Step, ...]] | None
type Integrals = dict[tuple[str, Sym, bool], Found]
type Plain = Callable[[Expr], Expr]


class OdeError(Exception):
    """A differential equation without an answer: ``key`` is the message that says
    why."""

    def __init__(self, key: str, **params: Expr | str | int) -> None:
        super().__init__(key)
        self.key = key
        self.params = params


@dataclass(frozen=True)
class Named:
    """``K_1\\operatorname{Ai}(x) + K_2\\operatorname{Bi}(x)`` in LaTeX and as text"""

    kind: str
    latex: str
    text: str
    constants: tuple[Expr, ...]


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
    short: Expr | None = None
    """The first terms of a series, next to the series itself."""
    meaning: tuple[Expr, ...] = ()
    """What the constants are, when it can be said: ``C = y(0)``."""
    named: Named | None = None
    """The same solutions with names, ``K_1\\operatorname{Ai}(x) + K_2\\operatorname{Bi}(x)``."""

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
    several: bool = False
    """The solutions have several constants, ``C_1, C_2, …``"""

    @staticmethod
    def of(ode: Ode) -> Names:
        found = {ode.x.name, *ode.names, *(s.name for s in ode.letters), "e"}
        return Names(found | {name.partition("_")[0] for name in found})

    def copy(self) -> Names:
        return Names(set(self.used), self.several)

    def new(self, wanted: str) -> Sym:
        """The first of the letters (separated by spaces) that is not in use."""
        letters = wanted.split()
        more = (f"{letters[0]}_{i}" for i in range(1, 100))
        name = next(w for w in (*letters, *more) if w not in self.used)
        self.used.add(name)
        return Sym(name)

    def constant(self) -> Sym:
        if not self.several:
            return self.new("C K D")
        first = next(w for w in ("C", "K", "D", "M") if w not in self.used)
        return self.new(" ".join(f"{first}_{i}" for i in range(1, 100)))

    def constants(self, count: int) -> tuple[Sym, ...]:
        return tuple(self.constant() for _ in range(count))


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
    plain: Plain | None = field(default=None, compare=False, repr=False)
    """Leaves out bars, on an interval where the sign of ``1 - x^2`` is known."""
    integrals: Integrals = field(default_factory=dict, compare=False, repr=False)
    """The integrals looked for: several methods, and the question with and without its
    starting values, need the same ones."""
    missing: list[tuple[Expr, Sym]] = field(default_factory=list, compare=False, repr=False)
    """The integrals that were not found, which takes the longest."""
    checked: dict[object, Any] = field(default_factory=dict, compare=False, repr=False)
    """What was found about answers: several methods lead to the same ones."""
    opens: tuple[Expr, ...] = ()
    """Where an integral without a closed form can start: then it stays in the answer as
    ``\\int_0^x f(t)\\,dt``. Without places it is not used at all."""
    in_the_way: set[Sym] = field(default_factory=set, compare=False, repr=False)
    """The variables of the integrals that were not found, also in equations on the way."""
    start: Expr | None = None
    """The starting place, also in the question without the given values."""

    def about(self, ode: Ode, names: Names, plain: Plain | None = None) -> Question:
        """The question about an equation on the way to the answer."""
        return Question(
            ode, names, self.ctx, plain=plain, opens=self.opens, in_the_way=self.in_the_way
        )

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
        return self.is_positive(self.x)

    @cached_property
    def sides(self) -> tuple[Expr, ...]:
        """``x > -1`` for an equation with ``\\ln(1 + x)`` in it"""
        lines = [
            n.args[0] if isinstance(n, Apply) else n.children()[0]
            for _, n in self.ode.equations[0].walk()
            if isinstance(n, (Apply, Root, Pow))
        ]
        out: list[Expr] = []
        for u in lines:
            if u == self.x or u.free_of(self.x) or not self.is_positive(u):
                continue
            line = constant_coefficients(u, self.x)
            known = [rational_value(c) for c in line or ()]
            if len(known) == 2 and known[0] is not None and known[1]:
                end = num(-known[0] / known[1])
                out.append(Gt(self.x, end) if known[1] > 0 else Lt(self.x, end))
        return tuple(dict.fromkeys(out))

    def is_positive(self, u: Expr) -> bool:
        """The equation has values only for ``u > 0``."""
        return any(_needs_positive(n, u) for _, n in self.ode.equations[0].walk())

    @cached_property
    def equation(self) -> Eq:
        """The equation in letters."""
        (eq,) = self.ode.equations
        return Eq(self.read(eq.lhs), self.read(eq.rhs))

    @property
    def order(self) -> int:
        return self.ode.orders[0]

    def letter(self, k: int) -> Sym:
        """``y^{(k)}`` as a letter."""
        return jet(self.ode.names[0], k) if k else self.y

    def read(self, e: Expr) -> Expr:
        return substitute(in_letters(e, self.ode), {jet(self.ode.names[0], 0): self.y})

    def said(self, e: Expr) -> Expr:
        """``e`` with the function and its derivatives for their letters."""
        name = self.ode.names[0]
        orders = range(max(1, self.order) + 1)
        back: dict[Expr, Expr] = {self.letter(k): self.ode.derivative(name, k) for k in orders}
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

    def antiderivative(self, f: Expr, v: Sym) -> Found:
        """``\\int f\\,dv`` without its constants, and the steps to it."""
        if f == ZERO:
            return ZERO, ()
        key = (to_latex(f), v, self.positive)  # as it is written: the steps show it
        if key not in self.integrals:
            found = None if self._is_missing(f, v) else self._antiderivative(f, v)
            self.integrals[key] = found
            if found is None:
                self.missing.append((f, v))
                self.in_the_way.add(v)
        found = self.integrals[key]
        return self._open(f, v) if found is None and v == self.x else found

    def _open(self, f: Expr, x: Sym) -> Found:
        """``\\int_0^x f(t)\\,dt``, from the first place at which ``f`` has a value."""
        if any(isinstance(n, Integral) for _, n in f.walk()) or size(f) > MAX_OPEN:
            return None
        front, inside = _without_front(f, x)
        for at in self.opens:
            if undefined_at(inside, {x: at}) is None:
                t = self.names.copy().new("t s w")
                goal = Integral(f, x)
                value = product(front, Integral(substitute(inside, {x: t}), t, at, x))
                said = {"integral": Integral(inside, x), "start": at, "f": inside}
                return value, (self.fact("open", goal, value, said, level=Level.MINOR),)
        return None

    def _is_missing(self, f: Expr, v: Sym) -> bool:
        """An integral that was not found before, up to its sign: ``\\int (y g - f)\\,dx``
        needs ``\\int f\\,dx``, because it is ``-\\int f\\,dx`` for ``y = 0``."""
        if self.ctx.fallback is None:
            return False  # for the rules the form matters, for the engines it does not
        left = f if v == self.y else neat(substitute(f, {self.y: ZERO}))
        return any(
            v == known and (same(left, e) or same(minus(left), e)) for e, known in self.missing
        )

    @cached_property
    def given(self) -> tuple[Expr, ...]:
        """What the question says about its letters: ``c < 0``."""
        letters = {*self.ode.letters}
        return tuple(c for c in one_by_one(self.ode.conditions) if free_letters(c) <= letters)

    def _antiderivative(self, f: Expr, v: Sym) -> Found:
        goal = Integral(f, v)
        ctx = replace(self.ctx, variable=v)
        found = under(self.given, goal, ctx, integrate) if self.given else integrate(goal, ctx)
        if found is None and self.ctx.fallback is not None:
            if is_beyond_roots(one_fraction(f, v), v):
                return None
            found = self.ctx.fallback(goal, replace(ctx, assumptions=self.given))
            if found is not None and (
                size(found.result) > MAX_FORMULA or _is_not_real(found.result)
            ):
                return None
        if found is None:
            return None
        value = _plain_logs(found.result)
        if self.positive and v == self.x:
            value = substitute(value, {Apply("abs", (v,)): v})
        value = short_roots(joined_roots(short_insides(shortest(value, expand(value)), v)))
        value = _without_log_factors(value, v)
        if isinstance(value, Frac) and any(_is_fraction(t) for t in terms_of(value.num)):
            value = shortest(value, simplified(value))
        if self.plain is not None and v == self.x:
            value = self.plain(value)
        return without_constants(value, v), (subproblem(goal, found),)


def _is_fraction(e: Expr) -> bool:
    return isinstance(e.arg if isinstance(e, Neg) else e, Frac)


def _without_front(f: Expr, x: Sym) -> tuple[Expr, Expr]:
    """``-\\frac{1}{2}`` and ``e^{2x}`` for ``-\\frac{e^{2x}}{2}``"""
    if isinstance(f, Neg):
        front, inside = _without_front(f.arg, x)
        return minus(front), inside
    found = split_constant(f, x)
    if found is None:
        return ONE, f
    front, inside = _without_front(found[1], x)
    return neat(product(found[0], front)), inside


def _is_not_real(e: Expr) -> bool:
    """An engine found ``\\operatorname{erf}(\\sqrt{-1}\\,x)``."""
    return is_complex(e) or undefined_part(e) is not None


def _needs_positive(n: Expr, x: Expr) -> bool:
    if isinstance(n, Root) and _is_same_line(n.radicand, x):
        index = rational_value(n.index)
        return index is not None and index % 2 == 0
    if isinstance(n, Pow) and _is_same_line(n.base, x):
        exponent = rational_value(n.exp)
        return exponent is not None and exponent.denominator % 2 == 0
    return isinstance(n, Apply) and n.fn == "ln" and _is_same_line(n.args[0], x)


def _is_same_line(e: Expr, u: Expr) -> bool:
    """``1 + x`` and ``x + 1``"""
    if e == u or isinstance(u, Sym) or not isinstance(e, Add) or not isinstance(u, Add):
        return e == u
    return set(e.terms) == set(u.terms)


def _without_log_factors(e: Expr, v: Sym) -> Expr:
    """``\\ln|e^{2x}|`` for ``\\ln|Ce^{2x}|``: they differ by a constant, and the second one says
    nothing for ``C = 0``. For a term of a sum only, where a constant can go."""
    if isinstance(e, Add):
        return total(*(_without_log_factors(t, v) for t in e.terms))
    if isinstance(e, Neg):
        return minus(_without_log_factors(e.arg, v))
    if isinstance(e, Frac) and e.den.free_of(v):
        above = _without_log_factors(e.num, v)
        parts = above.terms if isinstance(above, Add) else (above,)
        return e if above == e.num else total(*(neat(quotient(t, e.den)) for t in parts))
    if isinstance(e, Mul):
        moving = [f for f in e.factors if not f.free_of(v)]
        if len(moving) == 1 and moving[0] != (new := _without_log_factors(moving[0], v)):
            return product(*(new if f is moving[0] else f for f in e.factors))
    if isinstance(e, Apply) and e.fn == "ln":
        inside = e.args[0]
        bare = inside.args[0] if isinstance(inside, Apply) and inside.fn == "abs" else inside
        moving = [f for f in factors_of(bare) if not f.free_of(v)]
        if len(moving) == 1 and isinstance(moving[0], Pow) and moving[0].base == E:
            return moving[0].exp
    return e


def _plain_logs(e: Expr) -> Expr:
    """``\\ln(1 + x^2)`` for ``\\ln|1 + x^2|``, ``x`` for ``\\ln(e^x)``, and ``|\\frac{u}{v}|``
    for ``\\frac{|u|}{|v|}``"""
    bars: dict[Expr, Expr] = {
        n: Apply("abs", (Frac(n.num.args[0], n.den.args[0]),))
        for _, n in e.walk()
        if isinstance(n, Frac)
        and isinstance(n.num, Apply)
        and isinstance(n.den, Apply)
        and n.num.fn == n.den.fn == "abs"
    }
    e = substitute(e, bars)
    new: dict[Expr, Expr] = {
        n: n.args[0]
        for _, n in e.walk()
        if isinstance(n, Apply) and n.fn == "abs" and is_positive(n.args[0])
    }
    e = substitute(e, new)
    powers: dict[Expr, Expr] = {
        n: n.args[0].exp
        for _, n in e.walk()
        if isinstance(n, Apply)
        and n.fn == "ln"
        and isinstance(n.args[0], Pow)
        and n.args[0].base == E
    }
    return substitute(e, powers)


def short_roots(e: Expr) -> Expr:
    """``\\frac{7\\arctan u}{\\sqrt{31}}`` for ``\\frac{35\\arctan u}{\\sqrt 5\\sqrt{155}}``"""
    kids = e.children()
    new = tuple(short_roots(k) for k in kids)
    e = e if new == kids else e.rebuild(new)
    if not isinstance(e, (Mul, Frac)):
        return e
    top, below = (factors_of(e.num), factors_of(e.den)) if isinstance(e, Frac) else (e.factors, ())
    roots = sum(isinstance(f, Root) and isinstance(f.radicand, Int) for f in (*top, *below))
    wholes = [[f.value for f in side if isinstance(f, Int)] for side in (top, below)]
    if roots < 2 and not (roots and gcd(prod(wholes[0]), prod(wholes[1])) > 1):
        return e
    value: Surd = (Fraction(1), 1)
    rest: list[list[Expr]] = [[], []]
    for side, factors in enumerate((top, below)):
        for f in factors:
            number = surd_of(f)
            if number is None or number[0] == 0:
                rest[side].append(f)
                continue
            c, n = number if side == 0 else (1 / (number[0] * number[1]), number[1])
            value = times_sqrt(value[0] * c, value[1], n)
    return _with_number(value, *(product(*side) for side in rest))


def joined_roots(e: Expr) -> Expr:
    """``\\sqrt[4]{y}`` for ``\\sqrt{\\sqrt y}``, and ``y^{3/4}`` for ``(\\sqrt y)^{3/2}``: they
    have values for the same ``y``."""
    kids = e.children()
    new = tuple(joined_roots(k) for k in kids)
    e = e if new == kids else e.rebuild(new)
    if isinstance(e, Root) and isinstance(e.index, Int):
        inner = e.radicand
        if isinstance(inner, Root) and isinstance(inner.index, Int):
            return Root(inner.radicand, Int(e.index.value * inner.index.value))
    if isinstance(e, Pow) and isinstance(e.base, Root) and isinstance(e.base.index, Int):
        exponent = rational_value(e.exp)
        if exponent is not None and exponent.denominator > 1:
            return Pow(e.base.radicand, num(exponent / e.base.index.value))
    return e


def _with_number(value: Surd, above: Expr, below: Expr) -> Expr:
    """``\\frac{a}{2\\sqrt{89}\\,b}`` for ``\\frac{\\sqrt{89}}{178}\\cdot\\frac{a}{b}``"""
    c, n = value
    root = [Root(Int(n), Int(2))] if n > 1 else []
    if c.denominator % n == 0:
        return quotient(
            product(num(c.numerator), above), product(num(c.denominator // n), *root, below)
        )
    return quotient(product(num(c.numerator), *root, above), product(num(c.denominator), below))


def short_insides(e: Expr, v: Sym) -> Expr:
    """``\\ln|5v^2 + 7v - 2|`` for ``\\ln|\\frac{89}{20} - 5(v + \\frac{7}{10})^2|``: what comes off
    as a factor only changes the constant ``C``. And ``\\arctan\\frac{10v - 3}{\\sqrt{31}}`` for
    ``\\arctan\\frac{10(v - \\frac{3}{10})}{\\sqrt{31}}``."""
    new: dict[Expr, Expr] = {}
    for n in dict.fromkeys(n for _, n in e.walk() if isinstance(n, Apply)):
        assert isinstance(n, Apply)
        inside = n.args[-1]
        if n.fn == "ln" and _is_term(e, n):
            bars = isinstance(inside, Apply) and inside.fn == "abs"
            u = inside.args[0] if bars and isinstance(inside, Apply) else inside
            (c, _), short = _factored(u, v)
            if c < 0 and not bars:
                continue
            whole = Apply("abs", (short,)) if bars and not is_positive(short) else short
        elif n.fn == "arctan" and not isinstance(inside, Frac):
            continue
        elif n.fn == "arctan":
            value, short = _factored(inside, v)
            whole = _with_number(value, short, ONE)
        else:
            continue
        if size(whole) < size(inside):
            new[n] = Apply(n.fn, (whole,))
    return substitute(e, new)


def _is_term(e: Expr, n: Expr) -> bool:
    """``n`` stands in ``e`` as a term, with a number in front: ``2\\ln|v| + v``."""
    for t in terms_of(e):
        bare = t.arg if isinstance(t, Neg) else t
        above = factors_of(bare.num) if isinstance(bare, Frac) else factors_of(bare)
        if n in above:
            others = [f for f in above if f != n]
            below = [bare.den] if isinstance(bare, Frac) else []
            return all(not f.free_symbols() for f in (*others, *below))
    return False


def _factored(u: Expr, v: Sym) -> tuple[Surd, Expr]:
    """``u`` as a number times ``5v^2 + 7v - 2``, or times a quotient of such. The number is
    1 when ``u`` is something else."""
    none: Surd = (Fraction(1), 1)
    if isinstance(u, Frac) and not u.den.free_of(v):
        (a, m), above = _factored(u.num, v)
        (b, n), below = _factored(u.den, v)
        return times_sqrt(a / (b * n), m, n), quotient(above, below)
    found = constant_coefficients(u, v)
    top = surd_of(found[-1]) if found and len(found) > 1 else None
    if found is None or top is None or top[0] == 0:
        return none, u
    parts: list[tuple[Surd, int]] = []
    for degree, coefficient in enumerate(found):
        for t in terms_of(expand(coefficient)):
            s = surd_of(t)
            if s is None:
                return none, u
            if s[0] != 0:
                parts.append((times_sqrt(s[0] / (top[0] * top[1]), s[1], top[1]), degree))
    common = lcm(*(s[0].denominator for s, _ in parts))
    terms = [
        product(
            surd_expr((s[0] * common, s[1])), (ONE, v)[degree] if degree < 2 else power(v, degree)
        )
        for s, degree in sorted(parts, key=lambda p: (-p[1], p[0][1]))
    ]
    return (top[0] / common, top[1]), total(*terms)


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
    """The shortest way to write an expression; the first of equal ones, but ``2a`` and not
    ``a + a``."""
    return min(ways, key=lambda e: (size(e), _has_twins(e)))


def _has_twins(e: Expr) -> bool:
    return any(isinstance(n, Add) and len({*n.terms}) < len(n.terms) for _, n in e.walk())


def neat(e: Expr) -> Expr:
    """``e`` worked out, in the shortest of the usual forms. No new functions come in:
    ``\\frac{1}{\\cos x}`` does not become ``\\sec x``."""
    e = joined_roots(e)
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
    """``e`` with values like ``\\cos 0 = 1`` put in; ``\\int_0^0 f(t)\\,dt`` is 0."""
    none = [n for _, n in e.walk() if isinstance(n, Integral) and n.lower == n.upper is not None]
    e = substitute(e, dict.fromkeys(none, ZERO)) if none else e
    found = [d.result for d in islice(exact_values.run(e, Context()), 1)]
    return found[0] if found else e


def turned(u: Expr) -> Expr:
    """``x - 1`` for ``-(1 - x)``, and ``\\frac{1 - x}{x + 1}`` for ``-\\frac{x - 1}{x + 1}``"""
    if isinstance(u, Frac) and isinstance(u.num, Add):
        return Frac(turned(u.num), u.den)
    if not isinstance(u, Add):
        return neat(minus(u))
    terms = [minus(t) for t in u.terms]
    return Add(tuple(sorted(terms, key=lambda t: isinstance(t, Neg))))


def _half_power(e: Pow) -> Expr | None:
    """``\\sqrt{8}`` for ``2^{3/2}``"""
    base, n = rational_value(e.base), rational_value(e.exp)
    if base is None or n is None or n.denominator != 2 or not 0 < n < 10:
        return None
    return Root(num(base**n.numerator), Int(2))


def short_numbers(e: Expr) -> Expr:
    """``2\\sqrt{2}`` for ``2^{3/2}`` and ``\\sqrt{2}`` for ``\\frac{2}{\\sqrt{2}}``, but
    ``\\frac{1}{\\sqrt{10}}`` stays."""
    put: dict[Expr, Expr] = {}
    inside: tuple[object, ...] | None = None
    for path, n in e.walk():
        if inside is not None and path[: len(inside)] == inside:
            continue
        if not free_letters(n) and n.children():
            inside = path
            whole = {p: _half_power(p) for _, p in n.walk() if isinstance(p, Pow)}
            found = neat(substitute(n, {p: v for p, v in whole.items() if v is not None}))
            surd = surd_of(found)
            if surd is None and isinstance(n, (Add, Apply)):
                inside = None  # each term on its own
                continue
            short = n if surd is None else surd_expr(surd)
            if short != n and size(short) <= size(n) + 1:
                put[n] = short
    return substitute(e, put) if put else e


def rate(e: Expr, x: Sym) -> Expr | None:
    """The derivative, also of ``\\int_0^x f(t)\\,dt``, which is ``f(x)``, and of functions
    that are defined by integrals (``\\operatorname{Ei}``)."""
    found = None if open_integrals((e,), x) else derivative(e, x)
    if found is not None:
        return found.result
    try:
        raw = substitute(rate_of(e, x), {Apply("ln", (E,)): ONE})
    except UnsupportedError:
        return None
    return shortest(neat(raw), neat(expand(raw)))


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
    """``y = \\pm\\sqrt{x}`` as two equations, and the formulas of several functions."""
    if isinstance(part, (Or, And)):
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
    "short_numbers",
    "shortest",
    "size",
    "solved",
    "terms_of",
    "total",
    "turned",
    "whole_number",
    "without_constants",
    "without_inner",
]
