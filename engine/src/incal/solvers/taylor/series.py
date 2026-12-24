r"""The steps from a function to its Taylor series with the general term.

The function is written in powers of ``t = x - a`` (``t = x`` for the centre
0). Then there are three ways:

* **a derivation from the derivatives** for ``e^x``, ``\sin x``, ``\cos x``,
  ``\sinh x``, ``\cosh x`` and ``(1+x)^\alpha``: the pattern of ``f^{(n)}(a)``
  (:mod:`incal.solvers.taylor.patterns`);
* **integration term by term** for ``\ln(1 \pm x)``, ``\arctan x``,
  ``\arcsin x``, … and for a function whose derivative has a known series:
  ``f(x) = f(a) + \int_a^x f'``;
* **known series** for everything that :mod:`incal.solvers.taylor.rewrite` can
  write as terms ``c\,t^m\,F(b t^k)``: each series is put in, multiplied out,
  and those with the same powers are added.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, replace
from typing import Final, Literal

from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Msg, Param, Step, StepKind
from incal.ir.build import add, mul, num
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    At,
    Const,
    ConstKind,
    Derivative,
    Eq,
    Expr,
    Frac,
    Int,
    Le,
    Lt,
    Meta,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.derivative.solver import solve_derivative
from incal.solvers.series.convergence import Integrate
from incal.solvers.sums.common import Chain
from incal.solvers.taylor.general import ONE
from incal.solvers.taylor.rewrite import (
    Flat,
    Written,
    constant,
    flats,
    read_terms,
    standard_form,
)
from incal.solvers.taylor.sums import (
    Reach,
    Total,
    alone,
    joined,
    monomial_of,
    reach_of,
)
from incal.solvers.taylor.table import (
    E,
    Unit,
    Where,
    ascending,
    function,
    is_negative,
    line_of,
    minus,
    raw_series,
    standard,
    terms_of,
)
from incal.verify.polynomial import read_polynomial

FIRST_TERMS: Final = 4
"""So many terms that are not 0 are written out."""
INTEGRATED: Final = frozenset(
    (
        "logarithm-plus",
        "logarithm-minus",
        "arctangent",
        "artanh",
        "arcsine",
        "arsinh",
        "erf",
        "erfi",
        "sine-integral",
        "sinh-integral",
    )
)
"""The functions whose own series is found by integration."""
_BARE: Final = Meta(hints=("bare",))
_GROUP: Final = Meta(hints=("group",))
"""``(x - 1) - \\frac{(x-1)^2}{2}``: brackets also at the start of a sum."""


type Way = Literal["known", "integrated", "pattern"]


@dataclass(frozen=True)
class Series:
    """A series with its steps."""

    d: Derivation
    """From the function to the series, in powers of ``x - a``."""
    total: Total
    reach: Reach
    conditions: tuple[Expr, ...]
    """``|\\frac{x}{2}| < 1`` for each known series that does not hold for all
    numbers."""
    way: Way = "known"
    """How it was found."""


@dataclass(frozen=True)
class Setting:
    """The function, its variable and the centre."""

    f: Expr
    x: Sym
    a: Expr
    ctx: Context
    name: str = "f"
    integrate: Integrate | None = None
    """The rules for integrals, for a series that needs the integral test."""
    outer: tuple[str, ...] = ()
    """The names that are taken when this is a part of another function."""

    @property
    def call(self) -> Expr:
        """``f(x)``."""
        return Apply(self.name, (self.x,))

    def order(self, k: int) -> Expr:
        """``f^{(k)}(x)``."""
        return self.call if not k else Derivative(self.call, self.x, k)

    def order_at(self, k: int) -> Expr:
        """``f^{(k)}(a)``."""
        if not k:
            return Apply(self.name, (self.a,))
        return At(Derivative(self.call, self.x, k), self.x, self.a)

    @property
    def at_zero(self) -> bool:
        return rational_value(self.a) == 0

    @property
    def letter(self) -> Sym:
        """The letter that stands for ``x - a``."""
        return self.x if self.at_zero else Sym("t" if self.x.name != "t" else "s")

    @property
    def power(self) -> Expr:
        """``x - a``."""
        return difference(self.x, self.a)

    def centred(self) -> Expr:
        """The function in powers of :attr:`letter`."""
        return about(self.f, self.x, self.a, self.letter)


def difference(x: Sym, a: Expr) -> Expr:
    """``x - a``, or ``x + 2`` for ``a = -2``."""
    if rational_value(a) == 0:
        return x
    return Add((x, minus(a) if is_negative(a) else Neg(a)), _GROUP)


def find_series(s: Setting) -> Series | None:
    """The Taylor series of the function with its general term, or ``None``."""
    from incal.solvers.taylor.patterns import by_pattern  # noqa: PLC0415 - uses this module

    pattern = by_pattern(s)
    if pattern is not None:
        return pattern
    g = s.centred()
    found = _by_integral(s, g, plain=True)
    if found is None:
        found = powers_of(s, lambda e: by_known(e, s.letter))
    if found is None:
        found = _by_integral(s, g, plain=False)
    return None if found is None else in_x(found, s)


def powers_of(s: Setting, solve: Callable[[Expr], Series | None]) -> Series | None:
    """The series that ``solve`` finds for the function in powers of ``t``,
    after the step that writes it so. The steps are still in ``t``."""
    g = s.centred()
    found = solve(g)
    if found is None or s.at_zero:
        return found
    first = Chain(s.f)
    whole = Eq(s.x, add(s.a, s.letter))
    params: dict[str, Param] = {"x": s.x, "power": s.power, "whole": whole}
    first.go(g, "taylor.center", "taylor-center", params)
    return replace(found, d=Derivation(s.f, g, tuple(first.steps), 1.0).then(found.d))


def in_x(found: Series, s: Setting) -> Series:
    """The steps with ``x - a`` for ``t``."""
    if s.at_zero:
        return found
    place: dict[Expr, Expr] = {s.letter: s.power}
    steps = tuple(put_in(step, place) for step in found.d.steps)
    whole = replace(found.d, result=substitute(found.d.result, place), steps=steps)
    return replace(found, d=whole, conditions=tuple(substitute(c, place) for c in found.conditions))


def put_in(step: Step, place: dict[Expr, Expr]) -> Step:
    """The step with other expressions for the keys of ``place``."""

    def said(m: Msg | None) -> Msg | None:
        if m is None:
            return None
        params = tuple((k, substitute(v, place) if isinstance(v, Expr) else v) for k, v in m.params)
        return Msg(m.key, params)

    return replace(
        step,
        before=substitute(step.before, place),
        after=substitute(step.after, place),
        title=said(step.title) or step.title,
        explanation=said(step.explanation),
        conditions_added=tuple(substitute(c, place) for c in step.conditions_added),
        children=tuple(put_in(c, place) for c in step.children),
    )


MAX_WRITTEN: Final = 24
"""A polynomial with more terms is not written out."""


# -- powers of x - a -----------------------------------------------------------------------------
def about(f: Expr, x: Sym, a: Expr, t: Sym) -> Expr:
    """``f`` for ``x = a + t``: ``\\frac{1}{2 + t}`` for ``\\frac{1}{x}`` and
    ``a = 2``."""
    if t == x:
        return f
    return collected(substitute(f, {x: add(a, t)}), t)


def collected(e: Expr, t: Sym) -> Expr:
    """Polynomials in ``t`` in ascending powers."""
    if e.free_of(t) or e == t:
        return e
    if isinstance(e, Pow) and isinstance(e.exp, Int):
        base = collected(e.base, t)
        return base if e.exp.value == 1 else Pow(base, e.exp)
    p = read_polynomial(e, t)
    if p is not None:
        return ascending(p, t)
    line = line_of(e, t) if isinstance(e, Add) or e.free_of(t) else None
    if line is not None:
        c, b, k = line
        c, body = constant(c), Flat(constant(b), k, ()).written(t)
        return body if rational_value(c) == 0 else add(c, body)
    kids = e.children()
    new = tuple(_opened(c, t) if isinstance(e, Apply) else collected(c, t) for c in kids)
    return e if new == kids else e.rebuild(new)


def _opened(e: Expr, t: Sym) -> Expr:
    """An argument with its powers multiplied out."""
    p = None if e.free_of(t) else read_polynomial(e, t)
    if p is not None:
        return ascending(p, t)
    parts = None if e.free_of(t) else flats(e, t)
    if parts is None or any(f.others or f.m < 0 for f in parts):
        return collected(e, t)
    found: dict[int, list[Expr]] = {}
    for f in parts:  # 2(\\frac{\\pi}{4} + t) = \\frac{\\pi}{2} + 2t
        found.setdefault(f.m, []).append(f.c)
    whole = {m: constant(add(*c)) for m, c in found.items()}
    return Total({m: c for m, c in whole.items() if rational_value(c) != 0}).written(t)


# -- known series ----------------------------------------------------------------------------------
def by_known(g: Expr, t: Sym) -> Series | None:
    """The series of ``g`` in powers of ``t`` from known ones."""
    form = standard_form(g, t)
    if form is None:
        return None
    chain, terms = form
    units = list(dict.fromkeys(w.unit for w in terms if w.unit is not None))
    if not units:
        return None
    _put_in(chain, terms, units, t)
    return _finished(chain, terms, units, t)


def _finished(chain: Chain, terms: list[Written], units: list[Unit], t: Sym) -> Series:
    """The series multiplied out and added."""
    total = alone(terms)
    chain.go(total.written(t), "taylor.multiply_in", "taylor-multiply-in", {"x": t})
    whole = join(chain, total, t)
    reach = Reach()
    for u in units:
        reach = reach.within(reach_of(standard(u).where, u.b, u.k))
    return Series(chain.derivation(), whole, reach, conditions_of(units, t))


def join(chain: Chain, total: Total, t: Expr) -> Total:
    """One series for each kind of powers, with the first terms put
    together."""
    both = joined(total)
    after = both.total.written(t)
    key = "taylor-index"
    if sorted(both.total.parts, key=str) == sorted(total.parts, key=str):
        key = "taylor-sort"  # only the order is another one
    if both.added:
        key = "taylor-add-cancel" if both.cancelled else "taylor-add"
    elif both.cancelled:
        key = "taylor-first-terms"
    level = Level.MINOR if key in ("taylor-index", "taylor-sort") else Level.MAJOR
    chain.go(after, key.replace("-", ".", 1).replace("-", "_"), key, {"x": t}, level=level)
    return both.total


def conditions_of(units: list[Unit], t: Sym) -> tuple[Expr, ...]:
    """``|\\frac{t}{2}| < 1`` for every series that needs it."""
    out: dict[Expr, None] = {}
    for u in units:
        where = standard(u).where
        if where != "all":
            out[condition(where, argument(u, t))] = None
    return tuple(out)


def condition(where: Where, u: Expr) -> Expr:
    """``|u| < 1``, ``-1 < u \\le 1``."""
    size = Apply("abs", (u.arg if isinstance(u, Neg) else u,))
    if where == "open":
        return Lt(size, ONE)
    if where == "closed":
        return Le(size, ONE)
    lower, upper = (Lt, Le) if where == "high" else (Le, Lt)
    sign = _even_sign(u)
    if sign > 0:  # t^2 is never negative
        return upper(u, ONE)
    if sign < 0:
        assert isinstance(u, Neg)
        return lower(u.arg, ONE)
    return And((lower(Int(-1), u), upper(u, ONE)))


def _even_sign(u: Expr) -> int:
    """1 for ``\\frac{t^2}{4}``, -1 for ``-t^2``, else 0."""
    body = u.arg if isinstance(u, Neg) else u
    top = body.num if isinstance(body, Frac) else body
    power = top.factors[-1] if isinstance(top, Mul) else top
    k = rational_value(power.exp) if isinstance(power, Pow) else None
    if k is None or k.denominator != 1 or k % 2:
        return 0
    return -1 if isinstance(u, Neg) else 1


def argument(u: Unit, t: Sym) -> Expr:
    """``u = b t^k``."""
    return monomial_of(u.b, u.k, t)


def _put_in(chain: Chain, terms: list[Written], units: list[Unit], t: Sym) -> None:
    """One step for each known series."""
    names = list(dict.fromkeys((u.name, u.alpha) for u in units))
    done: set[Unit] = set()
    for name in names:
        same = [u for u in units if (u.name, u.alpha) == name]
        done |= set(same)
        letter = Sym("u" if t.name != "u" else "w")
        plain = len(same) == 1 and argument(same[0], t) == t
        shown: Expr = t if plain else letter
        one = replace(same[0], b=ONE, k=1)
        where = standard(one).where
        params: dict[str, Param] = {
            "formula": Eq(function(one, shown), raw_series(one, shown)),
            "u": shown,
            "x": t,
        }
        key = "taylor-known"
        if where == "all":
            key += "-everywhere"
        else:
            params["where"] = condition(where, shown)
        if not plain:
            key += "-at"
            values = [Eq(letter, argument(u, t)) for u in same]
            params["values"] = values[0] if len(values) == 1 else Tuple(tuple(values), _BARE)
        after = add(*(_term(w, done, t) for w in terms))
        chain.go(after, "taylor.known", key, params)


def _term(w: Written, done: set[Unit], t: Sym) -> Expr:
    """``c t^m F(b t^k)`` with the series of ``F`` when it is in ``done``."""
    if w.unit is None:
        return Flat(w.c, w.m, ()).written(t)
    u = argument(w.unit, t)
    if w.unit not in done:
        return Flat(w.c, w.m, ((function(w.unit, u), ONE),)).written(t)
    body = raw_series(w.unit, u)
    front = Flat(w.c, w.m, ()).written(t)
    signs = isinstance(body, Neg) != isinstance(front, Neg)
    body = body.arg if isinstance(body, Neg) else body
    front = front.arg if isinstance(front, Neg) else front
    whole = body if front == ONE else mul(front, body)
    return Neg(whole) if signs else whole


# -- integration term by term ----------------------------------------------------------------------
def _by_integral(s: Setting, g: Expr, *, plain: bool) -> Series | None:
    """``\\arctan x = \\int_0^x \\frac{ds}{1+s^2}``. ``plain``: only when ``g``,
    the function in powers of ``t``, is one of the functions
    :data:`INTEGRATED` of ``t`` itself."""
    t = s.letter
    known: Unit | None = None
    if plain:
        terms = read_terms(g, t)
        if terms is None or len(terms) != 1 or terms[0].unit is None or terms[0].m:
            return None
        known = terms[0].unit
        if known.name not in INTEGRATED or argument(known, t) not in (t, Neg(t)):
            return None
    goal = Derivative(s.f, s.x)
    found = _defined(s.f, s.x) or solve_derivative(goal, replace(s.ctx, variable=s.x))
    if found is None or found.result.free_of(s.x):
        return None
    slope = Setting(found.result, s.x, s.a, s.ctx)
    inner = powers_of(slope, lambda e: by_known(e, t) or _finite(e, t))
    if inner is None:
        return None
    rest = {m + 1: constant(Frac(c, Int(m + 1))) for m, c in inner.total.rest.items()}
    parts = []
    for p in inner.total.parts:
        if p.exponent(p.first) < 0:
            return None
        over = tuple(a.over(p.step, p.start + 1) for a in p.terms)
        parts.append(replace(p, terms=over, start=p.start + 1))
    total = Total(rest, tuple(parts))
    start = substitute(s.f, {s.x: s.a})
    value = constant(start)
    nothing = rational_value(value) == 0
    chain = Chain(s.f)
    whole = total.written(t) if nothing else add(start, *terms_of(total.written(t)))
    params: dict[str, Param] = {
        "x": s.x,
        "a": s.a,
        "f": s.f,
        "derivative": found.result,
        "value": start,
    }
    key = "taylor-integrate-zero" if nothing else "taylor-integrate"
    chain.go(whole, "taylor.integrate", key, params)
    children = (_derivative_step(goal, found), *inner.d.steps)
    chain.steps[-1] = replace(chain.steps[-1], children=children)
    if not nothing:
        total = Total({0: value, **total.rest}, total.parts)
        chain.go(total.written(t), "taylor.value", "taylor-value", {"value": Eq(start, value)})
    total = join(chain, total, t)
    return Series(chain.derivation(), total, inner.reach, inner.conditions, "integrated")


def _defined(f: Expr, x: Sym) -> Derivation | None:
    """The derivative of a function that is defined as an integral:
    ``\\operatorname{Si}(x) = \\int_0^x \\frac{\\sin t}{t}\\,dt``."""
    if not isinstance(f, Apply) or f.args != (x,) or f.fn not in _INTEGRANDS:
        return None
    return Derivation(Derivative(f, x), _INTEGRANDS[f.fn](x), (), 1.0)


def _gauss(sign: int) -> Callable[[Expr], Expr]:
    def at(x: Expr) -> Expr:
        square = Pow(x, Int(2))
        front = Frac(Int(2), Root(Const(ConstKind.PI), Int(2)))
        return mul(front, Pow(E, square if sign > 0 else Neg(square)))

    return at


_INTEGRANDS: Final[dict[str, Callable[[Expr], Expr]]] = {
    "erf": _gauss(-1),
    "erfi": _gauss(1),
    "Si": lambda x: Frac(Apply("sin", (x,)), x),
    "Shi": lambda x: Frac(Apply("sinh", (x,)), x),
}


def _finite(g: Expr, t: Sym) -> Series | None:
    """A function that is a polynomial, in ascending powers."""
    p = read_polynomial(g, t)
    if p is not None:
        if sum(1 for c in p if c) > MAX_WRITTEN:
            return None
        whole = Total({k: num(c) for k, c in enumerate(p) if c})
        chain = Chain(g)
        chain.go(whole.written(t), "taylor.expand", "taylor-expand-polynomial", {"x": t})
        return Series(chain.derivation(), whole, Reach(), ())
    form = standard_form(g, t)
    if form is None or any(w.unit is not None or w.m < 0 for w in form[1]):
        return None
    total = joined(alone(form[1])).total
    chain = form[0]
    chain.go(total.written(t), "taylor.sort", "taylor-sort", {"x": t}, level=Level.MINOR)
    return Series(chain.derivation(), total, Reach(), ())


def finite_series(s: Setting) -> Series | None:
    """The function in powers of ``x - a`` when there are only a few:
    ``\\frac{x^2-1}{x-1} = 1 + x``."""
    found = powers_of(s, lambda e: _finite(e, s.letter))
    return None if found is None else in_x(found, s)


def _derivative_step(goal: Derivative, found: Derivation) -> Step:
    """``f'(x) = \\frac{1}{1+x^2}``, with its steps."""
    key = "taylor-derivative" if found.steps else "taylor-derivative-defined"
    return Step(
        rule_id="taylor.derivative",
        kind=StepKind.SUBPROBLEM,
        level=Level.MAJOR,
        title=Msg.of(f"{key}.title"),
        explanation=Msg.of(key, {"result": found.result, "f": goal.expr}),
        before=goal,
        after=found.result,
        children=found.steps,
    )


# -- the answer ------------------------------------------------------------------------------------
def first_terms(total: Total, power: Expr, count: int = FIRST_TERMS) -> Expr:
    """``1 + x + \\frac{x^2}{2} + \\frac{x^3}{6}``."""
    terms = [monomial_of(c, k, power) for k, c in total.first_terms(count)]
    return add(*terms) if terms else Int(0)


__all__ = [
    "Series",
    "Setting",
    "about",
    "by_known",
    "collected",
    "condition",
    "conditions_of",
    "difference",
    "find_series",
    "finite_series",
    "first_terms",
    "in_x",
    "join",
    "powers_of",
    "put_in",
]
