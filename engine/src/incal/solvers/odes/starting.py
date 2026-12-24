r"""Starting values (ADR-0020 §4): from the solutions with a constant to the one with
``y(x_0) = y_0``, and the largest interval around ``x_0`` on which it is a solution."""

from __future__ import annotations

from collections.abc import Iterable, Iterator, Sequence
from dataclasses import dataclass, replace
from typing import Final

import mpmath

from incal.algebra.simplify import simplified
from incal.algebra.terms import expand, is_nonnegative, is_positive
from incal.core.rules import Context
from incal.core.steps import Step
from incal.ir.build import num
from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    Add,
    And,
    Apply,
    Const,
    ConstKind,
    Domain,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    In,
    Int,
    Interval,
    Lt,
    Ne,
    Neg,
    Or,
    Pow,
    Sym,
    Union,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.analysis.common import AnalysisError
from incal.solvers.analysis.domain import solve_domain
from incal.solvers.equation.solver import solve_equation
from incal.solvers.inequality.solver import solve_inequality
from incal.solvers.integral.common import constant_coefficients, derivative
from incal.solvers.odes.common import (
    SURE,
    OdeError,
    Question,
    Solution,
    either,
    equations,
    evaluated,
    minus,
    neat,
    plain_logarithms,
    same,
    shortest,
    terms_of,
    total,
    without_inner,
)
from incal.verify.analysis import Definition
from incal.verify.evaluate import Mpc, mp_value
from incal.verify.intervals import UnsupportedError
from incal.verify.ode_search import isolate
from incal.verify.odes import Given, Ode, branches, solves
from incal.verify.real_values import undefined_at

FAMILY: Final = (0, 1, -1)
"""Whole numbers that are tried in ``C = \\frac{\\pi}{4} + k\\pi``."""


def with_values(q: Question, general: Solution) -> Iterator[Solution]:
    """The solutions with the given values, from the general one. ``steps`` are the new
    ones only."""
    g, *more = q.ode.given
    if more:
        own = replace(q, ode=replace(q.ode, given=(g,)))
        for one in with_values(own, general):
            yield from _with_more(q, replace(one, ode=own.ode), more)
        return
    found: list[Solution] = []
    several = sum(len(equations(p)) for p in general.parts) > 1
    for part in general.parts:
        pieces = equations(part)
        for eq in pieces:
            key = "start-sign" if len(pieces) == 2 else "start-part"
            first = _first_step(q, g, general, eq, key) if several else ()
            found += _of_part(q, g, eq, general, first)
    distinct: list[Solution] = []
    for one in found:
        known = any(_same_part(one.parts[0], other.parts[0]) for other in distinct)
        if not known and _is_right(q, one):
            distinct.append(one)
    if distinct:
        whole = distinct[0] if len(distinct) == 1 else _all_of(q, general, distinct)
        yield replace(whole, general=general)


def _with_more(q: Question, found: Solution, more: Sequence[Given]) -> Iterator[Solution]:
    """A second value fixes a letter of the equation: ``y' = ky`` with ``y(0) = 100`` and
    ``y(2) = 300`` gives ``k``."""
    said = {s for g in q.ode.given for e in (g.at, g.value) for s in free_letters(e)}
    letters = [s for s in _in_order(q.ode.equations[0]) if s in q.ode.letters and s not in said]
    last = found
    for g in more:
        if len(last.parts) != 1 or not isinstance(last.parts[0], Eq) or g.order:
            return
        eq = last.parts[0]
        outside = [c for c in last.where if not c.free_of(q.x) and not _holds_at(q, g, c)]
        if outside:
            first = given_statement(q, q.ode.given[0])
            raise OdeError("ode-values-apart", first=first, where=last.conditions[-1])
        at = _at_start(q, g, eq)
        if at is None:
            return
        if not letters and same(at.lhs, at.rhs):
            continue
        if not letters:
            yield _contradiction(q, last, g, at)
            return
        k = letters.pop(0)
        if at.lhs.free_of(k) and at.rhs.free_of(k):
            return
        for found_value, steps in _values(q, at, k):
            value = plain_logarithms(found_value)
            chosen = Eq(k, value)
            put = _bound(g, q.fact("letter-put", eq, at, _said(q, g), key="start-put"))
            solve = q.fact("letter-value", at, chosen, {"k": k, "value": value}, steps)
            done = _with_constant(q, eq, k, value)
            end = q.fact("letter-solution", chosen, done, {"k": k, "value": value})
            new = _fixed(last.ode or q.ode, chosen)
            own = replace(q, ode=new)
            tail = next(_finished(own, new.given[0], done, (put, solve, end), ()), None)
            if tail is not None and _is_right(own, tail):
                last = replace(tail, general=last, ode=new, fixed=(*last.fixed, chosen))
                break
        else:
            return
    yield last


def _contradiction(q: Question, last: Solution, g: Given, at: Eq) -> Solution:
    """The one solution with the first value does not have the second one."""
    put = _bound(g, q.fact("letter-put", last.parts[0], at, _said(q, g), key="start-put"))
    none = In(q.said(q.y), EMPTY_SET)
    params = {**_said(q, g), "false": at, "first": given_statement(q, q.ode.given[0])}
    step = q.fact("start-contradiction", at, none, params)
    return Solution((none,), (put, step), general=last)


def _fixed(ode: Ode, chosen: Eq) -> Ode:
    """The question with the value of a letter in it."""
    put: dict[Expr, Expr] = {chosen.lhs: chosen.rhs}
    (eq,) = ode.equations
    return replace(
        ode,
        equations=(Eq(substitute(eq.lhs, put), substitute(eq.rhs, put)),),
        conditions=tuple(substitute(c, put) for c in ode.conditions),
    )


def _in_order(e: Expr) -> list[Sym]:
    """The letters as they come in the equation."""
    found = free_letters(e)
    return list(dict.fromkeys(n for _, n in e.walk() if isinstance(n, Sym) and n in found))


def _is_right(q: Question, found: Solution) -> bool:
    """The formula with its constant is a solution: with the other value of ``C`` in
    ``4 = (0 + C)^2`` it can fail."""
    try:
        parts = branches(q.ode, found.parts[0])
        return all(solves(q.ode, p, found.where).status in SURE for p in parts)
    except UnsupportedError:
        return False


def _first_step(q: Question, g: Given, general: Solution, eq: Eq, key: str) -> tuple[Step, ...]:
    params = {"given": given_statement(q, g), "part": eq}
    return (q.fact(key, either(general.parts), eq, params),)


def given_statement(q: Question, g: Given) -> Eq:
    """``y(0) = 1``"""
    return Eq(Apply(g.name, (g.at,)), g.value)


def _all_of(q: Question, general: Solution, found: list[Solution]) -> Solution:
    """Several solutions have the value: ``y = 0`` and ``y = \\frac{x^2}{4}``."""
    parts = tuple(p for s in found for p in s.parts)
    steps: list[Step] = []
    for s in found:
        steps += s.steps
    last = q.fact("start-several", either(general.parts), either(parts))
    where = tuple(dict.fromkeys(c for s in found for c in s.conditions))
    constants = tuple(dict.fromkeys(c for s in found for c in s.constants))
    return Solution(parts, (*steps, last), constants, where)


def _same_part(a: Expr, b: Expr) -> bool:
    if not isinstance(a, Eq) or not isinstance(b, Eq) or a.lhs != b.lhs:
        return a == b
    return same(a.rhs, b.rhs)


# -- one part of the general solution --------------------------------------------------------------
def _of_part(
    q: Question, g: Given, eq: Eq, general: Solution, first: tuple[Step, ...]
) -> Iterator[Solution]:
    at = _at_start(q, g, eq)
    if at is None:
        return
    constants = [c for c in general.constants if not (eq.lhs.free_of(c) and eq.rhs.free_of(c))]
    whole = [s for s in _letters(eq) if s.domain is Domain.INTEGER]
    letters = constants or whole
    if not letters:
        if same(at.lhs, at.rhs):
            yield from _finished(q, g, eq, first, ())
        return
    c = letters[0]
    if at.lhs.free_of(c) and at.rhs.free_of(c):
        if same(at.lhs, at.rhs):  # y = Cx^2 has y(0) = 0 for every C
            put = _bound(g, q.fact("start-put", eq, at, _said(q, g)))
            every = q.fact("start-any", at, eq, {"c": c})
            yield Solution((eq,), (*first, put, every), (c,), general.conditions)
        return
    put = _bound(g, q.fact("start-put", eq, at, _said(q, g)))
    for value, steps in _values(q, at, c):
        chosen = Eq(c, value)
        put_in = [_side(substitute(e, {c: value})) for e in general.conditions]
        where = [e for e in put_in if not _always(e)]
        if not all(_holds_at(q, g, e) for e in where):
            continue
        key = "start-constant-is" if c in {at.lhs, at.rhs} else "start-constant"
        said = {"c": c, "value": value}
        solve = q.fact("start-constant", at, chosen, said, steps, key=key)
        done = _with_constant(q, eq, c, value)
        last = q.fact("start-solution", chosen, done, {"c": c, "value": value})
        yield from _finished(q, g, done, (*first, put, solve, last), where)


def _always(c: Expr) -> bool:
    """``1 + 7e^{-x} \\ge 0`` holds wherever it has a value."""
    if not isinstance(c, (Gt, Ge)):
        return False
    terms = terms_of(total(c.lhs, minus(c.rhs)))
    known = [mp_value(t, {}) for t in terms if not free_letters(t)]
    if None in known:
        return False
    number = sum(v for v in known if v is not None)
    others = [t for t in terms if free_letters(t)]
    if number < 0 or not all(_is_not_negative(t) for t in others):
        return False
    return number > 0 or any(is_positive(t) for t in others)


def _is_not_negative(e: Expr) -> bool:
    exponent = rational_value(e.exp) if isinstance(e, Pow) else None
    return is_nonnegative(e) or (exponent is not None and exponent.denominator % 2 == 0)


def _side(c: Expr) -> Expr:
    """``x > 2`` for ``x > --2``"""
    return replace(c, rhs=_valued(c.rhs)) if isinstance(c, (Lt, Gt, Ge)) else c


def _said(q: Question, g: Given) -> dict[str, Expr | str | int]:
    return {"given": given_statement(q, g), "at": g.at, "value": g.value}


def _bound(g: Given, step: Step) -> Step:
    """The step with the place and the value that it is about."""
    return replace(step, bindings=(("at", g.at), ("value", g.value)))


def _letters(eq: Eq) -> list[Sym]:
    return sorted(free_letters(eq), key=lambda s: s.name)


def _at_start(q: Question, g: Given, eq: Eq) -> Eq | None:
    """The statement at the starting place: ``1 = Ce^0`` gives ``1 = C``."""
    read = q.read(eq)
    assert isinstance(read, Eq)
    if g.order == 0:
        put: dict[Expr, Expr] = {q.x: g.at, q.y: g.value}
        lhs, rhs = substitute(read.lhs, put), substitute(read.rhs, put)
    elif read.lhs == q.y and read.rhs.free_of(q.y):
        slope = derivative(read.rhs, q.x)
        if slope is None:
            return None
        lhs, rhs = g.value, substitute(slope.result, {q.x: g.at})
    else:
        return None
    return Eq(_valued(lhs), _valued(rhs))


def _valued(e: Expr) -> Expr:
    return neat(evaluated(neat(evaluated(e))))


def _values(q: Question, at: Eq, c: Sym) -> Iterator[tuple[Expr, tuple[Step, ...]]]:
    """The values of the constant, and the steps to them."""
    if c in {at.lhs, at.rhs}:
        yield (at.lhs if at.rhs == c else at.rhs), ()
        return
    real = Sym(c.name)
    goal = Eq(substitute(at.rhs, {c: real}), substitute(at.lhs, {c: real}))
    found = solve_equation(goal, real, replace(q.ctx, variable=real))
    if found is not None and not isinstance(found.result, In):
        result = found.result
        items = result.items if isinstance(result, Or) else (result,)
        for item in items:
            if isinstance(item, Eq) and item.lhs == real:
                yield from ((v, found.steps) for v in _members(item.rhs))
        return
    if found is None:
        try:
            values = isolate(at.rhs, c, at.lhs) if at.lhs.free_of(c) else ()
        except UnsupportedError:
            values = ()
        for v in values:
            out = _valued(v)
            if out.free_symbols() or _value(q, out) is not None:
                yield out, ()


def _members(e: Expr) -> Iterator[Expr]:
    """``\\frac{\\pi}{4}`` for ``\\frac{\\pi}{4} + k\\pi``"""
    whole = [s for s in free_letters(e) if s.domain is Domain.INTEGER]
    if not whole:
        yield e
        return
    for k in FAMILY:
        yield neat(substitute(e, dict.fromkeys(whole, num(k))))


def _with_constant(q: Question, eq: Eq, c: Sym, value: Expr) -> Eq:
    """The solution with the value put in, in a short form."""
    lhs, rhs = (substitute(e, {c: value}) for e in (eq.lhs, eq.rhs))
    if eq.lhs == q.said(q.y) or eq.lhs == q.x:
        flat = _valued(rhs)
        line = constant_coefficients(flat, q.x)
        if line is not None and len(line) <= 2:
            return Eq(lhs, expand(flat))
        flat = without_inner(shortest(flat, simplified(flat), expand(flat)))
        return Eq(lhs, _positive_front(flat))
    return Eq(lhs, _valued(rhs))


def _positive_front(e: Expr) -> Expr:
    """``\\frac{1}{1 - x}`` for ``-\\frac{1}{x - 1}``"""
    if not isinstance(e, Neg) or not isinstance(e.arg, Frac) or not isinstance(e.arg.den, Add):
        return e
    terms = e.arg.den.terms
    signs = [isinstance(t, Neg) for t in terms]
    if len(terms) != 2 or signs != [False, True]:
        return e
    return Frac(e.arg.num, Add((minus(terms[1]), minus(terms[0]))))


# -- where it holds --------------------------------------------------------------------------------
@dataclass(frozen=True)
class _Range:
    """An open interval; ``None`` for an end at infinity."""

    lo: Expr | None = None
    hi: Expr | None = None

    def conditions(self, x: Sym) -> tuple[Expr, ...]:
        if self.lo is not None and self.hi is not None:
            return (And((Lt(self.lo, x), Lt(x, self.hi))),)
        if self.lo is not None:
            return (Gt(x, self.lo),)
        return () if self.hi is None else (Lt(x, self.hi),)


def _finished(
    q: Question, g: Given, eq: Eq, steps: tuple[Step, ...], where: Iterable[Expr]
) -> Iterator[Solution]:
    """The solution with the interval on which it holds. ``y = \\frac{x^2}{4}`` with
    ``y(0) = 0`` holds only on one side of the starting place: this is no interval around
    it, and the condition ``x > 0`` stays."""
    kept = tuple(where)
    read = q.read(eq)
    assert isinstance(read, Eq)
    if read.lhs != q.y or not read.rhs.free_of(q.y):
        yield Solution((eq,), steps, (), kept)
        return
    found = _largest(q, g, read.rhs, kept)
    if found is None:
        yield Solution((eq,), steps, (), kept)
        return
    inside = found.conditions(q.x)
    if inside and not _is_inside(q, found, g.at):
        yield Solution((eq,), steps, (), inside)
        return
    if inside:
        params = {"where": inside[0], "at": g.at}
        found_there = q.fact("start-interval", eq, eq, params, conditions=inside)
        steps = (*steps, _bound(g, found_there))
    yield Solution((eq,), steps, (), inside)


def _largest(q: Question, g: Given, f: Expr, where: tuple[Expr, ...]) -> _Range | None:
    """The largest interval around the starting place on which ``f``, its derivative and
    the equation have values and the conditions hold."""
    x0 = _value(q, g.at)
    slope = derivative(f, q.x)
    if x0 is None or slope is None:
        return None
    put: dict[Expr, Expr] = {q.y: f, q.slope: slope.result}
    pieces = [f, slope.result, *(substitute(e, put) for e in q.equation.children())]
    out = _Range()
    for e in dict.fromkeys(pieces):
        if e.free_of(q.x):
            continue
        try:
            domain = solve_domain(Definition("f", (q.x,), e), _own(q.ctx)).result
        except AnalysisError:
            return None
        found = _component(q, domain, x0)
        if found is None:
            return None
        out = _common(q, out, found)
    for c in where:
        for part in _without_bars(c):
            solved = solve_inequality(part, q.x, _own(q.ctx))
            found = None if solved is None else _component(q, solved.result, x0)
            if found is None:
                return None
            out = _common(q, out, found)
    return out


def _is_inside(q: Question, found: _Range, at: Expr) -> bool:
    """The starting place is no end of the interval."""
    ends = {_value(q, e) for e in (found.lo, found.hi) if e is not None}
    return _value(q, at) not in ends


def _own(ctx: Context) -> Context:
    return replace(ctx, fallback=None)


def _without_bars(c: Expr) -> tuple[Expr, ...]:
    """``-a < u`` and ``u < a`` for ``|u| < a``"""
    if isinstance(c, Lt) and isinstance(c.lhs, Apply) and c.lhs.fn == "abs":
        u = c.lhs.args[0]
        return Lt(minus(c.rhs), u), Lt(u, c.rhs)
    return (c,)


def _component(q: Question, s: Expr, x0: Mpc) -> _Range | None:
    """The part of a set of numbers around ``x_0``."""
    if isinstance(s, In):
        if s.set == REALS:
            return _Range()
        items = s.set.items if isinstance(s.set, Union) else (s.set,)
        for item in items:
            if isinstance(item, Interval):
                lo, hi = (None if _is_infinite(e) else e for e in (item.lo, item.hi))
                if _is_between(q, lo, x0, hi):
                    return _Range(lo, hi)
        return None
    items = s.items if isinstance(s, And) else (s,)
    out = _Range()
    for item in items:
        if not isinstance(item, Ne) or item.lhs != q.x:
            return None
        found = _next_to(q, item.rhs, x0)
        if found is None:
            return None
        out = _common(q, out, found)
    return out


def _is_infinite(e: Expr) -> bool:
    return isinstance(e, Const) and e.kind in {ConstKind.INF, ConstKind.NEG_INF}


def _next_to(q: Question, left_out: Expr, x0: Mpc) -> _Range | None:
    """The interval around ``x_0`` between the points of ``\\frac{\\pi}{2} + k\\pi``."""
    whole = [s for s in free_letters(left_out) if s.domain is Domain.INTEGER]
    if not whole:
        v = _value(q, left_out)
        if v is None or v == x0:
            return None
        return _Range(left_out, None) if v < x0 else _Range(None, left_out)
    (k,) = whole
    base, step = (_value(q, substitute(left_out, {k: Int(n)})) for n in (0, 1))
    if base is None or step is None or step == base:
        return None
    n = (x0 - base) / (step - base)
    low = int(mpmath.floor(n))
    if n == low:
        return None
    ends = sorted((low, low + 1), reverse=bool(step < base))
    lo, hi = (_valued(simplified(substitute(left_out, {k: num(e)}))) for e in ends)
    return _Range(lo, hi)


def _is_between(q: Question, lo: Expr | None, x0: Mpc, hi: Expr | None) -> bool:
    a = -mpmath.inf if lo is None else _value(q, lo)
    b = mpmath.inf if hi is None else _value(q, hi)
    return a is not None and b is not None and bool(a <= x0 <= b)


def _common(q: Question, a: _Range, b: _Range) -> _Range:
    lows = [e for e in (a.lo, b.lo) if e is not None]
    highs = [e for e in (a.hi, b.hi) if e is not None]
    lo = max(lows, key=lambda e: _value(q, e) or 0) if lows else None
    hi = min(highs, key=lambda e: _value(q, e) or 0) if highs else None
    return _Range(lo, hi)


def _value(q: Question, e: Expr) -> Mpc | None:
    """The number ``e``; None with letters in it."""
    del q
    v = None if e.free_symbols() else mp_value(e, {})
    return mpmath.re(v) if v is not None and abs(mpmath.im(v)) < mpmath.mpf(10) ** -20 else None


def _holds_at(q: Question, g: Given, c: Expr) -> bool:
    """A condition holds at the starting place, or next to it. With letters it is
    kept."""
    at = _value(q, g.at)
    if at is None or not isinstance(c, (Lt, Gt, Ge)) or free_letters(c) - {q.x}:
        return True
    for aside in (0, 1, -1):
        env = {q.x: at + aside * mpmath.mpf(10) ** -12}
        a, b = mp_value(c.lhs, env), mp_value(c.rhs, env)
        if a is None or b is None or mpmath.im(a) or mpmath.im(b):
            continue
        if {Lt: a < b, Gt: a > b, Ge: a >= b}[type(c)]:
            return True
    return False


# -- no solution -----------------------------------------------------------------------------------
def impossible(q: Question) -> Solution | None:
    """The equation is false at the starting place, whatever ``y'`` is: ``xy' = 2y`` with
    ``y(0) = 1``."""
    g = q.ode.given[0]
    if g.order:
        return None
    put: dict[Expr, Expr] = {q.x: g.at, q.y: g.value}
    none = In(q.said(q.y), EMPTY_SET)
    for e in q.equation.children():
        missing = undefined_at(e, {q.x: g.at, q.y: g.value})
        if missing is not None and not missing.part.free_symbols():
            params = {**_said(q, g), "part": missing.part}
            step = q.fact("start-none", q.ode.equations[0], none, params, key="start-no-value")
            return Solution((none,), (_bound(g, step),))
    lhs, rhs = (_valued(substitute(e, put)) for e in q.equation.children())
    if not (lhs.free_of(q.slope) and rhs.free_of(q.slope)) or same(lhs, rhs):
        return None
    if any(_value(q, e) is None for e in (lhs, rhs)):
        return None
    params = {**_said(q, g), "false": Eq(lhs, rhs)}
    step = q.fact("start-none", q.ode.equations[0], none, params)
    return Solution((none,), (_bound(g, step),))


__all__ = ["given_statement", "impossible", "with_values"]
