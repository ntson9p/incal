r"""Starting values (ADR-0020 §4): from the solutions with a constant to the one with
``y(x_0) = y_0``, and the largest interval around ``x_0`` on which it is a solution."""

from __future__ import annotations

from collections.abc import Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, replace
from math import isqrt
from typing import Final

import mpmath

from incal.algebra.simplify import simplified
from incal.algebra.terms import expand, is_nonnegative, is_positive
from incal.core.rules import Context
from incal.core.steps import Step, VStatus
from incal.ir.build import num
from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    Add,
    And,
    Apply,
    At,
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
    Le,
    Lt,
    Mul,
    Ne,
    Neg,
    Or,
    Pow,
    Root,
    Sym,
    Union,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.analysis.common import AnalysisError
from incal.solvers.analysis.domain import solve_domain
from incal.solvers.equation.solver import solve_equation
from incal.solvers.inequality.solver import solve_inequality
from incal.solvers.integral.common import constant_coefficients
from incal.solvers.odes.common import (
    ONE,
    SURE,
    ZERO,
    OdeError,
    Question,
    Solution,
    either,
    equations,
    evaluated,
    factors_of,
    minus,
    neat,
    over_one_line,
    plain_logarithms,
    product,
    quotient,
    rate,
    same,
    short_numbers,
    shortest,
    size,
    terms_of,
    total,
    turned,
    without_inner,
)
from incal.solvers.odes.powers import squares_in
from incal.verify.analysis import Definition, function_domain
from incal.verify.check import conditions_hold, seed_for
from incal.verify.evaluate import Mpc, exact_value, mp_value
from incal.verify.intervals import UnsupportedError
from incal.verify.intervals import derivative as rate_of
from incal.verify.ode_intervals import needed, on_one_interval, slope_from, starts_inside
from incal.verify.ode_search import isolate, to_mp
from incal.verify.odes import Given, Ode, branches, draws, solves
from incal.verify.positive import sign_where
from incal.verify.real_values import undefined_at

SHORT: Final = 24
SAMPLES: Final = 3
"""Numbers that are tried in place of letters."""
"""Parts of a formula that is written instead of a relation."""
NEAR: Final = mpmath.mpf(10) ** -10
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
        if not known and is_right(q, one):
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
        if eq.lhs != q.said(q.y) and not same(g.at, q.ode.given[0].at):
            return  # the places can be on different curves of \ln|y| = ax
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
        for found_value, steps in values_of(q, at, k):
            value = plain_logarithms(found_value)
            chosen = Eq(k, value)
            put = _bound(g, q.fact("letter-put", eq, at, _said(q, g), key="start-put"))
            solve = q.fact("letter-value", at, chosen, {"k": k, "value": value}, steps)
            done = _with_constant(q, eq, k, value)
            end = q.fact("letter-solution", chosen, done, {"k": k, "value": value})
            new = _fixed(last.ode or q.ode, chosen)
            own = replace(q, ode=new)
            tail = next(finished(own, new.given[0], done, (put, solve, end), ()), None)
            if tail is not None and is_right(own, tail) and _has_places(own, tail):
                last = replace(tail, general=last, ode=new, fixed=(*last.fixed, chosen))
                break
        else:
            return
    yield last


def _has_places(q: Question, found: Solution) -> bool:
    """The places of all given values are in the interval."""
    return all(_holds_at(q, g, c) for g in q.ode.given for c in found.where if not c.free_of(q.x))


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


def is_right(q: Question, found: Solution) -> bool:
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
    """``y(0) = 1``, or ``y'(0) = 1``"""
    if g.order:
        return Eq(At(q.ode.derivative(g.name, g.order), q.x, g.at), g.value)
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
    return Solution(parts, (*steps, last), constants, _not_implied(q, where))


def _not_implied(q: Question, where: tuple[Expr, ...]) -> tuple[Expr, ...]:
    """Without ``x > -2`` when ``x \\ge -1`` is there too."""
    kept = list(where)
    for c in where:
        rest = [d for d in kept if d != c]
        span = _span(q, c)
        if span is not None and any(_is_inside(_span(q, d), span) for d in rest):
            kept = rest
    return tuple(kept)


type _End = tuple[Mpc, int]
"""An end of an interval, and how far it is inside: 1 for ``x > a``, 0 for ``x \\ge a``."""


def _span(q: Question, c: Expr) -> tuple[_End, _End] | None:
    """The ends of ``x \\ge a`` and of ``a < x < b``, the second with its sign changed."""
    items = c.items if isinstance(c, And) else (c,)
    lo = hi = (mpmath.mpf("-inf"), 0)
    for item in items:
        if not isinstance(item, (Lt, Le, Gt, Ge)) or q.x not in (item.lhs, item.rhs):
            return None
        end = _value(q, item.rhs if item.lhs == q.x else item.lhs)
        if end is None:
            return None
        found = 1 if isinstance(item, (Lt, Gt)) else 0
        if isinstance(item, (Gt, Ge)) == (item.lhs == q.x):
            lo = max(lo, (end, found))
        else:
            hi = max(hi, (-end, found))
    return lo, hi


def _is_inside(a: tuple[_End, _End] | None, b: tuple[_End, _End]) -> bool:
    return a is not None and a[0] >= b[0] and a[1] >= b[1]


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
            yield from finished(q, g, eq, first, ())
        return
    c = letters[0]
    if at.lhs.free_of(c) and at.rhs.free_of(c):
        if same(at.lhs, at.rhs):  # y = Cx^2 has y(0) = 0 for every C
            put = _bound(g, q.fact("start-put", eq, at, _said(q, g)))
            every = q.fact("start-any", at, eq, {"c": c})
            yield Solution((eq,), (*first, put, every), (c,), general.conditions)
        return
    put = _bound(g, q.fact("start-put", eq, at, _said(q, g)))
    for value, steps in values_of(q, at, c):
        if not same(*(substitute(e, {c: value}) for e in at.children())):
            continue  # 1 = -\frac{1}{\sqrt C} has no solution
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
        yield from finished(q, g, done, (*first, put, solve, last), where)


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
    """``x > 2`` for ``x > --2``, and ``\\tan x \\ge 0`` for ``\\tan(x + 0) \\ge 0``"""
    if not isinstance(c, (Lt, Le, Gt, Ge)):
        return c
    return replace(c, lhs=neat(c.lhs), rhs=_valued(c.rhs))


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
        slope = rate(read.rhs, q.x)
        if slope is None:
            return None
        lhs, rhs = g.value, substitute(slope, {q.x: g.at})
    else:
        return None
    return Eq(_valued(lhs), _valued(rhs))


def _valued(e: Expr) -> Expr:
    return neat(evaluated(neat(evaluated(e))))


def values_of(q: Question, at: Eq, c: Sym) -> Iterator[tuple[Expr, tuple[Step, ...]]]:
    """The values of the constant, and the steps to them."""
    if c in {at.lhs, at.rhs}:
        yield (at.lhs if at.rhs == c else at.rhs), ()
        return
    waves = arguments_of_sinh(at, c)
    if waves is not None:
        yield from ((v, ()) for v in waves)
        return
    real = Sym(c.name)
    goal = Eq(substitute(at.rhs, {c: real}), substitute(at.lhs, {c: real}))
    by_hand = any(_is_unchecked(n, c) for _, n in at.walk())
    found = None if by_hand else solve_equation(goal, real, replace(q.ctx, variable=real))
    if found is not None and not isinstance(found.result, In):
        result = found.result
        items = result.items if isinstance(result, Or) else (result,)
        for item in items:
            if isinstance(item, Eq) and item.lhs == real:
                yield from ((_without_squares(v), found.steps) for v in _members(item.rhs))
        return
    if found is None:
        try:
            a, b = (at.lhs, at.rhs) if at.rhs.free_of(c) else (at.rhs, at.lhs)
            values = isolate(a, c, b) if b.free_of(c) else ()
        except UnsupportedError:
            values = ()
        for v in values:
            out = short_numbers(_valued(v))
            if out.free_symbols() or _value(q, out) is not None:
                yield out, ()


def _without_squares(e: Expr) -> Expr:
    """``-2\\sqrt{a}`` for ``-\\sqrt{4a}``, for positive ``a`` only"""
    new: dict[Expr, Expr] = {}
    for _, n in e.walk():
        if isinstance(n, Root) and n.index == Int(2) and free_letters(n):
            outside, inside = squares_in(n.radicand)
            if outside != ONE and (rational_value(outside) or 0) > 0:
                new[n] = product(outside, Root(inside))
    return neat(substitute(e, new)) if new else e


def arguments_of_sinh(at: Eq, c: Sym, u: Expr | None = None) -> tuple[Expr, ...] | None:
    """``C = \\operatorname{arsinh} 1`` for ``\\sinh C = 1``, and the same for ``u`` with ``C``
    in it."""
    a, b = (at.lhs, at.rhs) if at.rhs.free_of(c) else (at.rhs, at.lhs)
    wave, s = Apply("sinh", (u or c,)), Sym("s#")
    alone = substitute(a, {wave: s})
    if alone == a or not alone.free_of(c) or not b.free_of(c):
        return None
    try:
        return tuple(_valued(Apply("arsinh", (_valued(v),))) for v in isolate(alone, s, b))
    except UnsupportedError:
        return None


def _is_unchecked(n: Expr, c: Sym) -> bool:
    """The methods for equations do not check a letter inside of a logarithm or a root, and
    not ``\\frac{a(1 + C)}{1 - C}`` with a letter and ``C`` below the line."""
    if isinstance(n, (Apply, Root)):
        return n.free_of(c) and bool(free_letters(n))
    return isinstance(n, Frac) and not n.den.free_of(c) and bool(free_letters(n) - {c})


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
        flat = quarter_turns(_valued(rhs))
        line = constant_coefficients(flat, q.x)
        if line is not None and len(line) <= 2:
            return Eq(lhs, short_numbers(expand(flat)))
        flat = without_inner(shortest(flat, simplified(flat), expand(flat)))
        return Eq(lhs, short_numbers(_positive_front(flat)))
    return Eq(lhs, _valued(rhs))


def quarter_turns(e: Expr) -> Expr:
    """``\\cos x`` for ``\\sin(x + \\frac{\\pi}{2})``"""
    put: dict[Expr, Expr] = {}
    for _, n in e.walk():
        if not isinstance(n, Apply) or n.fn not in {"sin", "cos"} or n in put:
            continue
        for t in terms_of(n.args[0]) if n.free_symbols() else ():
            v = None if t.free_symbols() else mp_value(t, {})
            turns = None if v is None else mpmath.re(v) * 2 / mpmath.pi
            if turns is None or abs(turns - mpmath.nint(turns)) > mpmath.mpf(10) ** -12:
                continue
            rest = Apply("cos", (total(n.args[0], minus(t)),))
            other = Apply("sin", rest.args)
            quarter = (int(mpmath.nint(turns)) - (n.fn == "sin")) % 4
            put[n] = (rest, minus(other), minus(rest), other)[quarter]
            break
    return neat(substitute(e, put)) if put else e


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
    out: Expr | None = None
    """The one place that is left out of the whole line."""

    def conditions(self, x: Sym) -> tuple[Expr, ...]:
        if self.out is not None:
            return (Ne(x, self.out),)
        if self.lo is not None and self.hi is not None:
            return (And((Lt(self.lo, x), Lt(x, self.hi))),)
        if self.lo is not None:
            return (Gt(x, self.lo),)
        return () if self.hi is None else (Lt(x, self.hi),)


def finished(
    q: Question, g: Given, eq: Eq, steps: tuple[Step, ...], where: Iterable[Expr]
) -> Iterator[Solution]:
    """The solution with the interval on which it holds. ``y = \\frac{x^2}{4}`` with
    ``y(0) = 0`` holds only on one side of the starting place, for ``x \\ge 0``."""
    kept = tuple(where)
    read = q.read(eq)
    assert isinstance(read, Eq)
    if read.lhs != q.y or not read.rhs.free_of(q.y):
        for done in _solved_for_y(q, g, read):
            step = q.fact("solve-y", eq, done)
            for one in finished(q, g, done, (*steps, step), kept):
                if is_right(q, one):
                    yield one
                    return
        yield Solution((eq,), steps, (), kept)
        return
    found, key = _around(q, g, read.rhs, kept)
    if found is None:
        yield Solution((eq,), steps, (), kept)
        return
    inside = found.conditions(q.x)
    side = _from_start(q, found, g.at) if key == "start-interval" else None
    if side is not None:
        inside, key = (side,), "start-side"
    open_needs = () if side is not None or q.edge else _open_needs(q, eq, inside)
    if open_needs:
        yield from _where_needed(q, g, eq, steps, (*inside, *open_needs))
        return
    if inside:
        params = {"where": inside[0], "at": g.at}
        found_there = q.fact(key, eq, eq, params, conditions=inside)
        steps = (*steps, _bound(g, found_there))
    short = without_signs(q, read.rhs, inside)
    if short is not None:
        plain, bars = short
        done = Eq(eq.lhs, plain)
        params = {"where": inside[0], "bars": bars, "u": in_bars(bars) or bars}
        steps = (*steps, q.fact("start-bars", eq, done, params))
        eq = done
    yield Solution((eq,), steps, (), inside)


def _solved_for_y(q: Question, g: Given, relation: Eq) -> Iterator[Eq]:
    """``y = \\frac{1}{(x - 1)^2}`` for ``-\\frac{2}{\\sqrt y} = 2x - 2``: with its constant
    known, a relation can have a short formula with the given value."""
    if g.order or not relation.rhs.free_of(q.y) or free_letters(relation) != {q.x, q.y}:
        return
    try:
        found = isolate(relation.lhs, q.y, relation.rhs)
    except UnsupportedError:
        return
    for e in found:
        short = neat(evaluated(neat(e)))
        if size(short) > SHORT:
            continue
        at = _value(q, substitute(short, {q.x: g.at}))
        wanted = _value(q, g.value)
        if at is not None and wanted is not None and abs(at - wanted) < NEAR:
            yield Eq(q.said(q.y), short)


def _open_needs(q: Question, eq: Eq, inside: tuple[Expr, ...]) -> tuple[Expr, ...]:
    """``t^2 + \\tan t + 25 > 0``, when no formula says where this ends."""
    try:
        (branch,) = branches(q.ode, eq)
        if on_one_interval(q.ode, branch, inside).status is not VStatus.FAILED:
            return ()
        for way in needed(q.ode, branch):
            needs = [c for e in way.parts for c in function_domain(e, q.x) or ()]
            for c in dict.fromkeys(needs):
                if isinstance(c, (Gt, Ge)):
                    strict = Gt(c.lhs, c.rhs)
                    if on_one_interval(q.ode, branch, (*inside, strict)).status in SURE:
                        return (strict,)
    except UnsupportedError:
        pass
    return ()


def _where_needed(
    q: Question, g: Given, eq: Eq, steps: tuple[Step, ...], where: tuple[Expr, ...]
) -> Iterator[Solution]:
    params = {"where": where[-1], "at": g.at}
    last = q.fact("start-needs", eq, eq, params, conditions=where)
    yield Solution((eq,), (*steps, _bound(g, last)), (), where)


def _short_root(e: Expr) -> Expr:
    """``\\sqrt{\\frac{2\\pi}{3}}``, not ``\\frac{\\sqrt 2\\sqrt\\pi}{\\sqrt 3}``"""
    if isinstance(e, Neg):
        return minus(_short_root(e.arg))
    whole = _valued(e)
    return shortest(whole, Root(_valued(e.radicand), e.index)) if isinstance(e, Root) else whole


def without_signs(q: Question, f: Expr, inside: tuple[Expr, ...]) -> tuple[Expr, Expr] | None:
    """``\\ln(-x)`` for ``\\ln|x|`` with ``x < 0``, and the ``|x|``."""
    put: dict[Expr, Expr] = {}
    for n in dict.fromkeys(n for _, n in f.walk()):
        out = _out_of_root(q, n, inside) if isinstance(n, Root) else None
        if out is not None:
            put[n] = out
            continue
        u = in_bars(n)
        if u is not None and q.ode.conditions and free_letters(n) <= {*q.ode.letters}:
            sign = sign_where(u, q.ode.conditions)
            if sign:
                put[n] = u if sign > 0 else turned(u)
        if u is None or n.free_of(q.x) or free_letters(n) != {q.x}:
            continue
        signs = {sign_at(u, q.x, v) for v in places_in(q, inside)}
        if signs in ({1}, {-1}):
            put[n] = u if signs == {1} else turned(u)
    return (neat(substitute(f, put)), next(iter(put))) if put else None


def in_bars(n: Expr) -> Expr | None:
    """``u`` for ``|u|`` and for ``\\sqrt{u^2}``, also with other factors under the root"""
    if isinstance(n, Apply) and n.fn == "abs":
        return n.args[0]
    if isinstance(n, Root) and n.index == num(2):
        under = _on_one_line(n.radicand)
        sides = (under.num, under.den) if isinstance(under, Frac) else (under,)
        powers = [f for side in sides for f in factors_of(side) if _half(f)]
        return powers[0].base if powers and isinstance(powers[0], Pow) else None
    return None


def _on_one_line(e: Expr) -> Expr:
    """``\\frac{2 - y^2}{y^2}`` for ``\\frac{2}{y^2} - 1``: a square comes out of the root"""
    if not isinstance(e, Add) or not any(isinstance(n, Frac) for t in e.terms for _, n in t.walk()):
        return e
    a, b = (neat(part) for part in over_one_line(e))
    return Frac(a, b) if any(_half(f) for f in factors_of(b)) else e


def _half(f: Expr) -> int:
    """How often ``u`` comes out of ``\\sqrt{u^n}``"""
    return f.exp.value // 2 if isinstance(f, Pow) and isinstance(f.exp, Int) else 0


def _out_of_root(q: Question, n: Root, inside: tuple[Expr, ...]) -> Expr | None:
    """``2y\\sqrt y`` for ``\\sqrt{4y^3}``, and ``\\frac{1}{y}`` for ``\\sqrt{\\frac{1}{y^2}}``
    with ``y > 0``"""
    if n.index != num(2) or free_letters(n) != {q.x}:
        return None
    under = _on_one_line(n.radicand)
    out: list[list[Expr]] = [[], []]
    left: list[list[Expr]] = [[], []]
    for side, e in enumerate((under.num, under.den) if isinstance(under, Frac) else (under,)):
        for f in factors_of(e):
            if isinstance(f, Int) and f.value > 0 and isqrt(f.value) ** 2 == f.value:
                out[side].append(num(isqrt(f.value)))
                continue
            k = _half(f)
            if k < 1 or not isinstance(f, Pow) or not isinstance(f.exp, Int):
                left[side].append(f)
                continue
            signs = {sign_at(f.base, q.x, v) for v in places_in(q, inside)}
            if signs not in ({1}, {-1}):
                return None
            u = f.base if signs == {1} else turned(f.base)
            out[side].append(u if k == 1 else Pow(u, num(k)))
            if f.exp.value % 2:
                left[side].append(f.base)
    if not any(not e.free_of(q.x) for e in (*out[0], *out[1])):
        return None
    rest = quotient(product(*left[0]), product(*left[1]))
    root = () if rest == num(1) else (Root(rest, n.index),)
    return quotient(product(*out[0], *root), product(*out[1]))


def sign_at(u: Expr, x: Sym, at: Mpc, letters: Mapping[Sym, Mpc] | None = None) -> int:
    v = mp_value(u, {**(letters or {}), x: at})
    return 0 if v is None or mpmath.im(v) else int(mpmath.sign(mpmath.re(v)))


def places_in(q: Question, where: tuple[Expr, ...]) -> list[Mpc]:
    """Some places at which the conditions hold."""
    places = [mpmath.mpf(k) / 7 for k in range(-70, 71)]
    ends = [_value(q, e) for c in where for _, e in c.walk() if not e.free_symbols()]
    for e in ends:
        places += [e + s * mpmath.mpf(k) / 90 for k in (1, 7, 30) for s in (1, -1)] if e else []
    return [v for v in places if all(_holds_there(c, q.x, v) for c in where)]


def _holds_there(c: Expr, x: Sym, at: Mpc) -> bool:
    if isinstance(c, And):
        return all(_holds_there(item, x, at) for item in c.items)
    if not isinstance(c, (Lt, Le, Gt, Ge)):
        return False
    a, b = mp_value(c.lhs, {x: at}), mp_value(c.rhs, {x: at})
    if a is None or b is None or mpmath.im(a) or mpmath.im(b):
        return False
    return bool({Lt: a < b, Le: a <= b, Gt: a > b, Ge: a >= b}[type(c)])


def _around(q: Question, g: Given, f: Expr, where: tuple[Expr, ...]) -> tuple[_Range | None, str]:
    """The interval, and the rule that says it. When the equation has no value at the starting
    place, it is the one after it, or else before it, or both for ``y = \\operatorname{Si}(x)``."""
    x0 = _value(q, g.at)
    if x0 is None and free_letters(g.at) <= {*q.ode.letters}:
        return _with_letters(q, g, f, where), "start-interval"
    if x0 is None or not q.edge:
        return (None if x0 is None else _largest(q, x0, f, where)), "start-interval"
    beside = []
    for side in (1, -1):
        found = _largest(q, x0 + side * mpmath.mpf(10) ** -9, f, where)
        end = None if found is None else (found.lo if side > 0 else found.hi)
        if found is not None and end is not None and _value(q, end) == x0:
            beside.append(found)
    whole = beside == [_Range(lo=g.at), _Range(hi=g.at)]
    if whole and without_signs(q, f, beside[0].conditions(q.x)) is None:
        return _Range(out=g.at), "start-edge"
    return (beside[0] if beside else None), "start-edge"


def _with_letters(q: Question, g: Given, f: Expr, where: tuple[Expr, ...]) -> _Range | None:
    """``r > 0`` around ``r = a`` with ``a > 0``: the interval, when it is the same for all
    numbers in place of the letters."""
    if q.edge or not q.ode.conditions:
        return None
    seen: list[_Range | None] = []
    for point in draws(g.at, g.at, seed_for(g.at, f), *q.ode.conditions):
        at = exact_value(g.at, dict(point))
        if at is not None and conditions_hold(q.ode.conditions, point):
            seen.append(_largest(q, to_mp(at), f, where))
        if len(seen) == SAMPLES or None in seen:
            break
    return seen[0] if len(seen) == SAMPLES and all(r == seen[0] for r in seen) else None


def _largest(q: Question, x0: Mpc, f: Expr, where: tuple[Expr, ...]) -> _Range | None:
    """The largest interval around the starting place on which ``f``, its derivative and
    the equation have values and the conditions hold. The derivative is the one of the
    formula, or the slope that the equation gives (:func:`incal.verify.ode_intervals.needed`)."""
    lhs, rhs = q.equation.children()
    rows, tops = [f], []
    try:
        for _ in range(q.order - 1):
            rows.append(rate_of(rows[-1], q.x))
        tops.append(rate_of(rows[-1], q.x))
    except UnsupportedError:
        if len(rows) < q.order:
            return None
    last = q.letter(q.order)
    given = slope_from(lhs, rhs, last)
    if given is not None:
        tops.append(given if given == rhs else neat(given))
    lower: dict[Expr, Expr] = {q.letter(k): e for k, e in enumerate(rows)}
    best: _Range | None = None
    for highest in tops:
        top = substitute(highest, lower)
        put = {**lower, last: top}
        found = _where_all(q, (*rows, top, substitute(lhs, put), substitute(rhs, put)), x0)
        if found is not None and (best is None or _is_larger(q, found, best)):
            best = found
    return None if best is None else _within(q, best, where, x0)


def _within(q: Question, found: _Range, where: tuple[Expr, ...], x0: Mpc) -> _Range | None:
    """The part of the interval on which the conditions hold."""
    for c in where:
        for part in _without_bars(c):
            kept = _of_need(q, part, x0)
            if kept is None:
                return None
            found = _common(q, found, kept)
    return found


def interval_for(
    q: Question, pieces: Iterable[Expr], where: tuple[Expr, ...], at: Expr
) -> tuple[Expr, ...] | None:
    """The largest interval around a place on which all the pieces have values and the
    conditions hold, as conditions: none for all numbers."""
    x0 = _value(q, at)
    found = None if x0 is None else _where_all(q, pieces, x0)
    if x0 is None or found is None:
        return None
    inside = _within(q, found, where, x0)
    return None if inside is None else inside.conditions(q.x)


def _where_all(q: Question, pieces: Iterable[Expr], x0: Mpc) -> _Range | None:
    """The interval around ``x_0`` on which all the pieces have values; None when one has no
    value at ``x_0``, or when it depends on a letter."""
    out = _Range()
    for e in dict.fromkeys(pieces):
        if e.free_symbols() == (q.x,):
            v = mp_value(e, {q.x: x0})
            if v is None or not mpmath.isfinite(v) or abs(mpmath.im(v)) > 0:
                return None
        needs = () if e.free_of(q.x) else function_domain(e, q.x)
        if needs is None:
            return None
        for c in dict.fromkeys(p for need in needs for p in _plain_needs(need, q.x)):
            if free_letters(c) - {q.x}:
                return None
            if isinstance(c, Ne) and _is_zero_at(q, total(c.lhs, minus(c.rhs)), x0):
                return None
            found = _of_need(q, c, x0)
            if found is not None:  # else the verifier sees whether it matters
                out = _common(q, out, found)
    return out


def _is_zero_at(q: Question, e: Expr, x0: Mpc) -> bool:
    v = mp_value(e, {q.x: x0})
    return v is not None and abs(v) < mpmath.mpf(10) ** -12


def _is_larger(q: Question, a: _Range, b: _Range) -> bool:
    """``a`` is ``b`` and more."""
    return a != b and _common(q, a, b) == b


def _plain_needs(c: Expr, x: Sym) -> Iterator[Expr]:
    """``u \\ne 0`` for ``\\sqrt{u} \\ne 0``, ``|u| > 0``, ``u^2 \\ne 0`` or ``3u \\ne 0``"""
    if c.free_of(x):
        return
    if not isinstance(c, (Ne, Gt)) or c.rhs != ZERO:
        yield c
        return
    u = c.lhs
    if isinstance(u, Apply) and u.fn == "abs":
        yield from _plain_needs(Ne(u.args[0], ZERO), x)
    elif isinstance(c, Gt):
        yield c
    elif isinstance(u, Root):
        yield from _plain_needs(Ne(u.radicand, ZERO), x)
    elif isinstance(u, Pow) and (rational_value(u.exp) or 0) > 0:
        yield from _plain_needs(Ne(u.base, ZERO), x)
    elif isinstance(u, Neg):
        yield from _plain_needs(Ne(u.arg, ZERO), x)
    elif isinstance(u, Frac):
        yield from _plain_needs(Ne(u.num, ZERO), x)
    elif isinstance(u, Mul):
        for f in u.factors:
            yield from _plain_needs(Ne(f, ZERO), x)
    else:
        yield c


def _of_need(q: Question, c: Expr, x0: Mpc) -> _Range | None:
    """The interval around ``x_0`` on which a need is met."""
    if not isinstance(c, (Ne, Lt, Le, Gt, Ge)):
        return None
    gap = total(c.lhs, minus(c.rhs))
    if not isinstance(c, Ne):
        return _half_line(q, c) or _solved(q, c, x0) or _between_zeros(q, gap, x0)
    end = _zero_of(q, gap)
    if end is not None:
        return _next_to(q, end, x0)
    try:
        domain = solve_domain(Definition("f", (q.x,), Frac(num(1), gap)), _own(q.ctx)).result
    except AnalysisError:
        return _between_zeros(q, gap, x0)
    return _component(q, domain, x0)


def _between_zeros(q: Question, gap: Expr, x0: Mpc) -> _Range | None:
    """The interval between the zeros next to ``x_0``: ``0 < x < e`` is one for
    ``1 - \\ln|x|``. The verifier sees whether one is missing."""
    try:
        zeros = isolate(gap, q.x, ZERO)
    except UnsupportedError:
        return None
    out = _Range()
    for z in map(_short_root, zeros):
        v = _value(q, z)
        left = None if v is None else mp_value(gap, {q.x: v})
        if v is None or left is None or abs(left) > mpmath.mpf(10) ** -12:
            continue
        if v == x0:
            return None
        out = _common(q, out, _Range(z, None) if v < x0 else _Range(None, z))
    return out


def _zero_of(q: Question, e: Expr) -> Expr | None:
    """``-\\frac{b}{a}`` for ``ax + b``, when it is a number."""
    line = constant_coefficients(e, q.x)
    if line is None or len(line) != 2:
        return None
    end = _valued(minus(quotient(line[0], line[1])))
    return None if _value(q, end) is None else end


def _solved(q: Question, c: Expr, x0: Mpc) -> _Range | None:
    found = solve_inequality(c, q.x, _own(q.ctx))
    return None if found is None else _component(q, found.result, x0)


def _half_line(q: Question, c: Expr) -> _Range | None:
    """``x < \\frac{\\pi}{3}`` for ``x + \\frac{\\pi}{6} < \\frac{\\pi}{2}``"""
    if not isinstance(c, (Lt, Le, Gt, Ge)):
        return None
    gap = total(c.lhs, minus(c.rhs))
    end = _zero_of(q, gap)
    line = constant_coefficients(gap, q.x)
    rise = None if end is None or line is None else _value(q, line[1])
    if not rise:
        return None
    return _Range(None, end) if isinstance(c, (Lt, Le)) == (rise > 0) else _Range(end, None)


def _from_start(q: Question, found: _Range, at: Expr) -> Expr | None:
    """``x \\ge 0`` when the starting place 0 is an end of the interval."""
    lo, hi = (None if e is None else _value(q, e) for e in (found.lo, found.hi))
    if _value(q, at) not in {lo, hi} - {None}:
        return None
    if _value(q, at) == lo:
        return Ge(q.x, at) if found.hi is None else And((Le(at, q.x), Lt(q.x, found.hi)))
    return Le(q.x, at) if found.lo is None else And((Lt(found.lo, q.x), Le(q.x, at)))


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
    """A condition holds at the starting place, or next to it; with letters, for some of
    their values."""
    at = _value(q, g.at)
    if isinstance(c, And):
        return all(_holds_at(q, g, item) for item in c.items)
    if not isinstance(c, (Lt, Le, Gt, Ge)):
        return True
    if at is None or free_letters(c) - {q.x}:
        return c.free_of(q.x) or starts_inside(q.ode, (c,), g.at)
    near = mpmath.mpf(10) ** -12
    return any(_holds_there(c, q.x, at + aside * near) for aside in (0, 1, -1))


# -- no solution -----------------------------------------------------------------------------------
def misses(q: Question, general: Solution) -> bool:
    """No solution goes to the given value: ``y = Cx`` is 0 at 0 for every ``C``."""
    for eq in (e for part in general.parts for e in equations(part)):
        at = _at_start(q, q.ode.given[0], eq)
        if at is None or any(_value(q, e) is None for e in at.children()) or same(*at.children()):
            return False
    return True


def without_value(q: Question, g: Given) -> Expr | None:
    """The part of the equation that has no value at the starting place."""
    if g.order:
        return None
    found = (undefined_at(e, {q.x: g.at, q.y: g.value}) for e in q.equation.children())
    parts = (u.part for u in found if u is not None)
    return next((p for p in parts if not p.free_symbols()), None)


def impossible(q: Question) -> Solution | None:
    """The equation is false at the starting place, whatever ``y'`` is: ``xy' = 2y`` with
    ``y(0) = 1``."""
    g = q.ode.given[0]
    if g.order:
        return None
    put: dict[Expr, Expr] = {q.x: g.at, q.y: g.value}
    put |= {q.letter(h.order): h.value for h in q.ode.given if h.at == g.at}
    none = In(q.said(q.y), EMPTY_SET)
    missing = without_value(q, g)
    if missing is not None:
        params = {**_said(q, g), "part": missing}
        step = q.fact("start-none", q.ode.equations[0], none, params, key="start-no-value")
        return Solution((none,), (_bound(g, step),))
    lhs, rhs = (_valued(substitute(e, put)) for e in q.equation.children())
    slopes = [q.letter(k) for k in range(1, q.order + 1)]
    if any(not (lhs.free_of(p) and rhs.free_of(p)) for p in slopes) or same(lhs, rhs):
        return None
    if any(_value(q, e) is None for e in (lhs, rhs)):
        return None
    params = {**_said(q, g), "false": Eq(lhs, rhs)}
    step = q.fact("start-none", q.ode.equations[0], none, params)
    return Solution((none,), (_bound(g, step),))


__all__ = [
    "finished",
    "given_statement",
    "impossible",
    "interval_for",
    "is_right",
    "misses",
    "places_in",
    "sign_at",
    "turned",
    "values_of",
    "with_values",
    "without_value",
]
