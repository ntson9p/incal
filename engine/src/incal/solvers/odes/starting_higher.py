r"""Given values for an equation of order ``n`` (P5.11): the solution with ``C_1, …, C_n``
and its derivatives have to take the values, which gives equations for the constants.

``n`` values at one place (``y(0) = 1``, ``y'(0) = 0``) belong to one solution. Values at two
places (``y(0) = 0``, ``y(\pi) = 0``) can belong to one, to none, or to infinitely many: then
some constants stay."""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import replace
from itertools import islice
from typing import Final

import mpmath

from incal.algebra.simplify import simplified
from incal.algebra.terms import expand
from incal.core.steps import Step
from incal.ir.nodes import EMPTY_SET, Add, Apply, Eq, Expr, Frac, In, Neg, Pow, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.equation.solver import solve_equation
from incal.solvers.integral.common import constant_coefficients, split_constant
from incal.solvers.odes.common import (
    ONE,
    E,
    Question,
    Solution,
    either,
    equations,
    evaluated,
    factors_of,
    functions,
    minus,
    neat,
    product,
    quotient,
    rate,
    same,
    short_numbers,
    shortest,
    total,
    turned,
)
from incal.solvers.odes.starting import (
    arguments_of_sinh,
    finished,
    given_statement,
    is_right,
    values_of,
)
from incal.solvers.odes.undetermined import TooLongError, eliminated, form_of, listed, system
from incal.solvers.odes.waves import Form, World, form_expr, read
from incal.solvers.system.common import items_of
from incal.solvers.system.solver import solve_system
from incal.verify.evaluate import mp_value
from incal.verify.odes import Given
from incal.verify.positive import sign_where

WAYS: Final = 4
"""Values of a constant that are tried."""

type Chosen = dict[Sym, Expr]


def with_all_values(q: Question, general: Solution) -> Iterator[Solution]:
    """The solutions with the given values; ``steps`` are the new ones only."""
    try:
        yield from _with_values(q, general)
    except TooLongError:
        return


def _with_values(q: Question, general: Solution) -> Iterator[Solution]:
    several = sum(len(equations(p)) for p in general.parts) > 1
    found = False
    for part in general.parts:
        for eq in equations(part):
            if eq.lhs != q.said(q.y):
                continue
            first: tuple[Step, ...] = ()
            if several:
                params = {"given": given_list(q), "part": eq}
                key = "start-part" if len(q.ode.given) == 1 else "start-part-of"
                first = (q.fact("start-part", either(general.parts), eq, params, key=key),)
            for one in _of_formula(q, general, eq, first):
                found = True
                yield replace(one, general=general)
    if not found and not several and isinstance(general.parts[0], Eq):
        none = _no_solution(q, general, general.parts[0])
        if none is not None:
            yield none


def given_list(q: Question) -> Expr:
    """``y(0) = 1 \\text{ and } y'(0) = 0``"""
    return listed([given_statement(q, g) for g in q.ode.given])


def _of_formula(
    q: Question, general: Solution, eq: Eq, first: tuple[Step, ...]
) -> Iterator[Solution]:
    read = _conditions(q, eq)
    if read is None:
        return
    steps, goals = read
    constants = [c for c in general.constants if not eq.rhs.free_of(c)]
    goal = system(goals)
    for chosen, solving in constants_from(q, goals, constants):
        put = [put_in(c, chosen) for c in general.conditions]
        named = [Eq(c, chosen[c]) for c in constants if c in chosen]
        if not named:
            continue
        said = {"constants": listed(named)}
        done = Eq(eq.lhs, with_constants_in(q, eq.rhs, chosen))
        left = tuple(c for c in constants if not done.rhs.free_of(c))
        key = "start-constants" if not left else "start-constants-free"
        middle: tuple[Step, ...] = ()
        if goal != system(named):
            middle = (q.fact("start-constants", goal, system(named), {}, solving, key=key),)
        last = q.fact("start-solution", system(named), done, said, key="start-all")
        every = (*first, *steps, *middle, last)
        start = q.ode.given[0]
        for one in finished(q, start, done, every, put):
            if is_right(q, one):
                yield replace(one, constants=left)


def _conditions(q: Question, eq: Eq) -> tuple[tuple[Step, ...], list[Eq]] | None:
    """The derivatives of the formula that are needed, and what the values say."""
    top = max(g.order for g in q.ode.given)
    rows, shown = [eq.rhs], []
    for k in range(1, top + 1):
        found = rate(rows[-1], q.x)
        if found is None:
            return None
        rows.append(_plain(found))
        shown.append(Eq(q.ode.derivative(q.ode.names[0], k), rows[-1]))
    steps: list[Step] = []
    if shown:
        steps.append(q.fact("general-rates", eq, listed(shown)))
    goals = [Eq(value_at(rows[g.order], q, g), value_at(g.value, q, g)) for g in q.ode.given]
    steps.append(q.fact("start-system", eq, system(goals), {"given": given_list(q)}))
    return tuple(steps), goals


def _plain(e: Expr) -> Expr:
    """The shorter one of the derivative and its other forms, without new functions."""
    ways = [w for w in (neat(e), neat(expand(e))) if functions(w) <= functions(e)]
    return shortest(*ways)


def value_at(e: Expr, q: Question, g: Given) -> Expr:
    """The value at the place, as a sum of the constants: ``C_1 + C_2``"""
    found = evaluated(neat(evaluated(_without_bars(q, substitute(e, {q.x: g.at})))))
    letters = [s for s in free_letters(found) if s not in set(q.ode.letters)]
    form = form_of(found, sorted(letters, key=lambda s: s.name)) if letters else None
    if form is not None:
        return form_expr({s: evaluated(neat(c)) for s, c in form.items()})
    return evaluated(neat(found))


def _without_bars(q: Question, e: Expr) -> Expr:
    """``\\ln a`` for ``\\ln|a|`` when the question says ``a > 0``"""
    put: dict[Expr, Expr] = {}
    for _, n in e.walk() if q.ode.conditions else ():
        if isinstance(n, Apply) and n.fn == "abs":
            sign = sign_where(n.args[0], q.ode.conditions)
            if sign:
                put[n] = n.args[0] if sign > 0 else turned(n.args[0])
    return substitute(e, put) if put else e


# -- the constants ---------------------------------------------------------------------------------
def constants_from(
    q: Question, goals: Sequence[Eq], constants: Sequence[Sym]
) -> Iterator[tuple[Chosen, tuple[Step, ...]]]:
    """The constants that the equations fix, and the steps to them."""
    if all(form_of(total(e.lhs, minus(e.rhs)), constants) is not None for e in goals):
        known = eliminated(goals, constants)
        if known is None:
            return
        found = {c: _plain_number(v) for c, v in known.items()}
        yield found, _system_steps(q, goals, constants, found)
        return
    yield from _one_by_one(q, tuple(goals), tuple(constants))


def _plain_number(e: Expr) -> Expr:
    """``\\frac{e}{e^2 - 1}`` for ``-\\frac{1}{\\frac{1}{e} - e}``"""
    if not isinstance(e, (Frac, Neg)) or not any(
        isinstance(n, Frac) for path, n in e.walk() if len(path) > isinstance(e, Neg)
    ):
        return e
    found = simplified(e)
    bare = found.arg if isinstance(found, Neg) else found
    if not isinstance(bare, Frac) or not isinstance(bare.den, Add):
        return found
    value = mp_value(bare.den, {})
    if value is None or mpmath.re(value) > 0:
        return found
    return (
        minus(quotient(bare.num, neat(minus(bare.den))))
        if found == bare
        else quotient(bare.num, neat(minus(bare.den)))
    )


def _system_steps(
    q: Question, goals: Sequence[Eq], constants: Sequence[Sym], found: Chosen
) -> tuple[Step, ...]:
    """The steps of the solver for systems, when it says the same."""
    used = tuple(c for c in constants if any(not g.free_of(c) for g in goals))
    goal = system(goals)
    if len(used) == 1 and isinstance(goal, Eq):
        solved = solve_equation(goal, used[0], q.ctx)
    else:
        solved = solve_system(goal, used, q.ctx) if len(used) > 1 else None
    if solved is None:
        return ()
    said = {i.lhs: i.rhs for i in items_of(solved.result) if isinstance(i, Eq)}
    fine = set(said) == set(found) and all(same(said[c], v) for c, v in found.items())
    return solved.steps if fine else ()


def _one_by_one(
    q: Question, goals: tuple[Eq, ...], constants: tuple[Sym, ...]
) -> Iterator[tuple[Chosen, tuple[Step, ...]]]:
    """An equation with one constant in it is solved first, and the value put in the others."""
    goals = tuple(_above_the_line(g) for g in goals)
    left = [g for g in goals if any(not g.free_of(c) for c in constants)]
    if any(not same(g.lhs, g.rhs) for g in goals if g not in left):
        return
    if not left:
        yield {}, ()
        return
    count = {g: sum(not g.free_of(c) for c in constants) for g in left}
    goal = min(left, key=lambda g: count[g])
    if count[goal] > 1:
        yield from _in_a_wave(q, left, constants)
        return
    (c,) = [c for c in constants if not goal.free_of(c)]
    for value, _ in islice(values_of(q, goal, c), WAYS):
        put: dict[Expr, Expr] = {c: value}
        rest = tuple(
            Eq(evaluated(neat(substitute(g.lhs, put))), evaluated(neat(substitute(g.rhs, put))))
            for g in left
            if g != goal
        )
        others = tuple(d for d in constants if d != c)
        for found, _ in _one_by_one(q, rest, others):
            yield {c: value, **found}, ()


def _above_the_line(goal: Eq) -> Eq:
    """``C_2 = 0`` for ``C_2(C_1 + C_2^2)^{-1/2} = 0``: only a factor above the line can be 0."""
    if rational_value(goal.rhs) != 0:
        return goal
    e = goal.lhs.arg if isinstance(goal.lhs, Neg) else goal.lhs
    e = e.num if isinstance(e, Frac) else e
    kept = [f for f in factors_of(e) if not isinstance(f, Pow) or (rational_value(f.exp) or 1) > 0]
    return Eq(product(*kept), goal.rhs) if kept else goal


def _in_a_wave(
    q: Question, goals: Sequence[Eq], constants: Sequence[Sym]
) -> Iterator[tuple[Chosen, tuple[Step, ...]]]:
    """``C_2 = -C_1`` from ``\\sinh(C_1 + C_2) = 0``: the start is not at 0."""
    for goal in goals:
        waves = {n for e in goal.children() for _, n in e.walk() if isinstance(n, Apply)}
        inside = [w.args[0] for w in waves if w.fn == "sinh"]
        if len(inside) != 1 or len(waves) != 1:
            continue
        (u,) = inside
        for c in reversed(constants):
            rest = neat(total(u, minus(c)))
            values = arguments_of_sinh(goal, c, u) if rest.free_of(c) else None
            for value in values or ():
                of_others = neat(total(value, minus(rest)))
                put: dict[Expr, Expr] = {c: of_others}
                left = tuple(
                    Eq(
                        evaluated(neat(substitute(g.lhs, put))),
                        evaluated(neat(substitute(g.rhs, put))),
                    )
                    for g in goals
                    if g != goal
                )
                others = tuple(d for d in constants if d != c)
                for found, _ in _one_by_one(q, left, others):
                    yield {c: evaluated(neat(put_in(of_others, found))), **found}, ()
            if values:
                return


def put_in(e: Expr, chosen: Chosen) -> Expr:
    values: dict[Expr, Expr] = dict(chosen.items())
    return substitute(e, values)


def with_constants_in(q: Question, f: Expr, chosen: Chosen) -> Expr:
    """The solution with the constants put in, in a short form."""
    whole = put_in(f, chosen)
    flat = evaluated(neat(evaluated(whole)))
    ways = [flat, neat(expand(flat))]
    if constant_coefficients(flat, q.x) is not None:
        return _in_order(expand(flat), q.x)
    if any(isinstance(n, Apply) and n.fn == "cosh" for _, n in f.walk()):
        return _in_order(_even(flat, q.x), q.x)
    world = World(q.x)
    waves = read(flat, world)
    if waves and not any(_has_e(f) for w in waves for p in (w.cos, w.sin) for f in p):
        return _in_order(total(*(world.written(w) for w in waves)), q.x)
    other = simplified(flat)
    if functions(other) <= functions(flat):
        ways.append(other)
    return _in_order(shortest(*ways), q.x)


def _even(e: Expr, x: Sym) -> Expr:
    """``\\sqrt{2}\\cosh(x + 1)`` for ``\\frac{2\\cosh(-x - 1)}{\\sqrt{2}}``"""
    put: dict[Expr, Expr] = {}
    for _, n in e.walk():
        if isinstance(n, Apply) and n.fn == "cosh":
            u = n.args[0]
            put[n] = Apply("cosh", (min(u, turned(expand(u)), key=_count_of_minus),))
    e = substitute(e, put) if put else e
    front, wave = split_constant(e, x) or (ONE, e)
    return product(short_numbers(front), wave)


def _count_of_minus(e: Expr) -> int:
    return sum(isinstance(n, Neg) for _, n in e.walk())


def _has_e(f: Form) -> bool:
    """A power of ``e`` as a number, which goes together with ``e^x``: ``e^{x + 1}``."""
    return any(
        (isinstance(n, Pow) and n.base == E) or n == E for c in f.values() for _, n in c.walk()
    )


def _in_order(e: Expr, x: Sym) -> Expr:
    """``e^2 - 1`` for ``-1 + e^2``"""
    put: dict[Expr, Expr] = {}
    for _, n in e.walk():
        if isinstance(n, Add) and n.free_of(x) and _is_minus(n.terms[0]):
            put[n] = Add(tuple(sorted(n.terms, key=_is_minus)))
    return substitute(e, put) if put else e


def _is_minus(e: Expr) -> bool:
    return isinstance(e, Neg) or (rational_value(e) or 0) < 0


def _no_solution(q: Question, general: Solution, eq: Eq) -> Solution | None:
    """The equations for the constants contradict each other."""
    read = _conditions(q, eq)
    if read is None:
        return None
    steps, goals = read
    linear = all(form_of(total(e.lhs, minus(e.rhs)), general.constants) is not None for e in goals)
    if not linear or eliminated(goals, general.constants) is not None:
        return None
    none = In(q.said(q.y), EMPTY_SET)
    said = {"given": given_list(q)}
    last = q.fact("start-impossible", system(goals), none, said)
    return Solution((none,), (*steps, last), general=general)


__all__ = [
    "constants_from",
    "given_list",
    "put_in",
    "value_at",
    "with_all_values",
    "with_constants_in",
]
