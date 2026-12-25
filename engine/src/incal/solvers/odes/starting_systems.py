r"""Given values for a system (P5.12): ``x(0) = 1`` and ``y(0) = 0``, also at two places or of
derivatives, are equations for the constants of ``x = … \\text{ and } y = …``."""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import replace

from incal.core.steps import Step
from incal.ir.nodes import EMPTY_SET, And, Eq, Expr, In, Tuple
from incal.ir.subst import substitute
from incal.solvers.odes.common import Question, Solution, minus, total
from incal.solvers.odes.starting import in_bars, interval_for, without_signs
from incal.solvers.odes.starting_higher import (
    constants_from,
    given_list,
    put_in,
    value_at,
    with_constants_in,
)
from incal.solvers.odes.systems import rate_of, shaped
from incal.solvers.odes.undetermined import eliminated, form_of, listed, system
from incal.verify.odes import in_letters, jet


def with_system_values(q: Question, general: Solution) -> Iterator[Solution]:
    """The solution with the given values; ``steps`` are the new ones only."""
    (answer,) = general.parts
    assert isinstance(answer, And)
    formulas = [item.rhs for item in answer.items if isinstance(item, Eq)]
    rows = _rates(q, general, formulas)
    if rows is None:
        return
    steps, goals = _conditions(q, answer, rows)
    constants = general.constants
    goal = system(goals)
    for chosen, solving in constants_from(q, goals, constants):
        named = [Eq(c, chosen[c]) for c in constants if c in chosen]
        if not named:
            continue
        found = [with_constants_in(q, f, chosen) for f in formulas]
        left = tuple(c for c in constants if any(not f.free_of(c) for f in found))
        found = [shaped(q, f, left) for f in found]
        key = "start-constants" if not left else "start-constants-free"
        middle: tuple[Step, ...] = ()
        if goal != system(named):
            middle = (q.fact("start-constants", goal, system(named), {}, solving, key=key),)
        done = And(tuple(Eq(f, e) for f, e in zip(q.ode.functions, found, strict=True)))
        said = {"constants": listed(named)}
        last = q.fact("start-solution", system(named), done, said, key="system-start-all")
        where = tuple(put_in(c, chosen) for c in general.conditions)
        one = Solution((done,), (*steps, *middle, last), left, where, general=general)
        yield _on_interval(q, one, found)
        return
    if _is_impossible(q, goals, general):
        none = In(Tuple(q.ode.functions), EMPTY_SET)
        end = q.fact("start-impossible", goal, none, {"given": given_list(q)})
        yield Solution((none,), (*steps, end), general=general)


type _Rows = dict[str, list[Expr]]


def _rates(q: Question, general: Solution, formulas: Sequence[Expr]) -> _Rows | None:
    """The formulas and those of their derivatives that have values."""
    out: _Rows = {}
    for name, f in zip(q.ode.names, formulas, strict=True):
        rows = [f]
        for _ in range(max((g.order for g in q.ode.given if g.name == name), default=0)):
            found = rate_of(rows[-1], q.x)
            if found is None:
                return None
            rows.append(shaped(q, found, general.constants))
        out[name] = rows
    return out


def _conditions(q: Question, answer: Expr, rows: _Rows) -> tuple[tuple[Step, ...], list[Eq]]:
    """What the values say about the constants."""
    steps: list[Step] = []
    shown = [
        Eq(q.ode.derivative(name, k), e) for name, r in rows.items() for k, e in enumerate(r) if k
    ]
    if shown:
        steps.append(q.fact("general-rates", answer, listed(shown)))
    goals = [
        Eq(value_at(rows[g.name][g.order], q, g), value_at(g.value, q, g)) for g in q.ode.given
    ]
    steps.append(q.fact("start-system", answer, system(goals), {"given": given_list(q)}))
    return tuple(steps), goals


def _on_interval(q: Question, one: Solution, formulas: Sequence[Expr]) -> Solution:
    """The solution with the interval on which it holds."""
    at = q.ode.given[0].at
    put: dict[Expr, Expr] = {}
    for name, top, f in zip(q.ode.names, q.ode.orders, formulas, strict=True):
        e: Expr | None = f
        for k in range(top + 1):
            if e is None:
                return one
            put[jet(name, k)] = e
            e = rate_of(e, q.x) if k < top else e
    sides = [in_letters(e, q.ode) for eq in q.ode.equations for e in eq.children()]
    pieces = [*put.values(), *(substitute(e, put) for e in sides)]
    moving = tuple(c for c in one.where if not c.free_of(q.x))
    inside = interval_for(q, pieces, moving, at)
    if not inside:
        return one
    (where,) = inside
    params = {"where": where, "at": at}
    answer = one.parts[0]
    step = q.fact(
        "start-interval", answer, answer, params, key="system-interval", conditions=inside
    )
    others = tuple(c for c in one.conditions if c.free_of(q.x))
    steps = (*one.steps, replace(step, bindings=(("at", at),)))
    short = [without_signs(q, f, inside) for f in formulas]
    bars = next((s[1] for s in short if s is not None), None)
    if bars is not None:
        plain = [f if s is None else s[0] for f, s in zip(formulas, short, strict=True)]
        done = And(tuple(Eq(f, e) for f, e in zip(q.ode.functions, plain, strict=True)))
        params = {"where": where, "bars": bars, "u": in_bars(bars) or bars}
        steps = (*steps, q.fact("start-bars", answer, done, params, key="system-bars"))
        answer = done
    return replace(one, parts=(answer,), steps=steps, conditions=(*others, where))


def _is_impossible(q: Question, goals: Sequence[Eq], general: Solution) -> bool:
    gaps = [total(e.lhs, minus(e.rhs)) for e in goals]
    linear = all(form_of(gap, general.constants) is not None for gap in gaps)
    return linear and eliminated(goals, general.constants) is None


__all__ = ["with_system_values"]
