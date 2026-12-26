r"""Solutions where the conditions of the question hold (docs/04 §4.2): ``Context.assumptions``."""

from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import replace

from incal.algebra.values import known_signs
from incal.core.rules import Context
from incal.core.search import best
from incal.core.steps import Derivation, Msg, Param, Step
from incal.ir.nodes import (
    Add,
    At,
    Bounds,
    Derivative,
    Expr,
    Gt,
    Int,
    Integral,
    Limit,
    Lt,
    Mul,
    Ne,
    Neg,
    Sym,
)
from incal.ir.subst import substitute
from incal.verify.check import conditions_hold, derivation_conditions
from incal.verify.given import is_settled, signs, with_signs
from incal.verify.odes import draws

MANY = 5
"""So many places are enough to see that conditions exclude each other."""
_STEADY = (Ne, Gt, Lt, Sym, Int, Neg, Add, Mul)
_UNFINISHED = (At, Bounds, Derivative, Integral, Limit)


def where_given(found: Derivation, ctx: Context) -> Derivation:
    """The steps where the conditions of the question hold: ``|x| = x`` for ``x > 0``, and
    ``a \\ne 0`` is not said again for ``a > 0``. Steps that need something else (``c > 0`` where
    ``c < 0`` is given) are no answer to the question."""
    given = ctx.assumptions
    if not given:
        return found
    stated = derivation_conditions(found.steps)
    if any(is_settled(c, given) is False for c in stated) or _never_hold(stated, given):
        return Derivation.identity(found.start)
    if found.steps and not any(isinstance(n, _UNFINISHED) for _, n in found.result.walk()):
        known = best(known_signs, found.result, ctx)
        found = found.then(known) if known is not None and known.steps else found
    said = {c for c in stated if is_settled(_at_the_point(c, found.start), given)}
    return replace(found, steps=tuple(_without_conditions(s, said) for s in found.steps))


def _at_the_point(c: Expr, goal: Expr) -> Expr:
    """``x \\ne 0`` for ``x + h \\ne 0`` in a limit for ``h \\to 0``: a sum of powers that is not
    0 at the place is not 0 near it."""
    if not isinstance(goal, Limit) or not isinstance(c, (Ne, Gt, Lt)) or c.free_of(goal.var):
        return c
    point = substitute(c, {goal.var: goal.point})
    steady = all(isinstance(n, _STEADY) for e in (c, point) for _, n in e.walk())
    return point if steady else c


def _never_hold(stated: tuple[Expr, ...], given: tuple[Expr, ...]) -> bool:
    """At no place where the given conditions hold, the stated ones hold as well."""
    if all(is_settled(c, given) for c in stated):
        return False
    zero = Int(0)
    places = [p for p in draws(zero, zero, 0, *given, *stated) if conditions_hold(given, p)]
    return len(places) > MANY and not any(conditions_hold(stated, p) for p in places)


def _without_conditions(step: Step, said: set[Expr]) -> Step:
    return replace(
        step,
        conditions_added=tuple(c for c in step.conditions_added if c not in said),
        children=tuple(_without_conditions(c, said) for c in step.children),
    )


def under(
    given: tuple[Expr, ...],
    goal: Expr,
    ctx: Context,
    work: Callable[[Expr, Context], Derivation | None],
) -> Derivation | None:
    """What ``work`` finds for ``goal`` when its letters have the signs that are given. In the
    result they are the letters of the question again."""
    known = signs(given)
    typed = replace(ctx, assumptions=tuple(with_signs(c, known) for c in given))
    found = work(with_signs(goal, known), typed)
    if found is None:
        return None
    found = where_given(found, typed)
    if not found.steps:
        return None
    back = {new: old for old, new in known.items()}
    return Derivation(
        with_signs(found.start, back),
        with_signs(found.result, back),
        tuple(_with_letters(s, back) for s in found.steps),
        found.cost,
    )


def _with_letters(step: Step, letters: Mapping[Sym, Sym]) -> Step:
    def said(message: Msg | None) -> Msg | None:
        if message is None:
            return None
        return Msg(message.key, tuple((k, told(v)) for k, v in message.params))

    def told(value: Param) -> Param:
        return with_signs(value, letters) if isinstance(value, Expr) else value

    title = said(step.title)
    assert title is not None
    return replace(
        step,
        title=title,
        before=with_signs(step.before, letters),
        after=with_signs(step.after, letters),
        explanation=said(step.explanation),
        bindings=tuple((k, with_signs(v, letters)) for k, v in step.bindings),
        conditions_added=tuple(with_signs(c, letters) for c in step.conditions_added),
        children=tuple(_with_letters(c, letters) for c in step.children),
    )


__all__ = ["under", "where_given"]
