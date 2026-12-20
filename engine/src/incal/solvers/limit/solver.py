r"""Limit steps (docs/06 §3): from ``\lim_{t\to p} g`` to its value.

The facts of :mod:`.analysis` become steps:

* when ``g`` is continuous at a finite point (on the side of the
  approach), one step puts the point in (``lim.substitute``) and the
  arithmetic is worked out;
* otherwise one step replaces the limit by the limits of its parts,
  combined by the limit laws (``\lim_{t\to\infty}(1 - \frac{1}{t}) = 1 - 0``,
  ``lim.combine``), or by its value when that is infinite or comes from a
  standard limit or a growth comparison. The facts it uses are its
  sub-steps (``\lim_{t\to\infty}\frac{1}{t} = 0``), each with the facts it
  rests on in turn; then the arithmetic is worked out.

When neither applies, the algebraic methods of :mod:`.methods` rewrite the
body (factor and cancel, …) into one with the same limit, and the new limit
is solved the same way, at most :data:`MAX_REWRITES` rewrites deep; the
cheapest finished derivation wins (ties keep the method tried first).

Every step states ``\lim … = value`` and is verified numerically
(:mod:`incal.verify.evaluate`).
"""

from __future__ import annotations

from collections.abc import Mapping

from incal.algebra.values import evaluate
from incal.core.rules import Context
from incal.core.search import best
from incal.core.steps import Derivation, Level, Msg, Step, StepKind
from incal.ir.nodes import Expr, Limit
from incal.ir.subst import substitute
from incal.solvers.limit.analysis import Approach, Fact, analyze
from incal.solvers.limit.methods import rewrites
from incal.verify.limits import infinity_sign


def approach_of(goal: Limit) -> Approach | None:
    """The approach of a one-sided limit or a limit at ``±∞``."""
    sign = infinity_sign(goal.point)
    if sign:
        return Approach(goal.var, goal.point, sign)
    if goal.side is None:
        return None
    return Approach(goal.var, goal.point, 1 if goal.side == "+" else -1)


MAX_REWRITES = 4
"""How many rewrites of the body one solution may chain."""


def solve_limit(goal: Limit, ctx: Context) -> Derivation | None:
    """Steps from ``goal`` to its value (a number, ``∞`` or ``-∞``), or
    ``None`` when the rules cannot find it."""
    return _solve(goal, ctx, MAX_REWRITES)


def _solve(goal: Limit, ctx: Context, depth: int) -> Derivation | None:
    direct = _direct(goal, ctx)
    if direct is not None or depth == 0:
        return direct
    found: Derivation | None = None
    for rewrite in rewrites(goal):
        assert isinstance(rewrite.result, Limit)
        rest = _solve(rewrite.result, ctx, depth - 1)
        if rest is None:
            continue
        whole = rewrite.then(rest)
        if found is None or whole.cost < found.cost:
            found = whole
    return found


def _direct(goal: Limit, ctx: Context) -> Derivation | None:
    """By continuity, or by the facts of :mod:`.analysis` about the body."""
    at = approach_of(goal)
    if at is None:
        return _two_sided(goal, ctx)
    fact = analyze(goal.expr, at)
    if fact is None or fact.value is None:
        return None
    if fact.continuous and not at.infinite:
        return _substitute(goal, ctx)
    if fact.skeleton and fact.finite and fact.combo is not None:
        step = _step(
            goal,
            fact.combo,
            rule_id="lim.combine",
            message="lim-combine",
            params={"t": goal.var, "p": goal.point},
            parts=fact.parts,
        )
        return _then_evaluate(Derivation(goal, fact.combo, (step,), step.cost), ctx)
    step = _fact_step(goal, fact)
    d = Derivation(goal, fact.value, (step,), step.cost)
    return _then_evaluate(d, ctx) if fact.finite else d


def _two_sided(goal: Limit, ctx: Context) -> Derivation | None:
    """A two-sided limit at a finite point: only by continuity here."""
    for direction in (1, -1):
        fact = analyze(goal.expr, Approach(goal.var, goal.point, direction))
        if fact is None or not fact.continuous:
            return None
    return _substitute(goal, ctx)


def _substitute(goal: Limit, ctx: Context) -> Derivation:
    value = substitute(goal.expr, {goal.var: goal.point})
    step = _step(
        goal,
        value,
        rule_id="lim.substitute",
        message="lim-substitute",
        params={"f": goal.expr, "t": goal.var, "p": goal.point},
        parts=(),
    )
    return _then_evaluate(Derivation(goal, value, (step,), step.cost), ctx)


def _then_evaluate(d: Derivation, ctx: Context) -> Derivation:
    worked = best(evaluate, d.result, ctx)
    return d.then(worked) if worked is not None and worked.steps else d


def _fact_step(goal: Limit, fact: Fact) -> Step:
    """The step ``\\lim g = value`` for a fact about the whole body."""
    assert fact.value is not None
    params = dict(fact.params)
    params.setdefault("t", goal.var)
    params.setdefault("p", goal.point)
    return _step(
        goal,
        fact.value,
        rule_id=fact.rule,
        message=fact.message,
        params=params,
        parts=fact.parts,
    )


def _part_step(goal: Limit, fact: Fact) -> Step:
    part = Limit(fact.expr, goal.var, goal.point, goal.side)
    return _fact_step(part, fact)


def _step(
    before: Limit,
    after: Expr,
    *,
    rule_id: str,
    message: str,
    params: Mapping[str, object],
    parts: tuple[Fact, ...],
) -> Step:
    children = tuple(_part_step(before, p) for p in dict.fromkeys(parts))
    shown = {k: v for k, v in params.items() if isinstance(v, (Expr, str, int))}
    return Step(
        rule_id=rule_id,
        kind=StepKind.REWRITE,
        level=Level.MAJOR,
        title=Msg.of(f"{message}.title", shown),
        explanation=Msg.of(message, shown),
        before=before,
        after=after,
        focus_before=((),),
        focus_after=((),),
        children=children,
        cost=0.5 + 0.2 * len(children),
    )


__all__ = ["MAX_REWRITES", "approach_of", "solve_limit"]
