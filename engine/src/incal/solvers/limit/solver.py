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
  rests on in turn; then the arithmetic is worked out. A two-sided limit
  at a finite point is read this way when the right and the left give the
  same steps.

When neither applies, the algebraic methods of :mod:`.methods` rewrite the
body (factor and cancel, …) into one with the same limit, and the new limit
is solved the same way, at most :data:`MAX_REWRITES` rewrites deep; the
cheapest finished derivation wins (ties keep the method tried first). A
limit that is not a fact is read from Taylor series instead (:mod:`.series`,
``lim.series``) where nothing else finds it, where the solution found
applies L'Hôpital's rule :data:`SERIES_AFTER` times or more (one
application, often followed by a standard limit, is the method of a first
calculus course; a chain of them is long to read), and where that solution
ends in series after some rewrites anyway.

Limits of sequences (``(-1)^n``, ``\\sin n``) and limits by the size of the
parts come last (:mod:`.sequences`, P5.2d).

When nothing finds the limit, it may not exist (P3.6): an oscillating body
(:mod:`.sides`), or, for the problem itself, a two-sided limit at a finite
point whose one-sided limits are found and differ (``lim.sides_differ``);
when they agree, that is the limit (``lim.sides_agree``). Where the body has
``|u|`` or ``\sqrt{u^2}``, the one-sided limits are compared in any case, and
the cheaper solution wins. L'Hôpital's rule never ends in "does not exist".

Every step states ``\lim … = value`` and is verified numerically
(:mod:`incal.verify.evaluate`).
"""

from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import replace

from incal.algebra.values import evaluate
from incal.core.rules import Context
from incal.core.search import best
from incal.core.steps import Derivation, Level, Msg, Param, Step, StepKind, VStatus
from incal.ir.build import add, neg
from incal.ir.nodes import Apply, Const, ConstKind, Expr, Int, Limit, Mul, Pow, Root
from incal.ir.subst import substitute
from incal.solvers.integral.common import bracketed, depends, rewrite_step, subproblem
from incal.solvers.limit.analysis import (
    Approach,
    Fact,
    analyze,
    approach_of,
    condition_param,
    positive_near,
)
from incal.solvers.limit.exponentials import EXPONENTIALS
from incal.solvers.limit.forms import FORMS
from incal.solvers.limit.methods import METHODS, REWRITE_COST
from incal.solvers.limit.sequences import factor_limits, first_methods, highest_powers, last_methods
from incal.solvers.limit.series import series_limit
from incal.solvers.limit.sides import oscillation
from incal.verify import equivalent
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.convergence import constant_value
from incal.verify.limits import NO_LIMIT, infinity_sign, is_no_limit, sides_differ

E = Const(ConstKind.E)
INF = Const(ConstKind.INF)


MAX_REWRITES = 4
"""How many rewrites of the body one solution may chain."""


def solve_limit(goal: Limit, ctx: Context) -> Derivation | None:
    """Steps from ``goal`` to its value (a number, ``∞`` or ``-∞``), or
    ``None`` when the rules cannot find it."""
    return _solve(goal, ctx, MAX_REWRITES, {})


COMPRESSED = frozenset({"lim.rational_cancel"})
"""Facts about a whole body that skip work a student should see: the
methods (factor and cancel) are tried first, the fact is the fallback."""


LHOPITAL = "lim.lhopital"
SERIES = "lim.series"

SERIES_AFTER = 2
"""Applications of L'Hôpital's rule from which Taylor series may take over."""


Solve = Callable[[Limit], Derivation | None]
_Memo = dict[tuple[Limit, int], Derivation | None]
"""Solutions already searched, by limit and rewrites left (one search)."""


def _solve(goal: Limit, ctx: Context, depth: int, memo: _Memo) -> Derivation | None:
    key = (goal, depth)
    if key in memo:
        return memo[key]
    memo[key] = None  # a rewrite that comes back here finds nothing

    def solve(g: Limit) -> Derivation | None:
        return _solve(g, ctx, depth - 1, memo)

    if depth > 0:
        first = first_methods(goal, solve)
        if first is not None:
            memo[key] = first
            return first
    direct = _direct(goal, ctx)
    if depth == 0 or (direct is not None and direct.steps[0].rule_id not in COMPRESSED):
        found = direct
    else:
        rewritten = _rewritten(goal, ctx, depth, memo)
        found = rewritten if rewritten is not None else direct
        if found is not None and direct is None and _applications(found.steps, LHOPITAL):
            by_factors = factor_limits(goal, solve)
            if by_factors is not None and by_factors.cost < found.cost:
                found = by_factors
    if direct is None and (
        found is None
        or _applications(found.steps, LHOPITAL) >= SERIES_AFTER
        or _applications(found.steps, SERIES) > 0  # series here save the rewrites
    ):
        series = series_limit(goal)
        if series is not None:
            found = series
    if found is None:
        found = oscillation(goal)
    if found is None and depth > 0:
        found = last_methods(goal, solve) or _continuous(goal, ctx, solve)
    # Both sides are solved wherever the body changes form across the point,
    # and for the problem itself when nothing else finds it and the
    # one-sided limits differ numerically (the numbers only choose what to
    # try; doing it for every limit the search meets would multiply the work).
    top = found is None and depth == MAX_REWRITES
    if _sign_sensitive(goal) or (top and sides_differ(goal)):
        sides = _by_sides(goal, ctx, depth, memo)
        if sides is not None and (found is None or sides.cost < found.cost):
            found = sides
    memo[key] = found
    return found


def _applications(steps: tuple[Step, ...], rule_id: str) -> int:
    """How many steps of ``steps``, sub-steps included, apply ``rule_id``."""
    return sum((step.rule_id == rule_id) + _applications(step.children, rule_id) for step in steps)


def _sign_sensitive(goal: Limit) -> bool:
    """Whether the body changes form across the point (``|u|``, ``\\sqrt{u^2}``),
    so that the two one-sided limits are worth comparing."""
    return any(
        (isinstance(n, Apply) and n.fn == "abs")
        or (isinstance(n, Root) and isinstance(n.radicand, Pow) and n.radicand.exp == Int(2))
        for _, n in goal.expr.walk()
    )


def _by_sides(goal: Limit, ctx: Context, depth: int, memo: _Memo) -> Derivation | None:
    """A two-sided limit at a finite point from its two one-sided limits:
    it does not exist when they differ, and is their value when they agree."""
    if goal.side is not None or infinity_sign(goal.point):
        return None
    goals = [Limit(goal.expr, goal.var, goal.point, side) for side in ("+", "-")]
    found = [_solve(g, ctx, depth, memo) for g in goals]
    right, left = found
    if right is None or left is None or is_no_limit(right.result) or is_no_limit(left.result):
        return None
    same = equivalent(right.result, left.result).status
    if same is VStatus.UNKNOWN:
        return None
    agree = same in (VStatus.PASSED, VStatus.NUMERIC)
    rule, message = (
        ("lim.sides_agree", "lim-sides-agree")
        if agree
        else ("lim.sides_differ", "lim-sides-differ")
    )
    value = right.result if agree else NO_LIMIT
    params: dict[str, Param] = {
        "t": goal.var,
        "p": goal.point,
        "right": right.result,
        "left": left.result,
    }
    step = Step(
        rule_id=rule,
        kind=StepKind.REWRITE,
        level=Level.MAJOR,
        title=Msg.of(f"{message}.title", params),
        explanation=Msg.of(message, params),
        before=goal,
        after=value,
        focus_before=((),),
        focus_after=((),),
        children=(subproblem(goals[0], right), subproblem(goals[1], left)),
        cost=REWRITE_COST,
    )
    return Derivation(goal, value, (step,), right.cost + left.cost + REWRITE_COST)


REWRITES = (*METHODS, *FORMS, *EXPONENTIALS, highest_powers)
"""Every rewrite of a limit's body, in the order they are tried (ties keep
the first)."""


def rewrites(goal: Limit) -> tuple[Derivation, ...]:
    """The derivations from ``goal`` to another limit with the same value,
    one per rewrite that applies, in a fixed order."""
    found = (method(goal) for method in REWRITES)
    return tuple(d for d in found if d is not None)


def _rewritten(goal: Limit, ctx: Context, depth: int, memo: _Memo) -> Derivation | None:
    """The cheapest solution that starts with a rewrite of the body."""
    found: Derivation | None = None
    for rewrite in rewrites(goal):
        assert isinstance(rewrite.result, Limit)
        rest = _solve(rewrite.result, ctx, depth - 1, memo)
        if rest is None or (is_no_limit(rest.result) and _needs_limit(rewrite)):
            continue
        whole = rewrite.then(rest)
        if found is None or whole.cost < found.cost:
            found = whole
    power = _exp_log(goal, ctx, depth, memo)
    if power is not None and (found is None or power.cost < found.cost):
        found = power
    return found


NEEDS_LIMIT = frozenset({LHOPITAL})
"""Rewrites that hold only when the new limit exists: L'Hôpital's rule says
nothing when the quotient of the derivatives has no limit. The others are
equalities near the point, so "no limit" carries back through them."""


def _needs_limit(rewrite: Derivation) -> bool:
    return any(step.rule_id in NEEDS_LIMIT for step in rewrite.steps)


def _approaches(goal: Limit) -> tuple[Approach, ...]:
    at = approach_of(goal)
    if at is not None:
        return (at,)
    return (Approach(goal.var, goal.point, 1), Approach(goal.var, goal.point, -1))


def _exp_log(goal: Limit, ctx: Context, depth: int, memo: _Memo) -> Derivation | None:
    """``f^g`` with a variable base and exponent (``1^∞``, ``0^0``, ``∞^0``):
    ``f^g = e^{g \\ln f}`` where ``f > 0``; the exponential is continuous, so
    the limit goes into the exponent, which is solved on its own."""
    f, t = goal.expr, goal.var
    if not isinstance(f, Pow) or not depends(f.base, t) or not depends(f.exp, t):
        return None
    if not all(positive_near(f.base, at) for at in _approaches(goal)):
        return None
    exponent = Mul((bracketed(f.exp), Apply("ln", (f.base,))))
    exponential = Pow(E, exponent)
    rewritten = Limit(exponential, t, goal.point, goal.side)
    params = {"f": f.base, "power": f, "exponential": exponential, "t": t, "p": goal.point}
    first = rewrite_step("lim.exp_log", "lim-exp-log", goal, rewritten, params, cost=REWRITE_COST)
    inner = Limit(exponent, t, goal.point, goal.side)
    outside = Pow(E, inner)
    second = rewrite_step(
        "lim.exp_continuous", "lim-exp-continuous", rewritten, outside, {"t": t}, cost=REWRITE_COST
    )
    sub = _solve(inner, ctx, depth - 1, memo)
    if sub is None or is_no_limit(sub.result):
        return None
    lifted = tuple(step.lifted(outside, (1,)) for step in sub.steps)
    value = Pow(E, sub.result)
    d = Derivation(goal, value, (first, second, *lifted), first.cost + second.cost + sub.cost)
    sign = infinity_sign(sub.result)
    if not sign:
        return _then_evaluate(d, ctx)
    end = INF if sign > 0 else Int(0)
    last = rewrite_step(
        "lim.exp_of_infinity",
        "lim-exp-of-infinity",
        value,
        end,
        {"inner": sub.result, "value": end},
        cost=REWRITE_COST,
    )
    return Derivation(goal, end, (*d.steps, last), d.cost + last.cost)


EVERYWHERE = frozenset({"sin", "cos", "arctan", "sinh", "cosh", "tanh", "arsinh"})
"""Functions that are continuous at every real number."""


def _continuous(goal: Limit, ctx: Context, solve: Solve) -> Derivation | None:
    """``\\lim \\cos g = \\cos(\\lim g)``: the last thing tried, for a ``g``
    whose limit takes some steps of its own (``\\frac{\\pi x}{3x+1}``)."""
    f, t = goal.expr, goal.var
    parts = f.children()
    moving = [i for i, part in enumerate(parts) if depends(part, t)]
    if not isinstance(f, (Apply, Root, Pow)) or len(moving) != 1:
        return None
    (place,) = moving
    inner = replace(goal, expr=parts[place])
    sub = solve(inner)
    if sub is None or is_no_limit(sub.result) or infinity_sign(sub.result):
        return None
    if not _is_continuous_at(f, place, sub.result):
        return None

    def around(part: Expr) -> Expr:
        return f.rebuild((*parts[:place], part, *parts[place + 1 :]))

    params = {"f": f, "g": parts[place], "t": t, "L": sub.result}
    outside = around(inner)
    first = rewrite_step(
        "lim.continuous", "lim-continuous", goal, outside, params, cost=REWRITE_COST
    )
    lifted = tuple(step.lifted(outside, (place,)) for step in sub.steps)
    d = Derivation(goal, around(sub.result), (first, *lifted), first.cost + sub.cost)
    return _then_evaluate(d, ctx)


def _is_continuous_at(f: Expr, place: int, limit: Expr) -> bool:
    """``f`` is continuous in its part ``place`` where that part is ``limit``."""

    def sign(e: Expr) -> int:
        try:
            value = constant_value(e)
        except (UndecidedError, UnsupportedError):
            return 0
        return 0 if value is None or value[0] else value[1].sign()

    if isinstance(f, Apply) and len(f.args) == 1:
        if f.fn in EVERYWHERE:
            return True
        if f.fn == "ln":
            return sign(limit) > 0
        if f.fn in {"arcsin", "arccos", "artanh"}:
            return sign(add(Int(1), neg(limit))) > 0 and sign(add(Int(1), limit)) > 0
        below = {"tan": "cos", "sec": "cos", "cot": "sin", "csc": "sin"}.get(f.fn)
        return below is not None and sign(Apply(below, (limit,))) != 0
    if isinstance(f, Root):
        return place == 0 and sign(limit) > 0
    if isinstance(f, Pow):
        return sign(limit if place == 0 else f.base) > 0
    return False


def _direct(goal: Limit, ctx: Context) -> Derivation | None:
    """By continuity, or by the facts of :mod:`.analysis` about the body."""
    at = approach_of(goal, ctx.assumptions)
    if at is None:
        return _two_sided(goal, ctx)
    return _from_facts(goal, ctx, at)


def _from_facts(goal: Limit, ctx: Context, at: Approach) -> Derivation | None:
    """The steps the facts about the body give as ``at`` describes the
    approach (the limits shown are those of ``goal``)."""
    fact = analyze(goal.expr, at)
    if fact is None or fact.value is None or not (fact.finite or fact.rule):
        return None  # \\lim \\infty is no limit of a function
    if fact.finite and not depends(goal.expr, goal.var):
        return _constant(goal, ctx, fact.conditions)
    if fact.continuous and not at.infinite:
        return _substitute(goal, ctx, fact.conditions)
    if fact.skeleton and fact.finite and fact.combo is not None:
        step = _step(
            goal,
            fact.combo,
            rule_id="lim.combine",
            message="lim-combine",
            params={"t": goal.var, "p": goal.point},
            parts=fact.parts,
            conditions=fact.conditions,
        )
        return _then_evaluate(Derivation(goal, fact.combo, (step,), step.cost), ctx)
    step = _fact_step(goal, fact)
    d = Derivation(goal, fact.value, (step,), step.cost)
    return _then_evaluate(d, ctx) if fact.finite else d


def _two_sided(goal: Limit, ctx: Context) -> Derivation | None:
    """A two-sided limit at a finite point: by continuity, or when the
    facts from the right and from the left give the same steps (every
    part shown has the same limit from both sides, so its two-sided limit
    is that value)."""
    sides = [Approach(goal.var, goal.point, d, ctx.assumptions) for d in (1, -1)]
    facts = [analyze(goal.expr, at) for at in sides]
    if all(f is not None and f.continuous for f in facts):
        conditions = tuple(dict.fromkeys(c for f in facts if f is not None for c in f.conditions))
        if not depends(goal.expr, goal.var):
            return _constant(goal, ctx, conditions)
        return _substitute(goal, ctx, conditions)
    if any(f is None or f.value is None for f in facts):
        return None
    right, left = (_from_facts(goal, ctx, at) for at in sides)
    return right if right is not None and right == left else None


def _substitute(goal: Limit, ctx: Context, conditions: tuple[Expr, ...] = ()) -> Derivation:
    """The point put in: the body is continuous there (where
    ``conditions`` hold, when it divides by an expression in the
    parameters)."""
    value = substitute(goal.expr, {goal.var: goal.point})
    step = _step(
        goal,
        value,
        rule_id="lim.substitute",
        message="lim-substitute",
        params={"f": goal.expr, "t": goal.var, "p": goal.point},
        parts=(),
        conditions=conditions,
    )
    return _then_evaluate(Derivation(goal, value, (step,), step.cost), ctx)


def _constant(goal: Limit, ctx: Context, conditions: tuple[Expr, ...]) -> Derivation:
    """A body without the variable, where it has a value."""
    step = _step(
        goal,
        goal.expr,
        rule_id="lim.constant",
        message="lim-constant",
        params={"f": goal.expr, "t": goal.var},
        parts=(),
        conditions=conditions,
    )
    return _then_evaluate(Derivation(goal, goal.expr, (step,), step.cost), ctx)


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
        conditions=fact.conditions,
    )


CONDITION_MESSAGES = frozenset({"lim-substitute", "lim-combine"})
"""Messages with a ``-condition`` form that says why the step needs the
conditions on the parameters it states (other steps list them only)."""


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
    conditions: tuple[Expr, ...] = (),
) -> Step:
    children = tuple(_part_step(before, p) for p in dict.fromkeys(parts))
    shown = {k: v for k, v in params.items() if isinstance(v, (Expr, str, int))}
    if conditions and message in CONDITION_MESSAGES:
        message = f"{message}-condition"
        shown["condition"] = condition_param(conditions)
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
        conditions_added=conditions,
    )


__all__ = ["COMPRESSED", "MAX_REWRITES", "approach_of", "solve_limit"]
