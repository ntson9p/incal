from __future__ import annotations

import pytest

from incal.core.rules import Context, GoalRule, Plan, RewriteRule, RuleRegistry
from incal.core.search import best, score
from incal.core.steps import Derivation, Level, Msg, StepKind
from incal.core.strategy import (
    alt,
    attempt,
    first,
    label,
    repeat,
    rule,
    seq,
    somewhere,
    when,
)
from incal.ir.build import add, mul, sym
from incal.ir.match import get_expr
from incal.ir.nodes import Expr, Int, Wild

x = sym("x")
_a = Wild("a")

ZERO_PLUS = RewriteRule(
    id="t.zero_plus",
    pattern=add(Int(0), _a),
    build=lambda b, _c: get_expr(b, "a"),
    message="t-zero-plus",
    cost=1.0,
)
ONE_TIMES = RewriteRule(
    id="t.one_times",
    pattern=mul(Int(1), _a),
    build=lambda b, _c: get_expr(b, "a"),
    message="t-one-times",
    cost=2.0,
)
LOOP = RewriteRule(
    id="t.loop",
    pattern=_a,
    build=lambda b, _c: add(Int(0), get_expr(b, "a")),
    message="t-loop",
)
CTX = Context(variable=x)


def test_rewrite_rule_step() -> None:
    step = ZERO_PLUS.apply(add(Int(0), x), CTX)
    assert step is not None
    assert step.after == x
    assert step.title == Msg("t-zero-plus.title")
    assert step.kind == StepKind.REWRITE
    assert ZERO_PLUS.apply(add(Int(1), x), CTX) is None


def test_registry_requires_unique_namespaced_ids() -> None:
    r = RuleRegistry()
    r.add(ZERO_PLUS)
    with pytest.raises(ValueError):
        r.add(ZERO_PLUS)
    with pytest.raises(ValueError):
        r.add(RewriteRule(id="plain", pattern=_a, build=lambda b, _c: None, message="m"))
    assert r.ids() == ("t.zero_plus",)
    assert r.messages() == ("t-zero-plus",)
    assert r.get("t.zero_plus") is ZERO_PLUS


def test_somewhere_lifts_steps_with_focus() -> None:
    e = mul(Int(2), add(Int(0), x))
    (d,) = list(somewhere(rule(ZERO_PLUS)).run(e, CTX))
    assert d.result == mul(Int(2), x)
    (step,) = d.steps
    assert step.before == e and step.after == d.result
    assert step.focus_before == ((1,),)


def test_repeat_and_seq() -> None:
    e = add(Int(0), mul(Int(1), add(Int(0), x)))
    s = repeat(somewhere(first(rule(ZERO_PLUS), rule(ONE_TIMES))))
    (d,) = list(s.run(e, CTX))
    assert d.result == x
    assert d.rule_ids() == ("t.zero_plus", "t.one_times", "t.zero_plus")
    (d2,) = list(seq(rule(ZERO_PLUS), attempt(rule(ZERO_PLUS))).run(add(Int(0), x), CTX))
    assert d2.result == x


def test_repeat_has_a_limit() -> None:
    with pytest.raises(RuntimeError):
        list(repeat(rule(LOOP), limit=5).run(x, CTX))


def test_alt_and_best_pick_cheapest() -> None:
    e = add(Int(0), mul(Int(1), x))
    s = alt(seq(rule(ZERO_PLUS), rule(ONE_TIMES)), somewhere(rule(ONE_TIMES)))
    d = best(s, e, CTX)
    assert d is not None
    # one step (cost 2) beats two steps (cost 3)
    assert d.rule_ids() == ("t.one_times",)
    assert score(d) < score(Derivation(e, x, d.steps, 10.0))


def test_when_and_label() -> None:
    both = seq(rule(ZERO_PLUS), somewhere(rule(ONE_TIMES)))
    s = when(lambda e, _c: e.contains(Int(0)), label("cleanup", both, Level.MINOR))
    (d,) = list(s.run(add(Int(0), mul(Int(1), x)), CTX))
    (group,) = d.steps
    assert group.kind == StepKind.GROUP and group.rule_id == "group.cleanup"
    assert [c.rule_id for c in group.children] == ["t.zero_plus", "t.one_times"]
    assert list(s.run(x, CTX)) == []


def test_a_label_around_one_step_is_that_step() -> None:
    (d,) = list(label("cleanup", rule(ZERO_PLUS)).run(add(Int(0), x), CTX))
    (step,) = d.steps
    assert step.rule_id == "t.zero_plus"


def _double_plans(b: dict[str, Expr | tuple[Expr, ...]], _c: Context):  # type: ignore[no-untyped-def]
    a = get_expr(b, "a")
    yield Plan(subgoals=(a, a), combine=lambda rs: add(*rs), show=add(a, a))


TWICE = GoalRule(id="t.twice", pattern=mul(Int(2), _a), plans=_double_plans, message="t-twice")


def test_goal_rule_solves_subgoals_with_context_solver() -> None:
    def solver(goal: Expr, ctx: Context) -> Derivation | None:
        return best(attempt(rule(ZERO_PLUS)), goal, ctx)

    ctx = Context(variable=x, solver=solver)
    (d,) = list(TWICE.apply(mul(Int(2), add(Int(0), x)), ctx))
    (goal,) = d.steps
    assert goal.kind == StepKind.GOAL
    assert d.result == add(x, x)
    kinds = [c.kind for c in goal.children]
    assert kinds == [StepKind.REWRITE, StepKind.SUBPROBLEM, StepKind.SUBPROBLEM, StepKind.REWRITE]


def test_goal_rule_fails_when_a_subgoal_fails() -> None:
    ctx = Context(variable=x, solver=lambda _g, _c: None)
    assert list(TWICE.apply(mul(Int(2), x), ctx)) == []


def test_context_without_solver_raises() -> None:
    with pytest.raises(RuntimeError):
        CTX.solve(x)
