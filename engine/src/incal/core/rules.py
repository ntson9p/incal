"""Rules: one named, explainable move each (docs/05 §2).

* A **rewrite rule** turns an expression into an equivalent one
  (pattern + guard → result).
* A **goal rule** splits a problem into sub-problems, has them solved by the
  engine (solvers call solvers) and combines the results.

Every rule has a stable namespaced ``id`` (``family.name``), a Fluent
``message`` id (``<message>.title`` is the short title, ``<message>`` the
one-sentence explanation), a pedagogical ``cost`` and a display ``level``.
Guards must state every side condition (CLAUDE.md).
"""

from __future__ import annotations

from collections.abc import Callable, Iterator, Mapping
from dataclasses import dataclass, field

from incal.core.steps import Derivation, Level, Msg, Param, Step, StepKind
from incal.ir.match import Bindings, match
from incal.ir.nodes import Expr, Sym

Solver = Callable[[Expr, "Context"], Derivation | None]
"""Solves a sub-goal (for goal rules)."""


@dataclass(frozen=True)
class Context:
    """What rules and strategies know besides the expression (docs/03 §7)."""

    variable: Sym | None = None
    assumptions: tuple[Expr, ...] = ()
    locale: str = "en"
    solver: Solver | None = field(default=None, compare=False)
    notation: tuple[str, ...] = ()
    """Print hints for nodes that rules create, e.g. ``("partial",)``: the
    derivatives of a partial-derivative problem are written with ∂."""
    fallback: Solver | None = field(default=None, compare=False)
    """Closes a sub-goal the rules cannot solve with a named ``gap`` step
    (the pipeline passes the oracle here), so the other parts of the
    problem keep their steps."""

    def solve(self, goal: Expr) -> Derivation | None:
        """Solve a sub-goal with the engine's solver."""
        if self.solver is None:
            raise RuntimeError("this context has no solver for sub-goals")
        return self.solver(goal, self)


RuleGuard = Callable[[Bindings, Context], bool]
Build = Callable[[Bindings, Context], Expr | None]
ParamsFn = Callable[[Bindings, Context], Mapping[str, Param]]
ConditionsFn = Callable[[Bindings, Context], tuple[Expr, ...]]


@dataclass(frozen=True)
class RewriteRule:
    """``pattern`` (+ ``guard``) → ``build(bindings)``."""

    id: str
    pattern: Expr
    build: Build
    message: str
    guard: RuleGuard | None = None
    cost: float = 1.0
    level: Level = Level.MAJOR
    curriculum: str = "calc1"
    params: ParamsFn | None = None
    conditions: ConditionsFn | None = None
    method_note: str | None = None

    def apply(self, expr: Expr, ctx: Context) -> Step | None:
        """The step for the first match whose guard holds and whose result
        differs from ``expr``; ``None`` if the rule does not apply."""
        for b in match(self.pattern, expr):
            if self.guard is not None and not self.guard(b, ctx):
                continue
            result = self.build(b, ctx)
            if result is None or result == expr:
                continue
            params = self.params(b, ctx) if self.params else {}
            return Step(
                rule_id=self.id,
                kind=StepKind.REWRITE,
                level=self.level,
                title=Msg.of(f"{self.message}.title", params),
                explanation=Msg.of(self.message, params),
                before=expr,
                after=result,
                focus_before=((),),
                focus_after=((),),
                conditions_added=self.conditions(b, ctx) if self.conditions else (),
                method_note=self.method_note,
                cost=self.cost,
            )
        return None


@dataclass(frozen=True)
class Plan:
    """How a goal rule splits a problem.

    ``show`` is the problem rewritten in terms of the sub-goals (for
    ``d/dx(f + g)``: ``d/dx f + d/dx g``); ``combine`` builds the answer
    from the sub-results, in sub-goal order.
    """

    subgoals: tuple[Expr, ...]
    combine: Callable[[tuple[Expr, ...]], Expr]
    show: Expr | None = None
    params: Mapping[str, Param] = field(default_factory=dict)
    bindings: tuple[tuple[str, Expr], ...] = ()
    conditions: tuple[Expr, ...] = ()
    inline: bool = False
    """With one sub-goal and no ``show``: its steps become the goal step's
    children directly (no "work out …" step in between)."""


PlansFn = Callable[[Bindings, Context], Iterator[Plan]]


@dataclass(frozen=True)
class GoalRule:
    """A rule that decomposes a goal into sub-goals."""

    id: str
    pattern: Expr
    plans: PlansFn
    message: str
    guard: RuleGuard | None = None
    cost: float = 1.0
    level: Level = Level.MAJOR
    curriculum: str = "calc1"
    method_note: str | None = None

    def apply(self, expr: Expr, ctx: Context) -> Iterator[Derivation]:
        """One derivation per plan whose sub-goals can all be solved."""
        for b in match(self.pattern, expr):
            if self.guard is not None and not self.guard(b, ctx):
                continue
            for plan in self.plans(b, ctx):
                d = self._execute(expr, plan, ctx)
                if d is not None:
                    yield d

    def _execute(self, expr: Expr, plan: Plan, ctx: Context) -> Derivation | None:
        subs: list[Derivation] = []
        for g in plan.subgoals:
            d = ctx.solve(g)
            if d is None:
                return None
            subs.append(d)
        result = plan.combine(tuple(d.result for d in subs))
        children: list[Step] = []
        if plan.show is not None:
            children.append(
                Step(
                    rule_id=self.id,
                    kind=StepKind.REWRITE,
                    level=Level.MAJOR,
                    title=Msg.of(f"{self.message}.title", plan.params),
                    explanation=Msg.of(self.message, plan.params),
                    before=expr,
                    after=plan.show,
                    focus_before=((),),
                    focus_after=((),),
                    bindings=plan.bindings,
                    method_note=self.method_note,
                )
            )
        for g, d in zip(plan.subgoals, subs, strict=True):
            if not d.steps and d.result == g:
                continue  # nothing to show: dy/dx stays dy/dx
            if plan.inline and len(subs) == 1 and plan.show is None:
                children.extend(d.steps)
                continue
            children.append(
                Step(
                    rule_id="core.subproblem",
                    kind=StepKind.SUBPROBLEM,
                    level=Level.MINOR,
                    title=Msg.of("core-subproblem.title", {"problem": g}),
                    explanation=Msg.of("core-subproblem", {"problem": g, "result": d.result}),
                    before=g,
                    after=d.result,
                    children=d.steps,
                    cost=d.cost,
                )
            )
        if plan.show is not None and plan.show != result:
            children.append(
                Step(
                    rule_id="core.combine",
                    kind=StepKind.REWRITE,
                    level=Level.MINOR,
                    title=Msg.of("core-combine.title"),
                    explanation=Msg.of("core-combine"),
                    before=plan.show,
                    after=result,
                    focus_before=((),),
                    focus_after=((),),
                )
            )
        cost = self.cost + sum(d.cost for d in subs)
        step = Step(
            rule_id=self.id,
            kind=StepKind.GOAL,
            level=self.level,
            title=Msg.of(f"{self.message}.title", plan.params),
            explanation=Msg.of(self.message, plan.params),
            before=expr,
            after=result,
            focus_before=((),),
            focus_after=((),),
            bindings=plan.bindings,
            conditions_added=plan.conditions,
            children=tuple(children),
            method_note=self.method_note,
            cost=cost,
        )
        return Derivation(expr, result, (step,), cost)


Transform = Callable[[Expr, Context], Expr | None]
StepParamsFn = Callable[[Expr, Expr, Context], Mapping[str, Param]]


@dataclass(frozen=True)
class TransformRule:
    """A whole-expression operation that is one step for the reader, such
    as "combine like terms" applied everywhere at once (docs/05 §4.1).

    ``transform`` computes the result directly (no pattern); the step
    highlights every sub-expression that changed. Like every step it is
    verified (``before ≡ after``), so a transform needs no proof of its own.
    """

    id: str
    transform: Transform
    message: str
    cost: float = 0.3
    level: Level = Level.MINOR
    curriculum: str = "algebra"
    params: StepParamsFn | None = None
    method_note: str | None = None

    def apply(self, expr: Expr, ctx: Context) -> Step | None:
        """The step, or ``None`` if the transform changes nothing."""
        result = self.transform(expr, ctx)
        if result is None or result == expr:
            return None
        params = self.params(expr, result, ctx) if self.params else {}
        paths = changed_paths(expr, result)
        return Step(
            rule_id=self.id,
            kind=StepKind.REWRITE,
            level=self.level,
            title=Msg.of(f"{self.message}.title", params),
            explanation=Msg.of(self.message, params),
            before=expr,
            after=result,
            focus_before=paths,
            focus_after=paths,
            method_note=self.method_note,
            cost=self.cost,
        )


MAX_FOCUS_PATHS = 6


def changed_paths(before: Expr, after: Expr) -> tuple[tuple[int, ...], ...]:
    """The outermost sub-expressions that differ, as paths valid in both
    trees (the trees are compared while their shapes agree). Many scattered
    changes are reported as one change of the whole."""
    out: list[tuple[int, ...]] = []
    _diff(before, after, (), out)
    if len(out) > MAX_FOCUS_PATHS:
        return ((),)
    return tuple(out)


def _diff(a: Expr, b: Expr, path: tuple[int, ...], out: list[tuple[int, ...]]) -> None:
    if a == b:
        return
    ka, kb = a.children(), b.children()
    if a.head() != b.head() or len(ka) != len(kb) or not ka:
        out.append(path)
        return
    for i, (ca, cb) in enumerate(zip(ka, kb, strict=True)):
        _diff(ca, cb, (*path, i), out)


Rule = RewriteRule | GoalRule | TransformRule


class RuleRegistry:
    """All rules by id; registration order is the deterministic tie-break."""

    def __init__(self) -> None:
        self._rules: dict[str, Rule] = {}

    def add[R: (RewriteRule, GoalRule, TransformRule)](self, rule: R) -> R:
        """Register a rule; ids must be unique and namespaced."""
        if "." not in rule.id:
            raise ValueError(f"rule id {rule.id!r} must be namespaced: family.name")
        if rule.id in self._rules:
            raise ValueError(f"duplicate rule id {rule.id!r}")
        self._rules[rule.id] = rule
        return rule

    def get(self, rule_id: str) -> Rule:
        """The rule with this id."""
        return self._rules[rule_id]

    def ids(self) -> tuple[str, ...]:
        """All rule ids in registration order."""
        return tuple(self._rules)

    def messages(self) -> tuple[str, ...]:
        """All message ids used by registered rules."""
        return tuple(dict.fromkeys(r.message for r in self._rules.values()))
