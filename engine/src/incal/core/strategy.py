"""Strategy combinators (docs/05 §3), modelled on the IDEAS framework.

A strategy maps an expression to zero or more derivations, lazily and in a
deterministic order. ``first`` commits to the first alternative that
applies; ``alt`` offers all of them to the search (:mod:`incal.core.search`).
``repeat`` is greedy: it follows the first derivation until nothing applies.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import dataclass

from incal.core.rules import Context, GoalRule, RewriteRule, TransformRule
from incal.core.steps import Derivation, Level, Msg, Step, StepKind
from incal.ir.nodes import Expr


class Strategy:
    """Base class: ``run`` yields derivations from ``expr``."""

    def run(self, expr: Expr, ctx: Context) -> Iterator[Derivation]:  # pragma: no cover
        raise NotImplementedError


@dataclass(frozen=True)
class Apply(Strategy):
    """Apply one rule at the root of the expression."""

    rule: RewriteRule | GoalRule | TransformRule

    def run(self, expr: Expr, ctx: Context) -> Iterator[Derivation]:
        if isinstance(self.rule, (RewriteRule, TransformRule)):
            step = self.rule.apply(expr, ctx)
            if step is not None:
                yield Derivation(expr, step.after, (step,), step.cost)
        else:
            yield from self.rule.apply(expr, ctx)


@dataclass(frozen=True)
class Seq(Strategy):
    """All parts in order; every part must succeed."""

    parts: tuple[Strategy, ...]

    def run(self, expr: Expr, ctx: Context) -> Iterator[Derivation]:
        yield from self._run(0, Derivation.identity(expr), ctx)

    def _run(self, i: int, acc: Derivation, ctx: Context) -> Iterator[Derivation]:
        if i == len(self.parts):
            yield acc
            return
        for d in self.parts[i].run(acc.result, ctx):
            yield from self._run(i + 1, acc.then(d), ctx)


@dataclass(frozen=True)
class First(Strategy):
    """The derivations of the first part that applies."""

    parts: tuple[Strategy, ...]

    def run(self, expr: Expr, ctx: Context) -> Iterator[Derivation]:
        for part in self.parts:
            found = False
            for d in part.run(expr, ctx):
                found = True
                yield d
            if found:
                return


@dataclass(frozen=True)
class Alt(Strategy):
    """The derivations of every part (explored by the search)."""

    parts: tuple[Strategy, ...]

    def run(self, expr: Expr, ctx: Context) -> Iterator[Derivation]:
        for part in self.parts:
            yield from part.run(expr, ctx)


@dataclass(frozen=True)
class Repeat(Strategy):
    """Apply ``part`` greedily until it no longer applies (possibly zero
    times). ``limit`` guards against rules that loop."""

    part: Strategy
    limit: int = 200

    def run(self, expr: Expr, ctx: Context) -> Iterator[Derivation]:
        acc = Derivation.identity(expr)
        for _ in range(self.limit):
            d = next(iter(self.part.run(acc.result, ctx)), None)
            if d is None or d.result == acc.result:
                yield acc
                return
            acc = acc.then(d)
        raise RuntimeError(f"Repeat exceeded {self.limit} applications (looping rules?)")


@dataclass(frozen=True)
class Attempt(Strategy):
    """``part`` if it applies, otherwise the empty derivation."""

    part: Strategy

    def run(self, expr: Expr, ctx: Context) -> Iterator[Derivation]:
        found = False
        for d in self.part.run(expr, ctx):
            found = True
            yield d
        if not found:
            yield Derivation.identity(expr)


@dataclass(frozen=True)
class Somewhere(Strategy):
    """Apply ``part`` at the first sub-expression where it applies, in
    ``"pre"`` order (outermost, then left to right) or ``"post"`` order
    (innermost first)."""

    part: Strategy
    order: str = "pre"

    def run(self, expr: Expr, ctx: Context) -> Iterator[Derivation]:
        for path, node in expr.walk(self.order):
            found = False
            for d in self.part.run(node, ctx):
                found = True
                steps = tuple(s.lifted(expr, path) for s in d.steps)
                yield Derivation(expr, expr.replace_at(path, d.result), steps, d.cost)
            if found:
                return


@dataclass(frozen=True)
class When(Strategy):
    """``part`` only if ``predicate(expr, ctx)`` holds."""

    predicate: Callable[[Expr, Context], bool]
    part: Strategy

    def run(self, expr: Expr, ctx: Context) -> Iterator[Derivation]:
        if self.predicate(expr, ctx):
            yield from self.part.run(expr, ctx)


@dataclass(frozen=True)
class Label(Strategy):
    """Group the steps of ``part`` under one titled, collapsible step."""

    message: str
    part: Strategy
    level: Level = Level.MAJOR

    def run(self, expr: Expr, ctx: Context) -> Iterator[Derivation]:
        for d in self.part.run(expr, ctx):
            if len(d.steps) <= 1:
                yield d  # a group of one step is just that step
                continue
            group = Step(
                rule_id=f"group.{self.message}",
                kind=StepKind.GROUP,
                level=self.level,
                title=Msg.of(f"{self.message}.title"),
                explanation=Msg.of(self.message),
                before=d.start,
                after=d.result,
                children=d.steps,
                cost=d.cost,
            )
            yield Derivation(d.start, d.result, (group,), d.cost)


# -- short constructors, as used in docs/05 ---------------------------------
def rule(r: RewriteRule | GoalRule | TransformRule) -> Strategy:
    """Apply ``r`` at the root."""
    return Apply(r)


def seq(*parts: Strategy) -> Strategy:
    """All parts in order."""
    return Seq(parts)


def first(*parts: Strategy) -> Strategy:
    """The first part that applies."""
    return First(parts)


def alt(*parts: Strategy) -> Strategy:
    """All parts, for the search to choose from."""
    return Alt(parts)


def first_rule(*rules: RewriteRule | GoalRule | TransformRule) -> Strategy:
    """The first rule that applies, at the root."""
    return First(tuple(Apply(r) for r in rules))


def repeat(part: Strategy, limit: int = 200) -> Strategy:
    """Greedy repetition."""
    return Repeat(part, limit)


def attempt(part: Strategy) -> Strategy:
    """Optional application."""
    return Attempt(part)


def somewhere(part: Strategy, order: str = "pre") -> Strategy:
    """Apply at the first matching sub-expression."""
    return Somewhere(part, order)


def when(predicate: Callable[[Expr, Context], bool], part: Strategy) -> Strategy:
    """Conditional application."""
    return When(predicate, part)


def label(message: str, part: Strategy, level: Level = Level.MAJOR) -> Strategy:
    """Group under a titled step."""
    return Label(message, part, level)
