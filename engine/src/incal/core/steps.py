"""The step tree: the data model of a solution (docs/05 §5).

Every step, whatever its kind, states ``before ≡ after`` on the step's
domain; that is what the verifier checks. Steps hold IR; rendering (LaTeX,
localized text, ids such as ``s1.2``) is the presenter's job.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field, replace
from enum import StrEnum

from incal.ir.nodes import Expr, Path

Param = Expr | str | int
"""A message parameter: math (rendered as LaTeX) or a plain word/number."""


class StepKind(StrEnum):
    """What a step represents."""

    REWRITE = "rewrite"  # one rewrite rule applied at one place
    GOAL = "goal"  # a goal rule: problem split into sub-problems and recombined
    SUBPROBLEM = "subproblem"  # the solution of one sub-goal of a goal rule
    GROUP = "group"  # a labelled group of steps (strategy ``label``)
    GAP = "gap"  # done by an algorithm without human steps (named, never hidden)
    INFO = "info"  # a statement that changes nothing (e.g. "rewrite in terms of …")
    CHECK = "check"  # a side derivation that checks its parent's result (docs/13 §3.7)


class Level(StrEnum):
    """Default display depth."""

    MAJOR = "major"
    MINOR = "minor"
    TRIVIAL = "trivial"


class VStatus(StrEnum):
    """Verification status of a step (docs/07 §1.3)."""

    PASSED = "passed"  # exact (rational sampling) or symbolic proof
    NUMERIC = "numeric"  # high-precision numeric agreement only
    UNKNOWN = "unknown"  # could not be checked
    FAILED = "failed"


@dataclass(frozen=True, slots=True)
class Msg:
    """A localizable text: a Fluent message id (optionally ``id.attribute``)
    plus parameters."""

    key: str
    params: tuple[tuple[str, Param], ...] = ()

    @staticmethod
    def of(key: str, params: Mapping[str, Param] | None = None) -> Msg:
        """Build a message, sorting parameters by name (deterministic)."""
        return Msg(key, tuple(sorted((params or {}).items())))


@dataclass(frozen=True, slots=True)
class Verification:
    """Result of checking one step."""

    status: VStatus
    method: str


@dataclass(frozen=True, slots=True)
class Step:
    """One step of a derivation."""

    rule_id: str
    kind: StepKind
    level: Level
    title: Msg
    before: Expr
    after: Expr
    explanation: Msg | None = None
    focus_before: tuple[Path, ...] = ()
    focus_after: tuple[Path, ...] = ()
    bindings: tuple[tuple[str, Expr], ...] = ()
    conditions_added: tuple[Expr, ...] = ()
    children: tuple[Step, ...] = ()
    method_note: str | None = None
    cost: float = 0.0
    verification: Verification | None = field(default=None)

    def with_verification(self, v: Verification) -> Step:
        """Copy with a verification result attached."""
        return replace(self, verification=v)

    def lifted(self, root: Expr, path: Path) -> Step:
        """This step seen inside ``root`` at ``path``: ``before``/``after``
        become whole trees and focus paths are prefixed. Children stay local
        (they are sub-solutions of the local problem)."""
        if not path:
            return self
        return replace(
            self,
            before=root.replace_at(path, self.before),
            after=root.replace_at(path, self.after),
            focus_before=tuple((*path, *p) for p in self.focus_before) or (path,),
            focus_after=tuple((*path, *p) for p in self.focus_after) or (path,),
        )

    def walk(self) -> list[Step]:
        """This step and all descendants, depth first."""
        out = [self]
        for c in self.children:
            out.extend(c.walk())
        return out

    def walk_solution(self) -> list[Step]:
        """Like :meth:`walk`, without check derivations: their steps are
        side computations, so the conditions they state and their
        verification are not the solution's."""
        out = [self]
        for c in self.children:
            if c.kind is not StepKind.CHECK:
                out.extend(c.walk_solution())
        return out


@dataclass(frozen=True, slots=True)
class Derivation:
    """A sequence of steps from a start expression to ``result``."""

    start: Expr
    result: Expr
    steps: tuple[Step, ...] = ()
    cost: float = 0.0

    def then(self, other: Derivation) -> Derivation:
        """Concatenate with a derivation that starts at this one's result."""
        if other.start != self.result:
            raise ValueError("derivations do not connect")
        return Derivation(
            self.start, other.result, self.steps + other.steps, self.cost + other.cost
        )

    @staticmethod
    def identity(expr: Expr) -> Derivation:
        """The empty derivation."""
        return Derivation(expr, expr)

    def rule_ids(self) -> tuple[str, ...]:
        """Rule ids of all steps, depth first (used for deterministic ties)."""
        return tuple(s.rule_id for top in self.steps for s in top.walk())
