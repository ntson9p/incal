"""The adapter contract of the oracle portfolio (docs/13 §3.2, ADR-0012).

Every answer engine (SymPy in process; FriCAS, Giac and Maxima as warm
subprocess pools) sits behind one :class:`Engine`. An engine answers a
:class:`Task` with a :class:`Candidate` in ``incal.ir`` (read from the
engine's output by our own grammar, never ``sympify``/``eval``), or with a
:class:`NoAnswer` that says why. Candidates are **never trusted**: the
portfolio verifies each one (:mod:`incal.verify`) before ranking them.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Literal, Protocol

from incal.ir.nodes import Expr, Sym

TaskId = Literal["integral.indefinite", "integral.definite", "limit"]
"""Integrals (Phase 2) and limits (Phase 3). Sums, equations, … are added
by later phases."""

TASK_IDS: tuple[TaskId, ...] = ("integral.indefinite", "integral.definite", "limit")

Side = Literal["+", "-"]
"""The side of a one-sided limit: from above (``+``) or from below (``-``)."""


@dataclass(frozen=True)
class Task:
    """What to compute.

    * ``integral.indefinite``: an antiderivative of ``expr`` in ``var``
      (without the constant of integration);
    * ``integral.definite``: the value of ``\\int_lower^upper expr\\,d(var)``;
      ``lower``/``upper`` may be ``Const(INF)``/``Const(NEG_INF)``;
    * ``limit``: the value of ``\\lim_{var \\to point} expr`` (a number,
      ``∞`` or ``-∞``), from the ``side`` ``"+"`` or ``"-"``, or from both
      sides for ``None``; ``point`` may be ``±∞`` (approached from inside:
      the side is then ignored).
    """

    id: TaskId
    expr: Expr
    var: Sym
    lower: Expr | None = None
    upper: Expr | None = None
    point: Expr | None = None
    side: Side | None = None

    def __post_init__(self) -> None:
        definite = self.id == "integral.definite"
        if definite != (self.lower is not None and self.upper is not None):
            raise ValueError("a definite integral task has both bounds; an indefinite one none")
        if (self.id == "limit") != (self.point is not None):
            raise ValueError("a limit task has a point; an integral task none")
        if self.side is not None and (self.id != "limit" or self.side not in ("+", "-")):
            raise ValueError("only a limit task has a side, '+' or '-'")


@dataclass(frozen=True)
class Case:
    """One of several answers an engine gave to the same problem, for some
    values of the parameters (ADR-0015)."""

    answer: Expr
    conditions: tuple[Expr, ...] = ()
    """The conditions under which the engine gave it (``a b > 0`` when
    Maxima was told that ``a b`` is positive), as IR relations; empty when
    the engine does not say (FriCAS). The portfolio verifies the answer
    where they hold, together with the conditions it derives from the
    answer itself."""


@dataclass(frozen=True)
class Candidate:
    """An answer from one engine, before verification."""

    engine: str
    answer: Expr
    """The answer in ``incal.ir``; ``Const(INF)``/``Const(NEG_INF)`` for a
    definite integral that diverges to ±∞ and for an infinite limit."""
    conditions: tuple[Expr, ...] = ()
    """Conditions the engine attached to ``answer`` (``a > 0``), as IR
    relations (see :attr:`Case.conditions`)."""
    seconds: float = 0.0
    raw: str = ""
    """The engine's output as received: kept for the log, never shown."""
    alternatives: tuple[Case, ...] = ()
    """Other answers the engine gave to the same problem, in its order,
    each with its own conditions (FriCAS: one antiderivative per case on
    the parameters, ``answer`` being the first; Maxima: one per answer to
    its questions about the parameters). The portfolio verifies every case
    when ``answer`` does not verify for all values of the parameters, and
    keeps the best."""

    @property
    def cases(self) -> tuple[Case, ...]:
        """``answer`` with its conditions, then the alternatives."""
        return (Case(self.answer, self.conditions), *self.alternatives)


NoAnswerReason = Literal[
    "unavailable",  # the engine is not installed or did not start
    "unsupported",  # the task or a function in it is outside the engine
    "unevaluated",  # the engine returned the problem unevaluated
    "divergent",  # no finite value: the integral diverges, or the limit is an unsigned ∞
    "no_limit",  # the engine says the limit does not exist (und, ind, undef, "failed")
    "sides_differ",  # the engine says the one-sided limits differ (FriCAS)
    "timeout",
    "error",  # the engine reported an error or crashed
    "unreadable",  # output our reader grammar does not accept
]


@dataclass(frozen=True)
class NoAnswer:
    """No usable answer from one engine, and why."""

    engine: str
    reason: NoAnswerReason
    detail: str = ""
    seconds: float = 0.0
    raw: str = ""


class Engine(Protocol):
    """One answer engine behind an adapter."""

    @property
    def name(self) -> str:
        """Short lowercase name: ``sympy``, ``fricas``, ``giac``, ``maxima``."""
        ...

    def version(self) -> str | None:
        """The engine's version (recorded in every solution), or ``None``
        when it is not installed."""
        ...

    def capabilities(self) -> frozenset[TaskId]:
        """The tasks this engine is asked."""
        ...

    def solve(self, task: Task, seconds: float) -> Candidate | NoAnswer:
        """Answer ``task`` within ``seconds`` of wall-clock time. Never
        raises for engine problems: they become a :class:`NoAnswer`."""
        ...

    def close(self) -> None:
        """Stop any processes the engine keeps."""
        ...


__all__ = [
    "TASK_IDS",
    "Candidate",
    "Case",
    "Engine",
    "NoAnswer",
    "NoAnswerReason",
    "Side",
    "Task",
    "TaskId",
]
