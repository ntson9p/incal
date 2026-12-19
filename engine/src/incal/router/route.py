"""Decide what the problem is (docs/02 §3, docs/04 §5).

Phase 0 knows one task: ``differentiate``. With ``task="auto"`` a top-level
``Derivative`` is differentiated; with ``task="differentiate"`` a plain
expression is differentiated with respect to its variable.
"""

from __future__ import annotations

from dataclasses import dataclass

from incal.ir.nodes import Derivative, Expr, Sym

TASKS = ("auto", "differentiate")
"""Task names the API accepts."""


class RouteError(ValueError):
    """The problem or the task is not supported; ``key`` is a message id."""

    def __init__(self, key: str, message: str) -> None:
        super().__init__(message)
        self.key = key


@dataclass(frozen=True)
class Problem:
    """A routed problem: what to compute, as an IR goal."""

    task: str
    goal: Expr
    variable: Sym | None
    notation: tuple[str, ...] = ()
    """Print hints for derivatives the rules create (``("partial",)``)."""


def route(expr: Expr, task: str = "auto") -> Problem:
    """The problem to solve for ``expr`` and the requested ``task``."""
    if task not in TASKS:
        raise RouteError("route-unknown-task", f"unknown task {task!r}")
    if isinstance(expr, Derivative):
        notation = ("partial",) if "partial" in expr.hints() else ()
        return Problem("differentiate", expr, expr.var, notation)
    if task == "differentiate":
        var = choose_variable(expr)
        return Problem("differentiate", Derivative(expr, var), var)
    raise RouteError(
        "route-unsupported",
        "only derivatives are supported so far; write d/dx(...) or pass task=differentiate",
    )


def choose_variable(expr: Expr) -> Sym:
    """The variable to differentiate by: ``x`` if present, else the only
    free symbol; a constant is differentiated by ``x``."""
    free = expr.free_symbols()
    for s in free:
        if s.name == "x":
            return s
    if len(free) == 1:
        return free[0]
    if not free:
        return Sym("x")
    names = ", ".join(s.name for s in free)
    raise RouteError("route-ambiguous-variable", f"which variable? the expression has {names}")
