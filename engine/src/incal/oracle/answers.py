"""Integral answers for the pipeline from the oracle portfolio (docs/13 §3,
ADR-0012).

The pipeline asks here when its rules leave an integral open: a gap inside
a derivation, or a whole problem it can only answer. Every installed engine
(FriCAS, Giac, Maxima, SymPy) is asked; the portfolio verifies each
candidate and ranks the verified ones (:mod:`incal.oracle.engines.portfolio`).
The pipeline still checks the chosen answer itself before showing it.

``complete=True`` waits for every engine (the corpus and the CI determinism
gate use it); otherwise the portfolio's stop rule ends the run as soon as
the highest-priority engine that can still answer has a verified answer.
"""

from __future__ import annotations

from dataclasses import dataclass

from incal.ir.nodes import Const, ConstKind, Expr, Sym
from incal.oracle.engine import Task

DISPLAY_NAMES = {
    "fricas": "FriCAS",
    "giac": "Giac",
    "maxima": "Maxima",
    "rubi": "Rubi",
    "sympy": "SymPy",
}


def display_name(engine: str) -> str:
    """The name an engine has in solutions (``giac`` → ``Giac``)."""
    return DISPLAY_NAMES.get(engine, engine)


@dataclass(frozen=True)
class OracleAnswer:
    """A verified answer from the portfolio."""

    value: Expr
    engine: str
    """Display name of the engine whose answer was chosen."""
    engines: tuple[str, ...] = ()
    """Display names of the engines whose answers were considered."""
    divergent: bool = False
    """A definite integral found divergent; ``value`` is ``±∞``."""
    conditions: tuple[Expr, ...] = ()
    """Conditions on the parameters under which the answer was verified
    (``a b > 0``); the answer is shown with them."""


def antiderivative(expr: Expr, var: Sym, *, complete: bool = False) -> OracleAnswer | None:
    """A verified antiderivative of ``expr`` (without a constant), or
    ``None`` when no engine gives one."""
    return _ask(Task("integral.indefinite", expr, var), complete)


def definite_integral(
    expr: Expr, var: Sym, lower: Expr, upper: Expr, *, complete: bool = False
) -> OracleAnswer | None:
    """The verified value of ``\\int_lower^upper expr\\,d(var)``; ``±∞``
    when it diverges to it; ``None`` when there is no verified value (or
    the integral diverges without a sign)."""
    return _ask(Task("integral.definite", expr, var, lower, upper), complete)


def _ask(task: Task, complete: bool) -> OracleAnswer | None:
    from incal.oracle.engines import portfolio  # noqa: PLC0415 - engines start lazily

    result = portfolio.solve(task, complete=complete)
    if result.chosen is None:
        return None
    engines = tuple(display_name(e) for e in result.engines_answered)
    value = result.chosen.answer
    divergent = result.divergent or (
        isinstance(value, Const) and value.kind in (ConstKind.INF, ConstKind.NEG_INF)
    )
    engine = display_name(result.chosen.engine)
    return OracleAnswer(value, engine, engines, divergent, result.chosen.conditions)


__all__ = [
    "DISPLAY_NAMES",
    "OracleAnswer",
    "antiderivative",
    "definite_integral",
    "display_name",
]
