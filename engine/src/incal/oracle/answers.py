"""Integral and limit answers for the pipeline from the oracle portfolio
(docs/13 §3, ADR-0012).

The pipeline asks here when its rules leave an integral open: a gap inside
a derivation, or a whole problem it can only answer; and for the value of
every limit (to compare the limit layer's steps with, or to show alone).
Every installed engine (FriCAS, Giac, Maxima, SymPy) may be asked; the
portfolio verifies each candidate and ranks the verified ones
(:mod:`incal.oracle.engines.portfolio`). The pipeline still checks the
chosen answer itself before showing it.

``complete=True`` waits for every engine (the corpus and the CI determinism
gate use it); otherwise the portfolio's stop rule ends the run as soon as
the highest-priority engine that can still answer has a verified answer.
For limits that engine is SymPy: when its value passes the numeric check,
no other engine is started.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING

from incal.ir.nodes import Const, ConstKind, Expr, Sym
from incal.oracle.engine import Side, Task

if TYPE_CHECKING:
    from incal.oracle.engines.portfolio import PortfolioResult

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
    agreed: tuple[str, ...] = ()
    """Display names of the other engines whose value agrees, when a
    limit's value was accepted because engines agree (the numeric check
    could not decide it); empty otherwise."""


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


def limit(
    expr: Expr, var: Sym, point: Expr, side: str | None = None, *, complete: bool = False
) -> OracleAnswer | None:
    """The verified value of ``\\lim_{var \\to point} expr`` from the
    ``side`` ``"+"`` or ``"-"`` (both sides for ``None``; towards ``±∞``
    from inside): a number, ``∞`` or ``-∞``. ``None`` when no value is
    verified: the engines say there is no limit (that is not a value), or
    none of their values passes the numeric check and no two of them
    agree where it cannot decide."""
    return limit_verdict(expr, var, point, side, complete=complete).answer


@dataclass(frozen=True)
class LimitVerdict:
    """What the portfolio found for a limit: the verified value, or none
    and the engines that say the limit does not exist."""

    answer: OracleAnswer | None
    no_limit: tuple[str, ...] = ()
    """Display names, in priority order, of the engines that say there is
    no limit (reason ``no_limit`` or ``sides_differ``: SymPy's
    :class:`~incal.oracle.errors.NoLimitError`, Giac's ``undef``, Maxima's
    ``und``, FriCAS's ``"failed"``, …) when no value is verified. A claim,
    not a value: the pipeline lets SymPy's confirm steps that find no
    limit."""


def limit_verdict(
    expr: Expr, var: Sym, point: Expr, side: str | None = None, *, complete: bool = False
) -> LimitVerdict:
    """:func:`limit`, with the engines' "no limit" claims when there is no
    value (one portfolio run)."""
    from incal.oracle.engines import portfolio  # noqa: PLC0415 - engines start lazily

    result = portfolio.solve(limit_task(expr, var, point, side), complete=complete)
    answer = _answer(result)
    if answer is not None:
        return LimitVerdict(answer)
    claims = tuple(
        display_name(o.engine)
        for o in result.no_answers
        if o.reason in ("no_limit", "sides_differ")
    )
    return LimitVerdict(None, claims)


def limit_task(expr: Expr, var: Sym, point: Expr, side: str | None = None) -> Task:
    """The portfolio task of a limit (``side`` is ``"+"``, ``"-"`` or
    ``None``; anything else raises ``ValueError``)."""
    return Task("limit", expr, var, point=point, side=_side(side))


def _side(side: str | None) -> Side | None:
    if side is None:
        return None
    if side == "+":
        return "+"
    if side == "-":
        return "-"
    raise ValueError("a limit's side is '+', '-' or None")


def _ask(task: Task, complete: bool) -> OracleAnswer | None:
    from incal.oracle.engines import portfolio  # noqa: PLC0415 - engines start lazily

    return _answer(portfolio.solve(task, complete=complete))


def _answer(result: PortfolioResult) -> OracleAnswer | None:
    task = result.task
    if result.chosen is None:
        return None
    engines = tuple(display_name(e) for e in result.engines_answered)
    value = result.chosen.answer
    divergent = result.divergent or (
        task.id == "integral.definite"
        and isinstance(value, Const)
        and value.kind in (ConstKind.INF, ConstKind.NEG_INF)
    )
    engine = display_name(result.chosen.engine)
    agreed = tuple(display_name(e) for e in result.chosen.agreed)
    return OracleAnswer(value, engine, engines, divergent, result.chosen.conditions, agreed)


__all__ = [
    "DISPLAY_NAMES",
    "LimitVerdict",
    "OracleAnswer",
    "antiderivative",
    "definite_integral",
    "display_name",
    "limit",
    "limit_task",
    "limit_verdict",
]
