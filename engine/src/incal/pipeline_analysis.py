"""The pipeline for function analysis, optimization, applications of
integrals and identity proofs (ADR-0018): a problem the router gives with a
:class:`~incal.router.problem.Function` or a
:class:`~incal.router.problem.Region`, to a Solution document.

The tasks of P4.9b: ``domain``, ``intercepts``, ``parity`` and ``period``.
Each solver writes steps; :func:`incal.verify.analysis.verify_analysis`
checks them, and the answer is checked on its own by the certificate of
its claims (the domain by its conditions and test points). An answer is
given only when that check passes; a task without its solver yet is
answered ``unsolved`` with ``analysis-not-yet``.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from typing import TYPE_CHECKING, Final

from incal import engine_version
from incal.algebra.values import evaluate
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Step, Verification, VStatus
from incal.ir.nodes import (
    EMPTY_SET,
    INTEGERS,
    Apply,
    Claim,
    Domain,
    Eq,
    Expr,
    FiniteSet,
    In,
    Int,
    Meta,
    Or,
    Tuple,
)
from incal.present.document import math_doc, steps_doc
from incal.present.latex import to_latex
from incal.present.schema import SCHEMA_ID, AnswerDoc, MathDoc, SolutionDoc
from incal.present.text import to_text
from incal.solvers.analysis import AnalysisError, solve_domain, solve_parity, solve_period
from incal.solvers.analysis.common import fact
from incal.solvers.equation import solve_equation
from incal.solvers.inequality import inequality_form, is_set_answer
from incal.verify import equivalent
from incal.verify.analysis import (
    NO_FACTS,
    Definition,
    Fact,
    Facts,
    answer_check,
    domain_check,
    in_domain,
    interval_items,
    verify_analysis,
)
from incal.verify.check import verify_derivation, worst_status
from incal.verify.relations import holds_at

if TYPE_CHECKING:
    from incal.present.messages import Bundle
    from incal.router import Problem
    from incal.verify.check import SymbolicCheck

KINDS: Final = ("analysis", "optimization", "application", "identity")
"""The problem kinds of ADR-0018."""

Compare = Callable[[Expr, Expr, tuple[Expr, ...]], Verification]


@dataclass(frozen=True)
class _Found:
    """What a task's solver found: the status, steps, answer and the
    verification of the whole."""

    status: str
    steps: tuple[Step, ...]
    answer: Expr | None
    verification: Verification


def solve_analysis_problem(
    source: str, problem: Problem, bundle: Bundle, use_oracle: bool = True
) -> SolutionDoc:
    """The Solution document of an ADR-0018 problem."""
    from incal.pipeline import _symbolic_check  # noqa: PLC0415 - imports this module

    fn = problem.function
    task = problem.task
    if fn is None or task not in SOLVERS:
        return _unsolved(source, problem, bundle, "analysis-not-yet")
    d = Definition(fn.name, fn.variables, fn.body, fn.interval)
    ctx = Context(variable=d.x, locale=bundle.locale)
    symbolic = _symbolic_check() if use_oracle else None

    def compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
        return equivalent(a, b, symbolic, where)

    try:
        found = SOLVERS[task](d, ctx, symbolic, compare, use_oracle)
    except AnalysisError as err:
        return _unsolved(source, problem, bundle, err.key)
    if found.answer is None or found.status == "unsolved":
        return _unsolved(source, problem, bundle, "analysis-unverified")
    return _document(source, problem, bundle, d, found)


# -- the tasks -----------------------------------------------------------------------
def _decided(
    d: Definition,
    derivation: Derivation,
    check: Callable[[Expr, tuple[Step, ...]], Verification],
    symbolic: SymbolicCheck | None,
    facts: Facts = NO_FACTS,
) -> _Found:
    """``full_steps`` when no step fails and the answer check passes."""
    verified = verify_analysis(derivation, d, symbolic, facts)
    step_status = worst_status(verified.steps) if verified.steps else VStatus.PASSED
    answer = verified.result
    found = check(answer, verified.steps)
    if step_status is VStatus.FAILED or found.status in (VStatus.FAILED, VStatus.UNKNOWN):
        return _Found("unsolved", (), None, found)
    status = min(step_status, found.status, key=_ORDER.index)
    return _Found(
        "full_steps", verified.steps, answer, Verification(status, f"steps; {found.method}")
    )


_ORDER = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)


def _domain(
    d: Definition, ctx: Context, symbolic: SymbolicCheck | None, compare: Compare, _oracle: bool
) -> _Found:
    return _decided(
        d, solve_domain(d, ctx), lambda a, steps: domain_check(a, d, compare, steps), symbolic
    )


def _parity(
    d: Definition, ctx: Context, symbolic: SymbolicCheck | None, compare: Compare, _oracle: bool
) -> _Found:
    return _decided(
        d, solve_parity(d, ctx), lambda a, _steps: answer_check(a, d, compare), symbolic
    )


def _period(
    d: Definition, ctx: Context, symbolic: SymbolicCheck | None, compare: Compare, _oracle: bool
) -> _Found:
    return _decided(
        d, solve_period(d, ctx), lambda a, _steps: answer_check(a, d, compare), symbolic
    )


def _intercepts(
    d: Definition,
    ctx: Context,
    symbolic: SymbolicCheck | None,
    compare: Compare,
    use_oracle: bool,
) -> _Found:
    """The x-intercepts are the solutions of ``f(x) = 0`` (the equation
    pipeline: steps, else SymPy's solutions alone); the y-intercept is
    ``(0, f(0))`` when 0 is in the domain."""
    from incal.pipeline import _decide_equation  # noqa: PLC0415 - imports this module

    x = d.x
    goal = Eq(d.body, Int(0))
    first = fact(
        "fn.x-intercept-equation",
        "fn-x-intercept-equation",
        d.equation,
        goal,
        {"f": d.call, "equation": goal},
    )
    solved = solve_equation(goal, x, ctx)
    derivation = None if solved is None else verify_derivation(solved, symbolic, unknown=x)
    outcome = _decide_equation(goal, x, derivation, compare, use_oracle)
    if outcome.answer is None or outcome.status == "unsolved":
        raise AnalysisError("intercepts-unsolved", "the equation f(x) = 0 is not solved")
    statement = outcome.answer
    steps: list[Step] = [first, *outcome.steps]
    if d.interval is not None:
        statement = _in_interval(d, statement, steps)
    values = _solutions(statement, x)
    points = tuple(Tuple((v, Int(0))) for v in values)
    x_claim = Claim("x_intercepts", points)
    steps.append(
        fact(
            "fn.x-intercepts",
            "fn-x-intercepts" if points else "fn-x-intercepts-none",
            statement,
            x_claim,
            {"solutions": statement},
        )
    )
    steps.extend(_y_steps(d, ctx))
    y_claim = steps[-1].after
    answer = Tuple((x_claim, y_claim), Meta(hints=("parts",)))
    derivation_all = Derivation(d.equation, answer, tuple(steps), float(len(steps)))
    solved_by = Verification(
        VStatus(outcome.verification["status"]), outcome.verification["method"]
    )
    facts: Facts = {goal: Fact(outcome.answer, solved_by)}
    found = _decided(
        d, derivation_all, lambda a, _steps: answer_check(a, d, compare, facts), symbolic, facts
    )
    if found.status == "full_steps" and outcome.status == "answer_only":
        # SymPy's solutions of f(x) = 0 have no steps to show
        return _Found("answer_only", (), found.answer, found.verification)
    return found


def _solutions(statement: Expr, x: Expr) -> tuple[Expr, ...]:
    """The values of ``x = a or …`` (families too), none for ``x \\in ∅``."""
    items = statement.items if isinstance(statement, Or) else (statement,)
    values: list[Expr] = []
    for item in items:
        if isinstance(item, In) and item.element == x and item.set == EMPTY_SET:
            continue
        if isinstance(item, In) and item.element == x and isinstance(item.set, FiniteSet):
            values.extend(item.set.items)
            continue
        if not (isinstance(item, Eq) and item.lhs == x):
            raise AnalysisError("intercepts-unsolved", "the solutions are not written as x = a")
        values.append(item.rhs)
    return tuple(values)


def _in_interval(d: Definition, statement: Expr, steps: list[Step]) -> Expr:
    """The solutions that lie in the interval (exactly decided)."""
    x = d.x
    values = _solutions(statement, x)
    if any(s.domain is Domain.INTEGER for v in values for s in v.free_symbols()):
        raise AnalysisError("intercepts-interval-family", "a family of solutions in an interval")
    kept: list[Expr] = []
    for v in values:
        truths = [holds_at(c, x, v) for c in interval_items(d.interval)]
        if None in truths:
            raise AnalysisError("intercepts-unsolved", "cannot tell whether a solution is inside")
        if all(truths):
            kept.append(v)
    if len(kept) == len(values):
        return statement
    after: Expr = (
        In(x, EMPTY_SET)
        if not kept
        else (Eq(x, kept[0]) if len(kept) == 1 else Or(tuple(Eq(x, v) for v in kept)))
    )
    assert d.interval is not None
    steps.append(
        fact(
            "fn.in-interval",
            "fn-x-intercepts-interval",
            statement,
            after,
            {"interval": d.interval},
            level=Level.MINOR,
        )
    )
    return after


def _y_steps(d: Definition, ctx: Context) -> list[Step]:
    """``f(0)``, simplified, and the y-intercept (none when 0 is not in the
    domain)."""
    call = Apply(d.name, (Int(0),))
    inside = in_domain(d, Int(0))
    if inside is None:
        raise AnalysisError("intercepts-unsolved", "cannot tell whether 0 is in the domain")
    if not inside:
        return [
            fact(
                "fn.y-intercept",
                "fn-y-intercept-none",
                call,
                Claim("y_intercept", ()),
                {"f": d.call},
            )
        ]
    written = d.at(Int(0))
    steps = [
        fact("fn.evaluate", "fn-y-intercept-substitute", call, written, {"call": call}),
    ]
    found = next(iter(evaluate.run(written, ctx)), None)
    value = written
    if found is not None and found.steps:
        steps.extend(found.steps)
        value = found.result
    point = Tuple((Int(0), value))
    steps.append(
        fact(
            "fn.y-intercept",
            "fn-y-intercept",
            value,
            Claim("y_intercept", (point,)),
            {"point": point},
        )
    )
    return steps


SOLVERS: Final[
    dict[str, Callable[[Definition, Context, SymbolicCheck | None, Compare, bool], _Found]]
] = {
    "domain": _domain,
    "intercepts": _intercepts,
    "parity": _parity,
    "period": _period,
}
"""The tasks of ADR-0018 that have a solver."""


# -- the document --------------------------------------------------------------------
def _document(
    source: str, problem: Problem, bundle: Bundle, d: Definition, found: _Found
) -> SolutionDoc:
    from incal.pipeline import _problem_doc, _vdoc  # noqa: PLC0415 - imports this module

    assert found.answer is not None
    answer = found.answer
    alt: list[MathDoc] = []
    if problem.task == "domain" and is_set_answer(answer, d.x):
        written = inequality_form(answer, d.x)
        if written is not None and written != answer:
            alt.append(math_doc(written))
    integers = [s for s in answer.free_symbols() if s.domain is Domain.INTEGER]
    return SolutionDoc(
        schema=SCHEMA_ID,
        status=found.status,  # type: ignore[typeddict-item]
        engine_version=engine_version(),
        problem=_problem_doc(source, problem),
        assumptions=[],
        answer=AnswerDoc(latex=to_latex(answer), text=to_text(answer), alt_forms=alt),
        conditions=[math_doc(In(k, INTEGERS)) for k in integers],
        verification=_vdoc(found.verification.status, found.verification.method),
        steps=steps_doc(found.steps, bundle) if found.steps else [],
    )


def _unsolved(source: str, problem: Problem, bundle: Bundle, key: str) -> SolutionDoc:
    from incal.pipeline import _localized, _problem_doc, _vdoc  # noqa: PLC0415 - imports this module

    return SolutionDoc(
        schema=SCHEMA_ID,
        status="unsolved",
        engine_version=engine_version(),
        problem=_problem_doc(source, problem),
        assumptions=[],
        answer=None,
        conditions=[],
        verification=_vdoc(VStatus.UNKNOWN, "not solved"),
        steps=[],
        error=_localized(bundle, key, key),
        error_key=key,
    )
