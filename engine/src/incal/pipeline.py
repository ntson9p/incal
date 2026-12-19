"""``solve``: LaTeX in, Solution document out (docs/02 §2).

parse → route → steps → verify → compare with the oracle → present.

Status policy (docs/07 §1, docs/09 §1.2):

* ``full_steps``: the rules reach an answer, no step fails verification and
  the answer agrees with the oracle (when one is available).
* ``partial_steps``: the rules stop early; a named ``gap`` step closes the
  rest with the oracle's answer, and is verified like any other step.
* ``answer_only``: no usable steps (none apply, a step fails, or the steps
  disagree with the oracle); the oracle's answer, verified, is shown alone.
* ``unsolved`` / ``invalid_input``: no verified answer, or the input does
  not parse.
"""

from __future__ import annotations

import hashlib
import time
from collections.abc import Callable
from dataclasses import dataclass, field

from incal import engine_version
from incal.algebra.simplify import simplified, tidy
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Msg, Step, StepKind, Verification, VStatus
from incal.ir.build import sub
from incal.ir.nodes import At, Derivative, Eq, Expr, Frac, Neg, Sym
from incal.ir.normal import canonical_key
from incal.ir.subst import substitute
from incal.present.document import (
    collect_conditions,
    math_doc,
    steps_doc,
    verification_doc,
)
from incal.present.latex import to_latex
from incal.present.messages import Bundle, MessageError, load_bundle
from incal.present.schema import (
    SCHEMA_ID,
    AnswerDoc,
    AssumptionDoc,
    ProblemDoc,
    SolutionDoc,
    SolutionStatus,
    StepDoc,
    VerificationDoc,
)
from incal.present.text import to_text
from incal.router import Problem, RouteError, route
from incal.solvers.derivative import has_derivative, solve_derivative_partial
from incal.solvers.derivative.variants import solve_implicit, solve_line, solve_point
from incal.verify import equivalent, verify_derivation, verify_step, worst_status
from incal.verify.check import SymbolicCheck, algebraic_view

ORACLE_NAME = "SymPy"


@dataclass
class _Clock:
    """Per-phase wall-clock timings (reported only on request: they are not
    deterministic)."""

    phases: dict[str, float] = field(default_factory=dict)
    _t: float = field(default_factory=time.perf_counter)

    def lap(self, name: str) -> None:
        now = time.perf_counter()
        self.phases[name] = round((now - self._t) * 1000, 1)
        self._t = now


def solve(
    latex: str,
    task: str = "auto",
    locale: str = "en",
    *,
    timings: bool = False,
    use_oracle: bool = True,
) -> SolutionDoc:
    """Solve a problem given in LaTeX and return the Solution document."""
    from incal.parse import ParseError, parse_latex  # noqa: PLC0415 - parser loads lazily

    bundle = load_bundle(locale)
    clock = _Clock()
    try:
        parsed = parse_latex(latex)
    except ParseError as err:
        # The parser's message names the exact problem ("unknown command
        # \\foo"); it is English until a second locale needs keyed errors.
        return _failure(latex, task, "invalid_input", err.message)
    clock.lap("parse")
    assumptions = [
        AssumptionDoc(
            id=a.id,
            message_key=a.message_key,
            message=_localized(bundle, a.message_key, a.message_key, dict(a.params)),
            chosen=a.chosen,
        )
        for a in parsed.assumptions
    ]
    try:
        problem = route(parsed.expr, task)
    except RouteError as err:
        doc = _failure(latex, task, "unsolved", _localized(bundle, err.key, str(err)))
        doc["assumptions"] = assumptions
        return doc
    doc = _solve_problem(latex, problem, bundle, clock, use_oracle)
    doc["assumptions"] = assumptions + [
        AssumptionDoc(
            id=key, message_key=key, message=_localized(bundle, key, key), chosen=problem.task
        )
        for key in problem.notes
    ]
    if timings:
        doc["timings_ms"] = clock.phases
    return doc


def _solve_problem(
    source: str, problem: Problem, bundle: Bundle, clock: _Clock, use_oracle: bool
) -> SolutionDoc:
    ctx = Context(
        variable=problem.variable,
        locale=bundle.locale,
        notation=problem.notation,
        fallback=_oracle_gap if use_oracle else None,
    )
    derivation = _steps(problem, ctx)
    clock.lap("steps")

    oracle_answer = _oracle_answer(problem) if use_oracle else None
    symbolic = _symbolic_check() if use_oracle else None
    clock.lap("oracle")

    derivation = verify_derivation(derivation, symbolic)
    outcome = _decide(_goal_value(problem), derivation, oracle_answer, symbolic)
    clock.lap("verify")

    steps: list[StepDoc] = steps_doc(outcome.steps, bundle) if outcome.steps else []
    answer: AnswerDoc | None = None
    if outcome.answer is not None:
        shown = _labelled(problem, outcome.answer)
        alt = [] if outcome.alt is None else [math_doc(_labelled(problem, outcome.alt))]
        answer = AnswerDoc(latex=to_latex(shown), text=to_text(shown), alt_forms=alt)
    clock.lap("present")
    return SolutionDoc(
        schema=SCHEMA_ID,
        status=outcome.status,
        engine_version=engine_version(),
        problem=_problem_doc(source, problem),
        assumptions=[],
        answer=answer,
        conditions=collect_conditions(outcome.steps),
        verification=outcome.verification,
        steps=steps,
    )


@dataclass(frozen=True)
class _Outcome:
    status: SolutionStatus
    steps: tuple[Step, ...]
    answer: Expr | None
    alt: Expr | None
    verification: VerificationDoc


def _steps(problem: Problem, ctx: Context) -> Derivation:
    """The rules' derivation for the problem (possibly incomplete)."""
    goal = problem.goal
    if problem.kind == "point":
        return solve_point(goal, ctx)
    if problem.kind == "line" and problem.line is not None:
        return solve_line(problem.line, ctx) or Derivation.identity(goal)
    if problem.kind == "implicit" and problem.implicit is not None:
        return solve_implicit(problem.implicit, ctx) or Derivation.identity(goal)
    return solve_derivative_partial(goal, ctx)


def _goal_value(problem: Problem) -> Expr | None:
    """An expression the answer must equal, in terms the verifier can
    evaluate on its own (derivatives by numerical differentiation)."""
    if problem.kind == "line" and problem.line is not None:
        return problem.line.definition()
    if problem.kind == "implicit" and problem.implicit is not None:
        # dy/dx = -F_x / F_y for F(x, y) = lhs - rhs, y an independent symbol
        imp = problem.implicit
        f = algebraic_view(sub(imp.equation.lhs, imp.equation.rhs))
        y = algebraic_view(imp.y)
        assert isinstance(y, Sym)
        return Eq(imp.dydx(), Neg(Frac(Derivative(f, imp.x), Derivative(f, y))))
    return problem.goal


def _labelled(problem: Problem, answer: Expr) -> Expr:
    """``\\frac{dy}{dx} = …`` when the input was ``y = f(x)``."""
    return answer if problem.answer_lhs is None else Eq(problem.answer_lhs, answer)


def _finished(e: Expr) -> bool:
    """No derivative or evaluation left to work out."""
    return not has_derivative(e) and not any(isinstance(n, At) for _, n in e.walk())


def _decide(
    goal: Expr | None,
    d: Derivation,
    oracle_answer: Expr | None,
    symbolic: SymbolicCheck | None,
) -> _Outcome:
    step_status = worst_status(d.steps) if d.steps else None
    steps_ok = step_status is not None and step_status != VStatus.FAILED
    # A part closed by the oracle (a gap step inside a sub-problem) makes the
    # solution partial, however complete the rest is.
    gaps = any(s.kind == StepKind.GAP for top in d.steps for s in top.walk())
    status: SolutionStatus = "partial_steps" if gaps else "full_steps"
    gap_note = f"; gap closed by {ORACLE_NAME}" if gaps else ""

    if steps_ok and _finished(d.result):
        if oracle_answer is None and goal is not None:
            whole = equivalent(goal, d.result, symbolic)
            if whole.status != VStatus.FAILED:
                return _Outcome(
                    status,
                    d.steps,
                    d.result,
                    None,
                    _vdoc(_weakest(step_status, whole.status), f"steps; {whole.method}{gap_note}"),
                )
        elif oracle_answer is not None:
            agree = equivalent(d.result, oracle_answer, symbolic)
            if agree.status != VStatus.FAILED:
                shown = tidy(oracle_answer)
                alt = shown if to_latex(shown) != to_latex(d.result) else None
                return _Outcome(
                    status,
                    d.steps,
                    d.result,
                    alt,
                    _vdoc(
                        _weakest(step_status, agree.status),
                        f"steps; {ORACLE_NAME} agrees ({agree.method}){gap_note}",
                    ),
                )
        # Steps and oracle disagree: show no steps (docs/07 §1).

    if oracle_answer is not None:
        oracle_answer = simplified(oracle_answer)  # shown on its own: tidy it fully
    if steps_ok and oracle_answer is not None and not _finished(d.result):
        gap = verify_step(_gap_step(d.result, oracle_answer), symbolic)
        if gap.verification is not None and gap.verification.status != VStatus.FAILED:
            steps = (*d.steps, gap)
            return _Outcome(
                "partial_steps",
                steps,
                oracle_answer,
                None,
                _vdoc(worst_status(steps), "steps; gap closed by " + ORACLE_NAME),
            )

    if oracle_answer is not None and goal is not None:
        check = equivalent(goal, oracle_answer, symbolic)
        if check.status != VStatus.FAILED:
            return _Outcome(
                "answer_only",
                (),
                oracle_answer,
                None,
                _vdoc(check.status, f"{ORACLE_NAME} answer; {check.method}"),
            )
    return _Outcome("unsolved", (), None, None, _vdoc(VStatus.UNKNOWN, "no verified answer"))


GAP_COST = 10.0
"""A gap costs more than any rule, so the search prefers real steps."""


def _oracle_gap(expr: Expr, _ctx: Context) -> Derivation | None:
    """Close what the rules leave with the oracle, as one named gap step."""
    from incal import oracle  # noqa: PLC0415 - SymPy loads lazily

    try:
        answer = oracle.evaluate_task(expr)
    except (oracle.OracleError, TypeError, ValueError, NotImplementedError):
        return None
    if has_derivative(answer):
        return None
    answer = simplified(answer)
    return Derivation(expr, answer, (_gap_step(expr, answer),), GAP_COST)


def _gap_step(before: Expr, after: Expr) -> Step:
    return Step(
        rule_id="core.gap",
        kind=StepKind.GAP,
        level=Level.MAJOR,
        title=Msg.of("core-gap.title"),
        explanation=Msg.of("core-gap", {"engine": ORACLE_NAME}),
        before=before,
        after=after,
    )


_ORDER = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)


def _weakest(a: VStatus | None, b: VStatus) -> VStatus:
    if a is None:
        return b
    return min(a, b, key=_ORDER.index)


def _vdoc(status: VStatus, method: str) -> VerificationDoc:
    return verification_doc(Verification(status, method))


def _oracle_answer(problem: Problem) -> Expr | None:
    from incal import oracle  # noqa: PLC0415 - SymPy loads lazily

    goal = problem.goal
    try:
        if problem.kind == "line" and problem.line is not None:
            ln = problem.line
            return oracle.line(ln.f, ln.x, ln.a, ln.y, normal=ln.normal)
        if problem.kind == "implicit" and problem.implicit is not None:
            imp = problem.implicit
            y = Sym(imp.y.fn)
            frozen = substitute(imp.equation, {imp.y: y})
            assert isinstance(frozen, Eq)
            r = oracle.implicit_derivative(frozen, y, imp.x)
            return Eq(imp.dydx(), substitute(r, {y: imp.y}))
        if problem.kind == "point":
            value = oracle.evaluate_task(goal)
            return value if _finished(value) else None
        if isinstance(goal, Derivative):
            return oracle.differentiate(goal.expr, goal.var, goal.order)
    except (oracle.OracleError, TypeError, ValueError, NotImplementedError):
        return None
    return None


def _symbolic_check() -> Callable[[Expr, Expr], bool | None]:
    from incal import oracle  # noqa: PLC0415 - SymPy loads lazily

    return oracle.symbolic_equal


def problem_hash(task: str, goal: Expr | None, source: str) -> str:
    """A short stable id: of the understood problem, or of the raw input
    when it did not parse."""
    basis = f"{task}\n{canonical_key(goal)}" if goal is not None else f"raw\n{source}"
    return hashlib.sha256(basis.encode("utf-8")).hexdigest()[:16]


def _problem_doc(source: str, problem: Problem) -> ProblemDoc:
    shown = problem.shown if problem.shown is not None else problem.goal
    return ProblemDoc(
        input=source,
        latex=to_latex(shown),
        text=to_text(shown),
        task=problem.task,
        hash=problem_hash(problem.task, problem.goal, source),
    )


def _failure(source: str, task: str, status: SolutionStatus, error: str) -> SolutionDoc:
    return SolutionDoc(
        schema=SCHEMA_ID,
        status=status,
        engine_version=engine_version(),
        problem=ProblemDoc(
            input=source, latex="", text="", task=task, hash=problem_hash(task, None, source)
        ),
        assumptions=[],
        answer=None,
        conditions=[],
        verification=_vdoc(VStatus.UNKNOWN, "not solved"),
        steps=[],
        error=error,
    )


def _localized(
    bundle: Bundle, key: str, fallback: str, params: dict[str, str] | None = None
) -> str:
    try:
        return bundle.format(key, params or {}) if bundle.has(key) else fallback
    except MessageError:
        return fallback


__all__ = ["problem_hash", "solve"]
