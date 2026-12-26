"""``solve``: LaTeX in, Solution document out (docs/02 §2).

parse → route → steps → verify → compare with the oracle → present.

Status policy (docs/07 §1, docs/09 §1.2):

* ``full_steps``: the rules reach an answer, no step fails verification and
  the answer agrees with the oracle (when one is available).
* ``partial_steps``: the rules stop early; a named ``gap`` step closes the
  rest with the oracle's answer, and is verified like any other step.

Integrals and limits ask the oracle portfolio (:mod:`incal.oracle.answers`:
FriCAS, Giac, Maxima and SymPy, each answer verified and ranked); every
other task asks SymPy. A solution names the engine whose answer it uses. A
limit's value is checked against the limit evaluated numerically
(:mod:`incal.verify.evaluate`), never against SymPy's own evaluation of
it: SymPy's value when it passes that check, else Giac's, Maxima's or
FriCAS's; where the check cannot decide, a value that two engines agree on
(named in the verification note). SymPy's "no limit" confirms steps that
find none.
* ``answer_only``: no usable steps (none apply, a step fails, or the steps
  disagree with the oracle); the oracle's answer, verified, is shown alone:
  an antiderivative as one gap step with its check derivation under it
  (differentiate the answer, arrive at the integrand: level L1, docs/13
  §3.7).
* ``unsolved`` / ``invalid_input``: no verified answer, or the input does
  not parse.
"""

from __future__ import annotations

import hashlib
import time
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field, replace

from incal import engine_version
from incal.algebra.simplify import simplified, simplify, tidy
from incal.algebra.values import evaluate, tidy_surds
from incal.core.rules import Context
from incal.core.search import best
from incal.core.steps import Derivation, Level, Msg, Step, StepKind, Verification, VStatus
from incal.core.work import metered
from incal.ir.build import add, mul, sub, system_answer, unknowns_of
from incal.ir.nodes import (
    EMPTY_SET,
    INTEGERS,
    REALS,
    Add,
    And,
    Apply,
    Approx,
    At,
    Bounds,
    Derivative,
    Domain,
    Eq,
    Expr,
    FiniteSet,
    Frac,
    Gt,
    In,
    Int,
    Integral,
    Interval,
    Limit,
    Lt,
    Ne,
    Neg,
    Or,
    Rat,
    Root,
    Sym,
    Tuple,
    Union,
)
from incal.ir.normal import canonical_key
from incal.ir.subst import substitute
from incal.pipeline_analysis import KINDS as ANALYSIS_KINDS
from incal.pipeline_analysis import solve_analysis_problem, unsolved
from incal.pipeline_fourier import KINDS as FOURIER_KINDS
from incal.pipeline_fourier import solve_fourier_problem
from incal.pipeline_generating import solve_generating_problem
from incal.pipeline_ode import KINDS as ODE_KINDS
from incal.pipeline_ode import solve_ode_problem
from incal.pipeline_ode_tables import KINDS as ODE_TABLE_KINDS
from incal.pipeline_ode_tables import solve_ode_table_problem
from incal.pipeline_recurrence import KINDS as RECURRENCE_KINDS
from incal.pipeline_recurrence import solve_recurrence_problem
from incal.pipeline_series import KINDS as SERIES_KINDS
from incal.pipeline_series import solve_series_problem
from incal.pipeline_transforms import KINDS as TRANSFORM_KINDS
from incal.pipeline_transforms import solve_transform_problem
from incal.pipeline_undefined import Refusal, answer_refusal, refusal
from incal.pipeline_z_recurrences import is_for_z_transform, solve_with_z_transform
from incal.present.document import (
    collect_conditions,
    math_doc,
    steps_doc,
    verification_doc,
)
from incal.present.latex import to_latex
from incal.present.messages import Bundle, MathValue, MessageError, Value, load_bundle
from incal.present.schema import (
    SCHEMA_ID,
    AnswerDoc,
    AssumptionDoc,
    MathDoc,
    ProblemDoc,
    SolutionDoc,
    SolutionStatus,
    StepDoc,
    VerificationDoc,
)
from incal.present.text import to_text
from incal.router import Problem, RouteError, route
from incal.solvers.check import antiderivative_check
from incal.solvers.derivative import has_derivative, solve_derivative_partial
from incal.solvers.derivative.variants import solve_implicit, solve_line, solve_point
from incal.solvers.equation import solve_equation
from incal.solvers.equation.literal import negated
from incal.solvers.given import where_given
from incal.solvers.inequality import inequality_form, is_set_answer, solve_inequality
from incal.solvers.inequality.forms import is_number
from incal.solvers.integral import integrate_partial, realify
from incal.solvers.integral.definite import solve_definite
from incal.solvers.integral.improper import is_divergent
from incal.solvers.iteration import MethodError, solve_method
from incal.solvers.limit import solve_limit
from incal.solvers.system import solve_system
from incal.verify import (
    equivalent,
    equivalent_up_to_constant,
    verify_derivation,
    verify_step,
    worst_status,
)
from incal.verify.check import SymbolicCheck, algebraic_view, derivation_conditions
from incal.verify.given import in_new_letters, is_settled
from incal.verify.limits import NO_LIMIT, is_no_limit
from incal.verify.numeric import numeric_certificate
from incal.verify.real_values import undefined_part
from incal.verify.relations import (
    difference,
    domain_conditions,
    finite_values,
    holds_at,
    same_solutions,
    solution_families,
)
from incal.verify.signs import number_sign
from incal.verify.systems import same_system_solutions, system_points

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
    complete: bool = False,
) -> SolutionDoc:
    """Solve a problem given in LaTeX and return the Solution document.

    With ``complete`` the oracle portfolio waits for every engine instead of
    stopping at the first verified answer of the top-priority engine: the
    corpus uses it, so that answers do not depend on timing."""
    from incal.parse import ParseError, parse_latex  # noqa: PLC0415 - parser loads lazily

    bundle = load_bundle(locale)
    clock = _Clock()
    try:
        parsed = parse_latex(latex, task=task)
    except ParseError as err:
        clock.lap("parse")
        # The parser's message names the exact problem ("unknown command
        # \\foo"); it is English until a second locale needs keyed errors.
        doc = _failure(latex, task, "invalid_input", err.message, err.key)
        return _measured(doc, clock, 0) if timings else doc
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
        doc = _failure(latex, task, "unsolved", _localized(bundle, err.key, str(err)), err.key)
        doc["assumptions"] = assumptions
        return _measured(doc, clock, 0) if timings else doc
    try:
        with metered() as meter:
            missing = refusal(parsed.expr, problem)
            if missing is not None:
                doc = unsolved(latex, problem, bundle, *missing)
            else:
                doc = _solve_problem(latex, problem, bundle, clock, use_oracle, complete=complete)
    except RecursionError:
        # Inputs within the parser's limits can still nest past Python's
        # recursion limit in some solver; that is a limit of the solver, not
        # an error in the problem. Other exceptions are bugs and propagate.
        doc = _resource_failure(latex, task, bundle, "solve-too-deep")
    except MemoryError:
        doc = _resource_failure(latex, task, bundle, "solve-out-of-memory")
    doc["assumptions"] = [
        *assumptions,
        *doc["assumptions"],
        *(
            AssumptionDoc(
                id=key, message_key=key, message=_localized(bundle, key, key), chosen=problem.task
            )
            for key in problem.notes
        ),
    ]
    return _measured(doc, clock, meter.spent) if timings else doc


def _measured(doc: SolutionDoc, clock: _Clock, work: int) -> SolutionDoc:
    """``doc`` with its measurements: every document has them when the
    caller asks (docs/09 §1.2), a failure too."""
    doc["timings_ms"] = clock.phases
    doc["work_units"] = work
    return doc


def _solve_problem(
    source: str,
    problem: Problem,
    bundle: Bundle,
    clock: _Clock,
    use_oracle: bool,
    *,
    complete: bool,
) -> SolutionDoc:
    if problem.kind == "equation":
        return _solve_equation_problem(source, problem, bundle, clock, use_oracle)
    if problem.kind == "inequality":
        return _solve_inequality_problem(source, problem, bundle, clock, use_oracle)
    if problem.kind == "system":
        return _solve_system_problem(source, problem, bundle, clock, use_oracle)
    if problem.kind == "iteration":
        return _solve_iteration_problem(source, problem, bundle, clock)
    if problem.kind in ANALYSIS_KINDS:
        return solve_analysis_problem(source, problem, bundle, use_oracle)
    if problem.kind == "generating":
        return solve_generating_problem(source, problem, bundle)
    if is_for_z_transform(problem):
        return solve_with_z_transform(source, problem, bundle)
    if problem.kind in RECURRENCE_KINDS:
        return solve_recurrence_problem(source, problem, bundle)
    if problem.kind in ODE_KINDS:
        return solve_ode_problem(
            source, problem, bundle, _gap_closer(complete) if use_oracle else None
        )
    if problem.kind in ODE_TABLE_KINDS:
        return solve_ode_table_problem(source, problem, bundle)
    if problem.kind in TRANSFORM_KINDS:
        return solve_transform_problem(source, problem, bundle)
    if problem.kind in FOURIER_KINDS:
        return solve_fourier_problem(source, problem, bundle)
    if problem.kind in SERIES_KINDS:
        return solve_series_problem(source, problem, bundle)
    outcome = _calculus_outcome(problem, bundle.locale, clock, use_oracle, complete=complete)
    clock.lap("verify")
    missing = _no_derivative(problem, outcome)
    if missing is not None:
        return unsolved(source, problem, bundle, *missing)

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
        conditions=_conditions_doc(outcome),
        verification=outcome.verification,
        steps=steps,
    )


def _no_derivative(problem: Problem, outcome: _Outcome) -> Refusal | None:
    if outcome.answer is None:
        return None
    return answer_refusal(problem, outcome.steps, outcome.answer)


def definite_outcome(goal: Integral, locale: str, use_oracle: bool) -> _Outcome:
    """A definite integral solved as its own problem would be (the rules'
    steps, the oracle where they stop, the same checks): used by the
    applications of integrals (ADR-0018 §6)."""
    problem = Problem("integrate", goal, goal.var, kind="definite")
    return _calculus_outcome(problem, locale, _Clock(), use_oracle, complete=True)


def _calculus_outcome(
    problem: Problem, locale: str, clock: _Clock, use_oracle: bool, *, complete: bool
) -> _Outcome:
    """The steps, the oracle's answer and the decision for a derivative,
    integral or limit problem."""
    ctx = Context(
        variable=problem.variable,
        assumptions=problem.given,
        locale=locale,
        notation=problem.notation,
        fallback=_gap_closer(complete) if use_oracle else None,
    )
    derivation = where_given(_steps(problem, ctx), ctx)
    clock.lap("steps")

    # An integral the rules finish without gaps is decided by its own check
    # (derivative of the answer, or quadrature): the oracle's answer would
    # only cost time.
    integral = problem.kind in ("integral", "definite")
    native = integral and _finished(derivation.result) and not _has_gap(derivation)
    # A divergent integral has no value to check by quadrature: the oracle's
    # answer (``∞``) is the independent check.
    native = native and not is_divergent(derivation.result)
    oracle_answer = _oracle_answer(problem, complete) if use_oracle and not native else None
    symbolic = _symbolic_check(integral) if use_oracle else None
    clock.lap("oracle")

    derivation = verify_derivation(derivation, symbolic, given=problem.given)
    checker = _checker(problem, ctx)
    outcome = _decide(
        _goal_value(problem),
        derivation,
        oracle_answer,
        symbolic,
        _comparator(problem, symbolic),
        checker=checker,
        given=problem.given,
    )
    if native and use_oracle and outcome.verification["status"] == VStatus.UNKNOWN.value:
        # Quadrature could not check the answer (an oscillating or slowly
        # decaying improper integral): compare with the oracle after all.
        oracle_answer = _oracle_answer(problem, complete)
        if oracle_answer is not None:
            outcome = _decide(
                _goal_value(problem),
                derivation,
                oracle_answer,
                symbolic,
                _comparator(problem, symbolic),
                checker=checker,
                given=problem.given,
            )
    outcome = _with_edges(problem, outcome)
    if problem.kind == "integral":
        outcome = _with_constant(problem, outcome, symbolic)
    return outcome


def _with_edges(problem: Problem, outcome: _Outcome) -> _Outcome:
    """For ``c \\le 0`` the answer was found with ``c < 0``. Where it is not the answer at
    ``c = 0`` too, ``c \\ne 0`` is stated."""
    answer = outcome.answer
    goal = _goal_value(problem)
    if answer is None or goal is None or not problem.edges:
        return outcome
    compare = _comparator(problem, None)

    def holds_at_edge(edge: Ne) -> bool:
        if not isinstance(edge.lhs, Sym) or edge.rhs.contains(edge.lhs):
            return False
        place: dict[Expr, Expr] = {edge.lhs: edge.rhs}
        there = substitute(answer, place)
        if undefined_part(there) is not None:
            return False
        where = tuple(substitute(c, place) for c in problem.given if c.free_of(edge.lhs))
        check = compare(substitute(goal, place), there, where)
        return check.status in (VStatus.PASSED, VStatus.NUMERIC)

    missing = tuple(e for e in problem.edges if not holds_at_edge(e))
    return replace(outcome, conditions=(*outcome.conditions, *missing))


@dataclass(frozen=True)
class _Found:
    """An oracle's answer and the engine(s) it came from."""

    value: Expr
    engine: str
    conditions: tuple[Expr, ...] = ()
    """Conditions on the parameters under which the answer holds."""
    agreed: tuple[str, ...] = ()
    """Other engines that give the same value, when it was accepted
    because engines agree (a limit the numeric check cannot decide)."""

    @property
    def source(self) -> str:
        """The engine, and the engines that confirm its value: ``SymPy,
        confirmed by Giac, Maxima``."""
        if not self.agreed:
            return self.engine
        return f"{self.engine}, confirmed by {', '.join(self.agreed)}"

    @property
    def also(self) -> str:
        """``; so do Giac, Maxima`` after "SymPy agrees" (empty when no
        engine confirms the value)."""
        return f"; so do {', '.join(self.agreed)}" if self.agreed else ""


@dataclass(frozen=True)
class _Outcome:
    status: SolutionStatus
    steps: tuple[Step, ...]
    answer: Expr | None
    alt: Expr | None
    verification: VerificationDoc
    conditions: tuple[Expr, ...] = ()
    """Conditions the answer holds under that no step states (an oracle's)."""
    searched: Expr | None = None
    """Numerical roots (ADR-0017 §7): the window the answer holds in, when
    it may miss solutions beyond it."""
    cases: tuple[Expr, ...] = ()
    """Parameters (ADR-0017 §8): the conditions of the main case the answer
    holds in, apart from those for the problem to be defined."""
    engine: str = ""
    """The engine of an answer given without steps (``answer_only``)."""


def _steps(problem: Problem, ctx: Context) -> Derivation:
    """The rules' derivation for the problem (possibly incomplete)."""
    goal = problem.goal
    if problem.kind == "integral":
        return integral_steps(goal, ctx)
    if problem.kind == "definite" and isinstance(goal, Integral):
        return _roots_tidied(solve_definite(goal, ctx, lambda node: integral_steps(node, ctx)), ctx)
    if problem.kind == "point":
        return solve_point(goal, ctx)
    if problem.kind == "line" and problem.line is not None:
        return solve_line(problem.line, ctx) or Derivation.identity(goal)
    if problem.kind == "implicit" and problem.implicit is not None:
        return solve_implicit(problem.implicit, ctx) or Derivation.identity(goal)
    if problem.kind == "limit" and isinstance(goal, Limit):
        return solve_limit(goal, ctx) or Derivation.identity(goal)
    return solve_derivative_partial(goal, ctx)


def _roots_tidied(found: Derivation, ctx: Context) -> Derivation:
    """A definite integral's value with its roots tidied for the eye
    (``5^{\\frac{3}{2}} = 5\\sqrt{5}``, roots cleared from denominators), as
    for the values of the function-analysis tasks."""
    value = found.result
    if not found.steps or value.free_symbols():
        return found
    if any(isinstance(n, (Integral, Bounds, Limit)) for _, n in value.walk()):
        return found
    tidied = next(iter(tidy_surds.run(value, ctx)), None)
    return found.then(tidied) if tidied is not None and tidied.steps else found


def integral_steps(goal: Expr, ctx: Context) -> Derivation:
    """The rules' steps; integrals they cannot do are closed one by one with
    the oracle (named gap steps); then the result is simplified."""
    d = integrate_partial(goal, ctx)
    while ctx.fallback is not None:
        found = next(
            ((p, n) for p, n in d.result.walk() if isinstance(n, Integral) and n.lower is None),
            None,
        )
        if found is None:
            break
        path, node = found
        rest = ctx.fallback(node, ctx)
        if rest is None:
            return d
        root = d.result
        steps = tuple(st.lifted(root, path) for st in rest.steps)
        d = Derivation(d.start, root.replace_at(path, rest.result), d.steps + steps, d.cost)
    if not _finished(d.result):
        return d
    tidy_up = best(simplify, d.result, ctx)
    return d.then(tidy_up) if tidy_up is not None and tidy_up.steps else d


Compare = Callable[[Expr, Expr, tuple[Expr, ...]], Verification]
"""``compare(a, b, conditions)``: are ``a`` and ``b`` the same where the
``conditions`` hold?"""


def _comparator(problem: Problem, symbolic: SymbolicCheck | None) -> Compare:
    """How the answer is compared: up to a constant for antiderivatives."""
    if problem.kind == "integral" and problem.variable is not None:
        x, goal = problem.variable, problem.goal

        def up_to_constant(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
            if not _finished(a):
                return equivalent_up_to_constant(a, b, x, symbolic, where)
            # Two antiderivatives agree when each one is an antiderivative of
            # the integrand (on the intervals where the integrand is real).
            first = equivalent_up_to_constant(goal, a, x, symbolic, where)
            if first.status == VStatus.FAILED:
                return first
            second = equivalent_up_to_constant(goal, b, x, symbolic, where)
            if second.status == VStatus.FAILED:
                return second
            return Verification(_weakest(first.status, second.status), second.method)

        return up_to_constant
    return lambda a, b, where: equivalent(a, b, symbolic, where)


def _conditions_doc(outcome: _Outcome) -> list[MathDoc]:
    """The conditions the steps state, then the oracle's, each once."""
    out = collect_conditions(outcome.steps)
    stated = {canonical_key(c) for c in derivation_conditions(outcome.steps)}
    for c in outcome.conditions:
        if canonical_key(c) not in stated:
            stated.add(canonical_key(c))
            out.append(math_doc(c))
    return out


def _constant_name(problem: Problem) -> Sym:
    used = {s.name for s in problem.goal.free_symbols()}
    for name in ("C", "K", "D"):
        if name not in used:
            return Sym(name)
    return Sym("C_1")


def _with_constant(problem: Problem, outcome: _Outcome, symbolic: SymbolicCheck | None) -> _Outcome:
    """``F`` → ``F + C``: the answer of an indefinite integral, with a last
    step that states the whole result."""
    if outcome.answer is None:
        return outcome
    c = _constant_name(problem)
    answer = add(outcome.answer, c)
    alt = None if outcome.alt is None else add(outcome.alt, c)
    steps = outcome.steps
    if steps:
        last = Step(
            rule_id="int.constant_of_integration",
            kind=StepKind.REWRITE,
            level=Level.MINOR,
            title=Msg.of("int-constant-of-integration.title", {"c": c}),
            explanation=Msg.of("int-constant-of-integration", {"c": c}),
            before=problem.goal,
            after=answer,
            focus_before=((),),
            focus_after=((),),
        )
        # The whole result holds where the solution's conditions do.
        where = (*problem.given, *derivation_conditions(steps), *outcome.conditions)
        steps = (*steps, verify_step(last, symbolic, where))
    return replace(outcome, steps=steps, answer=answer, alt=alt)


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
    """No derivative, evaluation, integral or limit left to work out."""
    unfinished = (At, Bounds, Integral, Limit)
    return not has_derivative(e) and not any(isinstance(n, unfinished) for _, n in e.walk())


def _decide(
    goal: Expr | None,
    d: Derivation,
    found: _Found | None,
    symbolic: SymbolicCheck | None,
    compare: Compare | None = None,
    *,
    checker: Checker | None = None,
    given: tuple[Expr, ...] = (),
) -> _Outcome:
    if compare is None:

        def compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
            return equivalent(a, b, symbolic, where)

    if found is not None and is_no_limit(found.value) and _finished(d.result):
        # "No limit" from the oracle confirms steps that find none; it never
        # overrides steps that find a value (an interval answer can be too
        # wide): those are judged on their own.
        found = found if is_no_limit(d.result) else None
    stated = derivation_conditions(d.steps)
    extra = () if found is None else tuple(c for c in found.conditions if c not in stated)
    where = (*given, *stated, *extra)
    step_status = worst_status(d.steps) if d.steps else None
    steps_ok = step_status is not None and step_status != VStatus.FAILED
    # A part closed by the oracle (a gap step inside a sub-problem) makes the
    # solution partial, however complete the rest is.
    gaps = _gap_engines(d)
    status: SolutionStatus = "partial_steps" if gaps else "full_steps"
    gap_note = f"; gap closed by {', '.join(gaps)}" if gaps else ""
    oracle_answer = None if found is None else found.value

    if steps_ok and _finished(d.result):
        if oracle_answer is None and goal is not None:
            whole = compare(goal, d.result, where)
            if whole.status != VStatus.FAILED:
                return _Outcome(
                    status,
                    d.steps,
                    d.result,
                    None,
                    _vdoc(_weakest(step_status, whole.status), f"steps; {whole.method}{gap_note}"),
                )
        elif found is not None and oracle_answer is not None:
            agree = compare(d.result, oracle_answer, where)
            if extra and agree.status == VStatus.UNKNOWN and goal is not None:
                # The oracle's conditions leave too little room next to the
                # steps' own (``ab > 0`` against ``-ab > 0``): judge the
                # steps on their own.
                whole = compare(goal, d.result, (*given, *stated))
                if whole.status != VStatus.FAILED:
                    doc = _vdoc(
                        _weakest(step_status, whole.status), f"steps; {whole.method}{gap_note}"
                    )
                    return _Outcome(status, d.steps, d.result, None, doc)
            elif agree.status != VStatus.FAILED:
                shown = tidy(oracle_answer)
                alt = shown if to_latex(shown) != to_latex(d.result) else None
                return _Outcome(
                    status,
                    d.steps,
                    d.result,
                    alt,
                    _vdoc(
                        _weakest(step_status, agree.status),
                        f"steps; {found.engine} agrees ({agree.method}){found.also}{gap_note}",
                    ),
                    extra,
                )
        # Steps and oracle disagree: show no steps (docs/07 §1).

    if oracle_answer is not None:
        oracle_answer = simplified(oracle_answer)  # shown on its own: tidy it fully
    if steps_ok and found is not None and oracle_answer is not None and not _finished(d.result):
        gap_step = _gap_step(d.result, oracle_answer, found.engine, found.conditions)
        gap = verify_step(gap_step, symbolic, where)
        if gap.verification is not None and gap.verification.status != VStatus.FAILED:
            steps = (*d.steps, gap)
            return _Outcome(
                "partial_steps",
                steps,
                oracle_answer,
                None,
                _vdoc(worst_status(steps), "steps; gap closed by " + found.engine),
            )

    if found is not None and oracle_answer is not None and goal is not None:
        check = compare(goal, oracle_answer, (*given, *found.conditions))
        if check.status != VStatus.FAILED:
            return _Outcome(
                "answer_only",
                _checked(goal, oracle_answer, found, symbolic, checker, given),
                oracle_answer,
                None,
                _vdoc(check.status, f"{found.source} answer; {check.method}"),
                found.conditions,
                engine=found.engine,
            )
    return _Outcome("unsolved", (), None, None, _vdoc(VStatus.UNKNOWN, "no verified answer"))


Checker = Callable[[Expr], Step | None]
"""The check derivation of an answer to the problem, if there is one."""


def _checker(problem: Problem, ctx: Context) -> Checker | None:
    """Antiderivatives are checked by differentiating them (L1, docs/13 §3.7)."""
    goal = problem.goal
    if problem.kind != "integral" or not isinstance(goal, Integral) or goal.lower is not None:
        return None
    integral = goal
    return lambda answer: antiderivative_check(answer, integral.expr, integral.var, ctx)


def _checked(  # noqa: PLR0917 - the answer and what its check needs
    goal: Expr,
    answer: Expr,
    found: _Found,
    symbolic: SymbolicCheck | None,
    checker: Checker | None,
    given: tuple[Expr, ...] = (),
) -> tuple[Step, ...]:
    """An engine's answer shown alone, as one gap step with its check
    derivation under it; no steps when there is no check that verifies."""
    check = None if checker is None else checker(answer)
    if check is None:
        return ()
    gap = verify_step(
        _gap_step(goal, answer, found.engine, found.conditions, check),
        symbolic,
        (*given, *found.conditions),
    )
    ok = gap.verification is not None and gap.verification.status != VStatus.FAILED
    return (gap,) if ok and gap.children else ()


GAP_COST = 10.0
"""A gap costs more than any rule, so the search prefers real steps."""


def _gap_closer(complete: bool) -> Callable[[Expr, Context], Derivation | None]:
    def close(expr: Expr, ctx: Context) -> Derivation | None:
        return _oracle_gap(expr, complete, ctx)

    return close


def _oracle_gap(expr: Expr, complete: bool, ctx: Context) -> Derivation | None:
    """Close what the rules leave with the oracle, as one named gap step
    (an antiderivative with its check derivation under it)."""
    from incal import oracle  # noqa: PLC0415 - SymPy loads lazily

    if isinstance(expr, Integral) and expr.lower is None:
        found = _oracle_antiderivative(expr, complete, ctx.assumptions)
        if found is None:
            return None
        check = antiderivative_check(found.value, expr.expr, expr.var, ctx)
        step = _gap_step(expr, found.value, found.engine, found.conditions, check)
        return Derivation(expr, found.value, (step,), GAP_COST)
    try:
        answer = oracle.evaluate_task(expr)
    except (oracle.OracleError, TypeError, ValueError, NotImplementedError):
        return None
    if has_derivative(answer) or any(isinstance(n, Integral) for _, n in answer.walk()):
        return None
    answer = simplified(answer)
    return Derivation(expr, answer, (_gap_step(expr, answer, ORACLE_NAME),), GAP_COST)


def _gap_step(
    before: Expr,
    after: Expr,
    engine: str,
    conditions: tuple[Expr, ...] = (),
    check: Step | None = None,
) -> Step:
    """A part done by ``engine`` without steps; ``check`` (a check
    derivation of the result, docs/13 §3.7) is shown under it."""
    return Step(
        rule_id="core.gap",
        kind=StepKind.GAP,
        level=Level.MAJOR,
        title=Msg.of("core-gap.title"),
        explanation=Msg.of("core-gap", {"engine": engine}),
        before=before,
        after=after,
        conditions_added=conditions,
        children=() if check is None else (check,),
    )


def _gap_engines(d: Derivation) -> tuple[str, ...]:
    """The engines that closed gaps in ``d``, in order of first use."""
    names: dict[str, None] = {}
    for top in d.steps:
        for s in top.walk():
            if s.kind == StepKind.GAP:
                params = dict(s.explanation.params) if s.explanation is not None else {}
                engine = params.get("engine", ORACLE_NAME)
                names[str(engine)] = None
    return tuple(names)


_ORDER = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)


def _weakest(a: VStatus | None, b: VStatus) -> VStatus:
    if a is None:
        return b
    return min(a, b, key=_ORDER.index)


def _vdoc(status: VStatus, method: str) -> VerificationDoc:
    return verification_doc(Verification(status, method))


def _oracle_answer(problem: Problem, complete: bool) -> _Found | None:
    from incal import oracle  # noqa: PLC0415 - SymPy loads lazily
    from incal.oracle import answers  # noqa: PLC0415 - engines start lazily

    goal = problem.goal
    letters = _Letters.of(problem.given)
    if problem.kind == "integral":
        return _oracle_integrals(goal, complete, problem.given)
    if problem.kind == "definite" and isinstance(goal, Integral):
        asked = letters.new(goal)
        assert isinstance(asked, Integral)
        assert asked.lower is not None and asked.upper is not None
        definite = answers.definite_integral(
            asked.expr, asked.var, asked.lower, asked.upper, complete=complete
        )
        if definite is None:
            return None
        return letters.old(_Found(definite.value, definite.engine, definite.conditions))
    if problem.kind == "limit" and isinstance(goal, Limit):
        asked = letters.new(goal)
        assert isinstance(asked, Limit)
        return letters.old(_oracle_limit(asked, complete))
    try:
        if problem.kind == "line" and problem.line is not None:
            ln = problem.line
            return _sympy(oracle.line(ln.f, ln.x, ln.a, ln.y, normal=ln.normal))
        if problem.kind == "implicit" and problem.implicit is not None:
            imp = problem.implicit
            y = Sym(imp.y.fn)
            frozen = substitute(imp.equation, {imp.y: y})
            assert isinstance(frozen, Eq)
            r = oracle.implicit_derivative(frozen, y, imp.x)
            return _sympy(Eq(imp.dydx(), substitute(r, {y: imp.y})))
        if problem.kind == "point":
            value = oracle.evaluate_task(goal)
            return _sympy(value) if _finished(value) else None
        if isinstance(goal, Derivative):
            return _sympy(oracle.differentiate(goal.expr, goal.var, goal.order))
    except (oracle.OracleError, TypeError, ValueError, NotImplementedError):
        return None
    return None


@dataclass(frozen=True)
class _Letters:
    """What the question gives, told to the engines: they get ``p = 1 + p_1`` with ``p_1 > 0``
    for ``p > 1``, and their answer is written with ``p`` again."""

    given: tuple[Expr, ...] = ()
    values: Mapping[Expr, Expr] = field(default_factory=dict)
    meaning: Mapping[Expr, Expr] = field(default_factory=dict)

    @staticmethod
    def of(given: tuple[Expr, ...], *variables: Sym) -> _Letters:
        """Conditions on ``variables`` are left out: only the check of the answer has them."""
        if not given:
            return _Letters()
        letters = in_new_letters(given, variables)
        return _Letters(given, letters.values, letters.meaning)

    def new(self, e: Expr) -> Expr:
        return substitute(e, self.values)

    def old(self, found: _Found | None) -> _Found | None:
        """The answer in the letters of the question, without the conditions it gives. An
        answer for another case is none."""
        if found is None or not self.given:
            return found
        conditions = [substitute(c, self.meaning) for c in found.conditions]
        settled = [is_settled(c, self.given) for c in conditions]
        if False in settled:
            return None
        value = found.value
        if any(value.contains(s) for s in self.meaning):
            value = simplified(substitute(value, self.meaning))
        rest = tuple(c for c, known in zip(conditions, settled, strict=True) if not known)
        return replace(found, value=value, conditions=rest)


def _oracle_limit(goal: Limit, complete: bool) -> _Found | None:
    """The oracle portfolio's value of a limit."""
    from incal.oracle import answers  # noqa: PLC0415 - engines start lazily

    verdict = answers.limit_verdict(goal.expr, goal.var, goal.point, goal.side, complete=complete)
    found = verdict.answer
    if found is not None:
        return _Found(found.value, found.engine, found.conditions, found.agreed)
    # SymPy's "no limit" (NoLimitError) confirms steps that find none;
    # the other engines' claims are not used. SymPy means a real variable:
    # \cos(\pi n!) has no limit then, but 1 over the whole numbers.
    if goal.var.domain is Domain.INTEGER:
        return None
    return _sympy(NO_LIMIT) if ORACLE_NAME in verdict.no_limit else None


def _decide_limit(
    goal: Limit, ctx: Context, symbolic: SymbolicCheck | None, use_oracle: bool
) -> _Outcome:
    """A limit inside another problem (an asymptote of a function): the
    rules' steps, decided on their own check (the limit evaluated
    numerically); where they stop early, the oracle portfolio's value
    closes the gap as for a limit problem, shown as a named gap step
    (``partial_steps``) even when no rule applies."""
    found_steps = solve_limit(goal, ctx) or Derivation.identity(goal)
    derivation = verify_derivation(found_steps, symbolic)
    outcome = _decide(goal, derivation, None, symbolic)
    if outcome.answer is not None or not use_oracle:
        return outcome
    found = _oracle_limit(goal, complete=False)
    outcome = _decide(goal, derivation, found, symbolic)
    if outcome.status == "answer_only" and found is not None and outcome.answer is not None:
        gap = verify_step(
            _gap_step(goal, outcome.answer, found.engine, found.conditions),
            symbolic,
            found.conditions,
        )
        if gap.verification is not None and gap.verification.status != VStatus.FAILED:
            return replace(outcome, status="partial_steps", steps=(gap,))
    return outcome


def _sympy(value: Expr) -> _Found:
    return _Found(value, ORACLE_NAME)


def _oracle_integrals(goal: Expr, complete: bool, given: tuple[Expr, ...] = ()) -> _Found | None:
    """``goal`` with every indefinite integral replaced by the oracle's
    antiderivative."""
    out = goal
    engines: dict[str, None] = {}
    conditions: dict[Expr, None] = {}
    while True:
        at = next(
            ((p, n) for p, n in out.walk() if isinstance(n, Integral) and n.lower is None), None
        )
        if at is None:
            return _Found(out, ", ".join(engines) or ORACLE_NAME, tuple(conditions))
        path, node = at
        found = _oracle_antiderivative(node, complete, given)
        if found is None:
            return None
        engines[found.engine] = None
        conditions.update(dict.fromkeys(found.conditions))
        out = out.replace_at(path, found.value)


def _oracle_antiderivative(
    node: Integral, complete: bool, given: tuple[Expr, ...] = ()
) -> _Found | None:
    """The portfolio's antiderivative, made real where the integrand is real
    (``\\ln x`` → ``\\ln|x|``) when it is not already, else ``None``."""
    from incal.oracle import answers  # noqa: PLC0415 - engines start lazily

    letters = _Letters.of(given, node.var)
    answer = answers.antiderivative(letters.new(node.expr), node.var, complete=complete)
    if answer is None:
        return None
    found = letters.old(_Found(answer.value, answer.engine, answer.conditions))
    if found is None:
        return None
    where = (*given, *found.conditions)
    for candidate in dict.fromkeys((found.value, realify(found.value))):
        check = equivalent_up_to_constant(node, candidate, node.var, None, where)
        if check.status != VStatus.FAILED:
            return replace(found, value=candidate)
    return None


SYMBOLIC_MAX_NODES = 60
"""Integral problems: larger sides skip the symbolic upgrade, and so do
derivatives of antiderivatives (``simplify`` on them often runs out of
time, and the numeric check has decided already). A rule on the
expressions, not a clock, so the output is deterministic."""


def _symbolic_check(integral: bool = False) -> Callable[[Expr, Expr], bool | None]:
    from incal import oracle  # noqa: PLC0415 - SymPy loads lazily

    if not integral:
        return oracle.symbolic_equal

    def bounded(a: Expr, b: Expr) -> bool | None:
        if _size(a) > SYMBOLIC_MAX_NODES or _size(b) > SYMBOLIC_MAX_NODES:
            return None
        if has_derivative(a) or has_derivative(b):
            return None
        return oracle.symbolic_equal(a, b)

    return bounded


def _size(e: Expr) -> int:
    return sum(1 for _ in e.walk())


def _has_gap(d: Derivation) -> bool:
    return any(s.kind == StepKind.GAP for top in d.steps for s in top.walk())


# -- equations (ADR-0017) ----------------------------------------------------------------
def _solve_equation_problem(
    source: str, problem: Problem, bundle: Bundle, clock: _Clock, use_oracle: bool
) -> SolutionDoc:
    """Steps to the real solutions, verified step by step; the answer is
    checked on its own (every value a solution, none missing) and, where
    that check cannot decide, against SymPy's solutions."""
    goal, x = problem.goal, problem.variable
    assert isinstance(goal, Eq) and x is not None
    ctx = Context(variable=x, locale=bundle.locale)
    found = solve_equation(goal, x, ctx)
    if found is not None and not found.steps:
        found = _worked_out(goal, ctx)
    clock.lap("steps")
    symbolic = _symbolic_check() if use_oracle else None

    def compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
        return equivalent(a, b, symbolic, where)

    derivation = None if found is None else verify_derivation(found, symbolic, unknown=x)

    def numeric(digits: int) -> Derivation | None:
        return solve_equation(goal, x, ctx, numeric=True, digits=digits)

    if problem.parameters:
        # ADR-0017 §8: the answer holds under the conditions its steps
        # state; SymPy's answer and numerical roots do not say under which.
        outcome = _decide_parametric(goal, x, derivation, compare)
    else:
        outcome = _decide_equation(goal, x, derivation, compare, use_oracle, numeric)
    clock.lap("verify")
    steps = steps_doc(outcome.steps, bundle) if outcome.steps else []
    answer: AnswerDoc | None = None
    conditions: list[MathDoc] = []
    if outcome.answer is not None:
        values = finite_values(outcome.answer, x)
        alt = [math_doc(In(x, FiniteSet(values)))] if values is not None and len(values) > 1 else []
        if outcome.alt is not None:
            alt.append(math_doc(outcome.alt))
        answer = AnswerDoc(
            latex=to_latex(outcome.answer), text=to_text(outcome.answer), alt_forms=alt
        )
        integers = [s for s in outcome.answer.free_symbols() if s.domain is Domain.INTEGER]
        conditions = [math_doc(In(k, INTEGERS)) for k in integers]
        if outcome.conditions:
            conditions.extend(math_doc(c) for c in outcome.conditions)
        if outcome.cases:
            _main_case(answer, outcome.cases, bundle)
        if outcome.searched is not None:
            window = math_doc(outcome.searched)
            conditions.append(window)
            key = "answer-incomplete"
            answer["complete"] = False
            answer["searched"] = window
            shown = MathValue(to_latex(outcome.searched), to_text(outcome.searched))
            answer["note"] = bundle.format(key, {"window": shown})
            answer["note_key"] = key
    clock.lap("present")
    return SolutionDoc(
        schema=SCHEMA_ID,
        status=outcome.status,
        engine_version=engine_version(),
        problem=_problem_doc(source, problem),
        assumptions=[],
        answer=answer,
        conditions=conditions,
        verification=outcome.verification,
        steps=steps,
    )


def _worked_out(goal: Eq, ctx: Context) -> Derivation:
    """An equation that is solved as it is written, with its value worked
    out where that makes it shorter: ``x = 2 + 3`` gives ``x = 5``."""
    d = next(evaluate.run(goal, ctx), None)
    if d is None or len(list(d.result.walk())) >= len(list(goal.walk())):
        return Derivation.identity(goal)
    return d


def _decide_parametric(goal: Expr, x: Sym, d: Derivation | None, compare: Compare) -> _Outcome:
    """ADR-0017 §8: ``full_steps`` when the steps are verified and reach
    solutions that the answer check accepts where the conditions on the
    parameters that the steps state hold; else ``unsolved``. No SymPy
    answer and no numerical roots: they do not say under which conditions
    they hold."""
    if d is not None:
        where = tuple(c for c in derivation_conditions(d.steps) if c.free_of(x))
        if isinstance(goal, Eq):
            found = _steps_outcome(goal, x, d, compare, use_oracle=False, where=where)
        else:
            found = _parametric_set(goal, x, d, compare, where)
        if found is not None and found.verification["status"] != VStatus.UNKNOWN.value:
            domain = {
                c
                for top in d.steps
                for st in top.walk_solution()
                if st.rule_id in ("eq.parameter_domain", "ineq.parameter_domain")
                for c in st.conditions_added
            }
            cases = tuple(c for c in where if c not in domain)
            return replace(found, conditions=_implied_dropped(where), cases=cases)
    return _Outcome("unsolved", (), None, None, _vdoc(VStatus.UNKNOWN, "no verified answer"))


def _implied_dropped(conditions: tuple[Expr, ...]) -> tuple[Expr, ...]:
    """``a \\ne 0`` left out when ``a > 0`` or ``a < 0`` is also there."""
    signed = {c.lhs for c in conditions if isinstance(c, (Gt, Lt)) and c.rhs == Int(0)}
    return tuple(
        c for c in conditions if not (isinstance(c, Ne) and c.rhs == Int(0) and c.lhs in signed)
    )


def _parametric_set(
    goal: Expr, x: Sym, d: Derivation, compare: Compare, where: tuple[Expr, ...]
) -> _Outcome | None:
    """``full_steps`` for verified steps to an interval whose ends hold
    parameters, certified to have the solutions of ``goal`` (ADR-0017 §8)."""
    if not (isinstance(d.result, In) and d.result.element == x):
        return None
    step_status = worst_status(d.steps) if d.steps else VStatus.PASSED
    if step_status == VStatus.FAILED:
        return None
    check = same_solutions(goal, d.result, x, compare, where)
    if check.status in (VStatus.FAILED, VStatus.UNKNOWN):
        return None
    status = _weakest(step_status, check.status)
    return _Outcome("full_steps", d.steps, d.result, None, _vdoc(status, f"steps; {check.method}"))


def _main_case(answer: AnswerDoc, conditions: tuple[Expr, ...], bundle: Bundle) -> None:
    """The note of an answer that holds under ``conditions`` on the
    parameters (ADR-0017 §8): them, and the cases left out."""
    joined = conditions[0] if len(conditions) == 1 else And(conditions)
    others = tuple(negated(c) for c in conditions)
    excluded = others[0] if len(others) == 1 else Or(others)
    key = "answer-main-case"
    answer["note"] = bundle.format(
        key,
        {
            "condition": MathValue(to_latex(joined), to_text(joined)),
            "excluded": MathValue(to_latex(excluded), to_text(excluded)),
        },
    )
    answer["note_key"] = key


def _decide_equation(  # noqa: PLR0917 - the problem, its steps and the checks
    goal: Eq,
    x: Sym,
    d: Derivation | None,
    compare: Compare,
    use_oracle: bool,
    numeric: Callable[[int], Derivation | None] | None = None,
) -> _Outcome:
    """``full_steps`` when the steps are verified and reach solutions that
    the answer check accepts; else the oracle's solutions alone
    (``answer_only``); else, with ``numeric`` (the steps of numerical roots
    to a number of significant digits, ADR-0017 §7), those steps when they
    and their answer are certified; else ``unsolved``."""
    found = _steps_outcome(goal, x, d, compare, use_oracle)
    if found is not None:
        return found
    oracle = _oracle_outcome(goal, x, compare) if use_oracle else None
    if oracle is not None:
        return oracle
    if numeric is not None:
        found = _numeric_outcome(goal, x, numeric, compare, use_oracle)
        if found is not None:
            return found
    return _Outcome("unsolved", (), None, None, _vdoc(VStatus.UNKNOWN, "no verified answer"))


def _steps_outcome(  # noqa: PLR0917 - the problem, its steps and the checks
    goal: Eq,
    x: Sym,
    d: Derivation | None,
    compare: Compare,
    use_oracle: bool,
    where: tuple[Expr, ...] = (),
) -> _Outcome | None:
    """``full_steps`` for verified steps to exact solutions that the answer
    check accepts (where the conditions ``where`` hold)."""
    if d is not None and _solved(d.result, x):
        step_status = worst_status(d.steps) if d.steps else VStatus.PASSED
        if step_status != VStatus.FAILED:
            check = _answer_check(goal, d.result, x, compare, use_oracle, where)
            if check.status != VStatus.FAILED:
                return _Outcome(
                    "full_steps",
                    d.steps,
                    d.result,
                    None,
                    _vdoc(_weakest(step_status, check.status), f"steps; {check.method}"),
                )
    return None


SHARP_DIGITS = 15
"""Significant digits of the alternate form of numerical roots."""


def _numeric_outcome(
    goal: Eq,
    x: Sym,
    numeric: Callable[[int], Derivation | None],
    compare: Compare,
    use_oracle: bool,
) -> _Outcome | None:
    """Verified steps to numerical roots whose answer the certificate of
    ADR-0017 §7 accepts, checked on its own (Sturm's count, or interval
    arithmetic), never by SymPy; the same roots to :data:`SHARP_DIGITS`
    significant digits, certified the same way, are the alternate form."""
    found = numeric(4)
    if found is None:
        return None
    d = verify_derivation(found, None if not use_oracle else _symbolic_check(), unknown=x)
    approximate = _approximate(d.result, x)
    step_status = worst_status(d.steps)
    if step_status == VStatus.FAILED or not (approximate or _solved(d.result, x)):
        return None
    window = derivation_conditions(d.steps)
    check = numeric_certificate(goal, d.result, x, compare, window)
    if check is None or check.status not in {VStatus.PASSED, VStatus.NUMERIC}:
        # exact values (every root a small fraction): the usual answer check
        return None if approximate else _steps_outcome(goal, x, d, compare, use_oracle)
    sharp = numeric(SHARP_DIGITS)
    alt = None
    if sharp is not None and _approximate(sharp.result, x):
        again = same_solutions(goal, sharp.result, x, compare, window)
        alt = sharp.result if again.status in {VStatus.PASSED, VStatus.NUMERIC} else None
    searched = window[0] if len(window) == 1 else (And(window) if window else None)
    return _Outcome(
        "full_steps",
        d.steps,
        d.result,
        alt,
        _vdoc(_weakest(step_status, check.status), f"steps; {check.method}"),
        searched=searched,
    )


def _approximate(e: Expr, x: Sym) -> bool:
    """Numerical roots: ``x \\approx d`` and ``x = c`` items, one ``≈`` at
    least."""
    items = e.items if isinstance(e, Or) else (e,)
    values = [i for i in items if isinstance(i, Approx) and i.lhs == x]
    exact = [i for i in items if isinstance(i, Eq) and i.lhs == x and i.rhs.free_of(x)]
    return bool(values) and len(values) + len(exact) == len(items)


def _oracle_outcome(goal: Eq, x: Sym, compare: Compare) -> _Outcome | None:
    """SymPy's solutions, ``answer_only``, when the answer check accepts
    them."""
    oracle_answer = _oracle_solutions(goal, x)
    if oracle_answer is None:
        return None
    check = _answer_check(goal, oracle_answer, x, compare, use_oracle=False)
    if check.status == VStatus.FAILED:
        return None
    return _Outcome(
        "answer_only",
        (),
        oracle_answer,
        None,
        _vdoc(check.status, f"{ORACLE_NAME} answer; {check.method}"),
    )


def _solved(e: Expr, x: Sym) -> bool:
    """A solved form: values and families (``x = a or x = b + p k or …``,
    ``x \\in \\varnothing``) or every real number."""
    if solution_families(e, x) is not None:
        return True
    return isinstance(e, In) and e.element == x and e.set == REALS


def _answer_check(  # noqa: PLR0917 - the problem, its answer and the checks
    goal: Eq,
    answer: Expr,
    x: Sym,
    compare: Compare,
    use_oracle: bool,
    where: tuple[Expr, ...] = (),
) -> Verification:
    """Every value solves ``goal`` and none is missing (where the
    conditions ``where`` on the parameters hold): by a certificate
    (Sturm's count for a polynomial), else by substitution and agreement
    with SymPy's solutions (``unknown`` when that cannot be had)."""
    direct = same_solutions(goal, answer, x, compare, where)
    if direct.status != VStatus.UNKNOWN:
        return direct
    found = solution_families(answer, x)
    values = None if found is None else (*found[0], *(_family_value(f) for f in found[1]))
    statuses: list[VStatus] = []
    for v in values or ():
        if _outside_domain(goal, x, v):
            return Verification(
                VStatus.FAILED, "a solution is outside the domain: a side is undefined there"
            )
        check = compare(substitute(sub(goal.lhs, goal.rhs), {x: v}), Int(0), where)
        if check.status == VStatus.FAILED:
            return Verification(
                VStatus.FAILED, f"a solution does not satisfy the equation: {check.method}"
            )
        statuses.append(check.status)
    satisfied = _weakest(None, min(statuses, key=_ORDER.index)) if statuses else VStatus.PASSED
    if values is None:
        what = "the solutions are not a list of values to substitute"
    elif values:
        what = "each solution satisfies the equation"
    else:
        what = "no solution to substitute"
    oracle_answer = _oracle_solutions(goal, x) if use_oracle else None
    if oracle_answer is None:
        return Verification(VStatus.UNKNOWN, f"{what}; completeness not checked")
    agree = same_solutions(answer, oracle_answer, x, compare)
    if agree.status == VStatus.FAILED:
        return Verification(VStatus.FAILED, f"{ORACLE_NAME} finds other solutions")
    return Verification(
        _weakest(satisfied, agree.status), f"{what}; {ORACLE_NAME} finds the same solutions"
    )


def _family_value(family: tuple[Expr, Expr]) -> Expr:
    """``a + p k`` for the family ``(a, p)``: substituted with ``k`` a symbol,
    the check evaluates it at several integers ``k``."""
    start, period = family
    return Add((start, mul(period, FAMILY_INDEX)))


def _oracle_solutions(goal: Eq, x: Sym) -> Expr | None:
    """SymPy's real solutions, without the values where ``goal`` is not
    defined: SymPy cancels ``\\frac{x}{x}`` to 1, so it can list such a
    value; each one dropped is proven not to be a solution."""
    from incal import oracle  # noqa: PLC0415 - SymPy loads lazily

    if _unreadable(goal, x):
        return None
    try:
        found = oracle.solve_real(goal, x)
    except (oracle.OracleError, TypeError, ValueError, NotImplementedError):
        return None
    values = finite_values(found, x)
    if not values:
        return found
    kept = [v for v in values if not _outside_domain(goal, x, v)]
    if len(kept) == len(values):
        return found
    if not kept:
        return In(x, EMPTY_SET)
    items = tuple(Eq(x, v) for v in kept)
    return items[0] if len(items) == 1 else Or(items)


UNREADABLE_DEGREE = 4
"""ADR-0017 §7: SymPy is not asked to solve a polynomial equation with an
irreducible factor of this degree or more (radical forms nobody reads, and
``solveset`` can take its whole time limit)."""


def _unreadable(goal: Eq, x: Sym) -> bool:
    from incal import oracle  # noqa: PLC0415 - SymPy loads lazily

    try:
        degrees = oracle.irreducible_degrees(sub(goal.lhs, goal.rhs), x)
    except (oracle.OracleError, TypeError, ValueError, NotImplementedError):
        return False
    return any(n >= UNREADABLE_DEGREE for n in degrees)


def _outside_domain(goal: Eq, x: Sym, v: Expr) -> bool:
    """Is ``v`` proven to break a condition of the domain of ``goal``
    (a denominator 0, a negative radicand of an even root, a logarithm of
    a number that is not positive)?"""
    conditions = domain_conditions(goal, x)
    return any(holds_at(c, x, v) is False for c in conditions or ())


# -- inequalities (ADR-0017 §4, P4.6) -------------------------------------------------------
def _solve_inequality_problem(
    source: str, problem: Problem, bundle: Bundle, clock: _Clock, use_oracle: bool
) -> SolutionDoc:
    """Steps to the real solutions in interval notation, verified step by
    step; the answer is checked on its own (the sign certificate, else test
    points and agreement with SymPy's set). The inequality form of the
    answer is its alternate form."""
    goal, x = problem.goal, problem.variable
    assert x is not None
    ctx = Context(variable=x, locale=bundle.locale)
    found = solve_inequality(goal, x, ctx)
    clock.lap("steps")
    symbolic = _symbolic_check() if use_oracle else None

    def compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
        return equivalent(a, b, symbolic, where)

    derivation = None if found is None else verify_derivation(found, symbolic, unknown=x)
    if problem.parameters:
        outcome = _decide_parametric(goal, x, derivation, compare)
    else:
        outcome = _decide_inequality(goal, x, derivation, compare, use_oracle)
    clock.lap("verify")
    steps = steps_doc(outcome.steps, bundle) if outcome.steps else []
    answer: AnswerDoc | None = None
    if outcome.answer is not None:
        written = inequality_form(outcome.answer, x)
        alt = [math_doc(written)] if written is not None else []
        answer = AnswerDoc(
            latex=to_latex(outcome.answer), text=to_text(outcome.answer), alt_forms=alt
        )
        if outcome.cases:
            _main_case(answer, outcome.cases, bundle)
    clock.lap("present")
    return SolutionDoc(
        schema=SCHEMA_ID,
        status=outcome.status,
        engine_version=engine_version(),
        problem=_problem_doc(source, problem),
        assumptions=[],
        answer=answer,
        conditions=[math_doc(c) for c in outcome.conditions],
        verification=outcome.verification,
        steps=steps,
    )


def _decide_inequality(
    goal: Expr, x: Sym, d: Derivation | None, compare: Compare, use_oracle: bool
) -> _Outcome:
    """As :func:`_decide_equation`, for an answer in interval notation."""
    if d is not None and is_set_answer(d.result, x):
        step_status = worst_status(d.steps) if d.steps else VStatus.PASSED
        if step_status != VStatus.FAILED:
            check = _set_answer_check(goal, d.result, x, compare, use_oracle)
            if check.status != VStatus.FAILED:
                return _Outcome(
                    "full_steps",
                    d.steps,
                    d.result,
                    None,
                    _vdoc(_weakest(step_status, check.status), f"steps; {check.method}"),
                )
    if use_oracle:
        oracle_answer = _oracle_set(goal, x)
        if oracle_answer is not None:
            check = _set_answer_check(goal, oracle_answer, x, compare, use_oracle=False)
            if check.status != VStatus.FAILED:
                return _Outcome(
                    "answer_only",
                    (),
                    oracle_answer,
                    None,
                    _vdoc(check.status, f"{ORACLE_NAME} answer; {check.method}"),
                )
    return _Outcome("unsolved", (), None, None, _vdoc(VStatus.UNKNOWN, "no verified answer"))


def _set_answer_check(
    goal: Expr, answer: Expr, x: Sym, compare: Compare, use_oracle: bool
) -> Verification:
    """The answer has exactly the solutions of ``goal``: by a certificate
    (the sign certificate decides inequalities of rational functions), else
    by test points (inside each piece, at each end and just beside it) and
    agreement with SymPy's set (``unknown`` without it)."""
    direct = same_solutions(goal, answer, x, compare)
    if direct.status != VStatus.UNKNOWN:
        return direct
    written = inequality_form(answer, x) or answer
    tested = 0
    for v in _test_points(answer, x):
        want, got = _truth(goal, x, v), _truth(written, x, v)
        if want is None or got is None:
            continue
        if want != got:
            return Verification(
                VStatus.FAILED, f"at x = {to_text(v)} the answer and the inequality differ"
            )
        tested += 1
    what = f"the answer agrees with the inequality at {tested} test points"
    oracle_answer = _oracle_set(goal, x) if use_oracle else None
    if oracle_answer is None:
        return Verification(VStatus.UNKNOWN, f"{what}; completeness not checked")
    agree = same_solutions(answer, oracle_answer, x, compare)
    if agree.status == VStatus.FAILED:
        return Verification(VStatus.FAILED, f"{ORACLE_NAME} finds another set")
    return Verification(
        _weakest(VStatus.NUMERIC, agree.status), f"{what}; {ORACLE_NAME} finds the same set"
    )


def _test_points(answer: Expr, x: Sym) -> list[Expr]:
    """Numbers to test an answer ``x \\in S`` at: a point inside each piece,
    each finite end, and points a little to either side of it."""
    assert isinstance(answer, In)
    s = answer.set
    items = s.items if isinstance(s, Union) else (s,)
    points: list[Expr] = []
    small = Rat(1, 1000)
    for item in items:
        if isinstance(item, FiniteSet):
            for v in item.items:
                points.extend((v, sub(v, small), add(v, small)))
        elif isinstance(item, Interval):
            ends = [e for e in (item.lo, item.hi) if is_number(e)]
            for e in ends:
                points.extend((e, sub(e, small), add(e, small)))
            if len(ends) == 2:
                points.append(Frac(add(item.lo, item.hi), Int(2)))
            elif ends:
                points.append(add(ends[0], Int(1)) if is_number(item.lo) else sub(ends[0], Int(1)))
            else:
                points.append(Int(0))
    if not items or s == REALS:
        points.append(Int(0))
    return points


def _truth(statement: Expr, x: Sym, v: Expr) -> bool | None:
    """Does ``statement`` hold at ``x = v`` (``None``: cannot tell)?"""
    if isinstance(statement, (And, Or)):
        values = [_truth(i, x, v) for i in statement.items]
        if isinstance(statement, And):
            return False if False in values else (None if None in values else True)
        return True if True in values else (None if None in values else False)
    if isinstance(statement, In) and statement.element == x:
        return True if statement.set == REALS else (False if statement.set == EMPTY_SET else None)
    return holds_at(statement, x, v)


def _oracle_set(goal: Expr, x: Sym) -> Expr | None:
    """SymPy's real solutions of an inequality as ``x \\in S``."""
    from incal import oracle  # noqa: PLC0415 - SymPy loads lazily

    try:
        found = oracle.solve_real(goal, x)
    except (oracle.OracleError, TypeError, ValueError, NotImplementedError):
        return None
    return found if is_set_answer(found, x) else None


# -- systems (ADR-0017 §6, P4.7) -----------------------------------------------------------
def _solve_system_problem(
    source: str, problem: Problem, bundle: Bundle, clock: _Clock, use_oracle: bool
) -> SolutionDoc:
    """Steps to the real solutions of a system, verified step by step; the
    answer is checked on its own (exactly for a linear system, else each
    solution substituted and SymPy's solutions compared). The points are
    the alternate form: ``(x, y) = (3, 2)``, or the set of them."""
    goal, unknowns = problem.goal, problem.unknowns
    ctx = Context(variable=unknowns[0], locale=bundle.locale)
    found = solve_system(goal, unknowns, ctx)
    clock.lap("steps")
    symbolic = _symbolic_check() if use_oracle else None

    def compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
        return equivalent(a, b, symbolic, where)

    derivation = None if found is None else verify_derivation(found, symbolic, unknowns=unknowns)
    if problem.parameters:
        outcome = _decide_parametric_system(goal, unknowns, derivation, compare)
    else:
        outcome = _decide_system(goal, unknowns, derivation, compare, use_oracle)
    clock.lap("verify")
    steps = steps_doc(outcome.steps, bundle) if outcome.steps else []
    answer: AnswerDoc | None = None
    if outcome.answer is not None:
        alt = _points_form(outcome.answer, unknowns)
        answer = AnswerDoc(
            latex=to_latex(outcome.answer),
            text=to_text(outcome.answer),
            alt_forms=[] if alt is None else [math_doc(alt)],
        )
        if outcome.cases:
            _main_case(answer, outcome.cases, bundle)
    clock.lap("present")
    return SolutionDoc(
        schema=SCHEMA_ID,
        status=outcome.status,
        engine_version=engine_version(),
        problem=_problem_doc(source, problem),
        assumptions=[],
        answer=answer,
        conditions=[math_doc(c) for c in outcome.conditions],
        verification=outcome.verification,
        steps=steps,
    )


def _points_form(answer: Expr, unknowns: tuple[Sym, ...]) -> Expr | None:
    """The solutions as points: ``(x, y) = (3, 2)``, or ``(x, y) \\in
    \\{(2, 3), (3, 2)\\}`` (none when an unknown is free or there is one
    unknown)."""
    points = system_points(answer, unknowns)
    if len(unknowns) < 2 or not points or any(v is None for p in points for v in p):
        return None
    tuples = [Tuple(tuple(v for v in p if v is not None)) for p in points]
    element = unknowns_of(unknowns)
    if len(tuples) == 1:
        return Eq(element, tuples[0])
    return In(element, FiniteSet(tuple(tuples)))


def _decide_system(
    goal: Expr, unknowns: tuple[Sym, ...], d: Derivation | None, compare: Compare, use_oracle: bool
) -> _Outcome:
    """As :func:`_decide_equation`, for the solved form of a system. The
    answer is written inline in the unknowns' order (``x = 3 \\text{ and }
    y = 2``), the last step's solved form rebuilt from its points."""
    points = None if d is None else system_points(d.result, unknowns)
    if d is not None and points is not None:
        step_status = worst_status(d.steps) if d.steps else VStatus.PASSED
        if step_status != VStatus.FAILED:
            answer = system_answer(points, unknowns)
            check = _system_answer_check(goal, answer, unknowns, compare, use_oracle)
            if check.status != VStatus.FAILED:
                return _Outcome(
                    "full_steps",
                    d.steps,
                    answer,
                    None,
                    _vdoc(_weakest(step_status, check.status), f"steps; {check.method}"),
                )
    if use_oracle:
        oracle_answer = _oracle_system(goal, unknowns)
        if oracle_answer is not None:
            check = _system_answer_check(goal, oracle_answer, unknowns, compare, use_oracle=False)
            if check.status != VStatus.FAILED:
                return _Outcome(
                    "answer_only",
                    (),
                    oracle_answer,
                    None,
                    _vdoc(check.status, f"{ORACLE_NAME} answer; {check.method}"),
                )
    return _Outcome("unsolved", (), None, None, _vdoc(VStatus.UNKNOWN, "no verified answer"))


def _decide_parametric_system(
    goal: Expr, unknowns: tuple[Sym, ...], d: Derivation | None, compare: Compare
) -> _Outcome:
    """ADR-0017 §8 for a system: ``full_steps`` when the steps are verified
    and the answer is certified to have the solutions of the system where
    the conditions the steps state hold; else ``unsolved`` (no SymPy
    answer: it does not say under which conditions it holds)."""
    points = None if d is None else system_points(d.result, unknowns)
    if d is not None and points is not None:
        step_status = worst_status(d.steps) if d.steps else VStatus.PASSED
        free = [c for c in derivation_conditions(d.steps) if all(c.free_of(u) for u in unknowns)]
        where = tuple(free)
        if step_status not in (VStatus.FAILED, VStatus.UNKNOWN):
            answer = system_answer(points, unknowns)
            check = same_system_solutions(goal, answer, unknowns, compare, where)
            if check.status in (VStatus.PASSED, VStatus.NUMERIC):
                return _Outcome(
                    "full_steps",
                    d.steps,
                    answer,
                    None,
                    _vdoc(_weakest(step_status, check.status), f"steps; {check.method}"),
                    conditions=_implied_dropped(where),
                    cases=where,
                )
    return _Outcome("unsolved", (), None, None, _vdoc(VStatus.UNKNOWN, "no verified answer"))


def _system_answer_check(
    goal: Expr, answer: Expr, unknowns: tuple[Sym, ...], compare: Compare, use_oracle: bool
) -> Verification:
    """The answer has exactly the solutions of the system: by a certificate
    (exact for linear equations), else every solution satisfies every
    equation (as an identity in the free unknowns) and SymPy finds the same
    solutions (``unknown`` without it)."""
    direct = same_system_solutions(goal, answer, unknowns, compare)
    if direct.status != VStatus.UNKNOWN:
        return direct
    points = system_points(answer, unknowns)
    if points is None:
        return Verification(VStatus.UNKNOWN, "the answer is not a list of solutions")
    equations = goal.items if isinstance(goal, And) else (goal,)
    statuses: list[VStatus] = []
    for point in points:
        mapping: dict[Expr, Expr] = {
            u: v for u, v in zip(unknowns, point, strict=True) if v is not None
        }
        for eq in equations:
            if not isinstance(eq, Eq):
                return Verification(VStatus.UNKNOWN, "not a system of equations")
            if _undefined_at(eq, mapping):
                return Verification(
                    VStatus.FAILED, "a solution is outside the domain: a side is undefined there"
                )
            check = compare(substitute(difference(eq), mapping), Int(0), ())
            if check.status == VStatus.FAILED:
                return Verification(
                    VStatus.FAILED,
                    f"a solution does not satisfy {to_text(eq)}: {check.method}",
                )
            statuses.append(check.status)
    satisfied = _weakest(None, min(statuses, key=_ORDER.index)) if statuses else VStatus.PASSED
    what = "each solution satisfies every equation" if points else "no solution to substitute"
    oracle_answer = _oracle_system(goal, unknowns) if use_oracle else None
    if oracle_answer is None:
        return Verification(VStatus.UNKNOWN, f"{what}; completeness not checked")
    agree = same_system_solutions(answer, oracle_answer, unknowns, compare)
    if agree.status == VStatus.FAILED:
        return Verification(VStatus.FAILED, f"{ORACLE_NAME} finds other solutions")
    return Verification(
        _weakest(satisfied, agree.status), f"{what}; {ORACLE_NAME} finds the same solutions"
    )


def _undefined_at(eq: Eq, mapping: dict[Expr, Expr]) -> bool:
    """Is a side of ``eq`` proven undefined at the point (a denominator 0, a
    negative radicand of an even root, a logarithm of a number that is not
    positive)? Only decided where every unknown has a number."""
    for _, n in eq.walk():
        condition: tuple[str, Expr] | None = None
        if isinstance(n, Frac) and n.den.free_symbols():
            condition = ("ne", n.den)
        elif isinstance(n, Root) and n.index == Int(2):
            condition = ("ge", n.radicand)
        elif isinstance(n, Apply) and n.fn == "ln" and len(n.args) == 1:
            condition = ("gt", n.args[0])
        if condition is None:
            continue
        kind, e = condition
        value = substitute(e, mapping)
        if value.free_symbols():
            continue
        sign = number_sign(value)
        if sign is None:
            if kind != "ge":
                return True  # zero (or not real) where it must not be
            continue
        if (kind == "gt" and sign[0] <= 0) or (kind == "ge" and sign[0] < 0):
            return True
    return False


def _oracle_system(goal: Expr, unknowns: tuple[Sym, ...]) -> Expr | None:
    """SymPy's real solutions of a system, without the points where an
    equation is undefined (SymPy can cancel ``\\frac{x}{x}`` first)."""
    from incal import oracle  # noqa: PLC0415 - SymPy loads lazily

    try:
        found = oracle.solve_system(goal, unknowns)
    except (oracle.OracleError, TypeError, ValueError, NotImplementedError):
        return None
    points = system_points(found, unknowns)
    if points is None:
        return None
    equations = [e for e in (goal.items if isinstance(goal, And) else (goal,)) if isinstance(e, Eq)]
    kept = [
        p
        for p in points
        if not any(
            _undefined_at(eq, {u: v for u, v in zip(unknowns, p, strict=True) if v is not None})
            for eq in equations
        )
    ]
    return found if len(kept) == len(points) else system_answer(kept, unknowns)


def _solve_iteration_problem(
    source: str, problem: Problem, bundle: Bundle, clock: _Clock
) -> SolutionDoc:
    """A named numerical method (ADR-0017 §9): each iteration a step that
    the verifier recomputes; the root, without ``n``, certified on its own
    (one solution within half a unit of its last digit). A method that
    cannot be carried out, or a step that does not verify, gives no
    answer."""
    goal, x, inputs = problem.goal, problem.variable, problem.iteration
    assert isinstance(goal, Eq) and x is not None and inputs is not None
    ctx = Context(variable=x, locale=bundle.locale)
    task = problem.task
    try:
        found = solve_method(goal, x, task, inputs.starts, inputs.bracket, inputs.count, ctx)
    except MethodError as err:
        return _failure(source, task, "unsolved", _localized(bundle, err.key, str(err)), err.key)
    clock.lap("steps")
    d = verify_derivation(found, None, unknown=x)
    clock.lap("verify")
    status = worst_status(d.steps)
    if status not in {VStatus.PASSED, VStatus.NUMERIC}:
        key = "iteration-unverified"
        return _failure(source, task, "unsolved", _localized(bundle, key, key), key)
    key = "answer-method-iterate" if inputs.count is not None else "answer-method-root"
    answer = AnswerDoc(latex=to_latex(d.result), text=to_text(d.result), alt_forms=[])
    answer["complete"] = False
    answer["note"] = bundle.format(key, {})
    answer["note_key"] = key
    method = "each iteration recomputed"
    last = d.steps[-1].verification
    if inputs.count is None and last is not None:
        method += f"; {last.method}"  # the root
    doc = SolutionDoc(
        schema=SCHEMA_ID,
        status="full_steps",
        engine_version=engine_version(),
        problem=_problem_doc(source, problem),
        assumptions=[],
        answer=answer,
        conditions=[],
        verification=_vdoc(status, method),
        steps=steps_doc(d.steps, bundle),
    )
    clock.lap("present")
    return doc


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


FAMILY_INDEX = Sym("k", Domain.INTEGER)
"""The integer a family of solutions is evaluated at in the answer check."""

RESOURCE_ERRORS = ("solve-too-deep", "solve-out-of-memory")
"""The ``error_key`` of an ``unsolved`` document when the solver ran out of
recursion depth or memory (the fuzzer, tools/fuzz_input.py, reports them)."""


def _resource_failure(source: str, task: str, bundle: Bundle, key: str) -> SolutionDoc:
    return _failure(source, task, "unsolved", _localized(bundle, key, key), key)


def _failure(source: str, task: str, status: SolutionStatus, error: str, key: str) -> SolutionDoc:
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
        error_key=key,
    )


def _localized(
    bundle: Bundle, key: str, fallback: str, params: Mapping[str, Value] | None = None
) -> str:
    try:
        return bundle.format(key, params or {}) if bundle.has(key) else fallback
    except MessageError:
        return fallback


__all__ = ["RESOURCE_ERRORS", "problem_hash", "solve"]
