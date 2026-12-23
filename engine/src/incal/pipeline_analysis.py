"""The pipeline for function analysis, optimization, applications of
integrals and identity proofs (ADR-0018): a problem the router gives with a
:class:`~incal.router.problem.Function` or a
:class:`~incal.router.problem.Region`, to a Solution document.

Each solver writes steps; :func:`incal.verify.analysis.verify_analysis`
checks them, and the answer is checked on its own by the certificate of
its claims (the domain by its conditions and test points). An answer is
given only when that check passes; a case without its method yet (an
interval in several variables, three constraints) is answered
``unsolved`` with ``analysis-not-yet``. Applications of integrals are in
:mod:`incal.pipeline_applications`, identity proofs in
:mod:`incal.pipeline_identities`.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import dataclass, field, replace
from functools import cmp_to_key
from itertools import pairwise
from typing import TYPE_CHECKING, Final

import mpmath

from incal import engine_version
from incal.algebra.values import evaluate
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Param, Step, Verification, VStatus
from incal.ir.build import add, mul
from incal.ir.nodes import (
    EMPTY_SET,
    INTEGERS,
    REALS,
    And,
    Apply,
    Claim,
    Const,
    ConstKind,
    Derivative,
    Domain,
    Eq,
    Expr,
    FiniteSet,
    Frac,
    In,
    Int,
    Interval,
    Le,
    Limit,
    Meta,
    Neg,
    Or,
    Sym,
    Tuple,
    Union,
)
from incal.ir.subst import substitute
from incal.present.document import math_doc, steps_doc
from incal.present.latex import to_latex
from incal.present.messages import Value
from incal.present.schema import SCHEMA_ID, AnswerDoc, AssumptionDoc, MathDoc, SolutionDoc
from incal.present.text import to_text
from incal.router.analysis import OPTIMIZATION_TASKS
from incal.solvers.analysis import AnalysisError, solve_domain, solve_parity, solve_period
from incal.solvers.analysis.asymptotes import (
    cancel_step,
    candidates_step,
    claim_step,
    height,
    limit_step,
    no_limit_step,
    shift_step,
    statements,
)
from incal.solvers.analysis.chart import (
    Cell,
    cells_of,
    chart_step,
    concavity,
    critical_step,
    derivative_steps,
    extrema,
    inflections,
    joined,
    monotonicity,
    one_fraction,
    undefined_step,
    value_steps,
    zeros_step,
)
from incal.solvers.analysis.chart import candidates_step as inflection_candidates_step
from incal.solvers.analysis.common import fact
from incal.solvers.analysis.image import constant_step, images_step, range_step, values_step
from incal.solvers.analysis.optimize import candidates_step as values_at_candidates
from incal.solvers.analysis.optimize import extreme_step
from incal.solvers.derivative import solve_derivative
from incal.solvers.equation import solve_equation
from incal.solvers.inequality import inequality_form, is_set_answer
from incal.verify import equivalent
from incal.verify.analysis import (
    NO_FACTS,
    Constraint,
    Definition,
    Fact,
    Facts,
    answer_check,
    domain_check,
    domain_statement,
    function_domain,
    in_domain,
    interval_items,
    verify_analysis,
)
from incal.verify.asymptotes import (
    Shape,
    cancel_line,
    end_point,
    line,
    line_term,
    minus_line,
    shape,
    slope_quotient,
)
from incal.verify.chart import (
    Numbers,
    critical_check,
    cut_equations,
    derivative_key,
    domain_pieces,
    family_index,
    listed,
    members,
    ordered_points,
    slope_joins,
    statement_values,
    value_of,
)
from incal.verify.check import verify_derivation, worst_status
from incal.verify.image import Order, Segment, merged, period_fact_key, range_check
from incal.verify.image import Value as RangeValue
from incal.verify.limits import NO_LIMIT, is_no_limit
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
    notes: tuple[str, ...] = ()
    """Assumptions the solution states (message keys)."""
    facts: Facts = field(default_factory=dict)
    """The facts the verified steps established (for a check of the
    answer on more than the steps saw, :func:`_on_one_period`)."""


def solve_analysis_problem(
    source: str, problem: Problem, bundle: Bundle, use_oracle: bool = True
) -> SolutionDoc:
    """The Solution document of an ADR-0018 problem."""
    from incal.pipeline import _symbolic_check  # noqa: PLC0415 - imports this module

    if problem.kind == "application":
        from incal.pipeline_applications import solve_application_problem  # noqa: PLC0415

        return solve_application_problem(source, problem, bundle, use_oracle)
    if problem.kind == "identity":
        from incal.pipeline_identities import solve_identity_problem  # noqa: PLC0415

        return solve_identity_problem(source, problem, bundle, use_oracle)
    fn = problem.function
    task = problem.task
    if fn is None or task not in SOLVERS or (fn.constraints and task not in OPTIMIZATION_TASKS):
        return unsolved(source, problem, bundle, "analysis-not-yet")
    try:
        constraints = _constraints(fn.name, fn.variables, fn.constraints)
    except AnalysisError as err:
        return unsolved(source, problem, bundle, err.key)
    d = Definition(fn.name, fn.variables, fn.body, fn.interval, constraints)
    ctx = Context(variable=d.x, locale=bundle.locale)
    symbolic = _symbolic_check() if use_oracle else None

    def compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
        return equivalent(a, b, symbolic, where)

    try:
        found = SOLVERS[task](d, ctx, symbolic, compare, use_oracle)
    except AnalysisError as err:
        return unsolved(source, problem, bundle, err.key)
    if found.answer is None or found.status == "unsolved":
        return unsolved(source, problem, bundle, "analysis-unverified")
    return _document(source, problem, bundle, d, found)


def _constraints(
    name: str, variables: tuple[Sym, ...], equations: tuple[Eq, ...]
) -> tuple[Constraint, ...]:
    """The constraints of an optimization problem as ``g(x, y) = c``."""
    if not equations:
        return ()
    from incal.pipeline_lagrange import constraints_of  # noqa: PLC0415 - imports this module

    return constraints_of(name, variables, equations)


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
        "full_steps",
        verified.steps,
        answer,
        Verification(status, f"steps; {found.method}"),
        facts=facts,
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


# -- critical points, monotonicity, local extrema (P4.9c) ---------------------------------
@dataclass(frozen=True)
class _Study:
    """What the steps of a sign chart found (:func:`_study`)."""

    steps: tuple[Step, ...]
    facts: Facts
    critical: Expr
    cells: list[list[Cell]] | None
    answer_only: bool
    notes: tuple[str, ...]
    first: Expr | None = None
    """``f'`` as written (the slope, for the concavity's joins)."""


def _equation_outcome(  # noqa: PLR0917 - the equation and the checks
    goal: Eq, x: Sym, ctx: Context, symbolic: SymbolicCheck | None, compare: Compare, oracle: bool
) -> tuple[Expr, tuple[Step, ...], Verification, bool] | None:
    """The equation pipeline on ``goal``: its solutions, steps, verification
    and whether they are SymPy's alone (``None``: unsolved)."""
    from incal.pipeline import _decide_equation  # noqa: PLC0415 - imports this module

    solved = solve_equation(goal, x, ctx)
    derivation = None if solved is None else verify_derivation(solved, symbolic, unknown=x)
    outcome = _decide_equation(goal, x, derivation, compare, oracle)
    if outcome.answer is None or outcome.status == "unsolved":
        return None
    v = Verification(VStatus(outcome.verification["status"]), outcome.verification["method"])
    if outcome.status == "full_steps" and v.status is VStatus.UNKNOWN:
        # without SymPy the answer check leaves completeness open; a chain
        # of verified steps from the equation to its solutions closes it
        chained = _chain_status(goal, outcome.answer, outcome.steps)
        if chained is not None:
            v = Verification(chained, "a verified chain of steps to the solutions")
    return outcome.answer, outcome.steps, v, outcome.status == "answer_only"


def _chain_status(goal: Expr, answer: Expr, steps: tuple[Step, ...]) -> VStatus | None:
    """The weakest status of steps that lead from ``goal`` to ``answer``,
    each verified (each keeps the solutions); ``None`` otherwise."""
    if not steps or steps[0].before != goal or steps[-1].after != answer:
        return None
    if any(a.after != b.before for a, b in pairwise(steps)):
        return None
    statuses = [s.verification.status if s.verification else VStatus.UNKNOWN for s in steps]
    if not all(st in (VStatus.PASSED, VStatus.NUMERIC) for st in statuses):
        return None
    return min(statuses, key=_ORDER.index)


def _study(
    d: Definition,
    ctx: Context,
    symbolic: SymbolicCheck | None,
    compare: Compare,
    oracle: bool,
    *,
    chart: bool,
    order: int = 1,
) -> _Study:
    """The domain, ``f'``, its zeros and the points where it is not
    defined, the critical points and (with ``chart``) the sign chart. With
    ``order`` 2, ``f''`` in place of ``f'``: its zeros, where it is not
    defined, the points inside the domain and its sign chart."""
    x = d.x
    errors = _ERRORS[order]
    if len(d.variables) != 1:
        raise AnalysisError("analysis-not-yet", "several variables: P4.9d")
    facts: dict[Expr, Fact] = {}
    steps: list[Step] = []
    answer_only = False
    domain = _domain_fact(d, ctx, symbolic, compare, steps=steps, facts=facts)
    # the derivative
    found = solve_derivative(Derivative(d.body, x), ctx)
    if found is None:
        raise AnalysisError("analysis-derivative-unsolved", "no derivative")
    derived = verify_derivation(found, symbolic)
    status = worst_status(derived.steps) if derived.steps else VStatus.PASSED
    if status not in (VStatus.PASSED, VStatus.NUMERIC):
        raise AnalysisError("analysis-derivative-unsolved", "the derivative is not verified")
    tidy = one_fraction(derived.result, x)
    written = tidy if tidy is not None else derived.result
    steps.extend(derivative_steps(d, derived.result, derived.steps, tidy))
    facts[derivative_key(d)] = Fact(written, Verification(status, "the derivative's steps"))
    first = written
    if order == 2:
        written = _second_derivative(d, first, ctx, symbolic, steps=steps, facts=facts)
    # f'(x) = 0
    goal = Eq(written, Int(0))
    zeros = _equation_outcome(goal, x, ctx, symbolic, compare, oracle)
    if zeros is None:
        raise AnalysisError(errors.unsolved, "the derivative = 0 is not solved")
    zeros_answer, zero_steps, zeros_ok, alone = zeros
    answer_only = answer_only or alone
    facts[goal] = Fact(zeros_answer, zeros_ok)
    steps.append(zeros_step(d, written, zero_steps, zeros_answer, order))
    zero_values = statement_values(zeros_answer, x)
    if zero_values is None:
        raise AnalysisError(errors.constant, "the derivative is 0 on an interval")
    # where f' is not defined
    cuts = cut_equations(d, written, order=order)
    if cuts is None:
        raise AnalysisError("domain-unsupported", "a derivative whose domain is not modelled")
    undefined: list[tuple[Eq, Expr, tuple[Step, ...], list[Expr]]] = []
    for eq in cuts[0]:
        solved = _equation_outcome(eq, x, ctx, symbolic, compare, oracle)
        if solved is None:
            raise AnalysisError(errors.undefined, "a cut equation is not solved")
        eq_answer, eq_steps, eq_ok, alone = solved
        answer_only = answer_only or alone
        facts[eq] = Fact(eq_answer, eq_ok)
        values = statement_values(eq_answer, x)
        if values is None:
            raise AnalysisError(errors.undefined, "not a list of points")
        undefined.append((eq, eq_answer, eq_steps, values))
    n = Numbers(compare)
    pieces = domain_pieces(domain, x, n)
    if pieces is None:
        raise AnalysisError("analysis-periodic", "families of points left out of the domain")
    points: list[list[Expr]] = []
    inside: list[list[Expr]] = [[] for _ in range(len(undefined) + 1)]  # 0: the zeros
    for piece in pieces:
        here: list[Expr] = []
        for i, values in enumerate([zero_values, *(u[3] for u in undefined)]):
            for v in values:
                listed_members = members(n, v, piece.lo, piece.hi)
                if listed_members is None:
                    return _families_study(
                        d, steps, facts, zeros_answer, undefined, chart=chart, order=order
                    )
                if family_index(v) is not None:
                    listed_members = [_tidy(m, ctx) for m in listed_members]
                here.extend(listed_members)
                inside[i].extend(listed_members)
        ordered = ordered_points(here, n)
        if ordered is None:
            raise AnalysisError("critical-unsolved", "points that cannot be ordered")
        points.append(ordered)
    # the equations a reader sees: those of f' as written with a solution, and
    # the verifier's others only for points they alone give
    visible = cut_equations(d, written, order=order, only_written=True)
    seen = {} if visible is None else dict.fromkeys(visible[0])
    shown = [i for i, u in enumerate(undefined) if u[0] in seen and u[3]]
    covered = [*inside[0], *(m for i in shown for m in inside[i + 1])]
    for i, _ in enumerate(undefined):
        if i not in shown and any(
            not any(n.sign(m, c) == 0 for c in covered) for m in inside[i + 1]
        ):
            shown.append(i)
            covered.extend(inside[i + 1])
    shown.sort()
    for i in shown:
        eq, eq_answer, eq_steps, _ = undefined[i]
        steps.append(undefined_step(eq, eq_steps, eq_answer, d, order))
    critical: list[Expr] = []
    for c in (c for piece in points for c in piece):
        if order == 2 or any(n.sign(c, z) == 0 for z in inside[0]):
            critical.append(c)  # f''(c) = 0, or not defined: every cut point
        elif value_of(substitute(written, {x: c})) is None:
            critical.append(c)  # f'(c) is not defined
    found_values = [v for v in zero_values if family_index(v) is None] + [
        v for i in shown for v in undefined[i][3] if family_index(v) is None
    ]
    all_cuts = [c for piece in points for c in piece]
    left_out = [v for v in found_values if not any(n.sign(v, c) == 0 for c in all_cuts)]
    before = joined([zeros_answer, *(undefined[i][1] for i in shown)], x)
    if order == 1:
        steps.append(critical_step(before, critical, x, _once(left_out, n)))
    else:
        steps.append(inflection_candidates_step(d, before, critical, _once(left_out, n)))
    ends = any((p.lo is not None and p.lo_in) or (p.hi is not None and p.hi_in) for p in pieces)
    notes = ("assume-critical-interior",) if ends and order == 1 else ()
    cells = None
    if chart:
        cells = cells_of(pieces, points, written, x, ctx=ctx, n=n)
        if cells is None:
            raise AnalysisError("analysis-sign-undecided", "a sign is not decided")
        if not any(cells):
            raise AnalysisError("analysis-no-interval", "no interval in the domain")
        steps.append(chart_step(d, cells, all_cuts, order))
    return _Study(tuple(steps), facts, listed(critical, x), cells, answer_only, notes, first)


def _domain_fact(
    d: Definition,
    ctx: Context,
    symbolic: SymbolicCheck | None,
    compare: Compare,
    *,
    steps: list[Step],
    facts: dict[Expr, Fact],
) -> Expr:
    """The domain, as the first step and a fact (verified by the domain
    certificate)."""
    where = domain_statement(d)
    if where is None:
        raise AnalysisError("domain-unsupported", "a part whose domain is not modelled")
    domain = verify_analysis(solve_domain(d, ctx), d, symbolic)
    domain_ok = domain_check(domain.result, d, compare, domain.steps)
    if domain_ok.status not in (VStatus.PASSED, VStatus.NUMERIC):
        raise AnalysisError("domain-unsolved", "the domain is not verified")
    facts[where] = Fact(domain.result, domain_ok)
    steps.append(
        fact(
            "fn.domain-of",
            "fn-domain-of",
            d.equation,
            domain.result,
            {"f": d.call},
            children=domain.steps,
        )
    )
    return domain.result


@dataclass(frozen=True)
class _Errors:
    """The error keys of a study of ``f'`` or ``f''``."""

    unsolved: str
    constant: str
    undefined: str
    periodic: str


_ERRORS: Final = {
    1: _Errors(
        "critical-unsolved", "analysis-constant", "critical-undefined-unsolved", "analysis-periodic"
    ),
    2: _Errors(
        "inflection-unsolved",
        "analysis-linear",
        "inflection-undefined-unsolved",
        "inflection-periodic",
    ),
}


def _second_derivative(
    d: Definition,
    first: Expr,
    ctx: Context,
    symbolic: SymbolicCheck | None,
    *,
    steps: list[Step],
    facts: dict[Expr, Fact],
) -> Expr:
    """``f''``: the derivative solver on ``f'`` as written, its steps and
    its fact; the result as one fraction when it has denominators."""
    x = d.x
    found = solve_derivative(Derivative(first, x), ctx)
    if found is None:
        raise AnalysisError("analysis-second-derivative-unsolved", "no second derivative")
    derived = verify_derivation(found, symbolic)
    status = worst_status(derived.steps) if derived.steps else VStatus.PASSED
    if status not in (VStatus.PASSED, VStatus.NUMERIC):
        raise AnalysisError(
            "analysis-second-derivative-unsolved", "the second derivative is not verified"
        )
    tidy = one_fraction(derived.result, x)
    written = tidy if tidy is not None else derived.result
    steps.extend(derivative_steps(d, derived.result, derived.steps, tidy, order=2))
    facts[derivative_key(d, 2)] = Fact(
        written, Verification(status, "the second derivative's steps")
    )
    return written


def _tidy(value: Expr, ctx: Context) -> Expr:
    """A member of a family, simplified (``\\frac{\\pi}{4} + \\pi \\cdot 1`` is
    ``\\frac{5\\pi}{4}``)."""
    found = next(iter(evaluate.run(value, ctx)), None)
    return found.result if found is not None else value


def _once(values: list[Expr], n: Numbers) -> list[Expr]:
    out: list[Expr] = []
    for v in values:
        if not any(n.sign(v, w) == 0 for w in out):
            out.append(v)
    return out


def _families_study(
    d: Definition,
    steps: list[Step],
    facts: dict[Expr, Fact],
    zeros: Expr,
    undefined: list[tuple[Eq, Expr, tuple[Step, ...], list[Expr]]],
    *,
    chart: bool,
    order: int,
) -> _Study:
    """Families of critical points without a bounded interval: the zeros of
    ``f'`` themselves, when ``f`` and ``f'`` are defined everywhere."""
    if order == 2:
        raise AnalysisError(_ERRORS[2].periodic, "a family of points in an unbounded interval")
    if chart or d.interval is not None or function_domain(d.body, d.x) != ():
        raise AnalysisError("analysis-periodic", "a family of points in an unbounded interval")
    if any(u[3] for u in undefined):
        raise AnalysisError("analysis-periodic", "f' is not defined at some points")
    return _Study(tuple(steps), facts, zeros, None, False, ())


def _critical_points(
    d: Definition, ctx: Context, symbolic: SymbolicCheck | None, compare: Compare, oracle: bool
) -> _Found:
    if len(d.variables) != 1:
        from incal.pipeline_several import critical_points  # noqa: PLC0415 - imports this module

        return critical_points(d, ctx, symbolic, compare, oracle)
    study = _study(d, ctx, symbolic, compare, oracle, chart=False)
    derivation = Derivation(d.equation, study.critical, study.steps, float(len(study.steps)))
    found = _decided(
        d,
        derivation,
        lambda a, _steps: critical_check(a, d, compare, study.facts),
        symbolic,
        study.facts,
    )
    return _finished(found, study)


def _monotonicity(
    d: Definition, ctx: Context, symbolic: SymbolicCheck | None, compare: Compare, oracle: bool
) -> _Found:
    study = _study(d, ctx, symbolic, compare, oracle, chart=True)
    assert study.cells is not None
    answer, step = monotonicity(study.cells, _cells_tuple(study))
    return _claimed(d, study, answer, step, symbolic, compare, notes=False)


def _extrema(
    d: Definition, ctx: Context, symbolic: SymbolicCheck | None, compare: Compare, oracle: bool
) -> _Found:
    if len(d.variables) != 1:
        from incal.pipeline_several import extrema as several  # noqa: PLC0415 - imports this module

        return several(d, ctx, symbolic, compare, oracle)
    study = _study(d, ctx, symbolic, compare, oracle, chart=True)
    assert study.cells is not None
    answer, step = extrema(d, study.cells, _cells_tuple(study), ctx)
    return _claimed(d, study, answer, step, symbolic, compare, notes=True)


def _concavity(
    d: Definition, ctx: Context, symbolic: SymbolicCheck | None, compare: Compare, oracle: bool
) -> _Found:
    study = _study(d, ctx, symbolic, compare, oracle, chart=True, order=2)
    assert study.cells is not None
    answer, step = concavity(d, study.cells, _cells_tuple(study), _apart(d, study, compare))
    return _claimed(d, study, answer, step, symbolic, compare, notes=False)


def _apart(d: Definition, study: _Study, compare: Compare) -> list[list[bool]]:
    """For each cut point of the chart of ``f''``: do neighbouring cells of
    one sign stay apart there (the slope jumps against the concavity)?"""
    assert study.cells is not None and study.first is not None
    n = Numbers(compare)
    out: list[list[bool]] = []
    for piece in study.cells:
        flags: list[bool] = []
        for a, b in pairwise(piece):
            joins = True
            if a.sign == b.sign and a.hi is not None:
                found = slope_joins(study.first, d.x, a.hi, a.sign, n)
                if found is None:
                    raise AnalysisError("analysis-sign-undecided", "a jump of f' is not decided")
                joins = found
            flags.append(not joins)
        out.append(flags)
    return out


def _inflection_points(
    d: Definition, ctx: Context, symbolic: SymbolicCheck | None, compare: Compare, oracle: bool
) -> _Found:
    study = _study(d, ctx, symbolic, compare, oracle, chart=True, order=2)
    assert study.cells is not None
    answer, step = inflections(d, study.cells, _cells_tuple(study), ctx)
    return _claimed(d, study, answer, step, symbolic, compare, notes=False)


# -- asymptotes (P4.9c-3) -------------------------------------------------------------------
@dataclass
class _Limits:
    """The limits of an asymptote problem, each worked out by the limit
    pipeline and filed as a fact; ``partial`` once the oracle closed a gap."""

    d: Definition
    ctx: Context
    symbolic: SymbolicCheck | None
    oracle: bool
    facts: dict[Expr, Fact]
    partial: bool = False
    error: str = "asymptotes-limit-unsolved"
    """The refusal when a limit is not found."""

    def find(
        self,
        expr: Expr,
        point: Expr,
        side: str | None,
        key: str,
        *,
        shown: Expr | None = None,
        cancel: tuple[Expr, Step] | None = None,
    ) -> tuple[Expr, Step]:
        """The limit of ``expr`` and the step that finds it; with ``cancel``
        (``expr`` with like terms cancelled, and the step that does it), the
        limit of that expression instead."""
        from incal.pipeline import _decide_limit  # noqa: PLC0415 - imports this module

        goal = Limit(expr, self.d.x, point, side)
        solved = goal if cancel is None else Limit(cancel[0], self.d.x, point, side)
        outcome = _decide_limit(solved, self.ctx, self.symbolic, self.oracle)
        if outcome.answer is None or outcome.status not in ("full_steps", "partial_steps"):
            raise AnalysisError(self.error, "a limit is not found")
        self.partial = self.partial or outcome.status == "partial_steps"
        v = outcome.verification
        status, method = VStatus(v["status"]), v["method"]
        if status is VStatus.UNKNOWN:
            # "does not exist" has no value to compare: the chain of verified
            # steps that shows it (witnesses) decides
            chained = _chain_status(solved, outcome.answer, outcome.steps)
            if chained is not None:
                status, method = chained, "a verified chain of steps to the limit"
        self.facts[goal] = Fact(outcome.answer, Verification(status, method))
        children = outcome.steps if cancel is None else (cancel[1], *outcome.steps)
        step = limit_step(self.d, goal, outcome.answer, children, key=key, shown=shown)
        return outcome.answer, step


def _asymptotes(
    d: Definition, ctx: Context, symbolic: SymbolicCheck | None, compare: Compare, oracle: bool
) -> _Found:
    """The vertical asymptotes (where the domain ends and a one-sided limit
    is infinite), the horizontal ones (finite limits at ``±∞``) and the
    slant ones (``m`` and ``b`` where ``f \\to ±∞``)."""
    if len(d.variables) != 1:
        raise AnalysisError("analysis-not-yet", "several variables: P4.9d")
    facts: dict[Expr, Fact] = {}
    steps: list[Step] = []
    domain = _domain_fact(d, ctx, symbolic, compare, steps=steps, facts=facts)
    where = shape(domain, d, compare)
    if isinstance(where, Verification):
        family = any(k.domain is Domain.INTEGER for k in domain.free_symbols())
        key = "asymptotes-periodic" if family else "asymptotes-unsolved"
        raise AnalysisError(key, where.method)
    limits = _Limits(d, ctx, symbolic, oracle, facts)
    n = Numbers(compare)
    vertical = _vertical(d, where, domain, limits, steps)
    horizontal, at_infinity = _horizontal(d, where, domain, limits, steps=steps, n=n)
    slant = _slant(d, at_infinity, limits, steps, compare)
    answer = Tuple((vertical, horizontal, slant), Meta(hints=("parts",)))
    derivation = Derivation(d.equation, answer, tuple(steps), float(len(steps)))
    found = _decided(
        d, derivation, lambda a, _steps: answer_check(a, d, compare, facts), symbolic, facts
    )
    if found.status == "full_steps" and limits.partial:
        found = replace(found, status="partial_steps")
    return found


def _vertical(
    d: Definition, where: Shape, domain: Expr, limits: _Limits, steps: list[Step]
) -> Claim:
    """The candidates, their one-sided limits and the vertical asymptotes."""
    x = d.x
    points = [c.point for c in where.candidates]
    steps.append(candidates_step(d, domain, points))
    shift = None if where.shift is None else _tidy(where.shift, limits.ctx)
    if shift is not None:
        steps.append(shift_step(d, shift))
    lines: list[Expr] = []
    holes: list[Expr] = []
    for c in where.candidates:
        shown = [_tidy(p, limits.ctx) for p in c.points] or [c.point]
        hits: list[Expr] = []
        for p in shown:
            infinite = False
            for side in c.sides:
                key = "fn-limit-left" if side == "-" else "fn-limit-right"
                value, step = limits.find(d.body, p, side, key)
                steps.append(step)
                infinite = infinite or _infinite(value) != 0
            (hits if infinite else holes).append(p)
        k = family_index(c.point)
        if k is None:
            lines.extend(Eq(x, h) for h in hits)
        elif len(hits) == len(shown):
            lines.append(Eq(x, c.point))
        else:
            assert shift is not None
            lines.extend(Eq(x, add(h, mul(shift, k))) for h in hits)
    claim = Claim("vertical_asymptotes", tuple(lines))
    if lines:
        key = "fn-vertical-asymptotes-holes" if holes else "fn-vertical-asymptotes"
    else:
        key = "fn-vertical-asymptotes-holes-only" if holes else "fn-vertical-asymptotes-none"
    steps.append(claim_step(d, listed(points, x), claim, key=key, lines=lines, holes=holes))
    return claim


def _horizontal(
    d: Definition, where: Shape, domain: Expr, limits: _Limits, *, steps: list[Step], n: Numbers
) -> tuple[Claim, list[tuple[int, Expr]]]:
    """The limits at ``±∞`` and the horizontal asymptotes; the limits for
    the slant ones."""
    x = d.x
    at_infinity: list[tuple[int, Expr]] = []
    values: list[Expr] = []
    if where.shift is not None:
        steps.append(no_limit_step(d, Limit(d.body, x, end_point(1), None), NO_LIMIT))
    else:
        for side in where.ends:
            value, step = limits.find(d.body, end_point(side), None, "fn-limit-infinity")
            steps.append(step)
            at_infinity.append((side, value))
            if _infinite(value) or is_no_limit(value):
                continue
            if not any(n.sign(value, v) == 0 for v in values):
                values.append(value)
    lines: list[Expr] = [Eq(height(d), v) for v in values]
    claim = Claim("horizontal_asymptotes", tuple(lines))
    if not where.ends:
        steps.append(claim_step(d, domain, claim, key="fn-horizontal-bounded", lines=lines))
    elif where.shift is not None:
        steps.append(
            claim_step(d, steps[-1].after, claim, key="fn-horizontal-periodic", lines=lines)
        )
    else:
        before = statements(
            [Eq(Limit(d.call, x, end_point(side), None), v) for side, v in at_infinity]
        )
        key = "fn-horizontal-asymptotes" if lines else "fn-horizontal-asymptotes-none"
        steps.append(claim_step(d, before, claim, key=key, lines=lines))
    return claim, at_infinity


def _slant(
    d: Definition,
    at_infinity: list[tuple[int, Expr]],
    limits: _Limits,
    steps: list[Step],
    compare: Compare,
) -> Claim:
    """Where ``f \\to ±∞``: ``m``, then ``b``, and the slant asymptotes."""
    x = d.x
    kept: list[Expr] = []
    found: list[Expr] = []
    for side, value in at_infinity:
        if not _infinite(value):
            continue
        end = end_point(side)
        m, step = limits.find(
            slope_quotient(d.body, x), end, None, "fn-slant-slope", shown=Frac(d.call, x)
        )
        steps.append(step)
        found.append(Eq(Limit(Frac(d.call, x), x, end, None), m))
        if _infinite(m) or is_no_limit(m) or Numbers(compare).sign(m, Int(0)) == 0:
            continue
        shown = minus_line(d.call, m, x)
        difference = minus_line(d.body, m, x)
        rest = cancel_line(d.body, m, x)
        cancel = None if rest is None else (rest, cancel_step(d, difference, rest, line_term(m, x)))
        b, step = limits.find(
            difference, end, None, "fn-slant-intercept", shown=shown, cancel=cancel
        )
        steps.append(step)
        found.append(Eq(Limit(shown, x, end, None), b))
        if _infinite(b) or is_no_limit(b):
            continue
        new = line(m, b, x)
        if not any(compare(new, old, ()).status is VStatus.PASSED for old in kept):
            kept.append(new)
    lines: list[Expr] = [Eq(height(d), v) for v in kept]
    claim = Claim("slant_asymptotes", tuple(lines))
    if found:
        key = "fn-slant-asymptotes" if lines else "fn-slant-asymptotes-none"
        steps.append(claim_step(d, statements(found), claim, key=key, lines=lines))
    return claim


def _infinite(e: Expr) -> int:
    """``1`` for ``∞``, ``-1`` for ``-∞``, else 0."""
    if isinstance(e, Neg):
        return -_infinite(e.arg)
    if isinstance(e, Const) and e.kind is ConstKind.INF:
        return 1
    if isinstance(e, Const) and e.kind is ConstKind.NEG_INF:
        return -1
    return 0


# -- range (P4.9c-4) --------------------------------------------------------------------------
def _range(
    d: Definition, ctx: Context, symbolic: SymbolicCheck | None, compare: Compare, oracle: bool
) -> _Found:
    """The range (:func:`_range_on`); for a periodic function with
    infinitely many critical points on ℝ, the range on one period
    ``[0, P]``, which is the range on the whole domain because
    ``f(x + P) = f(x)``."""
    if d.body.free_of(d.x):
        return _constant_range(d, ctx, symbolic, compare)
    try:
        return _range_on(d, ctx, symbolic, compare, oracle)
    except AnalysisError as err:
        if err.key != "analysis-periodic" or d.interval is not None:
            raise
    return _on_one_period(
        d,
        ctx,
        symbolic,
        compare,
        oracle,
        solve_on=lambda one: _range_on(one, ctx, symbolic, compare, oracle),
        rule=("fn.range-period", "fn-range-period"),
        check=lambda a, facts: range_check(a, d, compare, facts),
    )


def _on_one_period(
    d: Definition,
    ctx: Context,
    symbolic: SymbolicCheck | None,
    compare: Compare,
    oracle: bool,
    *,
    solve_on: Callable[[Definition], _Found],
    rule: tuple[str, str],
    check: Callable[[Expr, Facts], Verification],
    lift: Callable[[_Found, Expr], tuple[Expr, tuple[Step, ...]]] | None = None,
) -> _Found:
    """A task for a periodic function on ℝ, solved on one period
    ``[0, P]`` (``solve_on``): the period, ``f(x + P) = f(x)`` checked as an
    identity, the steps on ``[0, P]``, then (``lift``) the answer for ℝ and
    the steps that give it. The answer is checked for ℝ (``check``) with the
    facts of the steps and the fact that ``P`` is a period."""
    try:
        period = _period(d, ctx, symbolic, compare, oracle)
    except AnalysisError:
        raise AnalysisError("analysis-periodic", "f is not periodic") from None
    claims = period.answer
    if period.status != "full_steps" or not (
        isinstance(claims, Claim) and claims.kind == "period" and len(claims.items) == 1
    ):
        raise AnalysisError("analysis-periodic", "no period to restrict the function to")
    x = d.x
    p = claims.items[0]
    one = Definition(d.name, d.variables, d.body, And((Le(Int(0), x), Le(x, p))))
    found = solve_on(one)
    if found.answer is None or found.status == "unsolved":
        return found
    shifted = Apply(d.name, (add(x, p),))
    params: dict[str, Param] = {
        "formula": Eq(shifted, d.call),
        "f": Sym(d.name),
        "x": x,
        "interval": Interval(Int(0), p, left_open=False, right_open=False),
    }
    shift = fact(*rule, shifted, d.call, params)
    checked = verify_analysis(Derivation(shifted, d.call, (shift,), 1.0), d, symbolic)
    v = checked.steps[0].verification
    assert v is not None
    if v.status not in (VStatus.PASSED, VStatus.NUMERIC):
        raise AnalysisError("analysis-periodic", "f(x + P) = f(x) is not verified")
    is_period = Verification(min(period.verification.status, v.status, key=_ORDER.index), "")
    facts = {**found.facts, period_fact_key(d, p): Fact(p, is_period)}
    answer, more = (found.answer, ()) if lift is None else lift(found, p)
    if more:
        last = more[-1]
        lifted = verify_analysis(Derivation(last.before, answer, more, 1.0), d, symbolic, facts)
        more = lifted.steps
        if worst_status(more) not in (VStatus.PASSED, VStatus.NUMERIC):
            return _Found("unsolved", (), None, Verification(worst_status(more), "lifted"))
    whole = check(answer, facts)
    if whole.status not in (VStatus.PASSED, VStatus.NUMERIC):
        return _Found("unsolved", (), None, whole)
    status = min((is_period.status, found.verification.status, whole.status), key=_ORDER.index)
    return replace(
        found,
        steps=(*period.steps, checked.steps[0], *found.steps, *more),
        answer=answer,
        verification=Verification(status, f"period {to_text(p)}; {whole.method}"),
        facts=facts,
    )


def _constant_range(
    d: Definition, ctx: Context, symbolic: SymbolicCheck | None, compare: Compare
) -> _Found:
    """``f(x) = c`` takes the one value ``c`` on its domain."""
    steps: list[Step] = []
    facts: dict[Expr, Fact] = {}
    _domain_fact(d, ctx, symbolic, compare, steps=steps, facts=facts)
    answer = In(Apply(d.name, (d.x,)), FiniteSet((d.body,)))
    steps.append(constant_step(d, answer))
    derivation = Derivation(d.equation, answer, tuple(steps), float(len(steps)))
    return _decided(
        d,
        derivation,
        lambda a, _steps: range_check(a, d, compare, facts),
        symbolic,
        facts,
    )


def _range_on(
    d: Definition, ctx: Context, symbolic: SymbolicCheck | None, compare: Compare, oracle: bool
) -> _Found:
    """The range: on each cell of the sign chart of ``f'``, ``f`` is
    continuous and strictly monotonic, so it takes the open interval between
    its limits at the cell's ends; with the values at the points of the
    domain that cut the chart or end it, their union."""
    study = _study(d, ctx, symbolic, compare, oracle, chart=True)
    assert study.cells is not None
    x = d.x
    facts = dict(study.facts)
    steps = list(study.steps)
    chart = _cells_tuple(study)
    n = Numbers(compare)
    where = domain_statement(d)
    assert where is not None and where in facts
    pieces = domain_pieces(facts[where].statement, x, n)
    assert pieces is not None and len(pieces) == len(study.cells)
    # the values at the points of the domain that cut the chart or end it
    attained: list[Expr] = []
    for piece, cells in zip(pieces, study.cells, strict=True):
        if piece.lo is not None and piece.lo_in:
            attained.append(piece.lo)
        attained.extend(c.hi for c in cells[:-1] if c.hi is not None)
        if piece.hi is not None and piece.hi_in:
            attained.append(piece.hi)
    values: list[Expr] = []
    children: list[Step] = []
    for c in attained:
        worked, value = value_steps(d, c, ctx)
        children.extend(worked)
        values.append(value)
    if attained:
        steps.append(values_step(d, attained, values, tuple(children)))
    # the limits at the open ends of the cells, and the image of each cell
    limits = _Limits(d, ctx, symbolic, oracle, facts, error="range-limit-unsolved")
    stated: list[Expr] = []
    images: list[tuple[Expr, Expr]] = []
    for cells in study.cells:
        for cell in cells:
            ends: list[Expr] = []
            for end, side, sign in ((cell.lo, "+", -1), (cell.hi, "-", 1)):
                if end is not None and end in attained:
                    ends.append(values[attained.index(end)])
                    continue
                if end is None:
                    value, step = limits.find(d.body, end_point(sign), None, "fn-range-limit")
                else:
                    key = "fn-limit-right" if side == "+" else "fn-limit-left"
                    value, step = limits.find(d.body, end, side, key)
                steps.append(step)
                if is_no_limit(value):
                    raise AnalysisError("range-limit-unsolved", "f has no limit at an end")
                ends.append(value)
            lo, hi = ends if cell.sign > 0 else ends[::-1]
            images.append((lo, hi))
            stated.append(
                Eq(
                    Apply(d.name, (_open(cell.lo, cell.hi),)),
                    _open(lo, hi),
                )
            )
    steps.append(images_step(d, chart, stated))
    # the union
    order = Order(n)
    segments = [Segment(_value(lo), _value(hi), False, False) for lo, hi in images]
    segments.extend(Segment(_value(v), _value(v), True, True) for v in values)
    union = merged(segments, order)
    answer = In(Apply(d.name, (x,)), _as_set(union))
    raw: list[Expr] = [_open(lo, hi) for lo, hi in images]
    if values:

        def by_value(a: Expr, b: Expr) -> int:
            return order.cmp(_value(a), _value(b))

        ordered = sorted(_once(values, n), key=cmp_to_key(by_value))
        raw.append(FiniteSet(tuple(ordered)))
    before = In(Apply(d.name, (x,)), raw[0] if len(raw) == 1 else Union(tuple(raw)))
    steps.append(range_step(d, before, answer))
    derivation = Derivation(d.equation, answer, tuple(steps), float(len(steps)))
    found = _decided(
        d,
        derivation,
        lambda a, _steps: range_check(a, d, compare, facts),
        symbolic,
        facts,
    )
    if found.status == "full_steps" and limits.partial:
        found = replace(found, status="partial_steps")
    return _finished(found, replace(study, notes=()))


def _open(lo: Expr | None, hi: Expr | None) -> Interval:
    """``(lo, hi)``, an end ``None`` or ``±∞`` written ``±∞``."""
    return Interval(_end_of(lo, -1), _end_of(hi, 1), left_open=True, right_open=True)


def _end_of(e: Expr | None, side: int) -> Expr:
    if e is None:
        return Const(ConstKind.INF) if side > 0 else Const(ConstKind.NEG_INF)
    infinite = _infinite(e)
    if infinite:
        return Const(ConstKind.INF) if infinite > 0 else Const(ConstKind.NEG_INF)
    return e


def _value(e: Expr) -> RangeValue:
    infinite = _infinite(e)
    if infinite:
        return RangeValue(infinite * mpmath.inf)
    v = value_of(e)
    if v is None:
        raise AnalysisError("range-limit-unsolved", "a value that is not a number")
    return RangeValue(v, e)


def _as_set(union: list[Segment]) -> Expr:
    items: list[Expr] = []
    for seg in union:
        lo = seg.lo.expr if seg.lo.expr is not None else _end_of(None, -1 if seg.lo.num < 0 else 1)
        hi = seg.hi.expr if seg.hi.expr is not None else _end_of(None, -1 if seg.hi.num < 0 else 1)
        if seg.lo_in and seg.hi_in and seg.lo == seg.hi:
            items.append(FiniteSet((lo,)))
        elif _infinite(lo) < 0 and _infinite(hi) > 0:
            items.append(REALS)
        else:
            items.append(Interval(lo, hi, left_open=not seg.lo_in, right_open=not seg.hi_in))
    return items[0] if len(items) == 1 else Union(tuple(items))


# -- maximum and minimum (P4.9d) --------------------------------------------------------
_FAMILY_INDEX: Final = Sym("k", Domain.INTEGER)


def _optimize(
    kind: str,
) -> Callable[[Definition, Context, SymbolicCheck | None, Compare, bool], _Found]:
    """The solver of ``maximize`` (``kind`` ``maximum``) or ``minimize``."""

    def solve(
        d: Definition,
        ctx: Context,
        symbolic: SymbolicCheck | None,
        compare: Compare,
        oracle: bool,
    ) -> _Found:
        if len(d.variables) != 1 or d.constraints:
            from incal.pipeline_several import optimize  # noqa: PLC0415 - imports this module

            return optimize(d, ctx, symbolic, compare, oracle, kind)
        if d.body.free_of(d.x):
            raise AnalysisError("analysis-constant", "a constant function")
        try:
            return _extreme_on(d, ctx, symbolic, compare, oracle, kind)
        except AnalysisError as err:
            if err.key != "analysis-periodic" or d.interval is not None:
                raise
        return _on_one_period(
            d,
            ctx,
            symbolic,
            compare,
            oracle,
            solve_on=lambda one: _extreme_on(one, ctx, symbolic, compare, oracle, kind),
            rule=("opt.period", f"opt-{kind}-period"),
            check=lambda a, facts: answer_check(a, d, compare, facts),
            lift=lambda found, p: _families_of(d, found, p, ctx, compare),
        )

    return solve


def _extreme_on(  # noqa: PLR0917 - the checks and the kind
    d: Definition,
    ctx: Context,
    symbolic: SymbolicCheck | None,
    compare: Compare,
    oracle: bool,
    kind: str,
) -> _Found:
    """The closed-interval method: the critical points, the values there
    and at the ends that belong to the domain, the limits at the other
    ends, and the largest (smallest) of them, or none."""
    study = _study(d, ctx, symbolic, compare, oracle, chart=False)
    x = d.x
    facts = dict(study.facts)
    steps = list(study.steps)
    n = Numbers(compare)
    critical = statement_values(study.critical, x)
    if critical is None or any(family_index(c) is not None for c in critical):
        raise AnalysisError("analysis-periodic", "infinitely many critical points")
    where = domain_statement(d)
    assert where is not None and where in facts
    pieces = domain_pieces(facts[where].statement, x, n)
    assert pieces is not None
    # the values at the candidates, in the order of x
    points: list[Expr] = []
    for piece in pieces:
        if piece.lo is not None and piece.lo_in:
            points.append(piece.lo)
        points.extend(c for c in critical if n.inside(c, piece.lo, piece.hi))
        if piece.hi is not None and piece.hi_in:
            points.append(piece.hi)
    values: list[Expr] = []
    children: list[Step] = []
    for c in points:
        worked, value = value_steps(d, c, ctx)
        children.extend(worked)
        values.append(value)
    if points:
        steps.append(values_at_candidates(d, points, values, tuple(children)))
    # the limits at the ends that do not belong to the domain
    limits = _Limits(d, ctx, symbolic, oracle, facts, error="optimize-limit-unsolved")
    approached: list[tuple[Eq, Expr]] = []  # (the limit statement, its value)
    for piece in pieces:
        for end, inside, side in ((piece.lo, piece.lo_in, "+"), (piece.hi, piece.hi_in, "-")):
            if end is not None and inside:
                continue
            if end is None:
                target = end_point(-1 if side == "+" else 1)
                value, step = limits.find(d.body, target, None, "fn-range-limit")
                written = Limit(d.call, x, target, None)
            else:
                key = "fn-limit-right" if side == "+" else "fn-limit-left"
                value, step = limits.find(d.body, end, side, key)
                written = Limit(d.call, x, end, side)
            steps.append(step)
            if is_no_limit(value):
                raise AnalysisError("optimize-limit-unsolved", "f has no limit at an end")
            approached.append((Eq(written, value), value))
    # the largest (smallest)
    sign = 1 if kind == "maximum" else -1
    order = Order(n)
    numbers = [_extreme_value(v) for v in values] + [_extreme_value(v) for _, v in approached]
    if not numbers:
        raise AnalysisError("optimize-limit-unsolved", "no value and no limit")
    best = numbers[0]
    for v in numbers[1:]:
        if sign * order.cmp(v, best) > 0:
            best = v
    at = [i for i, v in enumerate(values) if order.cmp(_extreme_value(v), best) == 0]
    stated = [Eq(Apply(d.name, (c,)), v) for c, v in zip(points, values, strict=True)]
    before: list[Expr] = [*stated, *(statement for statement, _ in approached)]
    word = "maximum" if sign > 0 else "minimum"
    params: dict[str, Param] = {}
    if at:
        claim = Claim(kind, tuple(stated[i] for i in at))
        params["value"] = values[at[0]]
        key = f"opt-{word}-limits" if approached else f"opt-{word}"
    else:
        claim = Claim(kind, ())
        reached = next(st for st, v in approached if order.cmp(_extreme_value(v), best) == 0)
        params["statement"] = reached
        if mpmath.isinf(best.num):
            key = f"opt-{word}-unbounded"
        else:
            params["bound"] = reached.rhs
            key = f"opt-{word}-approached"
    steps.append(extreme_step(d, before, claim, key, params))
    derivation = Derivation(d.equation, claim, tuple(steps), float(len(steps)))
    found = _decided(
        d,
        derivation,
        lambda a, _steps: answer_check(a, d, compare, facts),
        symbolic,
        facts,
    )
    if found.status == "full_steps" and limits.partial:
        found = replace(found, status="partial_steps")
    return _finished(found, replace(study, notes=()))


def _extreme_value(e: Expr) -> RangeValue:
    infinite = _infinite(e)
    if infinite:
        return RangeValue(infinite * mpmath.inf)
    v = value_of(e)
    if v is None:
        raise AnalysisError("optimize-limit-unsolved", "a value that is not a number")
    return RangeValue(v, e)


def _families_of(
    d: Definition, found: _Found, period: Expr, ctx: Context, compare: Compare
) -> tuple[Expr, tuple[Step, ...]]:
    """The maximum (minimum) on ``[0, P]`` as families ``c + Pk`` on ℝ
    (the point ``P`` is the family of ``0``), and the step that says so."""
    claim = found.answer
    assert isinstance(claim, Claim)
    n = Numbers(compare)
    items: list[Expr] = []
    for item in claim.items:
        assert isinstance(item, Eq) and isinstance(item.lhs, Apply)
        c = item.lhs.args[0]
        if n.sign(c, period) == 0:
            continue  # f(P) = f(0): the family of 0
        family = _tidy(add(c, mul(period, _FAMILY_INDEX)), ctx)
        items.append(Eq(Apply(d.name, (family,)), item.rhs))
    lifted = Claim(claim.kind, tuple(items))
    params: dict[str, Param] = {
        "f": Sym(d.name),
        "period": period,
        "answer": lifted,
        "k": _FAMILY_INDEX,
    }
    step = fact("opt.periodic", "opt-periodic", claim, lifted, params)
    return lifted, (step,)


def _cells_tuple(study: _Study) -> Expr:
    return study.steps[-1].after


def _claimed(  # noqa: PLR0917 - the study, its claims and the checks
    d: Definition,
    study: _Study,
    answer: Expr,
    step: Step,
    symbolic: SymbolicCheck | None,
    compare: Compare,
    *,
    notes: bool,
) -> _Found:
    steps = (*study.steps, step)
    derivation = Derivation(d.equation, answer, steps, float(len(steps)))
    found = _decided(
        d,
        derivation,
        lambda a, _steps: answer_check(a, d, compare, study.facts),
        symbolic,
        study.facts,
    )
    return _finished(found, study if notes else replace(study, notes=()))


def _finished(found: _Found, study: _Study) -> _Found:
    """The status (``answer_only`` when an equation was solved by SymPy
    alone) and the notes of the study."""
    if found.status == "full_steps" and study.answer_only:
        found = _Found("answer_only", (), found.answer, found.verification)
    return replace(found, notes=study.notes)


SOLVERS: Final[
    dict[str, Callable[[Definition, Context, SymbolicCheck | None, Compare, bool], _Found]]
] = {
    "domain": _domain,
    "intercepts": _intercepts,
    "parity": _parity,
    "period": _period,
    "critical_points": _critical_points,
    "monotonicity": _monotonicity,
    "extrema": _extrema,
    "concavity": _concavity,
    "inflection_points": _inflection_points,
    "asymptotes": _asymptotes,
    "range": _range,
    "maximize": _optimize("maximum"),
    "minimize": _optimize("minimum"),
}
"""The tasks of ADR-0018 that have a solver."""


# -- the document --------------------------------------------------------------------
def _document(
    source: str, problem: Problem, bundle: Bundle, d: Definition, found: _Found
) -> SolutionDoc:
    from incal.pipeline import _localized, _problem_doc, _vdoc  # noqa: PLC0415 - imports this module

    assert found.answer is not None
    answer = found.answer
    alt: list[MathDoc] = []
    if problem.task == "domain" and is_set_answer(answer, d.x):
        written = inequality_form(answer, d.x)
        if written is not None and written != answer:
            alt.append(math_doc(written))
    if problem.task == "critical_points" and len(d.variables) > 1:
        from incal.pipeline import _points_form  # noqa: PLC0415 - imports this module

        points = _points_form(answer, d.variables)
        if points is not None:
            alt.append(math_doc(points))
    integers = [s for s in answer.free_symbols() if s.domain is Domain.INTEGER]
    return SolutionDoc(
        schema=SCHEMA_ID,
        status=found.status,  # type: ignore[typeddict-item]
        engine_version=engine_version(),
        problem=_problem_doc(source, problem),
        assumptions=[
            AssumptionDoc(
                id=key,
                message_key=key,
                message=_localized(bundle, key, key),
                chosen=problem.task,
            )
            for key in found.notes
        ],
        answer=AnswerDoc(latex=to_latex(answer), text=to_text(answer), alt_forms=alt),
        conditions=[math_doc(In(k, INTEGERS)) for k in integers],
        verification=_vdoc(found.verification.status, found.verification.method),
        steps=steps_doc(found.steps, bundle) if found.steps else [],
    )


def unsolved(
    source: str,
    problem: Problem,
    bundle: Bundle,
    key: str,
    params: Mapping[str, Value] | None = None,
) -> SolutionDoc:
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
        error=_localized(bundle, key, key, params),
        error_key=key,
    )
