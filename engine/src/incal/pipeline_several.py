r"""The analysis tasks for a function of several variables (ADR-0018 §5,
P4.9d-2): ``critical_points``, ``extrema``, ``maximize`` and ``minimize``
on all of ℝⁿ.

The study: ``f`` and its partial derivatives are defined everywhere; each
first partial derivative by the derivative solver, the other variables
held constant; ``∇f = 0`` solved by the system solver (after dividing out
factors that are never 0, such as ``e^{-(x^2 + y^2)}``), its solutions
filed as the fact the verifier's certificates read
(:mod:`incal.verify.several`). Then, in two variables, the
second-derivative test at each critical point, and for a maximum or a
minimum, a proof that it is the largest (smallest) value of all, or a
line along which ``f`` grows (falls) without bound; otherwise the local
maxima (minima) with a note that they are local.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, replace
from typing import TYPE_CHECKING, Final

from incal.core.rules import Context
from incal.core.steps import Derivation, Param, Step, Verification, VStatus
from incal.ir.build import mul, sub
from incal.ir.nodes import (
    And,
    Apply,
    Claim,
    Const,
    ConstKind,
    Derivative,
    Eq,
    Expr,
    Frac,
    Int,
    Limit,
    Meta,
    Pow,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.pipeline_analysis import _ORDER, _chain_status, _decided, _Found, _Limits
from incal.solvers.analysis import AnalysisError
from incal.solvers.analysis.chart import bare
from incal.solvers.analysis.common import fact
from incal.solvers.analysis.several import (
    critical_step,
    everywhere_step,
    global_step,
    gradient_step,
    hessian_step,
    line_step,
    partial_step,
    point_value_steps,
    second_value_step,
    test_step,
    unbounded_step,
    values_step,
    worked_out,
)
from incal.solvers.derivative import solve_derivative
from incal.solvers.system.solver import solve_system
from incal.verify.analysis import Definition, Fact, answer_check
from incal.verify.asymptotes import limit_of
from incal.verify.chart import Numbers
from incal.verify.check import verify_derivation, worst_status
from incal.verify.several import (
    DIRECTIONS,
    classify,
    critical_check_several,
    defined_everywhere,
    gradient_key,
    hessian,
    leading_part,
    line_parameter,
    line_point,
    nonzero_factors,
    nonzero_reduction_check,
    own_partial,
)
from incal.verify.systems import system_points

if TYPE_CHECKING:
    from incal.verify.check import SymbolicCheck

Compare = Callable[[Expr, Expr, tuple[Expr, ...]], Verification]
Point = tuple[Expr, ...]

_INF: Final = Const(ConstKind.INF)
_PARTIAL: Final = Meta(hints=("partial",))


def _worst(*statuses: VStatus) -> VStatus:
    return min(statuses, key=_ORDER.index)


@dataclass(frozen=True)
class _Several:
    """The study of ``f``: its steps, the facts they establish, the first
    partial derivatives as written, the critical points and their
    statement."""

    steps: tuple[Step, ...]
    facts: dict[Expr, Fact]
    partials: dict[Sym, Expr]
    points: list[Point]
    critical: Expr
    answer_only: bool


def _partial(  # noqa: PLR0917 - the derivative and the checks
    d: Definition,
    path: tuple[Sym, ...],
    of: Expr,
    ctx: Context,
    symbolic: SymbolicCheck | None,
    compare: Compare,
) -> tuple[Expr, Step, VStatus]:
    """The partial derivative of ``of`` (``f``, or a first partial derivative
    as written) in the last variable of ``path``, by the derivative solver,
    checked equal to the verifier's own."""
    var = path[-1]
    local = Context(variable=var, locale=ctx.locale, notation=("partial",))
    found = solve_derivative(Derivative(of, var, 1, _PARTIAL), local)
    if found is None:
        raise AnalysisError("analysis-derivative-unsolved", "no partial derivative")
    derived = verify_derivation(found, symbolic)
    status = worst_status(derived.steps) if derived.steps else VStatus.PASSED
    own = own_partial(d, path)
    if status not in (VStatus.PASSED, VStatus.NUMERIC) or own is None:
        raise AnalysisError("analysis-derivative-unsolved", "a partial derivative is not verified")
    same = compare(own, derived.result, ())
    if same.status not in (VStatus.PASSED, VStatus.NUMERIC):
        raise AnalysisError("analysis-derivative-unsolved", "a partial derivative is not verified")
    step = partial_step(d, path, derived.result, derived.steps)
    return derived.result, step, _worst(status, same.status)


def _on_the_plane(d: Definition) -> None:
    """``f`` is studied on all of ℝⁿ, where it and its partial derivatives
    must be defined (:func:`incal.verify.several.defined_everywhere`)."""
    if d.interval is not None:
        raise AnalysisError("analysis-not-yet", "an interval for several variables")
    if not defined_everywhere(d):
        raise AnalysisError("analysis-domain-several", "f is not defined everywhere")


def _study(
    d: Definition, ctx: Context, symbolic: SymbolicCheck | None, compare: Compare, oracle: bool
) -> _Several:
    """Where ``f`` is defined, its first partial derivatives and the
    solutions of ``∇f = 0``."""
    _on_the_plane(d)
    steps: list[Step] = [everywhere_step(d)]
    facts: dict[Expr, Fact] = {}
    partials: dict[Sym, Expr] = {}
    links: list[VStatus] = []  # the written partials and the factors divided out
    for v in d.variables:
        written, step, status = _partial(d, (v,), d.body, ctx, symbolic, compare)
        partials[v] = written
        steps.append(step)
        links.append(status)
    system = And(tuple(Eq(partials[v], Int(0)) for v in d.variables))
    children: list[Step] = []
    goal: Expr = system
    reduced = And(
        tuple(Eq(nonzero_factors(e.lhs)[0], Int(0)) for e in system.items if isinstance(e, Eq))
    )
    if reduced != system:
        divided = nonzero_reduction_check(system, reduced, compare)
        if divided.status not in (VStatus.PASSED, VStatus.NUMERIC):
            raise AnalysisError("critical-unsolved-several", "a factor is not shown never 0")
        links.append(divided.status)
        dropped = [c for e in system.items if isinstance(e, Eq) for c in nonzero_factors(e.lhs)[1]]
        children.append(_nonzero_step(system, reduced, dropped))
        goal = reduced
    solved = solved_system(
        goal,
        d.variables,
        ctx,
        symbolic,
        compare,
        oracle,
        ("critical-unsolved-several", "critical-infinite-several"),
    )
    # the fact is about the verifier's own partials: the written ones equal
    # them, and the factors divided out are never 0
    facts[gradient_key(d)] = Fact(
        solved.answer, Verification(_worst(solved.status, *links), solved.method)
    )
    children.extend(solved.steps)
    steps.append(
        gradient_step(d, [partials[v] for v in d.variables], tuple(children), solved.answer)
    )
    steps.append(critical_step(d, solved.answer, solved.answer, len(solved.points)))
    return _Several(
        tuple(steps),
        facts,
        partials,
        solved.points,
        solved.answer,
        solved.answer_only,
    )


@dataclass(frozen=True)
class Solved:
    """A system solved for the study: its solutions (finitely many points,
    fully given), the steps, the status and method of their check, and
    whether the solutions are SymPy's alone."""

    answer: Expr
    points: list[Point]
    steps: tuple[Step, ...]
    status: VStatus
    method: str
    answer_only: bool


def solved_system(  # noqa: PLR0917 - the system, the checks and the refusals
    goal: Expr,
    unknowns: tuple[Sym, ...],
    ctx: Context,
    symbolic: SymbolicCheck | None,
    compare: Compare,
    oracle: bool,
    errors: tuple[str, str],
) -> Solved:
    """``goal`` solved by the system solver (else SymPy's solutions, checked),
    or refused with ``errors``: (not solved, infinitely many solutions)."""
    from incal.pipeline import _decide_system  # noqa: PLC0415 - imports this module

    local = Context(variable=unknowns[0], locale=ctx.locale)
    solved = solve_system(goal, unknowns, local)
    derivation = None if solved is None else verify_derivation(solved, symbolic, unknowns=unknowns)
    outcome = _decide_system(goal, unknowns, derivation, compare, oracle)
    if outcome.answer is None or outcome.status not in ("full_steps", "answer_only"):
        raise AnalysisError(errors[0], "the system is not solved")
    status = VStatus(outcome.verification["status"])
    method = outcome.verification["method"]
    if outcome.status == "full_steps" and status is VStatus.UNKNOWN:
        chained = _chain_status(goal, outcome.answer, outcome.steps)
        if chained is not None:
            status, method = chained, "a verified chain of steps to the solutions"
    points = system_points(outcome.answer, unknowns)
    if points is None or any(v is None for p in points for v in p):
        raise AnalysisError(errors[1], "infinitely many solutions")
    found = [tuple(v for v in p if v is not None) for p in points]
    return Solved(
        outcome.answer, found, outcome.steps, status, method, outcome.status == "answer_only"
    )


def _nonzero_step(system: Expr, reduced: Expr, dropped: list[Expr]) -> Step:
    """The factors that are never 0 removed from the equations."""
    shown: list[Expr] = []
    for c in dropped:
        e = c.den if isinstance(c, Frac) else c
        if rational_value(e) is None and e not in shown:
            shown.append(e)
    params: dict[str, Param] = {"factors": bare(shown), "system": reduced}
    return fact("fn.gradient-nonzero", "fn-gradient-nonzero", system, reduced, params)


def _finished(found: _Found, answer_only: bool, notes: tuple[str, ...] = ()) -> _Found:
    """``answer_only`` when the critical points are SymPy's alone."""
    if found.status == "full_steps" and answer_only:
        found = _Found("answer_only", (), found.answer, found.verification)
    return replace(found, notes=notes)


def critical_points(
    d: Definition, ctx: Context, symbolic: SymbolicCheck | None, compare: Compare, oracle: bool
) -> _Found:
    """The solutions of ``∇f = 0``."""
    study = _study(d, ctx, symbolic, compare, oracle)
    derivation = Derivation(d.equation, study.critical, study.steps, float(len(study.steps)))
    found = _decided(
        d,
        derivation,
        lambda a, _steps: critical_check_several(a, d, compare, study.facts),
        symbolic,
        study.facts,
    )
    return _finished(found, study.answer_only)


# -- the second-derivative test --------------------------------------------------------------
@dataclass(frozen=True)
class _Tested:
    """The verdict at each critical point, the steps that give it, and the
    value of ``f`` at the maxima and minima."""

    verdicts: list[str | None]
    steps: tuple[Step, ...]
    values: dict[int, Expr]
    value_steps: tuple[Step, ...]


def _tested(
    d: Definition,
    study: _Several,
    ctx: Context,
    symbolic: SymbolicCheck | None,
    compare: Compare,
) -> _Tested:
    """The second partial derivatives, then at each critical point their
    values, ``D = f_{xx} f_{yy} - f_{xy}^2`` and the verdict (two
    variables)."""
    if len(d.variables) != 2:
        raise AnalysisError("analysis-not-yet", "the second-derivative test in three variables")
    x, y = d.variables
    steps: list[Step] = []
    second: dict[tuple[Sym, Sym], Expr] = {}
    for path, of in (
        ((x, x), study.partials[x]),
        ((x, y), study.partials[x]),
        ((y, y), study.partials[y]),
    ):
        written, step, _ = _partial(d, path, of, ctx, symbolic, compare)
        second[path] = written
        steps.append(step)
    n = Numbers(compare)
    verdicts: list[str | None] = []
    for p in study.points:
        mapping: dict[Expr, Expr] = dict(zip(d.variables, p, strict=True))
        values: list[Expr] = []
        children: list[Step] = []
        for path in ((x, x), (x, y), (y, y)):
            at = substitute(second[path], mapping)
            value, worked = worked_out(at, ctx)
            values.append(value)
            children.append(second_value_step(d, path, p, at, (value, worked)))
        a, b, c = values
        determinant, worked = worked_out(sub(mul(a, c), Pow(b, Int(2))), ctx)
        children.extend(worked)
        verdict = classify([[a, b], [b, c]], n)
        verdicts.append(verdict)
        steps.append(hessian_step(d, p, (a, b, c), determinant, verdict, tuple(children)))
    values_of: dict[int, Expr] = {}
    value_steps: list[Step] = []
    for i, (p, verdict) in enumerate(zip(study.points, verdicts, strict=True)):
        if verdict in ("max", "min"):
            worked_steps, value = point_value_steps(d, p, ctx)
            value_steps.extend(worked_steps)
            values_of[i] = value
    return _Tested(verdicts, tuple(steps), values_of, tuple(value_steps))


def _claims(d: Definition, study: _Several, tested: _Tested) -> Tuple:
    found: dict[str, list[Expr]] = {"local_max": [], "local_min": [], "saddle": []}
    for i, (p, verdict) in enumerate(zip(study.points, tested.verdicts, strict=True)):
        if verdict == "saddle":
            found["saddle"].append(Tuple(p))
        elif verdict is not None:
            kind = "local_max" if verdict == "max" else "local_min"
            found[kind].append(Eq(Apply(d.name, p), tested.values[i]))
    return Tuple(
        tuple(Claim(k, tuple(found[k])) for k in ("local_max", "local_min", "saddle")),
        Meta(hints=("parts",)),
    )


def _values_step(d: Definition, study: _Several, tested: _Tested) -> list[Step]:
    shown = sorted(tested.values)
    if not shown:
        return []
    return [
        values_step(
            d,
            [study.points[i] for i in shown],
            [tested.values[i] for i in shown],
            tested.value_steps,
        )
    ]


def extrema(
    d: Definition, ctx: Context, symbolic: SymbolicCheck | None, compare: Compare, oracle: bool
) -> _Found:
    """The local maxima and minima and the saddle points, by the
    second-derivative test."""
    study = _study(d, ctx, symbolic, compare, oracle)
    tested = _tested(d, study, ctx, symbolic, compare)
    if any(v is None for v in tested.verdicts):
        raise AnalysisError("extrema-undecided-several", "D = 0 at a critical point")
    answer = _claims(d, study, tested)
    steps = [*study.steps, *tested.steps, *_values_step(d, study, tested)]
    steps.append(test_step(d, study.critical, answer))
    derivation = Derivation(d.equation, answer, tuple(steps), float(len(steps)))
    found = _decided(
        d,
        derivation,
        lambda a, _steps: answer_check(a, d, compare, study.facts),
        symbolic,
        study.facts,
    )
    return _finished(found, study.answer_only)


# -- maxima and minima on all of ℝⁿ -----------------------------------------------------------
def optimize(  # noqa: PLR0917 - as the other tasks, and the kind
    d: Definition,
    ctx: Context,
    symbolic: SymbolicCheck | None,
    compare: Compare,
    oracle: bool,
    kind: str,
) -> _Found:
    """The maximum (``kind`` ``maximum``) or the minimum of ``f`` on ℝⁿ: by a
    proof that a critical point gives the largest (smallest) value of all,
    or ``\\text{no maximum}`` along a line; otherwise the local maxima
    (minima) the second-derivative test proves, with a note."""
    if d.constraints:
        from incal.pipeline_lagrange import optimize_constrained  # noqa: PLC0415 - imports this module

        return optimize_constrained(d, ctx, symbolic, compare, oracle, kind)
    sign = 1 if kind == "maximum" else -1
    verdict = "max" if sign > 0 else "min"
    _on_the_plane(d)
    n = Numbers(compare)
    h = hessian(d)
    constant = h is not None and not any(e.free_symbols() for row in h for e in row)
    quadratic = len(d.variables) == 2 and constant and h is not None and classify(h, n) == verdict
    leading = leading_part(d, compare)
    grows = leading is not None and leading[1] == -sign
    if not (quadratic or grows):
        # a line along which f grows without bound needs no critical point
        facts: dict[Expr, Fact] = {}
        line = _unbounded(d, sign, ctx, symbolic, oracle, facts)
        if line is not None:
            shown = (everywhere_step(d), *line[1])
            return _settled(d, facts, False, line[0], shown, symbolic, compare)
    study = _study(d, ctx, symbolic, compare, oracle)
    if quadratic:
        # a quadratic, strictly concave (convex): its one critical point
        tested = _tested(d, study, ctx, symbolic, compare)
        if len(study.points) == 1 and tested.verdicts == [verdict]:
            claim = Claim(kind, (Eq(Apply(d.name, study.points[0]), tested.values[0]),))
            steps = [*study.steps, *tested.steps, *_values_step(d, study, tested)]
            steps.append(global_step(d, _stated(d, study, tested.values), claim, "quadratic", None))
            return _settled(
                d, study.facts, study.answer_only, claim, tuple(steps), symbolic, compare
            )
    if grows and leading is not None and study.points:
        # f tends to -sign·∞ far from the origin: the best critical value
        steps = list(study.steps)
        best = _best(study, d, ctx, n, sign, steps)
        claim = Claim(kind, tuple(Eq(Apply(d.name, study.points[i]), v) for i, v in best))
        steps.append(global_step(d, steps[-1].after, claim, "growth", leading[0]))
        return _settled(d, study.facts, study.answer_only, claim, tuple(steps), symbolic, compare)
    tested = _tested(d, study, ctx, symbolic, compare)
    chosen = [i for i, v in enumerate(tested.verdicts) if v == verdict]
    if any(v is None for v in tested.verdicts) or not chosen:
        raise AnalysisError("optimize-unclassified", "no local maximum or minimum proven")
    local = "local_max" if sign > 0 else "local_min"
    claim = Claim(
        local, tuple(Eq(Apply(d.name, study.points[i]), tested.values[i]) for i in chosen)
    )
    steps = [*study.steps, *tested.steps, *_values_step(d, study, tested)]
    steps.append(test_step(d, study.critical, claim))
    found = _settled(d, study.facts, study.answer_only, claim, tuple(steps), symbolic, compare)
    return replace(found, notes=("optimize-local-only",)) if found.answer is not None else found


def _stated(d: Definition, study: _Several, values: dict[int, Expr]) -> Expr:
    """``f(a, b) = v`` at the points with a value (in their order)."""
    stated: list[Expr] = [Eq(Apply(d.name, study.points[i]), values[i]) for i in sorted(values)]
    if not stated:
        return study.critical
    return stated[0] if len(stated) == 1 else Tuple(tuple(stated))


def _best(  # noqa: PLR0917 - the study, the order and the steps
    study: _Several, d: Definition, ctx: Context, n: Numbers, sign: int, steps: list[Step]
) -> list[tuple[int, Expr]]:
    """The critical points where ``f`` is largest (``sign`` 1) or smallest,
    with the values (worked out in steps for the points not yet valued)."""
    values: dict[int, Expr] = {}
    extra: list[Step] = []
    for i, p in enumerate(study.points):
        worked, value = point_value_steps(d, p, ctx)
        extra.extend(worked)
        values[i] = value
    best = values[0]
    for v in values.values():
        s = n.sign(v, best)
        if s is None:
            raise AnalysisError("optimize-unclassified", "values not told apart")
        if sign * s > 0:
            best = v
    steps.append(
        values_step(
            d, list(study.points), [values[i] for i in range(len(study.points))], tuple(extra)
        )
    )
    return [(i, v) for i, v in values.items() if n.sign(v, best) == 0]


def _unbounded(  # noqa: PLR0917 - the function, the sign and the checks
    d: Definition,
    sign: int,
    ctx: Context,
    symbolic: SymbolicCheck | None,
    oracle: bool,
    facts: dict[Expr, Fact],
) -> tuple[Claim, tuple[Step, ...]] | None:
    """A line along which ``f`` tends to ``+\\infty`` (``sign`` 1) or
    ``-\\infty``: the line, the limit in steps, and ``\\text{no maximum}``."""
    t = line_parameter(d)
    for u in DIRECTIONS.get(len(d.variables), ()):
        for way in (1, -1):
            point = line_point(tuple(way * k for k in u), t)
            body = substitute(d.body, dict(zip(d.variables, point, strict=True)))
            seen = limit_of(body, t, _INF, None, facts)
            if seen is None or seen.value is None or not _infinite(seen.value, sign):
                continue
            simpler, worked = worked_out(body, ctx)
            line = Definition(d.name, (t,), simpler, None)
            limits = _Limits(line, ctx, symbolic, oracle, facts, error="optimize-limit-unsolved")
            call = Apply(d.name, point)
            try:
                value, limit = limits.find(simpler, _INF, None, "opt-line-limit", shown=call)
            except AnalysisError:
                continue
            claim = Claim("maximum" if sign > 0 else "minimum", ())
            restricted = line_step(d, point, simpler, worked)
            goal = Limit(call, t, _INF, None)
            return claim, (restricted, limit, unbounded_step(d, goal, value, claim))
    return None


def _infinite(value: object, sign: int) -> bool:
    import mpmath  # noqa: PLC0415 - one use

    return bool(mpmath.isinf(value)) and (value > 0) == (sign > 0)  # type: ignore[operator]


def _settled(  # noqa: PLR0917 - the facts, the answer and the checks
    d: Definition,
    facts: dict[Expr, Fact],
    answer_only: bool,
    answer: Expr,
    steps: tuple[Step, ...],
    symbolic: SymbolicCheck | None,
    compare: Compare,
) -> _Found:
    derivation = Derivation(d.equation, answer, steps, float(len(steps)))
    found = _decided(
        d,
        derivation,
        lambda a, _steps: answer_check(a, d, compare, facts),
        symbolic,
        facts,
    )
    return _finished(found, answer_only)


__all__ = ["critical_points", "extrema", "optimize"]
