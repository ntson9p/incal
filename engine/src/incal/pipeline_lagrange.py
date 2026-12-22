r"""``maximize`` and ``minimize`` under equality constraints (ADR-0018 §5,
P4.9d-3), by Lagrange multipliers.

The problem ``xy,\ x+y=10``: ``f`` and the constraints ``g(x, y) = c``
(:func:`constraints_of`), fewer than the variables, at most two (two only
when both are linear). The study: where ``f`` and ``g`` are defined (every
point); their partial derivatives by the derivative solver; that every
point of the constraint is regular (a constant gradient, or the solutions
of ``∇g = 0, g = c``); the system ``∇f = λ∇g, g = c`` by the system
solver, filed as the fact the verifier reads
(:mod:`incal.verify.lagrange`); the candidates and the values there. Then
the claim the verifier can prove: a largest (smallest) value exists (a
bounded constraint set, ``f`` falling without bound, ``f`` on the
constraints solved: linear ones, or a graph ``u = P(…)``), so it is the
best value at the candidates; or ``f`` grows without bound along a line
of linear constraints, or along points of one constraint solved for a
variable (``(t, \\frac{1}{t})`` on ``xy = 1``), looked for first, before
the study; or no candidate at all; else, in two variables with one
constraint, the local maxima (minima) by the bordered Hessian, with a
note.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, replace
from typing import TYPE_CHECKING, Final

from incal.algebra.terms import expand
from incal.core.rules import Context
from incal.core.steps import Level, Param, Step, Verification, VStatus
from incal.ir.build import mul, sub
from incal.ir.nodes import And, Apply, Claim, Const, ConstKind, Eq, Expr, Int, Limit, Pow, Sym
from incal.ir.subst import substitute
from incal.pipeline_analysis import _Found, _Limits
from incal.pipeline_several import _partial, _settled, _worst, solved_system
from incal.solvers.analysis import AnalysisError
from incal.solvers.analysis.common import fact
from incal.solvers.analysis.lagrange import (
    bordered_step,
    bordered_test_step,
    bounded_step,
    candidate_values_step,
    candidates_step,
    combination,
    constraint_step,
    curve_step,
    curve_unbounded_step,
    domain_step,
    growth_step,
    lagrange_step,
    no_candidates_step,
    regular_constant_step,
    regular_step,
    restrict_step,
    restricted_step,
)
from incal.solvers.analysis.several import (
    line_step,
    point_value_steps,
    second_value_step,
    unbounded_step,
    worked_out,
)
from incal.verify.analysis import Constraint, Definition, Fact
from incal.verify.asymptotes import limit_of
from incal.verify.chart import Numbers
from incal.verify.lagrange import (
    BOUNDED,
    RESTRICTED,
    Graph,
    Restriction,
    bounded_constraint,
    constant_gradient,
    existence,
    functions,
    lagrange_key,
    multipliers,
    rank,
    regular_key,
    restriction,
    restrictions,
)
from incal.verify.several import (
    DIRECTIONS,
    GROWTH,
    defined_everywhere,
    global_proof,
    leading_part,
    line_parameter,
    line_point,
)

if TYPE_CHECKING:
    from incal.verify.check import SymbolicCheck

Compare = Callable[[Expr, Expr, tuple[Expr, ...]], Verification]
Point = tuple[Expr, ...]

_INF: Final = Const(ConstKind.INF)
CONSTRAINT_NAMES: Final = ("g", "h", "k", "p", "q", "r")
"""The names of the constraints' functions: the first ones free."""
MAX_CONSTRAINTS: Final = 2


def constraints_of(
    name: str, variables: tuple[Sym, ...], equations: tuple[Eq, ...]
) -> tuple[Constraint, ...]:
    """Each constraint as ``g(x, y) = c``: ``g`` the side with the variables
    when the other side is free of them (``x^2 + y^2 = 1``), else ``g`` the
    difference of the sides and ``c = 0`` (``y = x^2``: ``g = y - x^2``)."""
    taken = {name, *(v.name for v in variables)}
    names = [n for n in CONSTRAINT_NAMES if n not in taken]
    if len(names) < len(equations):
        raise AnalysisError("optimize-constraints-count", "too many constraints")
    out: list[Constraint] = []
    for eq, g in zip(equations, names, strict=False):
        lhs, rhs = eq.lhs, eq.rhs
        if all(rhs.free_of(v) for v in variables):
            body, value = lhs, rhs
        elif all(lhs.free_of(v) for v in variables):
            body, value = rhs, lhs
        else:
            body, value = sub(lhs, rhs), Int(0)
        out.append(Constraint(Definition(g, variables, body), value, eq))
    return tuple(out)


def _check(d: Definition) -> None:
    """The problems the method takes (see the module)."""
    m = len(d.constraints)
    if d.interval is not None:
        raise AnalysisError("route-analysis-extra", "an interval and constraints")
    if not m < len(d.variables):
        raise AnalysisError("optimize-constraints-count", "as many constraints as variables")
    if m > MAX_CONSTRAINTS or len(multipliers(d)) != m:
        raise AnalysisError("analysis-not-yet", "more than two constraints")
    if not all(defined_everywhere(g) for g in functions(d)):
        raise AnalysisError("analysis-domain-several", "f or g is not defined everywhere")
    gradients = [constant_gradient(c.function) for c in d.constraints]
    if m > 1 and any(g is None for g in gradients):
        raise AnalysisError("optimize-constraints-form", "two constraints, one not linear")
    rows = [g for g in gradients if g is not None]
    if len(rows) == m and rank(rows) != m:
        raise AnalysisError("optimize-constraints-dependent", "dependent constraints")


def optimize_constrained(  # noqa: PLR0917 - as the other tasks, and the kind
    d: Definition,
    ctx: Context,
    symbolic: SymbolicCheck | None,
    compare: Compare,
    oracle: bool,
    kind: str,
) -> _Found:
    """The maximum (``kind`` ``maximum``) or the minimum of ``f`` on the
    constraint set (see the module)."""
    sign = 1 if kind == "maximum" else -1
    _check(d)
    n = Numbers(compare)
    proof = existence(d, sign, compare, n)
    shown: list[Step] = [constraint_step(c) for c in d.constraints]
    shown.append(domain_step(d))
    facts: dict[Expr, Fact] = {}
    if proof is None:
        line = _unbounded(d, sign, ctx, symbolic, oracle, facts)
        if line is not None:
            return _settled(d, facts, False, line[0], (*shown, *line[1]), symbolic, compare)
    study = _study(d, ctx, symbolic, compare, oracle, facts)
    steps = [*shown, *study.steps]
    if proof is None:
        if not study.candidates:
            claim = Claim(kind, ())
            steps.append(no_candidates_step(d, steps[-1].after, claim))
            return _settled(d, facts, study.answer_only, claim, tuple(steps), symbolic, compare)
        return _local(d, study, ctx, symbolic, compare, kind, steps, facts)
    if not study.candidates:
        raise AnalysisError("optimize-unclassified", "no candidate")
    best = _best(d, study.candidates, ctx, n, sign, steps)
    claim = Claim(kind, tuple(Eq(Apply(d.name, study.candidates[i]), v) for i, v in best))
    before = steps[-1].after
    if proof == BOUNDED:
        found = bounded_constraint(d, compare, n)
        assert found is not None
        steps.append(bounded_step(d, found[0], found[1], before, claim))
    elif proof == RESTRICTED:
        r = restriction(d, sign, compare, n)
        assert r is not None
        steps.extend(_restricted(d, r, ctx, compare, n, sign, before, claim))
    else:
        lead = leading_part(d, compare) if proof == GROWTH else None
        how = "growth" if proof == GROWTH else "quadratic"
        steps.append(growth_step(d, how, None if lead is None else lead[0], before, claim))
    return _settled(d, facts, study.answer_only, claim, tuple(steps), symbolic, compare)


@dataclass(frozen=True)
class _Study:
    """The steps from the partial derivatives to the candidates, the
    candidates (each once, in order), and whether a system's solutions are
    SymPy's alone; the written first partial derivatives of ``f`` and of
    each ``g``, the solutions ``(x, y, λ)`` and the points where ``∇g = 0``."""

    steps: list[Step]
    candidates: list[Point]
    answer_only: bool
    fparts: dict[Sym, Expr]
    gparts: list[dict[Sym, Expr]]
    solutions: list[Point]
    singular: list[Point]


def _study(  # noqa: PLR0917 - the problem, the checks and the facts it files
    d: Definition,
    ctx: Context,
    symbolic: SymbolicCheck | None,
    compare: Compare,
    oracle: bool,
    facts: dict[Expr, Fact],
) -> _Study:
    steps: list[Step] = []
    links: list[VStatus] = []  # the written partial derivatives
    fparts: dict[Sym, Expr] = {}
    for v in d.variables:
        written, step, status = _partial(d, (v,), d.body, ctx, symbolic, compare)
        fparts[v] = written
        steps.append(step)
        links.append(status)
    gparts: list[dict[Sym, Expr]] = []
    for c in d.constraints:
        g = c.function
        parts: dict[Sym, Expr] = {}
        for v in d.variables:
            written, step, status = _partial(g, (v,), g.body, ctx, symbolic, compare)
            parts[v] = written
            steps.append(step)
            links.append(status)
        gparts.append(parts)
    answer_only = False
    singular: list[Point] = []
    gradients = [constant_gradient(c.function) for c in d.constraints]
    rows = [g for g in gradients if g is not None]
    if len(rows) == len(gradients):
        steps.append(regular_constant_step(d, rows))
    else:  # one constraint (see _check)
        c = d.constraints[0]
        system = And((*(Eq(gparts[0][v], Int(0)) for v in d.variables), c.written))
        found = solved_system(
            system,
            d.variables,
            ctx,
            symbolic,
            compare,
            oracle,
            ("lagrange-unsolved", "lagrange-infinite"),
        )
        facts[regular_key(d)] = Fact(
            found.answer, Verification(_worst(found.status, *links), found.method)
        )
        steps.append(regular_step(d, system, found.steps, found.answer))
        singular = found.points
        answer_only = answer_only or found.answer_only
    ms = multipliers(d)
    items: list[Expr] = [
        Eq(fparts[v], combination(ms, [gp[v] for gp in gparts])) for v in d.variables
    ]
    items.extend(c.written for c in d.constraints)
    system = And(tuple(items))
    solved = solved_system(
        system,
        (*d.variables, *ms),
        ctx,
        symbolic,
        compare,
        oracle,
        ("lagrange-unsolved", "lagrange-infinite"),
    )
    facts[lagrange_key(d)] = Fact(
        solved.answer, Verification(_worst(solved.status, *links), solved.method)
    )
    steps.append(lagrange_step(d, system, solved.steps, solved.answer))
    answer_only = answer_only or solved.answer_only
    n = Numbers(compare)
    points: list[Point] = []
    for p in [q[: len(d.variables)] for q in solved.points] + singular:
        if not any(_same(p, q, n) for q in points):
            points.append(p)
    steps.append(candidates_step(d, solved.answer, points, bool(singular)))
    return _Study(steps, points, answer_only, fparts, gparts, solved.points, singular)


def _same(p: Point, q: Point, n: Numbers) -> bool:
    return all(n.sign(a, b) == 0 for a, b in zip(p, q, strict=True))


def _best(  # noqa: PLR0917 - the candidates, the order and the steps
    d: Definition, points: list[Point], ctx: Context, n: Numbers, sign: int, steps: list[Step]
) -> list[tuple[int, Expr]]:
    """The candidates where ``f`` is largest (``sign`` 1) or smallest, with
    the values (worked out in steps)."""
    values: list[Expr] = []
    extra: list[Step] = []
    for p in points:
        worked, value = point_value_steps(d, p, ctx)
        extra.extend(worked)
        values.append(value)
    best = values[0]
    for v in values:
        s = n.sign(v, best)
        if s is None:
            raise AnalysisError("optimize-unclassified", "values not told apart")
        if sign * s > 0:
            best = v
    steps.append(candidate_values_step(d, points, values, tuple(extra)))
    return [(i, v) for i, v in enumerate(values) if n.sign(v, best) == 0]


def _restricted(  # noqa: PLR0917 - the restriction, its reason and the claim
    d: Definition,
    r: Restriction | Graph,
    ctx: Context,
    compare: Compare,
    n: Numbers,
    sign: int,
    before: Expr,
    claim: Claim,
) -> list[Step]:
    """``f`` on the constraints solved (linear ones, or a graph),
    substituted and multiplied out, then the claim by its terms of the
    highest degree (or a definite quadratic)."""
    point = r.point(d)
    worked, written = point_value_steps(d, point, ctx)
    value = written
    if (expanded := expand(written)) != written:
        params: dict[str, Param] = {"formula": Eq(written, expanded)}
        worked.append(
            fact("alg.expand", "alg-expand", written, expanded, params, level=Level.MINOR)
        )
        value = expanded
    step = restrict_step(d, r, value, tuple(worked))
    lead = leading_part(r.function, compare)
    if lead is None and global_proof(r.function, sign, compare, n) is None:
        raise AnalysisError("optimize-unclassified", "f on the constraints")
    restricted = Eq(Apply(d.name, point), value)
    return [
        step,
        restricted_step(d, restricted, None if lead is None else lead[0], before, claim),
    ]


def _local(  # noqa: PLR0917 - the study, the checks and the steps so far
    d: Definition,
    study: _Study,
    ctx: Context,
    symbolic: SymbolicCheck | None,
    compare: Compare,
    kind: str,
    steps: list[Step],
    facts: dict[Expr, Fact],
) -> _Found:
    """The local maxima (minima) on the constraint by the bordered Hessian
    at each solution (two variables, one constraint, every point regular),
    with a note that they are local."""
    if len(d.variables) != 2 or len(d.constraints) != 1 or study.singular:
        raise AnalysisError("optimize-unclassified", "no reason a largest value exists")
    x, y = d.variables
    g = d.constraints[0].function
    (lam,) = multipliers(d)
    second: dict[tuple[str, tuple[Sym, ...]], Expr] = {}
    paths: tuple[tuple[Sym, ...], ...] = ((x, x), (x, y), (y, y))
    for of, parts in ((d, study.fparts), (g, study.gparts[0])):
        for path in paths:
            written, step, _ = _partial(of, path, parts[path[0]], ctx, symbolic, compare)
            second[(of.name, path)] = written
            steps.append(step)
    lagrangian = Definition("L", d.variables, sub(d.body, mul(lam, g.body)))
    n = Numbers(compare)
    chosen: list[int] = []
    wanted = 1 if kind == "maximum" else -1
    for i, p in enumerate(study.solutions):
        mapping: dict[Expr, Expr] = dict(zip((x, y, lam), p, strict=True))
        point = p[:2]
        found: dict[tuple[Sym, ...], Expr] = {}
        children: list[Step] = []
        named: list[tuple[Definition, tuple[Sym, ...], Expr]] = [
            (g, (x,), study.gparts[0][x]),
            (g, (y,), study.gparts[0][y]),
        ]
        named += [
            (lagrangian, path, sub(second[(d.name, path)], mul(lam, second[(g.name, path)])))
            for path in paths
        ]
        for of, path, e in named:
            at = substitute(e, mapping)
            value, worked = worked_out(at, ctx)
            found[path] = value
            children.append(second_value_step(of, path, point, at, (value, worked)))
        a, b = found[(x,)], found[(y,)]
        lxx, lxy, lyy = (found[path] for path in paths)
        numbers = sub(
            sub(mul(Int(2), a, b, lxy), mul(Pow(a, Int(2)), lyy)), mul(Pow(b, Int(2)), lxx)
        )
        determinant, worked = worked_out(numbers, ctx)
        children.extend(worked)
        s = n.sign(determinant, Int(0))
        steps.append(bordered_step(d, lagrangian, p, numbers, determinant, s, tuple(children)))
        if s is None or s == 0:
            raise AnalysisError("optimize-unclassified", "the bordered Hessian does not decide")
        if s == wanted:
            chosen.append(i)
    if not chosen:
        raise AnalysisError("optimize-unclassified", "no local maximum or minimum proven")
    points = [study.solutions[i][:2] for i in chosen]
    values: list[Expr] = []
    extra: list[Step] = []
    for q in points:
        worked_steps, value = point_value_steps(d, q, ctx)
        extra.extend(worked_steps)
        values.append(value)
    steps.append(candidate_values_step(d, points, values, tuple(extra)))
    local = "local_max" if kind == "maximum" else "local_min"
    claim = Claim(
        local, tuple(Eq(Apply(d.name, q), v) for q, v in zip(points, values, strict=True))
    )
    steps.append(bordered_test_step(d, steps[-1].after, claim))
    found_all = _settled(d, facts, study.answer_only, claim, tuple(steps), symbolic, compare)
    if found_all.answer is None:
        return found_all
    return replace(found_all, notes=("optimize-local-only-constraint",))


def _unbounded(  # noqa: PLR0917 - the function, the sign and the checks
    d: Definition,
    sign: int,
    ctx: Context,
    symbolic: SymbolicCheck | None,
    oracle: bool,
    facts: dict[Expr, Fact],
) -> tuple[Claim, tuple[Step, ...]] | None:
    """A line on linear constraints (or a curve on one constraint solved for
    a variable: ``(t, \\frac{1}{t})`` on ``xy = 1``) along which ``f`` tends
    to ``+\\infty`` (``sign`` 1) or ``-\\infty``: the line, the limit in
    steps, and ``\\text{no maximum}``."""
    for r in restrictions(d):
        found = _unbounded_on(d, r, sign, ctx, symbolic, oracle, facts)
        if found is not None:
            return found
    return None


def _unbounded_on(  # noqa: PLR0917 - the restriction, the sign and the checks
    d: Definition,
    r: Restriction | Graph,
    sign: int,
    ctx: Context,
    symbolic: SymbolicCheck | None,
    oracle: bool,
    facts: dict[Expr, Fact],
) -> tuple[Claim, tuple[Step, ...]] | None:
    import mpmath  # noqa: PLC0415 - one use

    t = line_parameter(d)
    for u in DIRECTIONS.get(len(r.free), ()):
        for way in (1, -1):
            at = dict(zip(r.free, line_point(tuple(way * k for k in u), t), strict=True))
            if not r.defined_along(at):
                continue
            point = tuple(worked_out(v, ctx)[0] for v in r.point(d, at))
            body = d.at(*point)
            seen = limit_of(body, t, _INF, None, facts)
            if seen is None or seen.value is None:
                continue
            value = seen.value
            if not (mpmath.isinf(value) and (value > 0) == (sign > 0)):
                continue
            simpler, worked = worked_out(body, ctx)
            line = Definition(d.name, (t,), simpler, None)
            limits = _Limits(line, ctx, symbolic, oracle, facts, error="optimize-limit-unsolved")
            call = Apply(d.name, point)
            try:
                found, limit = limits.find(simpler, _INF, None, "opt-line-limit", shown=call)
            except AnalysisError:
                continue
            claim = Claim("maximum" if sign > 0 else "minimum", ())
            goal = Limit(call, t, _INF, None)
            if isinstance(r, Restriction):
                restricted = line_step(d, point, simpler, worked)
                return claim, (restricted, limit, unbounded_step(d, goal, found, claim))
            restricted = curve_step(d, r, point, simpler, worked)
            return claim, (restricted, limit, curve_unbounded_step(d, goal, found, claim))
    return None


__all__ = ["CONSTRAINT_NAMES", "constraints_of", "optimize_constrained"]
