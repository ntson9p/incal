"""Derivative problems beyond ``\\frac{d}{dx} f`` (docs/04 §4.1, docs/05 §3):

* **the value at a point**: ``\\left.\\frac{d}{dx}f\\right|_{x=a}`` — find the
  derivative, substitute, evaluate exactly;
* **tangent and normal lines** at ``x = a``: the point, the slope, the
  point-slope form, solved for ``y``;
* **implicit differentiation** of an equation in ``x`` and ``y``: both sides
  differentiated (``y`` is a function of ``x``), the ``\\frac{dy}{dx}`` terms
  collected, then solved for ``\\frac{dy}{dx}``.

Every step is verified like any other: the substitution and evaluation steps
by evaluation, the equation steps by the equation checks of
:mod:`incal.verify.check`. The two statements a line solution starts from
(the point-slope form) are definitions; the line as a whole is checked
against the oracle and against ``y = f(a) + f'(a)(x - a)``.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, replace

from incal.algebra.simplify import simplified, simplify, tidy
from incal.algebra.values import evaluate
from incal.core.rules import Context, GoalRule, Plan, RewriteRule, RuleRegistry
from incal.core.search import best
from incal.core.steps import Derivation, Level, Msg, Param, Step, StepKind
from incal.core.strategy import Strategy, attempt, rule, seq
from incal.ir.build import add, mul, sub
from incal.ir.match import Bindings, get_expr, var_wild
from incal.ir.nodes import (
    Add,
    Apply,
    At,
    Derivative,
    Eq,
    Expr,
    Frac,
    Int,
    Meta,
    Mul,
    Ne,
    Neg,
    Sym,
    Tuple,
    Wild,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.derivative.rules import d as derivative_of
from incal.solvers.derivative.solver import has_derivative, solve_derivative_with_gaps

registry = RuleRegistry()

_X = var_wild("x")
_e = Wild("e")
_a = Wild("a")

DEPENDENT = Meta(hints=("dependent",))


def dependent(name: str, x: Sym) -> Apply:
    """The dependent variable ``y`` as the function ``y(x)`` (prints as ``y``)."""
    return Apply(name, (x,), DEPENDENT)


# -- the value at a point ---------------------------------------------------------
def _at_point_plans(b: Bindings, ctx: Context) -> Iterator[Plan]:
    e, x, a = get_expr(b, "e"), get_expr(b, "x"), get_expr(b, "a")
    assert isinstance(x, Sym)
    yield Plan(
        subgoals=(e,),
        combine=lambda r: At(r[0], x, a),
        params={"point": Eq(x, a)},
        inline=True,
    )


def _derivative_in(e: Expr, x: Expr) -> bool:
    """``e`` is a derivative with respect to the bar's variable ``x``."""
    return isinstance(e, Derivative) and e.var == x


AT_POINT = registry.add(
    GoalRule(
        id="diff.at_point",
        pattern=At(_e, _X, _a),
        guard=lambda b, _c: _derivative_in(get_expr(b, "e"), get_expr(b, "x")),
        plans=_at_point_plans,
        message="diff-at-point",
        cost=0.5,
    )
)
"""``\\left.\\frac{d}{dx}f\\right|_{x=a} → \\left.f'(x)\\right|_{x=a}``: the
derivative first."""


SUBSTITUTE = registry.add(
    RewriteRule(
        id="calc.substitute",
        pattern=At(_e, _X, _a),
        guard=lambda b, _c: not has_derivative(get_expr(b, "e")),
        build=lambda b, _c: substitute(get_expr(b, "e"), {get_expr(b, "x"): get_expr(b, "a")}),
        message="calc-substitute",
        params=lambda b, _c: {"point": Eq(get_expr(b, "x"), get_expr(b, "a"))},
        cost=0.5,
    )
)
"""``\\left.f(x)\\right|_{x=a} → f(a)``."""

point_value: Strategy = seq(attempt(rule(AT_POINT)), rule(SUBSTITUTE), attempt(evaluate))
"""The value of ``\\left.g\\right|_{x=a}`` (a derivative or not)."""


def solve_point(goal: Expr, ctx: Context) -> Derivation:
    """Steps for ``\\left.\\frac{d}{dx}f\\right|_{x=a}`` or ``\\left.f\\right|_{x=a}``;
    the identity derivation if the rules find none."""
    found = best(point_value, goal, _derivative_solver(ctx))
    return found if found is not None else Derivation.identity(goal)


def _derivative_solver(ctx: Context) -> Context:
    def sub_goal(g: Expr, c: Context) -> Derivation | None:
        return solve_derivative_with_gaps(g, c)

    return replace(ctx, solver=sub_goal)


# -- tangent and normal lines ---------------------------------------------------
@dataclass(frozen=True)
class Line:
    """A tangent or normal line problem: the curve ``y = f(x)`` at ``x = a``
    (``b`` is the y-coordinate if the input gave the point as ``(a, b)``)."""

    f: Expr
    x: Sym
    a: Expr
    y: Sym
    normal: bool
    b: Expr | None = None

    def goal(self) -> Expr:
        """The problem as an expression (for its hash and its display)."""
        point: Expr = Eq(self.x, self.a) if self.b is None else Tuple((self.a, self.b))
        return Tuple((Eq(self.y, self.f), point))

    def definition(self) -> Eq:
        """The line by its definition, in terms of evaluations the verifier
        can compute: ``y = f(a) + f'(a)(x - a)``, or for the normal
        ``f'(a)(y - f(a)) + (x - a) = 0`` (also right when ``f'(a) = 0``)."""
        fa = At(self.f, self.x, self.a)
        slope = At(Derivative(self.f, self.x), self.x, self.a)
        if self.normal:
            return Eq(add(mul(slope, sub(self.y, fa)), sub(self.x, self.a)), Int(0))
        return Eq(self.y, add(fa, mul(slope, sub(self.x, self.a))))


def solve_line(line: Line, ctx: Context) -> Derivation | None:
    """The line through ``(a, f(a))``: tangent, or normal (perpendicular).
    ``None`` if the rules cannot find the point or the slope."""
    x, a, y = line.x, line.a, line.y
    point_d = solve_point(At(line.f, x, a), ctx)
    slope_d = solve_point(At(Derivative(line.f, x), x, a), ctx)
    if not point_d.steps or not slope_d.steps:
        return None
    b, m = point_d.result, slope_d.result
    if has_derivative(m) or b.free_symbols() or m.free_symbols():
        return None
    steps = [
        _sub_step(
            "line.point",
            "line-point",
            point_d,
            {"formula": Eq(At(line.f, x, a), b), "point": Tuple((a, b))},
        ),
        _sub_step("line.slope", "line-slope", slope_d, {"point": Eq(x, a)}),
    ]
    if line.normal:
        if rational_value(m) == 0:
            vertical = Eq(x, a)
            steps.append(
                _info(
                    "line.vertical_normal", "line-vertical-normal", vertical, {"formula": vertical}
                )
            )
            return Derivation(line.goal(), vertical, tuple(steps))
        normal_d = _evaluate(Frac(Neg(Int(1)), m), ctx)
        steps.append(_sub_step("line.normal_slope", "line-normal-slope", normal_d, {"slope": m}))
        m = normal_d.result
    run = tidy(sub(x, a))
    rise: Expr = Int(0) if rational_value(m) == 0 else _times(m, run)
    point_slope = Eq(tidy(sub(y, b)), rise)
    steps.append(
        _info(
            "line.point_slope",
            "line-point-slope",
            point_slope,
            {"point": Tuple((a, b)), "slope": m, "formula": point_slope},
        )
    )
    solved = Eq(y, rise if rational_value(b) == 0 else add(rise, b))
    steps.append(_step("line.solve_for_y", "line-solve-for-y", point_slope, solved, {"y": y}))
    answer = Eq(y, _slope_intercept(m, a, b, x, ctx))
    if answer != solved:
        form = Eq(y, add(mul(Sym("m"), x), Sym("c")))
        steps.append(
            _step("line.slope_intercept", "line-slope-intercept", solved, answer, {"form": form})
        )
    return Derivation(line.goal(), answer, tuple(steps))


def _slope_intercept(m: Expr, a: Expr, b: Expr, x: Sym, ctx: Context) -> Expr:
    """``mx + c`` with ``c = b - ma`` worked out: the x term first, as in
    ``y = -\\frac{x}{3} + \\frac{4}{3}``."""
    c = _evaluate(sub(b, mul(m, a)), ctx).result
    if rational_value(m) == 0:
        return c
    mx = tidy(mul(m, x))
    if _is_zero(c):
        return mx
    return add(mx, *(c.terms if isinstance(c, Add) else (c,)))


def _evaluate(e: Expr, ctx: Context) -> Derivation:
    d = next(iter(evaluate.run(e, ctx)), None)
    return d if d is not None else Derivation.identity(e)


# -- implicit differentiation ------------------------------------------------------
@dataclass(frozen=True)
class Implicit:
    """``F(x, y) = G(x, y)`` with ``y`` a function of ``x``."""

    equation: Eq
    x: Sym
    y: Apply

    def dydx(self) -> Derivative:
        return Derivative(self.y, self.x)


def solve_implicit(problem: Implicit, ctx: Context) -> Derivation | None:
    """``\\frac{dy}{dx}`` from the equation: differentiate both sides, collect
    the ``\\frac{dy}{dx}`` terms, divide by their coefficient, simplify."""
    x, dy = problem.x, problem.dydx()
    sides = Eq(Derivative(problem.equation.lhs, x), Derivative(problem.equation.rhs, x))
    sub_ctx = _derivative_solver(ctx)
    lhs = sub_ctx.solve(sides.lhs)
    rhs = sub_ctx.solve(sides.rhs)
    if lhs is None or rhs is None or has_derivative(lhs.result) or has_derivative(rhs.result):
        return None
    differentiated = Eq(lhs.result, rhs.result)
    params: dict[str, Param] = {"x": x, "y": problem.y, "dy": dy}
    steps = [
        Step(
            rule_id="implicit.both_sides",
            kind=StepKind.GOAL,
            level=Level.MAJOR,
            title=Msg.of("implicit-both-sides.title", params),
            explanation=Msg.of("implicit-both-sides", params),
            before=sides,
            after=differentiated,
            focus_before=((),),
            focus_after=((),),
            children=tuple(
                _subproblem(g, dg) for g, dg in ((sides.lhs, lhs), (sides.rhs, rhs)) if dg.steps
            ),
        )
    ]
    split = _collect(differentiated, dy)
    if split is None:
        return None
    coefficients, others = split
    if not coefficients:
        return None
    collected = Eq(
        tidy(add(*(_times(c, dy) for c in coefficients))), tidy(add(*others)) if others else Int(0)
    )
    current: Eq = differentiated
    if collected != differentiated:
        steps.append(_step("implicit.collect", "implicit-collect", current, collected, params))
        current = collected
    coefficient = tidy(add(*coefficients))
    if len(coefficients) > 1:
        factored = Eq(_times(coefficient, dy), current.rhs)
        steps.append(_step("implicit.factor", "implicit-factor", current, factored, params))
        current = factored
    if rational_value(coefficient) == 0:
        return None
    solved = Eq(
        dy, current.rhs if rational_value(coefficient) == 1 else Frac(current.rhs, coefficient)
    )
    if solved != current:
        divide = _step(
            "implicit.divide",
            "implicit-divide",
            current,
            solved,
            {**params, "c": coefficient},
            conditions=(Ne(coefficient, Int(0)),) if rational_value(coefficient) is None else (),
        )
        steps.append(divide)
        current = solved
    tidy_d = next(iter(simplify.run(current, ctx)), None)
    if tidy_d is not None and tidy_d.steps:
        steps.extend(tidy_d.steps)
        current = tidy_d.result if isinstance(tidy_d.result, Eq) else current
    result = Eq(dy, simplified(current.rhs))
    return Derivation(problem.equation, result, tuple(steps))


def linear_in(e: Expr, u: Expr) -> tuple[Expr, Expr] | None:
    """``(c, r)`` with ``e = c·u + r`` and ``c``, ``r`` free of ``u``, or
    ``None`` if ``e`` is not linear in ``u``."""
    if e == u:
        return Int(1), Int(0)
    if e.free_of(u):
        return Int(0), e
    if isinstance(e, Neg):
        inner = linear_in(e.arg, u)
        return None if inner is None else (_neg(inner[0]), _neg(inner[1]))
    if isinstance(e, Add):
        parts = [linear_in(t, u) for t in e.terms]
        if any(p is None for p in parts):
            return None
        cs = [p[0] for p in parts if p is not None and not _is_zero(p[0])]
        rs = [p[1] for p in parts if p is not None and not _is_zero(p[1])]
        return (add(*cs) if cs else Int(0)), (add(*rs) if rs else Int(0))
    if isinstance(e, Mul):
        with_u = [i for i, f in enumerate(e.factors) if not f.free_of(u)]
        if len(with_u) != 1:
            return None
        i = with_u[0]
        inner = linear_in(e.factors[i], u)
        if inner is None:
            return None
        rest = e.factors[:i] + e.factors[i + 1 :]
        return _scaled(inner[0], rest), _scaled(inner[1], rest)
    if isinstance(e, Frac) and e.den.free_of(u):
        inner = linear_in(e.num, u)
        if inner is None:
            return None
        return _over(inner[0], e.den), _over(inner[1], e.den)
    return None


def _collect(eq: Eq, u: Expr) -> tuple[list[Expr], list[Expr]] | None:
    """The coefficients of ``u`` (moved to the left) and the other terms
    (moved to the right), summand by summand."""
    coefficients: list[Expr] = []
    others: list[Expr] = []
    for side, sign in ((eq.lhs, 1), (eq.rhs, -1)):
        for t in _summands(side):
            lin = linear_in(t, u)
            if lin is None:
                return None
            c, r = lin
            if not _is_zero(c):
                coefficients.append(c if sign == 1 else _neg(c))
            if not _is_zero(r):
                others.append(_neg(r) if sign == 1 else r)
    return coefficients, others


def _summands(e: Expr) -> list[Expr]:
    if isinstance(e, Add):
        return [s for t in e.terms for s in _summands(t)]
    if isinstance(e, Neg) and isinstance(e.arg, Add):
        return [_neg(s) for s in _summands(e.arg)]
    return [] if _is_zero(e) else [e]


def _times(c: Expr, u: Expr) -> Expr:
    if rational_value(c) == 1:
        return u
    if rational_value(c) == -1:
        return Neg(u)
    if isinstance(c, Neg):
        return Neg(_times(c.arg, u))
    return mul(c, u)


def _scaled(c: Expr, factors: tuple[Expr, ...]) -> Expr:
    if _is_zero(c):
        return Int(0)
    return mul(*factors, c) if rational_value(c) != 1 else mul(*factors)


def _over(c: Expr, den: Expr) -> Expr:
    return Int(0) if _is_zero(c) else Frac(c, den)


def _neg(e: Expr) -> Expr:
    if _is_zero(e):
        return e
    return e.arg if isinstance(e, Neg) else Neg(e)


def _is_zero(e: Expr) -> bool:
    return rational_value(e) == 0


# -- step builders ----------------------------------------------------------------
def _step(
    rule_id: str,
    message: str,
    before: Expr,
    after: Expr,
    params: dict[str, Param],
    *,
    conditions: tuple[Expr, ...] = (),
) -> Step:
    return Step(
        rule_id=rule_id,
        kind=StepKind.REWRITE,
        level=Level.MAJOR,
        title=Msg.of(f"{message}.title", params),
        explanation=Msg.of(message, params),
        before=before,
        after=after,
        focus_before=((),),
        focus_after=((),),
        conditions_added=conditions,
    )


def _info(rule_id: str, message: str, statement: Expr, params: dict[str, Param]) -> Step:
    """A statement the solution builds on (a definition): nothing changes."""
    return Step(
        rule_id=rule_id,
        kind=StepKind.INFO,
        level=Level.MAJOR,
        title=Msg.of(f"{message}.title", params),
        explanation=Msg.of(message, params),
        before=statement,
        after=statement,
    )


def _sub_step(rule_id: str, message: str, d: Derivation, params: dict[str, Param]) -> Step:
    """A part of the solution with its own steps."""
    return Step(
        rule_id=rule_id,
        kind=StepKind.GOAL,
        level=Level.MAJOR,
        title=Msg.of(f"{message}.title", params),
        explanation=Msg.of(message, params),
        before=d.start,
        after=d.result,
        focus_before=((),),
        focus_after=((),),
        children=d.steps,
        cost=d.cost,
    )


def _subproblem(goal: Expr, d: Derivation) -> Step:
    return Step(
        rule_id="core.subproblem",
        kind=StepKind.SUBPROBLEM,
        level=Level.MINOR,
        title=Msg.of("core-subproblem.title", {"problem": goal}),
        explanation=Msg.of("core-subproblem", {"problem": goal, "result": d.result}),
        before=goal,
        after=d.result,
        children=d.steps,
        cost=d.cost,
    )


MESSAGES = (
    "line-point",
    "line-slope",
    "line-normal-slope",
    "line-vertical-normal",
    "line-point-slope",
    "line-solve-for-y",
    "line-slope-intercept",
    "implicit-both-sides",
    "implicit-collect",
    "implicit-factor",
    "implicit-divide",
)
"""Messages of the steps built here (besides the registry's rules)."""

__all__ = [
    "AT_POINT",
    "MESSAGES",
    "SUBSTITUTE",
    "Implicit",
    "Line",
    "dependent",
    "derivative_of",
    "linear_in",
    "point_value",
    "registry",
    "solve_implicit",
    "solve_line",
    "solve_point",
]
