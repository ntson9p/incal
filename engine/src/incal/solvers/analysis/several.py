r"""The steps for a function of several variables (ADR-0018 §5, P4.9d-2):
critical points, the second-derivative test, and maxima and minima on
the whole plane.

A teacher's order (Stewart §14.7): where ``f`` is defined; its partial
derivatives, each with the other variables held constant; the system
``f_x = 0, f_y = 0`` solved by the system solver; at each critical point
the second partial derivatives, ``D = f_{xx} f_{yy} - f_{xy}^2`` and the
verdict; the values of ``f`` there; for a maximum or minimum, the reason
it is the largest or smallest value of all, or a line along which ``f``
grows without bound. :mod:`incal.pipeline_analysis` builds them;
:mod:`incal.verify.several` checks the answers.
"""

from __future__ import annotations

from incal.algebra.values import evaluate, tidy_surds
from incal.core.rules import Context
from incal.core.steps import Level, Param, Step
from incal.ir.build import mul, sub
from incal.ir.nodes import (
    REALS,
    And,
    Apply,
    Claim,
    Derivative,
    Eq,
    Expr,
    In,
    Int,
    Limit,
    Meta,
    Pow,
    Sym,
    Tuple,
)
from incal.solvers.analysis.chart import bare
from incal.solvers.analysis.common import fact
from incal.verify.analysis import Definition
from incal.verify.several import gradient_key, partial_key

Point = tuple[Expr, ...]


def _point(p: Point) -> Tuple:
    return Tuple(tuple(p))


def short(d: Definition, path: tuple[Sym, ...]) -> Expr:
    """``f_{xy}``: a partial derivative written without its variables."""
    e: Expr = Apply(d.name, d.variables, Meta(hints=("short",)))
    if len(path) == 2 and path[0] == path[1]:
        return Derivative(e, path[0], 2)
    for v in path:
        e = Derivative(e, v)
    return e


def everywhere_step(d: Definition) -> Step:
    """``f`` and its partial derivatives are defined at every point."""
    n = len(d.variables)
    after = In(Tuple(tuple(d.variables)), Pow(REALS, Int(n)))
    params: dict[str, Param] = {"f": d.call, "where": after}
    return fact("fn.domain-everywhere", "fn-domain-everywhere", d.equation, after, params)


def partial_step(
    d: Definition, path: tuple[Sym, ...], written: Expr, children: tuple[Step, ...]
) -> Step:
    """``f_x(x, y)`` (or a second partial ``f_{xy}``) by the derivative
    solver's steps, the other variables held constant."""
    key = partial_key(d, path)
    var = path[-1]
    others = [w for w in d.variables if w != var]
    params: dict[str, Param] = {"call": key, "var": var, "others": bare(list(others)), "f": d.call}
    if len(path) == 1:
        return fact("fn.partial", "fn-partial", key, written, params, children=children)
    params["from"] = partial_key(d, path[:1])
    return fact("fn.partial", "fn-second-partial", key, written, params, children=children)


def gradient_step(
    d: Definition, written: list[Expr], children: tuple[Step, ...], solved: Expr
) -> Step:
    """``f_x = 0 and f_y = 0``: the partial derivatives written out, then the
    system solver's steps to its solutions."""
    key = gradient_key(d)
    system = And(tuple(Eq(w, Int(0)) for w in written))
    first = fact(
        "fn.gradient-written",
        "fn-gradient-written",
        key,
        system,
        {"system": system},
        level=Level.MINOR,
    )
    params: dict[str, Param] = {"system": system, "f": d.call}
    return fact(
        "fn.gradient-zero",
        "fn-gradient-zero",
        key,
        solved,
        params,
        children=(first, *children),
    )


def critical_step(d: Definition, solved: Expr, answer: Expr, count: int) -> Step:
    """The critical points: the solutions of the system."""
    key = "fn-critical-points-several" if count else "fn-critical-points-several-none"
    params: dict[str, Param] = {"points": answer, "f": d.call}
    return fact("fn.critical-points-several", key, solved, answer, params)


def second_value_step(
    d: Definition,
    path: tuple[Sym, ...],
    point: Point,
    at: Expr,
    worked: tuple[Expr, tuple[Step, ...]],
) -> Step:
    """A second partial derivative at a critical point, worked out."""
    value, children = worked
    params: dict[str, Param] = {"value": Eq(short(d, path), value), "point": _point(point)}
    return fact(
        "opt.second-partial-value",
        "opt-second-partial-value",
        at,
        value,
        params,
        children=children,
        level=Level.MINOR,
    )


VERDICT_KEYS = {
    "min": "opt-hessian-min",
    "max": "opt-hessian-max",
    "saddle": "opt-hessian-saddle",
    None: "opt-hessian-undecided",
}


def hessian_step(  # noqa: PLR0917 - the point, its numbers and the verdict
    d: Definition,
    point: Point,
    values: tuple[Expr, Expr, Expr],
    determinant: Expr,
    verdict: str | None,
    children: tuple[Step, ...],
) -> Step:
    """``D = f_{xx} f_{yy} - f_{xy}^2`` at a critical point (two
    variables), and the test's verdict."""
    x, y = d.variables
    fxx, fxy, fyy = (short(d, (x, x)), short(d, (x, y)), short(d, (y, y)))
    a, b, c = values
    numbers = sub(mul(a, c), Pow(b, Int(2)))
    params: dict[str, Param] = {
        "point": _point(point),
        "f": Sym(d.name),
        "formula": Eq(Sym("D"), sub(mul(fxx, fyy), Pow(fxy, Int(2)))),
        "numbers": numbers,
        "value": determinant,
        "fxx": Eq(fxx, a),
    }
    return fact(
        "opt.hessian", VERDICT_KEYS[verdict], numbers, determinant, params, children=children
    )


def values_step(
    d: Definition, points: list[Point], values: list[Expr], children: tuple[Step, ...]
) -> Step:
    """``f(a, b) = v`` at the critical points."""
    calls: list[Expr] = [Apply(d.name, p) for p in points]
    stated: list[Expr] = [Eq(c, v) for c, v in zip(calls, values, strict=True)]
    before = calls[0] if len(calls) == 1 else Tuple(tuple(calls))
    after = stated[0] if len(stated) == 1 else Tuple(tuple(stated))
    params: dict[str, Param] = {"values": bare(stated), "f": Sym(d.name)}
    return fact("opt.values", "opt-values", before, after, params, children=children)


def test_step(d: Definition, before: Expr, answer: Expr) -> Step:
    """The verdicts as claims: local maxima, local minima, saddle points."""
    params: dict[str, Param] = {"answer": answer, "f": Sym(d.name)}
    return fact("opt.second-derivative-test", "opt-second-derivative-test", before, answer, params)


def line_step(d: Definition, at: Point, restricted: Expr, children: tuple[Step, ...]) -> Step:
    """``f`` along a line through the origin: ``f(t, 0) = …``."""
    call = Apply(d.name, at)
    params: dict[str, Param] = {
        "line": Eq(Tuple(tuple(d.variables)), _point(at)),
        "f": Sym(d.name),
        "statement": Eq(call, restricted),
    }
    return fact("opt.line", "opt-line", call, restricted, params, children=children)


def point_value_steps(d: Definition, point: Point, ctx: Context) -> tuple[list[Step], Expr]:
    """``f(a, b)`` written out and simplified."""
    call = Apply(d.name, point)
    written = d.at(*point)
    params: dict[str, Param] = {
        "call": call,
        "point": Eq(Tuple(tuple(d.variables)), _point(point)),
    }
    value, worked = worked_out(written, ctx)
    first = fact("fn.evaluate", "fn-value-substitute-point", call, written, params)
    return [first, *worked], value


def worked_out(e: Expr, ctx: Context) -> tuple[Expr, tuple[Step, ...]]:
    """A numeric expression simplified, and the steps."""
    steps: list[Step] = []
    value = e
    found = next(iter(evaluate.run(e, ctx)), None)
    if found is not None and found.steps:
        steps.extend(found.steps)
        value = found.result
    tidy = next(iter(tidy_surds.run(value, ctx)), None)
    if tidy is not None and tidy.steps:
        steps.extend(tidy.steps)
        value = tidy.result
    return value, tuple(steps)


def unbounded_step(d: Definition, limit: Limit, value: Expr, claim: Claim) -> Step:
    """No maximum (minimum): ``f`` grows (falls) without bound along the line."""
    word = "maximum" if claim.kind == "maximum" else "minimum"
    params: dict[str, Param] = {"statement": Eq(limit, value), "f": Sym(d.name)}
    return fact(f"opt.{word}", f"opt-{word}-line", Eq(limit, value), claim, params)


def global_step(d: Definition, before: Expr, claim: Claim, how: str, leading: Expr | None) -> Step:
    """The largest (smallest) value of all: by a definite Hessian
    (``how`` ``quadratic``) or by growth in every direction
    (``growth``)."""
    word = "maximum" if claim.kind == "maximum" else "minimum"
    params: dict[str, Param] = {"answer": claim, "f": Sym(d.name), "fxx": short(d, (d.x, d.x))}
    if leading is not None:
        params["leading"] = leading
    return fact(f"opt.{word}", f"opt-{word}-{how}", before, claim, params)


__all__ = [
    "VERDICT_KEYS",
    "critical_step",
    "everywhere_step",
    "global_step",
    "gradient_step",
    "hessian_step",
    "line_step",
    "partial_step",
    "point_value_steps",
    "second_value_step",
    "short",
    "test_step",
    "unbounded_step",
    "values_step",
    "worked_out",
]
