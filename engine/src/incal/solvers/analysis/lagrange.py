r"""The steps of a maximum or minimum under constraints, by Lagrange
multipliers (ADR-0018 §5, P4.9d-3).

A teacher's order (Stewart §14.8): each constraint written ``g(x, y) =
c``; where ``f`` and ``g`` are defined; their partial derivatives; that the
method applies (``∇g`` is never 0, or the points where it is); the system
``∇f = λ∇g``, ``g = c`` solved by the system solver; the candidates and
the values of ``f`` there; the reason a largest (smallest) value exists,
so that it is the largest (smallest) value at the candidates. Or, without
such a reason, a line on the constraint along which ``f`` grows without
bound, or no candidate at all, or the local maxima (minima) by the
bordered Hessian. :mod:`incal.pipeline_lagrange` builds them;
:mod:`incal.verify.lagrange` checks them.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

from incal.algebra.terms import Term, read_sum, write_sum
from incal.core.steps import Level, Param, Step
from incal.ir.build import add, mul, num, sub
from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    And,
    Apply,
    Claim,
    Eq,
    Expr,
    FiniteSet,
    In,
    Int,
    Limit,
    Ne,
    Pow,
    Sym,
    Tuple,
)
from incal.solvers.analysis.chart import bare
from incal.solvers.analysis.common import fact
from incal.solvers.analysis.several import short
from incal.solvers.integral.common import EXPANDED
from incal.verify.analysis import Constraint, Definition
from incal.verify.lagrange import Graph, Restriction, lagrange_key, multipliers, regular_key
from incal.verify.several import partial_key

Point = tuple[Expr, ...]


def scaled(m: Sym, e: Expr) -> Expr | None:
    """``λ g_x`` as a teacher writes it: ``λ``, ``2λ``, ``2λx``, ``λ(2x + 1)``;
    ``None`` when ``g_x`` is 0."""
    terms = read_sum(e, EXPANDED)
    if not terms:
        return None
    if len(terms) == 1:
        return write_sum([Term(Fraction(1), ((m, Fraction(1)),)).times(terms[0])])
    return mul(m, e)


def combination(ms: Sequence[Sym], parts: Sequence[Expr]) -> Expr:
    """``λ g_x + μ h_x``, each term as :func:`scaled` writes it."""
    terms = [t for m, e in zip(ms, parts, strict=True) if (t := scaled(m, e)) is not None]
    return add(*terms) if terms else Int(0)


def constraint_step(c: Constraint) -> Step:
    """``x^2 + y^2 = 1`` written ``g(x, y) = 1``, with ``g(x, y) = x^2 + y^2``."""
    g = c.function
    params: dict[str, Param] = {
        "source": c.source,
        "equation": c.equation,
        "definition": Eq(g.call, g.body),
    }
    return fact("opt.constraint", "opt-constraint", c.source, c.equation, params)


def domain_step(d: Definition) -> Step:
    """``f``, ``g`` and their partial derivatives are defined at every point."""
    after = In(Tuple(tuple(d.variables)), Pow(REALS, Int(len(d.variables))))
    calls = [c.function.call for c in d.constraints]
    params: dict[str, Param] = {"f": d.call, "g": calls[0], "where": after}
    key = "opt-domain-everywhere-one"
    if len(calls) == 2:
        params["h"] = calls[1]
        key = "opt-domain-everywhere-two"
    return fact("fn.domain-everywhere", key, d.equation, after, params)


def _names(d: Definition) -> dict[str, Param]:
    ms = multipliers(d)
    params: dict[str, Param] = {
        "f": Sym(d.name),
        "g": Sym(d.constraints[0].function.name),
        "lambda": ms[0],
    }
    if len(d.constraints) == 2:
        params["h"] = Sym(d.constraints[1].function.name)
        params["mu"] = ms[1]
    return params


def regular_constant_step(d: Definition, gradients: Sequence[Sequence[Fraction]]) -> Step:
    """The gradients of linear constraints: numbers, never 0 (not parallel)."""
    keys = [Tuple(tuple(partial_key(c.function, (v,)) for v in d.variables)) for c in d.constraints]
    vectors = [Tuple(tuple(num(r) for r in g)) for g in gradients]
    one = len(vectors) == 1
    before = keys[0] if one else Tuple(tuple(keys))
    after = vectors[0] if one else Tuple(tuple(vectors))
    params = _names(d)
    params["gradient"] = vectors[0]
    if not one:
        params["gradient2"] = vectors[1]
    key = "opt-regular-constant" if one else "opt-regular-linear"
    return fact("opt.regular-constant", key, before, after, params)


def _written(key: And, system: And) -> Step:
    return fact(
        "opt.written-out", "opt-written-out", key, system, {"system": system}, level=Level.MINOR
    )


def regular_step(d: Definition, system: And, children: tuple[Step, ...], solved: Expr) -> Step:
    """The points of the constraint where ``∇g = 0``: the system solver's
    steps from ``g_x = 0, g_y = 0, g = c``."""
    key = regular_key(d)
    params = _names(d)
    params["system"] = system
    return fact(
        "opt.regular",
        "opt-regular",
        key,
        solved,
        params,
        children=(_written(key, system), *children),
    )


def lagrange_step(d: Definition, system: And, children: tuple[Step, ...], solved: Expr) -> Step:
    """``∇f = λ∇g`` with the constraint: the system solver's steps."""
    key = lagrange_key(d)
    params = _names(d)
    params["system"] = system
    message = "opt-lagrange" if len(d.constraints) == 1 else "opt-lagrange-two"
    return fact(
        "opt.lagrange", message, key, solved, params, children=(_written(key, system), *children)
    )


def candidates_step(d: Definition, solved: Expr, points: list[Point], singular: bool) -> Step:
    """The candidates: the points of the solutions (and where ``∇g = 0``)."""
    after: Expr = FiniteSet(tuple(Tuple(p) for p in points)) if points else EMPTY_SET
    params = _names(d)
    params["variables"] = Tuple(tuple(d.variables))
    params["points"] = after
    if not points:
        key = "opt-lagrange-candidates-none"
    elif singular:
        key = "opt-lagrange-candidates-singular"
    else:
        key = "opt-lagrange-candidates"
    return fact("opt.lagrange-candidates", key, solved, after, params)


def candidate_values_step(
    d: Definition, points: list[Point], values: list[Expr], children: tuple[Step, ...]
) -> Step:
    """``f(a, b) = v`` at the candidates."""
    calls: list[Expr] = [Apply(d.name, p) for p in points]
    stated: list[Expr] = [Eq(c, v) for c, v in zip(calls, values, strict=True)]
    before = calls[0] if len(calls) == 1 else Tuple(tuple(calls))
    after = stated[0] if len(stated) == 1 else Tuple(tuple(stated))
    params: dict[str, Param] = {"values": bare(stated), "f": Sym(d.name)}
    return fact("opt.values", "opt-candidate-values", before, after, params, children=children)


def _word(claim: Claim) -> str:
    return "maximum" if claim.kind == "maximum" else "minimum"


def bounded_step(
    d: Definition, c: Constraint, leading: Expr | None, before: Expr, claim: Claim
) -> Step:
    """The constraint set is closed and bounded: the largest (smallest) value
    at the candidates."""
    word = _word(claim)
    g = c.function
    shifted = g.call if c.value == Int(0) else sub(g.call, c.value)
    params: dict[str, Param] = {
        "constraint": c.equation,
        "shifted": shifted,
        "g": g.call,
        "answer": claim,
        "f": Sym(d.name),
    }
    key = f"opt-{word}-bounded"
    if leading is None:
        key += "-quadratic"
    else:
        params["leading"] = leading
    return fact(f"opt.{word}", key, before, claim, params)


def growth_step(d: Definition, how: str, leading: Expr | None, before: Expr, claim: Claim) -> Step:
    """``f`` itself falls (grows) without bound far from the origin
    (``how``: ``growth`` or ``quadratic``)."""
    word = _word(claim)
    constraint = (
        d.constraints[0].equation
        if len(d.constraints) == 1
        else bare([c.equation for c in d.constraints])
    )
    params: dict[str, Param] = {"constraint": constraint, "answer": claim, "f": Sym(d.name)}
    if leading is not None:
        params["leading"] = leading
    return fact(f"opt.{word}", f"opt-{word}-constraint-{how}", before, claim, params)


def restrict_step(
    d: Definition, r: Restriction | Graph, value: Expr, children: tuple[Step, ...]
) -> Step:
    """``f`` on the constraints, solved for some of the variables: ``f(x,
    10 - x) = 10x - x^2``."""
    call = Apply(d.name, r.point(d))
    solved: list[Expr] = list(r.equations)
    params: dict[str, Param] = {
        "solved": solved[0] if len(solved) == 1 else bare(solved),
        "statement": Eq(call, value),
        "f": Sym(d.name),
    }
    return fact("opt.restrict", "opt-restrict", call, value, params, children=children)


def curve_step(
    d: Definition, r: Graph, point: Point, restricted: Expr, children: tuple[Step, ...]
) -> Step:
    """``f`` along points of the constraint: on ``xy = 1``, ``y =
    \\frac{1}{x}`` wherever ``x \\neq 0``, so along ``(t, \\frac{1}{t})``,
    ``f(t, \\frac{1}{t}) = t + \\frac{1}{t}``."""
    call = Apply(d.name, point)
    params: dict[str, Param] = {
        "solved": r.equations[0],
        "line": Eq(Tuple(tuple(d.variables)), Tuple(point)),
        "statement": Eq(call, restricted),
        "f": Sym(d.name),
    }
    key = "opt-curve-everywhere"
    if not r.everywhere:
        params["nonzero"] = Ne(r.coefficient, Int(0))
        key = "opt-curve"
    return fact("opt.curve", key, call, restricted, params, children=children)


def curve_unbounded_step(d: Definition, limit: Limit, value: Expr, claim: Claim) -> Step:
    """No maximum (minimum): ``f`` grows (falls) without bound along the
    points of the constraint."""
    word = _word(claim)
    params: dict[str, Param] = {"statement": Eq(limit, value), "f": Sym(d.name)}
    return fact(f"opt.{word}", f"opt-{word}-curve", Eq(limit, value), claim, params)


def restricted_step(
    d: Definition, restricted: Expr, leading: Expr | None, before: Expr, claim: Claim
) -> Step:
    """``f`` on the constraint falls (grows) without bound far out: the
    largest (smallest) value at the candidates."""
    word = _word(claim)
    params: dict[str, Param] = {"restricted": restricted, "answer": claim, "f": Sym(d.name)}
    key = f"opt-{word}-restricted"
    if leading is None:
        key += "-quadratic"
    else:
        params["leading"] = leading
    return fact(f"opt.{word}", key, before, claim, params)


def no_candidates_step(d: Definition, before: Expr, claim: Claim) -> Step:
    """No candidate, every point regular: no largest (smallest) value."""
    word = _word(claim)
    params: dict[str, Param] = {"f": Sym(d.name)}
    return fact(f"opt.{word}", f"opt-{word}-no-candidates", before, claim, params)


def bordered_step(  # noqa: PLR0917 - the point, its numbers and the verdict
    d: Definition,
    lagrangian: Definition,
    solution: Point,
    numbers: Expr,
    value: Expr,
    sign: int | None,
    children: tuple[Step, ...],
) -> Step:
    """The bordered Hessian at a solution ``(x, y, λ)`` of the Lagrange
    system (two variables, one constraint), and the verdict."""
    x, y = d.variables
    g = d.constraints[0].function
    (lam,) = multipliers(d)
    gx, gy = short(g, (x,)), short(g, (y,))
    lxx, lxy, lyy = (short(lagrangian, p) for p in ((x, x), (x, y), (y, y)))
    formula = sub(
        sub(mul(Int(2), gx, gy, lxy), mul(Pow(gx, Int(2)), lyy)), mul(Pow(gy, Int(2)), lxx)
    )
    params: dict[str, Param] = {
        "point": Tuple(tuple(solution[:2])),
        "multiplier": Eq(lam, solution[2]),
        "lagrangian": sub(Sym(d.name), mul(lam, Sym(g.name))),
        "formula": formula,
        "numbers": numbers,
        "value": value,
        "f": Sym(d.name),
    }
    key = {1: "opt-bordered-max", -1: "opt-bordered-min"}.get(sign or 0, "opt-bordered-undecided")
    return fact("opt.bordered", key, numbers, value, params, children=children)


def bordered_test_step(d: Definition, before: Expr, claim: Claim) -> Step:
    """The verdicts as claims: the local maxima (minima) on the constraint."""
    params: dict[str, Param] = {"answer": claim, "f": Sym(d.name)}
    return fact("opt.bordered-test", "opt-bordered-test", before, claim, params)


__all__ = [
    "bordered_step",
    "bordered_test_step",
    "bounded_step",
    "candidate_values_step",
    "candidates_step",
    "combination",
    "constraint_step",
    "curve_step",
    "curve_unbounded_step",
    "domain_step",
    "growth_step",
    "lagrange_step",
    "no_candidates_step",
    "regular_constant_step",
    "regular_step",
    "restrict_step",
    "restricted_step",
    "scaled",
]
