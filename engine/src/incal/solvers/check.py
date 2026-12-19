"""Check derivations: an answer that an engine found, checked by steps
(level L1, docs/13 §3.7).

An engine's antiderivative comes without a method, but it can always be
*checked* by a method the step engine covers completely: differentiate the
answer and arrive at the integrand. The check is shown under the gap step
that names the engine, as a side derivation of kind ``check``:

1. the derivative rules work out ``\\frac{d}{dx} F`` step by step;
2. if that is not the integrand yet, the simplifier's stages bring it there,
   or, for a sum of fractions in ``x`` with rational coefficients, putting
   it over a common denominator and cancelling does;
3. if neither reaches it, one last step says that the result simplifies
   to the integrand. It is verified like every step (exact sampling, then
   numbers), but its algebra is not shown.

A check never decides anything: the gap step is verified on its own, and a
check that does not verify in full is dropped (:func:`incal.verify.verify_step`).
Its work is bounded by the size of the answer and the derivative search's
candidate budget, so the output does not depend on the machine.
"""

from __future__ import annotations

from dataclasses import replace
from fractions import Fraction
from math import gcd, lcm

from incal.algebra import poly
from incal.algebra.simplify import simplify
from incal.core.rules import Context
from incal.core.search import Budget, best
from incal.core.steps import Level, Msg, Step, StepKind
from incal.ir.nodes import Add, Derivative, Expr, Frac, Int, Neg, Sym
from incal.ir.normal import canonical_key
from incal.solvers.derivative import solve_derivative
from incal.solvers.integral.common import as_poly, poly_expr

CHECK_MAX_SIZE = 400
"""Answers with more nodes than this get no check (their derivative is
long, and so is its simplification)."""

CHECK_BUDGET = Budget(max_candidates=8)
"""Derivations the derivative search compares for a check."""


def antiderivative_check(answer: Expr, integrand: Expr, x: Sym, ctx: Context) -> Step | None:
    """The derivation ``\\frac{d}{dx}(answer) = … = integrand`` as one
    ``check`` step, or ``None`` when the answer is too large or the rules
    cannot differentiate it."""
    if answer.size() > CHECK_MAX_SIZE or integrand.size() > CHECK_MAX_SIZE:
        return None
    # The check stands alone: no gap of its own, and differentiation by x.
    local = replace(ctx, variable=x, fallback=None)
    goal = Derivative(answer, x)
    d = solve_derivative(goal, local, CHECK_BUDGET)
    if d is None or not d.steps:
        return None
    steps = d.steps + _to_integrand(d.result, integrand, x, local)
    return Step(
        rule_id="core.check",
        kind=StepKind.CHECK,
        level=Level.MINOR,
        title=Msg.of("core-check.title"),
        explanation=Msg.of("core-check", {"integrand": integrand}),
        before=goal,
        after=integrand,
        children=steps,
    )


def _to_integrand(result: Expr, integrand: Expr, x: Sym, ctx: Context) -> tuple[Step, ...]:
    """Steps from the derivative's ``result`` to ``integrand``."""
    if result == integrand:
        return ()
    tidy = best(simplify, result, ctx)
    if tidy is not None and tidy.steps and _same(tidy.result, integrand):
        return tidy.steps + _last(tidy.result, integrand, "core-check-reorder")
    if _same(result, integrand):
        return _last(result, integrand, "core-check-reorder")
    combined = common_denominator(result, x)
    if combined is not None and _same(combined, integrand):
        step = Step(
            rule_id="core.check_common_denominator",
            kind=StepKind.REWRITE,
            level=Level.MINOR,
            title=Msg.of("core-check-common-denominator.title"),
            explanation=Msg.of("core-check-common-denominator", {"result": combined}),
            before=result,
            after=combined,
        )
        return (step, *_last(combined, integrand, "core-check-reorder"))
    return _last(result, integrand, "core-check-integrand")


def common_denominator(e: Expr, x: Sym) -> Expr | None:
    """A sum of quotients of polynomials in ``x`` with rational coefficients
    as one quotient in lowest terms (``\\frac{1}{3(x + 1)} - \\frac{x - 2}{3(x^2 -
    x + 1)} = \\frac{1}{x^3 + 1}``), or ``None`` for anything else."""
    parts = [_quotient(t, x) for t in (e.terms if isinstance(e, Add) else (e,))]
    if len(parts) < 2 or any(p is None for p in parts):
        return None
    den: poly.Poly = (Fraction(1),)
    for p in parts:
        assert p is not None
        den = poly.mul(den, poly.divide(p[1], poly.gcd(den, p[1]))[0])
    top: poly.Poly = ()
    for p in parts:
        assert p is not None
        top = poly.add(top, poly.mul(p[0], poly.divide(den, p[1])[0]))
    if not top:
        return Int(0)
    common = poly.gcd(top, den)
    top, den = poly.divide(top, common)[0], poly.divide(den, common)[0]
    if poly.degree(den) == 0:
        return poly_expr(poly.scale(top, 1 / den[0]), x)
    top, den = _integral(top, den)
    return Frac(poly_expr(top, x), poly_expr(den, x))


def _integral(top: poly.Poly, den: poly.Poly) -> tuple[poly.Poly, poly.Poly]:
    """``top/den`` with integer coefficients, no common content, and a
    positive leading coefficient below: ``\\frac{3}{2x}``, not
    ``\\frac{3/2}{x}``."""
    coefficients = [*top, *den]
    scale = Fraction(lcm(*(c.denominator for c in coefficients)))
    content = gcd(*(int(c * scale) for c in coefficients if c))
    factor = scale / content * (1 if den[-1] > 0 else -1)
    return poly.scale(top, factor), poly.scale(den, factor)


def _quotient(t: Expr, x: Sym) -> tuple[poly.Poly, poly.Poly] | None:
    """``(N, D)`` for a term ``\\pm N / D`` with ``N``, ``D`` polynomials in ``x``."""
    if isinstance(t, Neg):
        inner = _quotient(t.arg, x)
        return None if inner is None else (poly.scale(inner[0], Fraction(-1)), inner[1])
    num, den = (t.num, t.den) if isinstance(t, Frac) else (t, Int(1))
    n, d = as_poly(num, x), as_poly(den, x)
    if n is None or d is None or not d:
        return None
    return n, d


def _same(a: Expr, b: Expr) -> bool:
    """Equal up to the order of terms and factors."""
    return a == b or canonical_key(a) == canonical_key(b)


def _last(before: Expr, integrand: Expr, key: str) -> tuple[Step, ...]:
    if before == integrand:
        return ()
    return (
        Step(
            rule_id=key.replace("core-check-", "core.check_"),
            kind=StepKind.REWRITE,
            level=Level.MINOR,
            title=Msg.of(f"{key}.title"),
            explanation=Msg.of(key),
            before=before,
            after=integrand,
        ),
    )


__all__ = ["CHECK_BUDGET", "CHECK_MAX_SIZE", "antiderivative_check"]
