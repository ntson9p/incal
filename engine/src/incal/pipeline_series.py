"""The pipeline for sums, products and series (ADR-0019): a problem of
the kinds in :data:`KINDS` to a Solution document.

**Finite sums and products** (P5.1), and numbers with factorials:

1. :func:`incal.solvers.sums.solve_sums` finds steps to a value without a
   sum. Each step is an equality that the verifier proves for every whole
   number in the bounds (:mod:`incal.verify.sums`), and so is the answer.
   A sum with a term that has no real value (``\\sum_{k=0}^{n}
   \\frac{1}{k}``) is answered with the index of that term.
2. A sum of numbers without a formula (``\\sum_{k=1}^{1000} \\frac{1}{k}``)
   is added up by the verifier, and the answer is a decimal.

**Infinite series of numbers** (P5.2): :func:`solve_convergence` finds steps
to "converges absolutely", "converges conditionally" or "diverges". Every
step is verified
(:mod:`incal.verify.series_tests`), and the answer also by the growth of the
terms, without the test that the steps use (:mod:`incal.verify.convergence`).

The other kinds are answered ``unsolved`` with ``series-not-yet`` until
their work packages (P5.3 to P5.6) add the solvers.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import replace
from fractions import Fraction
from typing import Any, Final

import mpmath

from incal import engine_version
from incal.algebra.closed_form import expanded_form, read_form
from incal.algebra.terms import normalize
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Msg, Step, StepKind, Verification, VStatus
from incal.ir.build import add
from incal.ir.nodes import (
    Add,
    Approx,
    BigOperator,
    Claim,
    Dec,
    Expr,
    Frac,
    Ge,
    Int,
    Integral,
    Limit,
    Mul,
    Neg,
    Pow,
    Product,
    Sum,
    Sym,
)
from incal.ir.normal import canonical_key, rational_value
from incal.pipeline_analysis import unsolved
from incal.present.document import math_doc, steps_doc
from incal.present.latex import to_latex
from incal.present.messages import Bundle, MathValue
from incal.present.schema import SCHEMA_ID, AnswerDoc, AssumptionDoc, SolutionDoc
from incal.present.text import to_text
from incal.router.problem import Problem
from incal.solvers.integral.definite import solve_definite
from incal.solvers.series.convergence import solve_convergence
from incal.solvers.sums import solve_sums
from incal.solvers.sums.forms import COMBINED, is_long
from incal.verify.check import derivation_conditions, equivalent, verify_derivation, worst_status
from incal.verify.evaluate import longer_sums, mp_value
from incal.verify.intervals import decimal_text, decimals_for, rounded
from incal.verify.series_tests import check_claim, verify_series
from incal.verify.sum_terms import undefined_term, zero_power_term
from incal.verify.sums import outer_sums

KINDS: Final = ("sum", "convergence", "taylor", "expansion")
"""The problem kinds of ADR-0019."""

_SHOWN: Final = (VStatus.PASSED, VStatus.NUMERIC)
DPS: Final = 50
MAX_ADDED: Final = 50_000
"""The most terms that are added up for a decimal answer."""
MAX_ALTERNATE: Final = 12
"""The most terms of a multiplied-out alternate form."""
MAX_BITS: Final = 200_000
SHARP_DIGITS: Final = 15
"""Significant digits of the alternate form of a decimal answer."""


def solve_series_problem(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    """The solution of a sum, a product, a convergence question or an
    expansion."""
    goal = problem.goal
    if isinstance(goal, Sum) and goal.is_infinite and problem.kind in ("sum", "convergence"):
        return _infinite_series(source, problem, bundle, goal)
    if problem.kind != "sum" or _infinite(goal):
        return unsolved(source, problem, bundle, "series-not-yet")
    return _finite(source, problem, bundle)


def _infinite_series(source: str, problem: Problem, bundle: Bundle, goal: Sum) -> SolutionDoc:
    """Whether an infinite series of numbers converges. (Its value comes with
    P5.3, series with a letter in them with P5.4.)"""
    if _free(goal) or _infinite(goal.expr) or rational_value(goal.lower) is None:
        return unsolved(source, problem, bundle, "series-not-yet")
    missing = undefined_term(goal)
    if missing is not None:
        place = {"index": _math(goal.var), "value": _math(missing)}
        return unsolved(source, problem, bundle, "series-undefined-term", place)
    ctx = Context(variable=problem.variable, locale=bundle.locale)
    found = solve_convergence(goal, ctx, _integral_solver(ctx))
    if found is None or not isinstance(found.result, Claim):
        return unsolved(source, problem, bundle, "series-convergence-unknown")
    d = verify_series(found)
    steps = worst_status(d.steps)
    own = check_claim(goal, found.result)
    if steps not in _SHOWN or own.status not in _SHOWN:
        return unsolved(source, problem, bundle, "series-convergence-unknown")
    status = Verification(steps, f"every step; {own.method}")
    doc = _document(source, problem, bundle, d, status, None)
    zero_power = zero_power_term(goal)
    if zero_power is not None:
        place = {"index": _math(goal.var), "value": _math(zero_power)}
        doc["assumptions"] = [_zero_power_note(problem, bundle, place)]
    return doc


def _zero_power_note(problem: Problem, bundle: Bundle, place: dict[str, Any]) -> AssumptionDoc:
    key = "series-zero-power"
    return AssumptionDoc(
        id=key, message_key=key, message=bundle.format(key, place), chosen=problem.task
    )


def _integral_solver(ctx: Context) -> Callable[[Integral], Derivation | None]:
    """The rules for improper integrals, for the integral test."""
    from incal.pipeline import integral_steps  # noqa: PLC0415 - imports this module

    def solve(goal: Integral) -> Derivation | None:
        inner = replace(ctx, variable=goal.var)
        d = solve_definite(goal, inner, lambda node: integral_steps(node, inner))
        done = d.steps and not any(isinstance(n, (Integral, Limit)) for _, n in d.result.walk())
        return d if done else None

    return solve


def _infinite(e: Expr) -> bool:
    return any(isinstance(n, BigOperator) and n.is_infinite for _, n in e.walk())


def _finite(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    goal = problem.goal
    for op in outer_sums(goal):
        missing = undefined_term(op)
        if missing is not None:
            place = {"index": _math(op.var), "value": _math(missing)}
            key = "product-undefined-factor" if isinstance(op, Product) else "sum-undefined-term"
            return unsolved(source, problem, bundle, key, place)
    found = solve_sums(goal, Context(variable=problem.variable, locale=bundle.locale))
    if found is not None:
        d = verify_derivation(found)
        status = _checked(goal, d)
        if status is not None:
            return _document(source, problem, bundle, d, status, _alternate(d.result))
    decimal = _added_up(goal)
    if decimal is not None:
        d, sharp = decimal
        value = Verification(VStatus.NUMERIC, f"{DPS}-digit evaluation")
        return _document(source, problem, bundle, d, value, sharp)
    if not any(isinstance(n, BigOperator) for _, n in goal.walk()):
        return unsolved(source, problem, bundle, "factorial-simple")
    kind = "product" if _only_products(goal) else "sum"
    key = "no-formula" if _free(goal) else "too-long"
    return unsolved(source, problem, bundle, f"{kind}-{key}")


def _only_products(e: Expr) -> bool:
    return all(isinstance(op, Product) for op in outer_sums(e))


def _math(e: Expr) -> MathValue:
    return MathValue(to_latex(e), to_text(e))


def _checked(goal: Expr, d: Derivation) -> Verification | None:
    """The check of the answer, or ``None`` when it may not be shown. When
    every step is proven, so is the answer: the steps lead from the goal to
    it (the direct comparison may still be numerical only, when the terms
    depend on the upper bound)."""
    steps = worst_status(d.steps)
    if steps not in _SHOWN or d.start != goal:
        return None
    direct = equivalent(goal, d.result, None, derivation_conditions(d.steps))
    if steps is VStatus.PASSED and direct.status is VStatus.UNKNOWN:
        return Verification(steps, "every step is proven")  # too many terms to add up
    if direct.status not in _SHOWN:
        return None
    if steps is VStatus.PASSED:
        return Verification(steps, f"every step is proven; {direct.method}")
    return Verification(VStatus.NUMERIC, f"steps; {direct.method}")


def _alternate(e: Expr) -> Expr | None:
    """``\\frac{n(n+1)}{2}`` multiplied out, and ``\\ln(100!)`` or
    ``2^{1001} - 2`` as a decimal."""
    if not e.free_symbols():
        plain = all(isinstance(n, (Int, Neg, Frac)) for _, n in e.walk())  # -\\frac{3}{4}
        return None if plain and not is_long(e) else _as_decimal(e)
    f = read_form(e)
    other = None if f is None or not e.free_symbols() else expanded_form(f)
    if other is None or canonical_key(other) == canonical_key(e):
        return None
    if is_long(other) or (isinstance(other, Add) and len(other.terms) > MAX_ALTERNATE):
        return None
    return other


def _as_decimal(e: Expr) -> Expr | None:
    """``e`` with its value to :data:`SHARP_DIGITS` significant digits."""
    with mpmath.workdps(DPS):
        w = mp_value(e, {})
        if w is None or not mpmath.isfinite(w) or mpmath.im(w) != 0:
            return None
        v = _as_fraction(mpmath.re(w))
    return None if v is None else Approx(e, _decimal(v, SHARP_DIGITS))


# -- a decimal value -------------------------------------------------------------------------
def _added_up(goal: Expr) -> tuple[Derivation, Expr] | None:
    """The value as a decimal with at least 4 places, and with
    :data:`SHARP_DIGITS` significant digits."""
    if _free(goal):
        return None
    with mpmath.workdps(DPS), longer_sums(MAX_ADDED):
        w = mp_value(goal, {})
        if w is None or not mpmath.isfinite(w) or mpmath.im(w) != 0:
            return None
        v = _as_fraction(mpmath.re(w))
    if v is None:
        return None
    after = Approx(goal, _decimal(v))
    kind = "prod" if _only_products(goal) else "sum"
    step = Step(
        rule_id=f"{kind}.decimal",
        kind=StepKind.INFO,
        level=Level.MAJOR,
        title=Msg.of(f"{kind}-decimal.title"),
        explanation=Msg.of(f"{kind}-decimal"),
        before=goal,
        after=after,
        verification=Verification(VStatus.NUMERIC, f"{DPS}-digit evaluation"),
    )
    return Derivation(goal, after, (step,), 1.0), Approx(goal, _decimal(v, SHARP_DIGITS))


def _as_fraction(w: Any) -> Fraction | None:
    """The exact value of a binary number of a reasonable size."""
    sign, mantissa, exponent, _ = mpmath.mpf(w)._mpf_
    if abs(exponent) > MAX_BITS:
        return None
    v = Fraction(int(mantissa)) * Fraction(2) ** int(exponent)
    return -v if sign else v


LARGE: Final = 15
SMALL: Final = -6
"""A number of size ``10^{15}`` or more, or below ``10^{-6}``, is written
``1.2345 \\cdot 10^{20}``."""


def _decimal(v: Fraction, significant: int = 4) -> Expr:
    """``v`` rounded to 4 decimal places or to so many significant digits,
    whichever is more."""
    size = _exponent(v)
    if v and not SMALL <= size < LARGE:
        mantissa = _decimal(v / Fraction(10) ** size, significant)
        power = Pow(Int(10), Int(size) if size > 0 else Neg(Int(-size)))
        if isinstance(mantissa, Neg):
            return Neg(Mul((mantissa.arg, power)))
        return Mul((mantissa, power))
    places = decimals_for(v, v, significant)
    q = rounded(v, places)
    text = Dec(decimal_text(q, places))
    return Neg(text) if q < 0 else text


def _exponent(v: Fraction) -> int:
    """``e`` with ``10^e \\le |v| < 10^{e+1}``."""
    if not v:
        return 0
    v = abs(v)
    e = int(mpmath.floor(mpmath.log10(mpmath.mpf(v.numerator) / v.denominator)))
    while v < Fraction(10) ** e:
        e -= 1
    while v >= Fraction(10) ** (e + 1):
        e += 1
    return e


def _free(e: Expr) -> set[Sym]:
    """The letters of ``e`` that are not the index of a sum in it."""
    if isinstance(e, Sym):
        return {e}
    inner = {s for c in e.children() for s in _free(c)}
    return inner - {e.var} if isinstance(e, BigOperator) else inner


# -- the document ----------------------------------------------------------------------------
def _conditions(steps: tuple[Step, ...]) -> list[Expr]:
    """The conditions of the steps; of ``n \\ge 0`` and ``n \\ge 1`` only the
    second, and of ``n \\ge m`` and ``n \\ge m + 1``."""
    stated = derivation_conditions(steps)
    out: list[Expr] = []
    for c in stated:
        weaker = isinstance(c, Ge) and any(
            isinstance(o, Ge)
            and o.lhs == c.lhs
            and (d := rational_value(normalize(add(o.rhs, Neg(c.rhs)), COMBINED))) is not None
            and d > 0
            for o in stated
        )
        if not weaker and canonical_key(c) not in {canonical_key(o) for o in out}:
            out.append(c)
    return out


def _document(  # noqa: PLR0917 - the parts of a document
    source: str,
    problem: Problem,
    bundle: Bundle,
    d: Derivation,
    status: Verification,
    alternate: Expr | None,
) -> SolutionDoc:
    from incal.pipeline import _problem_doc, _vdoc  # noqa: PLC0415 - imports this module

    answer = d.result
    return SolutionDoc(
        schema=SCHEMA_ID,
        status="full_steps",
        engine_version=engine_version(),
        problem=_problem_doc(source, problem),
        assumptions=[],
        answer=AnswerDoc(
            latex=to_latex(answer),
            text=to_text(answer),
            alt_forms=[] if alternate is None else [math_doc(alternate)],
        ),
        conditions=[math_doc(c) for c in _conditions(d.steps)],
        verification=_vdoc(status.status, status.method),
        steps=steps_doc(d.steps, bundle),
    )


__all__ = ["KINDS", "solve_series_problem"]
