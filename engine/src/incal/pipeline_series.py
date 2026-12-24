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

**Infinite sums and products of numbers**:

1. Under ``auto``, :func:`incal.solvers.series.values.solve_values` finds
   steps to the value (P5.3). The answer is shown when the verifier confirms
   it against the problem itself, with proven enclosures, or when every step
   is proven.
2. Without a known value, and for the task ``convergence``, the answer is
   whether the sum or product converges (P5.2): :func:`solve_convergence`
   finds steps to "converges absolutely", "converges conditionally" or
   "diverges". Every step is verified (:mod:`incal.verify.series_tests`),
   and the answer also by the growth of the terms, without the test that the
   steps use (:mod:`incal.verify.convergence`). The value is given as a
   decimal then, from a proven enclosure
   (:mod:`incal.verify.enclosures`).

**Infinite series with a letter besides the index** (P5.4): where they
converge (:mod:`incal.pipeline_power`).

The tasks ``taylor`` and ``series`` have their own modules
(:mod:`incal.pipeline_taylor`, :mod:`incal.pipeline_expansion`). What no solver
takes is answered ``unsolved`` with ``series-not-yet``.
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
    Eq,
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
from incal.ir.subst import free_letters, substitute
from incal.pipeline_analysis import unsolved
from incal.pipeline_expansion import solve_expansion_problem
from incal.pipeline_power import (
    Function,
    for_which_exponents,
    sum_as_function,
    variable_of,
    where_it_converges,
)
from incal.pipeline_taylor import solve_taylor_problem
from incal.present.document import math_doc, steps_doc
from incal.present.latex import to_latex
from incal.present.messages import Bundle, MathValue
from incal.present.schema import SCHEMA_ID, AnswerDoc, AssumptionDoc, SolutionDoc
from incal.present.text import to_text
from incal.router.problem import Problem
from incal.solvers.integral.definite import solve_definite
from incal.solvers.recurrences.common import problem_of
from incal.solvers.series.convergence import solve_convergence
from incal.solvers.series.products import solve_product
from incal.solvers.series.values import solve_values
from incal.solvers.sums import solve_sums
from incal.solvers.sums.forms import COMBINED, is_long
from incal.solvers.sums.parity import even_and_odd
from incal.solvers.sums.recurrence import recurrence_steps
from incal.solvers.sums.solver import counted_from_zero
from incal.verify.check import derivation_conditions, equivalent, verify_derivation, worst_status
from incal.verify.evaluate import longer_sums, mp_value
from incal.verify.intervals import decimal_text, decimals_for, rounded
from incal.verify.power_series import has_zero, read_powers
from incal.verify.real_values import undefined_part
from incal.verify.series_tests import check_claim, verify_series
from incal.verify.series_values import value_of
from incal.verify.sum_terms import undefined_term, zero_power_term
from incal.verify.sums import outer_sums
from incal.verify.telescoping import gives_all_values
from incal.verify.telescoping_steps import verify_sum_steps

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
NOTHING: Final = Fraction(1, 10**18)
"""An enclosure around 0 that is narrower is shown as 0."""


def solve_series_problem(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    """The solution of a sum, a product, a convergence question or an
    expansion."""
    goal = problem.goal
    if problem.kind in ("sum", "convergence") and _infinite(goal):
        return _infinite_problem(source, problem, bundle)
    if problem.kind == "taylor":
        return solve_taylor_problem(source, problem, bundle)
    if problem.kind == "expansion":
        return solve_expansion_problem(source, problem, bundle)
    if problem.kind != "sum":
        return unsolved(source, problem, bundle, "series-not-yet")
    return _finite(source, problem, bundle)


# -- infinite sums and products -------------------------------------------------------------------
def _infinite_problem(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    goal = problem.goal
    letters = free_letters(goal)
    if letters:
        return _with_letters(source, problem, bundle, letters)
    if any(rational_value(op.lower) is None for op in _operators(goal)):
        return unsolved(source, problem, bundle, "series-not-yet")
    for op in _operators(goal):
        missing = undefined_term(op)
        if missing is not None:
            place = {"index": _math(op.var), "value": _math(missing)}
            kind = "product-undefined-factor" if isinstance(op, Product) else "undefined-term"
            return unsolved(source, problem, bundle, f"series-{kind}", place)
    ctx = Context(variable=problem.variable, locale=bundle.locale)
    doc = None if problem.kind == "convergence" else _value(source, problem, bundle, ctx)
    if doc is None and isinstance(goal, BigOperator) and not _infinite(goal.expr):
        doc = _verdict(source, problem, bundle, goal, ctx)
    if doc is None:
        doc = _enclosed(source, problem, bundle)
    if doc is None:
        return _no_value(source, problem, bundle)
    if doc["status"] != "unsolved":
        doc["assumptions"] = _zero_power_notes(problem, bundle)
    return doc


def _with_letters(source: str, problem: Problem, bundle: Bundle, letters: set[Sym]) -> SolutionDoc:
    """A series with a letter besides the index: where it converges."""
    goal = problem.goal
    if (
        not isinstance(goal, Sum)
        or _infinite(goal.expr)
        or rational_value(goal.lower) is None
        or any(isinstance(n, (Integral, Limit)) for _, n in goal.walk())
    ):
        return unsolved(source, problem, bundle, "series-not-yet")
    missing = undefined_term(goal)
    if missing is not None:
        place = {"index": _math(goal.var), "value": _math(missing)}
        return unsolved(source, problem, bundle, "series-undefined-term", place)
    x = variable_of(goal, letters)
    if x is None:
        return unsolved(source, problem, bundle, "series-which-letter")
    asked = replace(problem, variable=x)
    ctx = Context(variable=x, locale=bundle.locale)
    integrate = _integral_solver(ctx)
    found = where_it_converges(goal, x, ctx, integrate)
    if found is None and letters == {x}:
        found = for_which_exponents(goal, x, ctx, integrate)
    if found is None:
        return unsolved(source, asked, bundle, "series-letters-unknown")
    d, status = found
    whole = None
    if problem.kind == "sum":
        whole = sum_as_function(d, x, ctx, _integral_solver(ctx), lambda s: _number(s, ctx))
    if whole is None:
        doc = _document(source, asked, bundle, d, status, None)
    else:
        doc = _document(source, asked, bundle, whole.d, whole.status, None)
        _add_other_values(doc, whole, bundle)
    doc["assumptions"] = _center_notes(goal, x, asked, bundle)
    return doc


def _number(series: Sum, ctx: Context) -> Derivation | None:
    """The verified value of a series of numbers."""
    found = solve_values(series, ctx, _integral_solver(ctx))
    if found is None:
        return None
    d = verify_series(found)
    return None if _confirmed(series, d) is None else d


def _add_other_values(doc: SolutionDoc, found: Function, bundle: Bundle) -> None:
    """The other formula, and the values at the numbers that the answer leaves
    out, as a note."""
    answer = doc["answer"]
    if answer is None:
        return
    key = "answer-single-value"
    parts = [
        bundle.format(key, {"at": _math(at), "value": _math(value)}) for at, value in found.singles
    ]
    if found.other is not None:
        key = "answer-other-case"
        where, value = found.other
        parts.insert(0, bundle.format(key, {"at": _math(where), "value": _math(value)}))
    if parts:
        answer["note"] = " ".join(parts)
        answer["note_key"] = key


def _center_notes(goal: Sum, x: Sym, problem: Problem, bundle: Bundle) -> list[AssumptionDoc]:
    """``x^0`` is read as 1 for ``x = 0`` too."""
    p = read_powers(goal.expr, goal.var)
    first = rational_value(goal.lower)
    if p is None or first is None or first > 0 or first.denominator != 1:
        return []
    k = int(first)
    power = next(
        (
            e
            for _, e in goal.expr.walk()
            if isinstance(e, Pow)
            and not e.base.free_of(x)
            and rational_value(substitute(e.exp, {goal.var: Int(0)})) == 0
        ),
        None,
    )
    if power is None or k > 0 or not has_zero(power.base, x):
        return []
    key = "series-center-power"
    place = {"power": _math(Pow(power.base, Int(0))), "zero": _math(Eq(power.base, Int(0)))}
    return [
        AssumptionDoc(
            id=key, message_key=key, message=bundle.format(key, place), chosen=problem.task
        )
    ]


def _operators(goal: Expr) -> list[BigOperator]:
    """The infinite sums and products of numbers in ``goal``."""
    found = [n for _, n in goal.walk() if isinstance(n, BigOperator) and n.is_infinite]
    return [op for op in found if not free_letters(op)]


def _value(source: str, problem: Problem, bundle: Bundle, ctx: Context) -> SolutionDoc | None:
    """The value with steps."""
    goal = problem.goal
    found = solve_values(goal, ctx, _integral_solver(ctx))
    if found is None:
        return None
    d = verify_series(found)
    for state in (*(s.after for s in d.steps), d.result):
        nowhere = undefined_part(state)
        if nowhere is not None:
            part = {"part": _math(nowhere.part)}
            return unsolved(source, problem, bundle, "undefined-answer", part)
    status = _confirmed(goal, d)
    if status is None:
        return None
    return _document(source, problem, bundle, d, status, _alternate(d.result))


def _confirmed(goal: Expr, d: Derivation) -> Verification | None:
    """The check of a value: every step, and the answer against the problem
    itself. A sum that depends on the index of a sum around it has no
    enclosure: then the answer is compared with the first state that has
    one."""
    steps = worst_status(d.steps)
    if steps not in _SHOWN or d.start != goal:
        return None
    if steps is VStatus.PASSED:
        return Verification(steps, "every step is proven")
    for step in d.steps:
        direct = equivalent(step.before, d.result)
        if direct.status in _SHOWN:
            return Verification(VStatus.NUMERIC, f"every step; {direct.method}")
        if direct.status is VStatus.FAILED:
            return None
    return None


def _verdict(
    source: str, problem: Problem, bundle: Bundle, goal: BigOperator, ctx: Context
) -> SolutionDoc | None:
    """Whether an infinite sum or product of numbers converges, and its value
    as a decimal."""
    integrate = _integral_solver(ctx)
    if isinstance(goal, Product):
        found = solve_product(goal, ctx, integrate)
    else:
        assert isinstance(goal, Sum)
        found = solve_convergence(goal, ctx, integrate)
    if found is None or not isinstance(found.result, Claim):
        return None
    d = verify_series(found)
    steps = worst_status(d.steps)
    assert isinstance(goal, (Sum, Product))
    own = check_claim(goal, found.result)
    if steps not in _SHOWN or own.status not in _SHOWN:
        return None
    status = Verification(steps, f"every step; {own.method}")
    decimal = None
    if problem.kind != "convergence" and found.result.kind != "diverges":
        decimal = _enclosed_decimal(goal, SHARP_DIGITS)
    return _document(source, problem, bundle, d, status, decimal)


def _enclosed(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc | None:
    """The value as a decimal, when nothing else is known."""
    goal = problem.goal
    after = None if problem.kind == "convergence" else _enclosed_decimal(goal)
    if after is None:
        return None
    checked = Verification(VStatus.NUMERIC, "a proven enclosure")
    step = Step(
        rule_id="series.decimal",
        kind=StepKind.INFO,
        level=Level.MAJOR,
        title=Msg.of("series-decimal.title"),
        explanation=Msg.of("series-decimal"),
        before=goal,
        after=after,
        verification=checked,
    )
    d = Derivation(goal, after, (step,), 1.0)
    return _document(source, problem, bundle, d, checked, _enclosed_decimal(goal, SHARP_DIGITS))


def _enclosed_decimal(goal: Expr, significant: int = 4) -> Expr | None:
    """``goal`` with its value rounded to as many of the ``significant``
    digits as both ends of its enclosure agree on."""
    ends = value_of(goal)
    if ends is None:
        return None
    low, high = (_as_fraction(v) for v in ends)
    if low is None or high is None:
        return None
    if low <= 0 <= high and high - low < NOTHING:
        return Approx(goal, Int(0))
    for digits in range(significant, 3, -1):
        shown = _decimal(low, digits)
        if shown == _decimal(high, digits):
            return Approx(goal, shown)
    return None


def _no_value(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    goal = problem.goal
    whole = isinstance(goal, BigOperator)
    if not whole:
        for op in _operators(goal):
            if _diverges(op):
                return unsolved(
                    source, problem, bundle, "series-part-diverges", {"part": _math(op)}
                )
    if problem.kind == "convergence" or (whole and not _infinite(goal.children()[0])):
        kind = "product" if isinstance(goal, Product) else "series"
        return unsolved(source, problem, bundle, f"{kind}-convergence-unknown")
    return unsolved(source, problem, bundle, "series-value-unknown")


def _diverges(op: BigOperator) -> bool:
    assert isinstance(op, (Sum, Product))
    return check_claim(op, Claim("diverges", ())).status in _SHOWN


def _zero_power_notes(problem: Problem, bundle: Bundle) -> list[AssumptionDoc]:
    for op in _operators(problem.goal):
        zero_power = zero_power_term(op)
        if zero_power is not None:
            place = {"index": _math(op.var), "value": _math(zero_power)}
            return [_zero_power_note(problem, bundle, place)]
    return []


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
            doc = _document(source, problem, bundle, d, status, _alternate(d.result))
            if doc["answer"] is not None and any(isinstance(n, Sum) for _, n in d.result.walk()):
                doc["answer"]["note_key"] = "answer-simpler-sum"
                doc["answer"]["note"] = bundle.format("answer-simpler-sum", {})
            return doc
    by_recurrence = _recurrence_of(source, problem, bundle)
    if by_recurrence is not None:
        return by_recurrence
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


def _recurrence_of(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc | None:
    """What we know about a sum without a formula whose terms change with its
    upper bound: a recurrence, which gives the values from the first ones."""
    goal = problem.goal
    if not isinstance(goal, Sum):
        return None
    moved = counted_from_zero(goal)
    whole = goal if moved is None else moved.current
    found = recurrence_steps(whole) if isinstance(whole, Sum) else None
    if found is None or not isinstance(whole, Sum):
        return None
    where = (Ge(found.recurrence.n, Int(found.question.first)), *found.stated)
    before = () if moved is None else verify_derivation(moved.derivation()).steps
    steps = (*before, *verify_sum_steps(whole, found.steps, where))
    if worst_status(steps) is not VStatus.PASSED:
        return None
    answer, key = problem_of(found.recurrence), "answer-only-a-recurrence"
    apart = even_and_odd(found, Context())
    if apart is not None:
        more = verify_sum_steps(whole, apart[1], where)
        if worst_status(more) is VStatus.PASSED:
            answer, steps, key = apart[0], (*steps, *more), "answer-even-and-odd"
    d = Derivation(goal, answer, steps, 0.0)
    proven = Verification(VStatus.PASSED, "every step is proven")
    doc = _document(source, problem, bundle, d, proven, None)
    needed = (Ge(found.recurrence.n, Int(found.start)), *found.stated)
    doc["conditions"] = [math_doc(c) for c in needed]
    if doc["answer"] is not None:
        params = {"sum": _math(found.whole), "n": _math(found.recurrence.n)}
        if apart is None and not gives_all_values(found.question, found.relation, where):
            key = "answer-only-a-recurrence-letters"
            params["front"] = _math(found.front)
        doc["answer"]["note_key"] = key
        doc["answer"]["note"] = bundle.format(key, params)
    return doc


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
def _conditions(steps: tuple[Step, ...], start: Expr) -> list[Expr]:
    """The conditions of the steps; of ``n \\ge 0`` and ``n \\ge 1`` only the
    second, and of ``n \\ge m`` and ``n \\ge m + 1``. What holds for every index
    of the sum is left out."""
    stated = [c for c in derivation_conditions(steps) if not _holds_for_index(c, start)]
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


def _holds_for_index(c: Expr, start: Expr) -> bool:
    """``n \\ge 1`` in ``\\sum_{n=1}^{\\infty}``."""
    if not (isinstance(start, BigOperator) and isinstance(c, Ge) and c.lhs == start.var):
        return False
    least, first = rational_value(c.rhs), rational_value(start.lower)
    return least is not None and first is not None and least <= first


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
        conditions=[math_doc(c) for c in _conditions(d.steps, d.start)],
        verification=_vdoc(status.status, status.method),
        steps=steps_doc(d.steps, bundle),
    )


__all__ = ["KINDS", "solve_series_problem"]
