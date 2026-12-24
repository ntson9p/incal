r"""Solution documents for generating functions (ADR-0019 §5, P5.7):
``G(x) = \sum a_n x^n`` for a sequence.

* A linear recurrence with constant coefficients is turned into an equation for
  ``G(x)`` (:mod:`incal.solvers.recurrences.generating`). The answer has two parts,
  ``G(x)`` and the formula for ``a_n`` that is read off from it.
* For a sequence with a formula, ``a_n = n^2``, or a recurrence whose formula is
  found in another way, ``\sum f(n) x^n`` is summed as a power series
  (:mod:`incal.pipeline_power`).

Every step is checked by :mod:`incal.verify.generating`.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from fractions import Fraction
from math import ceil
from typing import Final

from incal.algebra.factorials import shifted
from incal.core.rules import Context
from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import add, num
from incal.ir.nodes import (
    REALS,
    Apply,
    BigOperator,
    Const,
    ConstKind,
    Eq,
    Expr,
    In,
    Int,
    Neg,
    Pow,
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.sequences import elements
from incal.ir.subst import substitute
from incal.pipeline_analysis import unsolved
from incal.pipeline_power import Function, sum_as_function, where_it_converges
from incal.pipeline_recurrence import (
    Note,
    conditions_of,
    confirmed,
    first_values,
    symbolic_check,
    without_extra,
    wrong_values,
)
from incal.present.document import math_doc
from incal.present.latex import to_latex
from incal.present.messages import Bundle, MathValue
from incal.present.schema import SolutionDoc
from incal.present.text import to_text
from incal.router.problem import Problem
from incal.solvers.recurrences.common import (
    Names,
    RecurrenceError,
    Solution,
    cancelled,
    fact,
    flat,
    formula,
    listed,
    moved,
    problem_of,
    read_linear,
    worked,
)
from incal.solvers.recurrences.generating import (
    Generated,
    Summed,
    by_binomial,
    by_known_series,
    by_waves,
    is_geometric,
    new_call,
    solve_generating,
    with_power,
)
from incal.solvers.recurrences.solver import solve_recurrence
from incal.solvers.sums.solver import solve_sums
from incal.verify import verify_derivation
from incal.verify.check import worst_status
from incal.verify.evaluate import exact_value
from incal.verify.generating import Answer, Question, verify_generating
from incal.verify.power_series import claims_of
from incal.verify.recurrences import Initial, Recurrence, element_value, same_value, shift, worst
from incal.verify.sum_ranges import slope_of

_SHOWN: Final = (VStatus.PASSED, VStatus.NUMERIC)
_INF: Final = Const(ConstKind.INF)
MAX_LOWER: Final = 60


@dataclass(frozen=True)
class _Found:
    """The verified solution for the document."""

    d: Derivation
    status: Verification
    conditions: tuple[Expr, ...]
    notes: tuple[Note, ...] = ()


def solve_generating_problem(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    """``G(x)``, and ``a_n`` when the sequence was given by a recurrence."""
    rec = problem.recurrence
    assert rec is not None
    if rec.start < 0:
        return unsolved(source, problem, bundle, "generating-start")
    ctx = Context(variable=rec.n, locale=bundle.locale)
    explicit = _explicit(rec)
    found: _Found | Note
    if explicit is not None:
        reason = _values_fit(rec, explicit)
        found = reason or _by_partial_sums(rec, explicit, ctx) or _by_formula(rec, explicit, ctx)
    else:
        found = first_values(rec) or _by_recurrence(rec, ctx) or _by_solution(rec, ctx)
    if isinstance(found, tuple):
        return unsolved(source, problem, bundle, *found)
    from incal.pipeline_series import _document  # noqa: PLC0415 - imports this module

    doc = _document(source, problem, bundle, found.d, found.status, None)
    doc["conditions"] = [math_doc(c) for c in dict.fromkeys(found.conditions)]
    if found.notes and doc["answer"] is not None:
        doc["answer"]["note"] = " ".join(bundle.format(key, said) for key, said in found.notes)
        doc["answer"]["note_key"] = found.notes[0][0]
    return doc


# -- a recurrence ----------------------------------------------------------------------------------
def _by_partial_sums(rec: Recurrence, f: Expr, ctx: Context) -> _Found | None:
    """``a_n = \\sum_{k=1}^{n} \\frac{1}{k}`` as the recurrence ``a_{n+1} = a_n +
    \\frac{1}{n+1}``."""
    low = rational_value(f.lower) if isinstance(f, Sum) else None
    if not isinstance(f, Sum) or f.upper != rec.n or not f.expr.free_of(rec.n):
        return None
    if low is None or low.denominator != 1 or not 0 <= low <= MAX_LOWER:
        return None
    n, name = rec.n, rec.names[0]
    first = max(int(low) - 1, 0)  # the sum without numbers is 0
    more = moved(substitute(f.expr, {f.var: n}), n, 1)
    after = Eq(rec.element(name, shifted(n, 1)), flat(rec.element(name, n), more))
    value = Int(0) if low else cancelled(substitute(f.expr, {f.var: Int(0)}))
    new = replace(rec, equations=(after,), initial=(Initial(name, first, value),), start=first)
    step = fact("gen.partial-sums", "gen-partial-sums", rec.equations[0], problem_of(new))
    return _by_recurrence(new, ctx, (step,))


def _by_recurrence(rec: Recurrence, ctx: Context, before: tuple[Step, ...] = ()) -> _Found | None:
    """The equation for ``G(x)`` of a linear recurrence."""
    rec = without_extra(rec)
    lin = read_linear(rec, rec.equations[0])
    if lin is None or lin.name != rec.names[0]:
        return None
    names = Names.of(rec)
    try:
        got = solve_generating(rec, lin, names, ctx, _summed(ctx), solve_recurrence)
    except RecurrenceError:
        return None
    if got is None:
        return None
    known = bool(before) and _has_sum(got.formula)  # the given formula again
    if known:
        got = replace(got, formula=None, steps=got.steps[:-1])
    result = _answer(rec, got)
    d = Derivation(problem_of(rec), result, (*before, *got.steps), 0.0)
    q = Question(got.call, rec, rec.names[0])
    answer = Answer(got.function, got.formula, got.where)
    d, own = verify_generating(d, q, answer, got.conditions, symbolic_check())
    status = _status(d, own)
    if status is None:
        return None
    notes: list[Note] = []
    if got.formula is None and not known:
        notes.append(("generating-no-elements", {"element": _math(_element(rec))}))
    if got.near:
        notes.append(("generating-near", {"x": _math(got.call.args[0])}))
    where = () if got.where is None else (got.where,)
    needed = got.conditions
    if got.formula is not None:
        needed = conditions_of(rec, Solution({lin.name: got.formula}, (), (), needed))
    return _Found(d, status, (*where, *got.without, *needed), tuple(notes))


def _has_sum(f: Expr | None) -> bool:
    return f is not None and any(isinstance(e, Sum) for _, e in f.walk())


def _element(rec: Recurrence) -> Expr:
    return rec.element(rec.names[0], rec.n)


def _answer(rec: Recurrence, got: Generated) -> Expr:
    first = Eq(got.call, got.function)
    if got.formula is None:
        return first
    return listed([first, formula(rec, rec.names[0], got.formula)])


def _status(d: Derivation, own: Verification) -> Verification | None:
    steps = worst_status(d.steps)
    if steps not in _SHOWN or own.status not in _SHOWN:
        return None
    worst = own.status if steps is VStatus.PASSED else steps
    return Verification(worst, f"every step; {own.method}")


def _summed(ctx: Context) -> Summed:
    """The sum of the right side as a function."""

    def solve(series: Sum, x: Sym) -> tuple[Expr, tuple[Step, ...], tuple[Expr, ...]] | None:
        found = _function(series, x, ctx)
        if not isinstance(found, Function) or found.other is not None:
            return None
        return found.d.result, found.d.steps, _region(found.d, x)

    return solve


# -- a formula -------------------------------------------------------------------------------------
def _explicit(rec: Recurrence) -> Expr | None:
    """``f(n)`` for ``a_n = f(n)``."""
    (eq,) = rec.equations
    for one, other in ((eq.lhs, eq.rhs), (eq.rhs, eq.lhs)):
        if isinstance(one, Apply) and elements(one) == (one,) and not elements(other):
            return moved(other, rec.n, -shift(one, rec.n))
    return None


def _by_solution(rec: Recurrence, ctx: Context) -> _Found | Note:
    """A recurrence of another kind: first its formula."""
    try:
        solved = solve_recurrence(without_extra(rec), Names.of(rec), ctx)
    except RecurrenceError:
        solved = None
    if solved is None:
        return "generating-no-recurrence", {}
    wrong = wrong_values(rec, solved)
    if wrong is not None:
        return wrong
    shown = confirmed(rec, solved)
    if shown is None:
        return "generating-no-recurrence", {}
    d, status = shown
    name = rec.names[0]
    f = solved.formulas[name]
    first = fact("gen.formula", "gen-formula", d.start, formula(rec, name, f), children=d.steps)
    found = _by_formula(rec, f, ctx, first)
    if isinstance(found, tuple):
        return found
    return replace(
        found,
        d=replace(found.d, result=listed([found.d.result, formula(rec, name, f)])),
        status=worst([found.status, status]),
        conditions=tuple(dict.fromkeys((*found.conditions, *conditions_of(rec, solved)))),
    )


def _worked_out(rec: Recurrence, f: Expr, ctx: Context) -> tuple[Step, Expr] | None:
    r"""``a_n = \sum_{k=0}^{n} 2^k 3^{n-k}`` as ``a_n = 3^{n+1} - 2^{n+1}``."""
    if not any(isinstance(e, BigOperator) and not e.is_infinite for _, e in f.walk()):
        return None
    solved = solve_sums(f, ctx)
    if solved is None or any(isinstance(e, BigOperator) for _, e in solved.result.walk()):
        return None
    d = verify_derivation(solved)
    if worst_status(d.steps) not in _SHOWN:
        return None
    name = _element(rec)
    after = Eq(name, d.result)
    return fact("gen.worked-out", "gen-worked-out", Eq(name, f), after, children=d.steps), d.result


def _first_terms(f: Expr, n: Sym, start: int) -> tuple[int, Expr] | None:
    r"""``|n-3|`` is ``n - 3`` from ``n = 3`` on: the place, and the formula from there
    on."""
    known: dict[Expr, Expr] = {}
    first = start
    for _, e in f.walk():
        if not (isinstance(e, Apply) and e.fn == "abs") or e.free_of(n):
            continue
        u = e.args[0]
        slope, at = slope_of(u, n), rational_value(worked(substitute(u, {n: Int(0)})))
        if not slope or at is None:
            return None
        known[e] = worked(u if slope > 0 else Neg(u))
        first = max(first, ceil(-at / slope))
    if not known or first > MAX_LOWER:
        return None
    return first, worked(substitute(f, known))


def _by_first_terms(
    call: Apply, f: Expr, n: Sym, start: int, series: Sum
) -> tuple[tuple[Step, ...], Generated] | None:
    """The terms with another sign one by one, and the rest by known series."""
    apart = _first_terms(f, n, start)
    if apart is None:
        return None
    first, later = apart
    known = by_known_series(call, later, n, first)
    if known is None or known.where is None:
        return None
    (x,) = call.args
    sizes = [e for _, e in f.walk() if isinstance(e, Apply) and e.fn == "abs"]
    ones: list[Expr] = []
    for i in range(start, first):
        known_here: dict[Expr, Expr] = {
            e: num(v) for e in sizes if (v := exact_value(e, {n: Fraction(i)})) is not None
        }
        value = worked(substitute(substitute(f, known_here), {n: Int(i)}))
        if value != Int(0):
            ones.append(value if i == 0 else with_power(value, Pow(x, Int(i)) if i > 1 else x))

    def whole(e: Expr) -> Expr:
        assert isinstance(e, Eq)
        return Eq(call, add(*ones, e.rhs))

    rest = Sum(with_power(later, Pow(x, n)), n, Int(first), _INF)
    said: dict[str, Expr | str | int] = {"size": sizes[0], "first": first, "n": n}
    key = "gen-first-terms" if first > start else "gen-known-sign"
    cut = fact("gen.first-terms", key, Eq(call, series), Eq(call, add(*ones, rest)), said)
    steps = [replace(s, before=whole(s.before), after=whole(s.after)) for s in known.steps]
    value = add(*ones, known.function)
    return (cut,), replace(known, function=value, steps=tuple(steps))


def _by_formula(rec: Recurrence, f: Expr, ctx: Context, first: Step | None = None) -> _Found | Note:
    """``\\sum f(n) x^n`` as a function."""
    work = None if first is not None else _worked_out(rec, f, ctx)
    if work is not None:
        first, f = work
    names = Names.of(rec)
    call = new_call(names)
    (x,) = call.args
    assert isinstance(x, Sym)
    n, name = rec.n, rec.names[0]
    series = Sum(with_power(f, Pow(x, n)), n, Int(rec.start), _INF)
    start = problem_of(rec) if first is None else first.after
    params = {"call": call, "element": rec.element(name, n), "power": Pow(x, n)}
    steps = [] if first is None else [first]
    steps.append(fact("gen.define", "gen-define-formula", start, Eq(call, series), params))
    notes: tuple[Note, ...] = ()
    without: list[Expr] = []
    known = by_binomial(call, f, n, rec.start)
    if known is None:
        known = by_waves(call, f, n, rec.start)
    cut = _by_first_terms(call, f, n, rec.start, series) if known is None else None
    if cut is not None:
        steps += cut[0]
        known = cut[1]
    if known is None and is_geometric(f, n):
        known = by_known_series(call, f, n, rec.start)
    found = None if known is not None else _function(series, x, ctx)
    if isinstance(found, tuple):
        return found
    if found is None:
        known = known or by_known_series(call, f, n, rec.start)
        if known is None:
            return "generating-no-function", {"series": _math(series)}
        steps += known.steps
        value, where = known.function, known.where
    else:
        value = found.d.result
        where, *without = _region(found.d, x)
        said = Eq(call, value)
        steps.append(
            fact("gen.function", "gen-function", steps[-1].after, said, children=found.d.steps)
        )
        notes = _other_values(found)
    d = Derivation(steps[0].before, Eq(call, value), tuple(steps), 0.0)
    q = Question(call, rec, name, f)
    answer = Answer(value, None, where)
    d, own = verify_generating(d, q, answer, (), symbolic_check())
    status = _status(d, own)
    if status is None:
        return "generating-no-function", {"series": _math(series)}
    held = () if where in (None, In(x, REALS)) else (where,)
    if work is not None:  # a_n without the sum is part of the answer
        d = replace(d, result=listed([d.result, work[0].after]))
    return _Found(d, status, (*held, *without), notes)


def _other_values(found: Function) -> tuple[Note, ...]:
    """The other formula, and the values at the numbers that are left out."""
    notes: list[Note] = []
    if found.other is not None:
        where, value = found.other
        notes.append(("answer-other-case", {"at": _math(where), "value": _math(value)}))
    for at, value in found.singles:
        notes.append(("answer-single-value", {"at": _math(at), "value": _math(value)}))
    return tuple(notes)


def _function(series: Sum, x: Sym, ctx: Context) -> Function | Note | None:
    """The sum of a power series, or why there is none."""
    from incal.pipeline_series import _integral_solver, _number  # noqa: PLC0415 - imports pipeline

    inner = replace(ctx, variable=x)
    integrate = _integral_solver(inner)
    region = where_it_converges(series, x, inner, integrate)
    if region is None:
        return None
    claims = claims_of(region[0].result)
    if "converges_everywhere" not in claims and "converges_for" not in claims:
        return "generating-diverges", {"series": _math(series), "x": _math(x)}
    return sum_as_function(region[0], x, inner, integrate, lambda s: _number(s, inner))


def _region(d: Derivation, x: Sym) -> tuple[Expr, ...]:
    """Where the series is the function: the set of the first step, and the
    numbers that are left out."""
    first, *others = d.steps
    where = next(iter(first.conditions_added), In(x, REALS))
    return (where, *dict.fromkeys(c for s in others for c in s.conditions_added))


def _values_fit(rec: Recurrence, f: Expr) -> Note | None:
    """The first values next to a formula are those of the formula."""
    for i in rec.initial:
        at = element_value(rec, f, i.place)
        if same_value(at, i.value, rec.n).status is VStatus.FAILED:
            element = _math(rec.element(i.name, Int(i.place)))
            said: dict[str, MathValue | str | int] = {
                "element": element,
                "value": _math(i.value),
                "own": _math(worked(at)),
            }
            return "generating-does-not-fit", said
    return None


def _math(e: Expr) -> MathValue:
    return MathValue(to_latex(e), to_text(e))


__all__ = ["solve_generating_problem"]
