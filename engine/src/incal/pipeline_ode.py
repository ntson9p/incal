r"""Solution documents for differential equations (ADR-0020).

The methods (:mod:`incal.solvers.odes`) propose answers, the best one first. The first
one that passes every check is shown: each part of it solves the equation
(:mod:`incal.verify.odes`), no solution is missing
(:mod:`incal.verify.ode_solutions`), and every step holds
(:mod:`incal.verify.ode_steps`). An answer that holds only for ``x > 0`` says so.

Two equations for two functions have checks of their own
(:mod:`incal.pipeline_ode_systems`)."""

from __future__ import annotations

from collections.abc import Iterable, Iterator, Sequence
from dataclasses import replace
from typing import Any, Final

from incal.core.rules import Context, Solver
from incal.core.steps import Derivation, Step, StepKind, Verification, VStatus
from incal.ir.nodes import And, Apply, Approx, Expr, Gt, In, Int, Lt, Sym, Tuple
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.pipeline_analysis import unsolved
from incal.pipeline_ode_decimals import decimal_answers
from incal.pipeline_ode_series import series_answers
from incal.pipeline_ode_systems import confirmed_resting, confirmed_system
from incal.pipeline_recurrence import symbolic_check
from incal.present.document import math_doc
from incal.present.latex import to_latex
from incal.present.messages import Bundle, MathValue
from incal.present.schema import SolutionDoc
from incal.present.text import to_text
from incal.router.problem import Problem
from incal.router.transforms import has_switches
from incal.solvers.odes.common import Names, OdeError, Question, Solution, either, equations
from incal.solvers.odes.decimals import decimal_values, values_step
from incal.solvers.odes.letters import with_letters
from incal.solvers.odes.places import has_places, on_an_interval
from incal.solvers.odes.solver import solutions
from incal.solvers.odes.starting import (
    given_statement,
    impossible,
    interval_for,
    misses,
    with_values,
    without_value,
)
from incal.solvers.odes.starting_higher import with_all_values
from incal.solvers.odes.stepwise import at_rest, values_on_the_way
from incal.solvers.odes.undetermined import listed
from incal.verify.check import SymbolicCheck, worst_status
from incal.verify.intervals import UnsupportedError
from incal.verify.ode_intervals import on_one_interval, only_one
from incal.verify.ode_parametric import complete_with_slope, solves_with_slope
from incal.verify.ode_solutions import EDGE, ELSEWHERE, SEVERAL, complete
from incal.verify.ode_steps import verify_ode_steps
from incal.verify.ode_values import complete_with_values
from incal.verify.odes import Branch, Ode, branches, fits, solves, worst
from incal.verify.open_integrals import open_integrals
from incal.verify.series_strands import is_series

KINDS: Final = ("ode",)
STARTS: Final = tuple(Int(k) for k in (0, 1, -1, 2))
"""Where an integral without a closed form starts when no values are given."""
_SHOWN: Final = (VStatus.PASSED, VStatus.NUMERIC)

Values = tuple[Approx, ...]
Note = tuple[str, dict[str, MathValue | str | int]]


def solve_ode_problem(
    source: str, problem: Problem, bundle: Bundle, fallback: Solver | None = None
) -> SolutionDoc:
    """The solutions of a differential equation, or the reason why there are none.
    ``fallback`` closes integrals that the rules do not solve."""
    ode = problem.ode
    assert ode is not None
    if problem.task == "laplace" or any(has_switches(eq) for eq in ode.equations):
        return unsolved(source, problem, bundle, "ode-laplace-later")
    ctx = Context(variable=ode.x, locale=bundle.locale, fallback=fallback)
    start = ode.given[0].at if ode.given else None
    q = Question(ode, Names.of(ode), ctx, start=start)
    try:
        found = _found(q)
    except OdeError as gone:
        why = {k: _math(v) if isinstance(v, Expr) else v for k, v in gone.params.items()}
        return unsolved(source, problem, bundle, gone.key, why)
    if found is None:
        return _without_values(source, problem, bundle, q)
    solution, d, status = found
    d, values = _with_decimals(q, solution, d)
    from incal.pipeline_series import _document  # noqa: PLC0415 - imports this module

    doc = _document(source, problem, bundle, d, status, solution.short)
    if has_gap(d.steps):
        doc["status"] = "partial_steps"
    shown = (*solution.fixed, *solution.conditions)
    doc["conditions"] = [math_doc(c) for c in dict.fromkeys(shown)]
    notes = _notes(ode, solution)
    if notes and doc["answer"] is not None:
        doc["answer"]["note"] = " ".join(bundle.format(key, params) for key, params in notes)
        doc["answer"]["note_key"] = notes[0][0]
    if values and doc["answer"] is not None:
        doc["answer"]["values"] = [math_doc(v) for v in values]
    return doc


def _found(q: Question) -> tuple[Solution, Derivation, Verification] | None:
    """A formula, else one with an integral that stays in it, else one with rounded numbers, else
    a series"""
    try:
        formula = next(_answers(q), None) or next(_with_open_integrals(q), None)
    except OdeError:
        # a system of another kind: its first terms can be found from the starting values
        first = _from_values(q) if len(q.ode.names) > 1 else None
        if first is None:
            raise
        return first
    return formula or next(decimal_answers(q), None) or _from_values(q)


def _from_values(q: Question) -> tuple[Solution, Derivation, Verification] | None:
    """No formula for all solutions: one that does not change, else a series"""
    if len(q.ode.names) > 1 and q.ode.given:
        try:
            still = next(confirmed_resting(q, confirmed_answers), None)
        except OdeError:
            still = None  # the equation that is left has no solution with these values
        if still is not None:
            return still
    return next(series_answers(q), None)


def _with_decimals(q: Question, found: Solution, d: Derivation) -> tuple[Derivation, Values]:
    """Decimal values next to a series, or a formula with an integral that has no closed
    form"""
    if len(found.parts) > 1:
        return d, ()
    if not open_integrals(found.parts, q.x) and not is_series(found.parts[0]):
        return d, ()
    values = decimal_values(q)
    if not values:
        return d, ()
    last = Derivation(d.result, d.result, (values_step(q, d.result, values),), 0.0)
    done = verify_ode_steps(last, q.ode)
    if worst_status(done.steps) not in _SHOWN:
        return d, ()
    return replace(d, steps=(*d.steps, *done.steps)), values


def _without_values(source: str, problem: Problem, bundle: Bundle, q: Question) -> SolutionDoc:
    """No answer: there is no formula, or only the given values are not met by it."""
    given = q.ode.given
    ode = replace(q.ode, given=())
    general = next(_answers(replace(q, ode=ode)), None) if given else None
    if general is None:
        return unsolved(source, problem, bundle, "ode-no-formula")
    said = [given_statement(q, g) for g in given]
    values = MathValue(r",\ ".join(map(to_latex, said)), ", ".join(map(to_text, said)))
    why = {"solutions": _math(either(general[0].parts)), "given": values}
    return unsolved(source, problem, bundle, "ode-values-not-used", why)


def _with_open_integrals(q: Question) -> Iterator[tuple[Solution, Derivation, Verification]]:
    """The last resort for a formula: an integral that was not found stays in it."""
    if q.x not in q.in_the_way:
        return
    places = tuple(dict.fromkeys(g.at for g in q.ode.given)) or STARTS
    yield from _answers(replace(q, opens=places, checked={}))


def _answers(q: Question) -> Iterator[tuple[Solution, Derivation, Verification]]:
    """The answers for one function or for several."""
    if len(q.ode.names) > 1:
        return confirmed_system(q, confirmed_answers)
    return confirmed_answers(q)


def confirmed_answers(q: Question) -> Iterator[tuple[Solution, Derivation, Verification]]:
    """The answers that pass every check. A starting value at which the equation has no value
    comes first: the solution holds only on one side of it."""
    general = replace(q, ode=replace(q.ode, given=()))
    if q.ode.given:
        given = tuple(sorted(q.ode.given, key=lambda g: without_value(q, g) is None))
        q = replace(q, ode=replace(q.ode, given=given))
        none = impossible(q)
        if none is not None:
            part = without_value(q, q.ode.given[0])
            if part is not None:
                yield from _at_edge(q, none, part)
                return
            checked = _nothing(q.ode, none)
            if checked is not None:
                yield none, *checked
            return
    kept: tuple[Solution, Derivation, Verification] | None = None
    for found in values_on_the_way(q) if q.ode.given else ():
        last = with_letters(q.ode, found)
        own = confirmed(q.ode, last, q.checked)
        if own is not None and not has_gap(own[0].steps):
            kept = (last, *own)
            break
        kept = kept or (None if own is None else (last, *own))
    if kept is not None and _is_formula(kept[0]) and not has_gap(kept[1].steps):
        yield kept
        return
    for found in _ways(q, general):
        if kept is not None and has_gap(found.steps):
            continue
        shown = _first(q, found)
        if shown is None:
            continue
        if not has_gap(shown[1].steps):
            better = kept is None or has_gap(kept[1].steps) or _is_formula(shown[0])
            yield shown if better or kept is None else kept
            return
        kept = kept or shown  # another method can do without the engine
    for found in at_rest(q) if kept is None else ():
        own = confirmed(q.ode, found, q.checked)
        kept = None if own is None else (found, *own)
    if kept is not None:
        yield kept


def _ways(q: Question, general: Question) -> Iterator[Solution]:
    """The solutions with constants. When the factor of the highest derivative is 0 somewhere,
    the rules come first, also on an interval between such places; an engine would find the
    integral with the bars in it, which is long."""
    special = has_places(q)
    if special and q.ctx.fallback is not None:
        own = replace(q, ctx=replace(q.ctx, fallback=None), integrals={}, missing=[])
        yield from solutions(replace(own, ode=general.ode))
        yield from on_an_interval(own, solutions)
    yield from solutions(general)
    if special:
        yield from on_an_interval(q, solutions)


def is_unknown(e: Expr) -> bool:
    """``y(x)``, and not ``\\ln|y|``"""
    return isinstance(e, Apply) and e.meta is not None and "dependent" in e.meta.hints


def _is_formula(found: Solution) -> bool:
    """``y = …``, not a relation of ``x`` and ``y``"""
    return all(
        isinstance(part, In)
        or all(is_unknown(eq.lhs) and not eq.rhs.contains(eq.lhs) for eq in equations(part))
        for part in found.parts
    )


def _at_edge(
    q: Question, none: Solution, part: Expr
) -> Iterator[tuple[Solution, Derivation, Verification]]:
    """The equation has no value at the starting place. A solution next to it can have the
    given value there; or all solutions have another one, as ``y = Cx`` with ``y(0) = 1``."""
    general = replace(q, ode=replace(q.ode, given=()))
    for found in solutions(general):
        shown = _first(replace(q, edge=True), found)
        if shown is not None:
            yield shown
            return
    known = next(confirmed_answers(general), None)
    checked = _nothing(q.ode, none) if known is not None and misses(q, known[0]) else None
    if checked is None and known is not None and len(q.ode.given) > 1:
        return  # the solutions are known, and none of them is seen to have all values
    if checked is None:
        raise OdeError("ode-start-singular", given=given_statement(q, q.ode.given[0]), part=part)
    yield none, *checked


def _first(q: Question, found: Solution) -> tuple[Solution, Derivation, Verification] | None:
    """This answer, or the one for ``x > 0`` only, with the given values."""
    for solution in (found, *_around_integrals(q, found), *_on_one_side(q, found)):
        general = replace(with_letters(q.ode, solution), ode=replace(q.ode, given=()))
        if q.ode.given and any(isinstance(p, And) for p in solution.parts):
            continue
        way = with_values if q.order == 1 else with_all_values
        for one in way(q, general) if q.ode.given else (general,):
            last = with_letters(one.ode or q.ode, one)
            shown = confirmed(q.ode, last, q.checked)
            if shown is not None:
                return last, *shown
    return None


def has_gap(steps: Iterable[Step]) -> bool:
    """A step has no steps of its own: an engine did it."""
    return any(s.kind is StepKind.GAP for top in steps for s in top.walk())


def _around_integrals(q: Question, found: Solution) -> Iterator[Solution]:
    """The answer for the interval around the lower limit of an integral that stays in it: for
    ``\\int_0^x \\ln(\\sec t + \\tan t)\\,dt`` between ``-\\frac{\\pi}{2}`` and
    ``\\frac{\\pi}{2}``."""
    integrals = open_integrals(found.parts, q.x)
    starts = {n.lower for n in integrals if n.lower is not None}
    if len(starts) != 1:
        return
    inside = [substitute(n.expr, {n.var: q.x}) for n in integrals]
    where = interval_for(q, inside, found.conditions, starts.pop())
    if where:
        yield replace(found, conditions=where)


def _on_one_side(q: Question, found: Solution) -> Iterator[Solution]:
    """The answer for ``x > 0`` only, or for ``x < 0`` when the starting place is there."""
    side: Expr = Gt(q.x, Int(0))
    if q.order > 1 and all(eq.free_of(q.x) for eq in q.equation.children()):
        return  # every place is like any other one
    said = [c for s in found.steps for c in s.conditions_added]  # x > -1 for \\sqrt{x + 1}
    known = {q.x, *q.ode.letters}
    own = [c for c in said if q.x in free_letters(c) <= known and c not in found.conditions]
    for where in dict.fromkeys((*q.sides, *own)):
        yield replace(found, conditions=(where, *found.conditions))
    if q.ode.given:
        at = rational_value(q.ode.given[0].at)
        if at == 0:
            return
        side = Lt(q.x, Int(0)) if at is not None and at < 0 else side
    yield replace(found, conditions=(side, *found.conditions))


def _no_solution(
    asked: Ode, found: Solution, steps: tuple[Step, ...]
) -> tuple[Derivation, Verification] | None:
    """The one solution with the first of the given values does not have another one."""
    before = found.general
    assert before is not None
    assert before.ode is not None
    parts = branches(before.ode, either(before.parts))
    checks = [solves(before.ode, p, before.where) for p in parts]
    checks += [fits(before.ode, p) for p in parts]
    try:
        checks += [only_one(replace(before.ode, given=asked.given), p) for p in parts]
        whole = complete(before.ode, parts, before.where)
    except UnsupportedError:
        return None
    d = Derivation(problem_of(asked), found.parts[0], found.steps, 0.0)
    d = verify_ode_steps(d, asked, before.where)
    if worst([*checks, whole]).status not in _SHOWN or worst_status(d.steps) not in _SHOWN:
        return None
    status = Verification(worst([*checks, whole]).status, "the only solution with the first value")
    return replace(d, steps=(*steps, *d.steps)), status


def _nothing(ode: Ode, found: Solution) -> tuple[Derivation, Verification] | None:
    """The answer that no solution has the given values."""
    d = verify_ode_steps(Derivation(problem_of(ode), found.parts[0], found.steps, 0.0), ode)
    status = worst_status(d.steps)
    if status not in _SHOWN:
        return None
    return d, Verification(status, "the equation at the starting place")


def confirmed(
    asked: Ode, found: Solution, known: dict[object, Any]
) -> tuple[Derivation, Verification] | None:
    """The solution with its checks, when every step and the answer pass. ``known`` keeps the
    checks of answers, to which other steps can lead too."""
    symbolic = symbolic_check()
    steps: tuple[Step, ...] = ()
    before = found.general
    while before is not None:
        assert before.ode is not None
        own = Derivation(problem_of(asked), either(before.parts), before.steps, 0.0)
        done = verify_ode_steps(own, before.ode, before.where, symbolic).steps
        if worst_status(done) not in _SHOWN:
            return None
        steps, before = (*done, *steps), before.general
    answer = either(found.parts)
    ode = found.ode or asked
    if isinstance(answer, In):
        way = _no_solution if asked.order == 1 else _contradicted
        return way(asked, found, steps)
    first = found.general
    key = (ode, asked.given, answer, found.where, first and (first.parts, first.where))
    if key not in known:
        known[key] = _checked(asked, ode, found, symbolic)
    if known[key] is None:
        return None
    own, whole = known[key]
    d = Derivation(problem_of(asked), answer, found.steps, 0.0)
    d = verify_ode_steps(d, replace(ode, given=asked.given), found.where, symbolic)
    d = replace(d, steps=(*steps, *d.steps))
    every = worst_status(d.steps)
    if every not in _SHOWN:
        return None
    last = whole if whole not in (SEVERAL, EDGE) else own
    status = VStatus.NUMERIC if VStatus.NUMERIC in {every, own.status} else last.status
    return d, Verification(status, f"every step; {last.method}")


def _checked(
    asked: Ode, ode: Ode, found: Solution, symbolic: SymbolicCheck | None
) -> tuple[Verification, Verification] | None:
    """The answer solves the equation, has the given values, and no solution is missing."""
    try:
        if any(isinstance(p, And) for p in found.parts):
            return _checked_with_slope(ode, found, symbolic) if not asked.given else None
        parts = branches(ode, either(found.parts))
        checks = [solves(ode, p, found.where, symbolic) for p in parts]
        if worst(checks).status not in _SHOWN:
            return None
        with_given = replace(ode, given=asked.given)
        checks += [fits(with_given, p, symbolic) for p in parts]
        checks += [on_one_interval(with_given, p, found.where) for p in parts]
        if worst(checks).status not in _SHOWN:
            return None
        whole = _complete(ode, parts, found)
    except UnsupportedError:
        return None
    if whole.status not in _SHOWN and whole not in (SEVERAL, EDGE):
        return None
    return worst(checks), whole


def _checked_with_slope(
    ode: Ode, found: Solution, symbolic: SymbolicCheck | None
) -> tuple[Verification, Verification] | None:
    """The same for ``x = X(p)`` and ``y = Y(p)``."""
    curve, *others = found.parts
    points, said = solves_with_slope(ode, curve, found.where, symbolic)
    parts = branches(ode, either(others)) if others else ()
    checks = [said, *(solves(ode, p, found.where, symbolic) for p in parts)]
    if points is None or worst(checks).status not in _SHOWN:
        return None
    whole = complete_with_slope(ode, points, parts, found.where)
    return (worst(checks), whole) if whole.status in _SHOWN else None


def _complete(ode: Ode, parts: Sequence[Branch], found: Solution) -> Verification:
    """No solution is missing. Values at several places leave some of the constants."""
    whole = complete(ode, parts, found.where)
    before = found.general
    if whole != ELSEWHERE or before is None:
        return whole
    return complete_with_values(ode, either(before.parts), parts, before.where)


def _contradicted(
    asked: Ode, found: Solution, steps: tuple[Step, ...]
) -> tuple[Derivation, Verification] | None:
    """No solution with ``C_1, …, C_n`` has the given values."""
    before = found.general
    assert before is not None
    try:
        whole = complete_with_values(asked, either(before.parts), (), before.where)
    except UnsupportedError:
        return None
    d = Derivation(problem_of(asked), found.parts[0], found.steps, 0.0)
    d = verify_ode_steps(d, asked, before.where)
    if whole.status not in _SHOWN or worst_status(d.steps) not in _SHOWN:
        return None
    return replace(d, steps=(*steps, *d.steps)), whole


def problem_of(ode: Ode) -> Expr:
    """The equations as they are asked."""
    if len(ode.equations) == 1:
        return ode.equations[0]
    return Tuple(ode.equations)


def _notes(ode: Ode, found: Solution) -> list[Note]:
    notes: list[Note] = []
    if len(found.constants) == 1:
        key = "ode-one-constant" if not ode.given else "ode-any-constant"
        notes.append((key, {"constant": _math(found.constants[0])}))
    elif found.constants:
        several = Tuple(found.constants)
        notes.append(("ode-several-constants", {"constants": _math(several)}))
    curve = found.parts[0]
    if isinstance(curve, And) and len(ode.names) == 1:
        (letter,) = free_letters(curve.items[0]) - {ode.x, *ode.letters, *found.constants}
        slope = ode.derivative(ode.names[0])
        notes.append(("ode-with-parameter", {"p": _math(letter), "slope": _math(slope)}))
    if found.meaning:
        notes.append(("ode-constants-mean", {"meaning": _math(listed(found.meaning))}))
    opens = len(open_integrals(found.parts, ode.x))
    if opens:
        key = "ode-open-integral" if opens == 1 else "ode-open-integrals"
        notes.append((key, {"x": _math(ode.x)}))
    if isinstance(found.parts[0], Approx):
        return [*notes, ("ode-decimal-roots", {})]
    if is_series(found.parts[0]):
        said: dict[str, MathValue | str | int]
        orders = [n for _, n in found.parts[0].walk() if isinstance(n, Apply) and n.fn == "O"]
        if orders:
            said = {
                "order": _math(orders[0]),
                "power": _math(orders[0].args[0]),
            }
            notes.append(("ode-first-terms", said))
        if found.named is not None:
            formula = MathValue(found.named.latex, found.named.text)
            others = _math(Tuple(found.named.constants))
            said = {"formula": formula, "constants": others}
            notes.append((f"ode-named-{found.named.kind}", said))
        return notes
    if ode.given and len(ode.names) == 1 and not isinstance(found.parts[0], In):
        own = found.ode or ode
        parts = branches(own, either(found.parts))
        sure = _complete(own, parts, found)
        if sure == SEVERAL:
            key = "ode-several-solutions" if ode.order == 1 else "ode-several-with-values"
            notes.append((key, {"y": _math(Sym(ode.names[0]))}))
        if sure == EDGE:
            notes.append(("ode-start-at-edge", {}))
    return notes


def _math(e: Expr) -> MathValue:
    return MathValue(to_latex(e), to_text(e))


__all__ = ["KINDS", "confirmed", "confirmed_answers", "solve_ode_problem"]
