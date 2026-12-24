r"""Solution documents for the task ``series`` (ADR-0019 §5, P5.6).

* First the verifier's own expansions (:mod:`incal.verify.expansions`) tell on
  which sides of the point the function can be expanded. If on none, the answer
  is a reason: ``\ln(-x^2)`` has no real value, ``\sin x`` oscillates at infinity.
* The answer is the series with its general term when there is a simple one
  (:mod:`incal.solvers.expansions.full`), and else the first terms with
  ``O(\dots)`` (:mod:`incal.solvers.expansions.first`). With a degree, ``n=4``,
  it is always the terms up to this power.
* When the two sides of a number have different expansions, the answer is the
  one for ``x > a``, and a note has the one for ``x < a``.

Every step and every answer is checked before it is shown
(:mod:`incal.verify.expansion_check`, :mod:`incal.verify.full_expansion`).
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, replace
from typing import Final

from incal.core.rules import Context
from incal.core.steps import Derivation, Verification, VStatus
from incal.ir.nodes import Claim, Expr, Int, Pow, Tuple
from incal.pipeline_analysis import unsolved
from incal.pipeline_taylor import confirmed as confirmed_taylor
from incal.present.latex import to_latex
from incal.present.messages import Bundle, MathValue
from incal.present.schema import SolutionDoc
from incal.present.text import to_text
from incal.router.problem import Problem
from incal.solvers.expansions.first import first_terms, with_order
from incal.solvers.expansions.full import full_series
from incal.solvers.taylor.series import Setting
from incal.solvers.taylor.solve import FALLBACK, solve_series
from incal.verify.check import worst_status
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.expansion_check import verify_expansion, verify_polynomial
from incal.verify.expansions import Asked, Missing, Side, missing, same_on_both_sides
from incal.verify.full_expansion import reaches, verify_full
from incal.verify.local import NoSeriesError, TooShortError, coefficients
from incal.verify.pieces import differs_on_a_piece
from incal.verify.taylor import Question, verify_taylor

_SHOWN: Final = (VStatus.PASSED, VStatus.NUMERIC)


@dataclass(frozen=True)
class _Solution:
    """A verified answer with its steps."""

    d: Derivation
    status: Verification
    sides: tuple[Side, ...]
    """The sides of the point on which it holds."""
    is_cut: bool = False
    """First terms and ``O``."""
    short: bool = False
    """The degree asked for is never reached."""


def solve_expansion_problem(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    """The expansion of a function at a number or at infinity."""
    from incal.pipeline_series import _document  # noqa: PLC0415 - imports this module

    goal = problem.expansion
    assert goal is not None and problem.variable is not None
    fn = goal.function
    q = Asked(fn.body, problem.variable, goal.centre, goal.side, goal.degree, fn.name)
    gone = {s: missing(q.f, s) for s in q.sides}
    here = tuple(s for s, why in gone.items() if why is None)
    ctx = Context(variable=q.x, locale=bundle.locale)
    if not here:
        found = _about_infinity(q, gone, ctx)
        if found is None:
            return _no_expansion(source, problem, bundle, gone)
        here, gone = q.sides, dict.fromkeys(q.sides)
    else:
        found = _solved(q, here, ctx)
    if found is None:
        return unsolved(source, problem, bundle, "expansion-unknown", _to(here[0]))
    doc = _document(source, problem, bundle, found.d, found.status, None)
    notes = _notes(q, here, gone, found, ctx)
    if notes and doc["answer"] is not None:
        doc["answer"]["note"] = " ".join(bundle.format(key, params) for key, params in notes)
        doc["answer"]["note_key"] = notes[0][0]
    return doc


# -- the answer ------------------------------------------------------------------------------------
def _solved(q: Asked, here: tuple[Side, ...], ctx: Context) -> _Solution | None:
    """The solution for both sides, or for the first one."""
    if q.degree is None:
        found = _with_general_term(q, here, ctx)
        if found is not None:
            return found
    if len(here) > 1 and same_on_both_sides(q.f, here[0], here[1]):
        found = _cut(q, here, ctx)
        if found is not None:
            return found
    found = _cut(q, here[:1], ctx)
    if found is None and q.degree is not None:
        found = _with_general_term(q, here, ctx, ends=True)
        if found is None:
            shorter = _cut(replace(q, degree=None), here[:1], ctx)
            found = None if shorter is None else replace(shorter, short=True)
    return found


def _about_infinity(q: Asked, gone: dict[Side, Missing | None], ctx: Context) -> _Solution | None:
    """``\\sin\\frac{1}{x}`` at 0 oscillates, and is a series in
    ``\\frac{1}{x}``."""
    reasons = {why.reason for why in gone.values() if why is not None}
    if q.degree is not None or q.sides[0].infinite or "undefined" in reasons:
        return None
    return _with_general_term(q, q.sides, ctx)


def _with_general_term(
    q: Asked, here: tuple[Side, ...], ctx: Context, *, ends: bool = False
) -> _Solution | None:
    """The Taylor or Laurent series, or one in another letter; with ``ends``
    only sums that end."""
    side = here[0]
    analytic = not side.infinite and not ends and _is_analytic(q)
    if analytic:
        found = solve_series(_setting(q, ctx))
        if found is not None and found.where is not None:
            if differs_on_a_piece(found.d.result, q.f, q.x, found.where, found.holes):
                return None  # \\operatorname{arccot} x at 1: it jumps at 0
            shown = confirmed_taylor(found, _question(q))
            if shown is not None:
                return _Solution(shown[1], shown[2], here)
    for full in full_series(q, side, ctx, powers=not analytic):
        answer = full.d.result
        if ends and isinstance(answer, Tuple) and isinstance(answer.items[0], Claim):
            continue
        own = full.d.steps[-1].rule_id == "taylor.result"
        checked = verify_taylor(full.d, _question(q)) if own else verify_full(full.d, q)
        shown_ = _confirmed(*checked)
        if shown_ is not None:
            sides = tuple(s for s in here if reaches(full.where, full.holes, s))
            return _Solution(*shown_, sides)
    return None


def _cut(q: Asked, sides: tuple[Side, ...], ctx: Context) -> _Solution | None:
    """The first terms and ``O``, on one side or on both."""
    one_sided = len(sides) == 1 and not sides[0].infinite
    for d in _first(q, sides[0], ctx, one_sided=one_sided):
        by_polynomial = d.steps[-1].rule_id == "series.order"
        checked = verify_polynomial(d, q) if by_polynomial else verify_expansion(d, q)
        shown = _confirmed(*checked)
        if shown is not None:
            return _Solution(*shown, sides, is_cut=True)
    return None


def _first(q: Asked, side: Side, ctx: Context, *, one_sided: bool) -> Iterator[Derivation]:
    """The derivations to try: a function with a Taylor series whose expansion
    is only known by name, such as ``\\tan x``, gets it from its derivatives."""
    own = first_terms(q, side, one_sided=one_sided)
    short = own is None or len(own.steps) == 1
    if short and not side.infinite and not one_sided and _is_analytic(q):
        try:
            d = with_order(_setting(q, ctx), FALLBACK if q.degree is None else q.degree)
        except (UndecidedError, UnsupportedError, TooShortError):
            d = None
        if d is not None:
            yield d
    if own is not None:
        yield own


def _is_analytic(q: Asked) -> bool:
    """The function has a Taylor series at the point."""
    try:
        coefficients(q.f, q.x, q.a, FALLBACK)
    except (NoSeriesError, UndecidedError, UnsupportedError, TooShortError):
        return False
    return True


def _setting(q: Asked, ctx: Context) -> Setting:
    from incal.pipeline_series import _integral_solver  # noqa: PLC0415 - imports this module

    return Setting(q.f, q.x, q.a, ctx, q.name, _integral_solver(ctx))


def _question(q: Asked) -> Question:
    return Question(q.f, q.x, q.a, q.name)


def _confirmed(d: Derivation, answer: Verification) -> tuple[Derivation, Verification] | None:
    """The solution, when every step and the answer pass."""
    steps = worst_status(d.steps)
    if steps not in _SHOWN or answer.status not in _SHOWN:
        return None
    worst = answer.status if steps is VStatus.PASSED else steps
    return d, Verification(worst, f"every step; {answer.method}")


# -- notes and refusals ----------------------------------------------------------------------------
type _Params = dict[str, MathValue]


def _notes(
    q: Asked,
    here: tuple[Side, ...],
    gone: dict[Side, Missing | None],
    found: _Solution,
    ctx: Context,
) -> list[tuple[str, _Params]]:
    notes: list[tuple[str, _Params]] = []
    if found.short:
        assert q.degree is not None
        power = Pow(q.x, Int(-q.degree)) if here[0].infinite else Pow(q.x, Int(q.degree))
        notes.append(("expansion-degree", {"power": _math(power)}))
    elif found.is_cut and q.degree is None:
        notes.append(("expansion-first-terms", {}))
    for side, why in gone.items():
        if side in found.sides:
            continue
        params = {"side": _math(side.condition)}
        if why is not None:
            if why.reason == "undefined":
                notes.append(("expansion-one-side", params))
            continue
        sign = "+" if side.sign > 0 else "-"
        other = _solved(replace(q, side=sign), (side,), ctx)
        if other is None:
            notes.append(("expansion-other-side-unknown", params))
        else:
            notes.append(("expansion-other-side", _other(other.d.result, side)))
    return notes


def _other(answer: Expr, side: Side) -> _Params:
    """The answer for the other side: ``f = \\dots`` and the set of the
    numbers."""
    said = answer.items[0] if isinstance(answer, Tuple) else answer
    where: tuple[Expr, ...] = (side.condition,)
    if isinstance(answer, Tuple):
        valid = answer.items[-1]
        if isinstance(valid, Claim) and valid.kind == "valid_for":
            where = valid.items
    conditions = MathValue(
        ",\\ ".join(to_latex(c) for c in where), ", ".join(to_text(c) for c in where)
    )
    return {"side": conditions, "answer": _math(said)}


def _no_expansion(
    source: str, problem: Problem, bundle: Bundle, gone: dict[Side, Missing | None]
) -> SolutionDoc:
    """Why there is no expansion: the reason for the right side counts."""
    side, why = next((s, w) for s, w in gone.items() if w is not None)
    params = _to(side)
    part = why.part
    if why.need is not None and why.need.kind == "not zero":
        return unsolved(source, problem, bundle, "expansion-zero", params)
    if part is not None and why.reason != "unknown":
        params["part"] = _math(part)
    return unsolved(source, problem, bundle, f"expansion-{why.reason}", params)


def _to(side: Side) -> _Params:
    """``x \\to 0^+``."""
    mark = "" if side.infinite else "+" if side.sign > 0 else "-"
    latex = f"{to_latex(side.x)} \\to {to_latex(side.a)}" + (f"^{mark}" if mark else "")
    return {"to": MathValue(latex, f"{to_text(side.x)} -> {to_text(side.a)}{mark}")}


def _math(e: Expr) -> MathValue:
    return MathValue(to_latex(e), to_text(e))


__all__ = ["solve_expansion_problem"]
