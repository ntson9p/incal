r"""Solution documents for Z transforms and their inverses (ADR-0022 §6)."""

from __future__ import annotations

from dataclasses import dataclass, replace
from typing import Final

from incal.core.rules import Context
from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.nodes import And, Apply, Eq, Expr, Frac, Ge, Gt, Int, Le, Lt, Ne, Sym, Transform
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters
from incal.ir.transforms import is_inverse
from incal.pipeline_analysis import unsolved
from incal.pipeline_recurrence import Note
from incal.present.document import math_doc
from incal.present.latex import to_latex
from incal.present.messages import Bundle, MathValue
from incal.present.schema import AssumptionDoc, SolutionDoc
from incal.present.text import to_text
from incal.router.problem import Problem
from incal.solvers.laplace.common import LaplaceError
from incal.solvers.laplace.forward import has_unknown
from incal.solvers.odes.common import neat
from incal.solvers.z.common import ONE, ZERO, Found, Work, ZError, depends, less, product
from incal.solvers.z.forward import transform
from incal.solvers.z.inverse import invert
from incal.solvers.z.region import between, need_ring, outside, singular
from incal.solvers.z.sides import is_two_sided, lasting, two_sided
from incal.verify.signs import number_sign
from incal.verify.z_transforms import Checker

_SHOWN: Final = (VStatus.PASSED, VStatus.NUMERIC)


@dataclass(frozen=True)
class Ring:
    """``r_1 < |z| < r_2``"""

    low: Expr | None = None
    high: Expr | None = None

    @property
    def circles(self) -> tuple[tuple[Expr, str], ...]:
        both = ((self.low, "low"), (self.high, "high"))
        return tuple((r, side) for r, side in both if r is not None)


def solve_z_transform(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    """The transform with its steps and where it exists, or the sequence."""
    goal = problem.goal
    assert isinstance(goal, Transform)
    assert isinstance(goal.target, Sym)
    n = goal.target if is_inverse(goal.kind) else goal.var
    z = goal.var if is_inverse(goal.kind) else goal.target
    w = Work(n, z, Context(variable=goal.var, locale=bundle.locale), tuple(problem.given))
    w.note_letters(goal)
    try:
        solve = _inverse if is_inverse(goal.kind) else _forward
        doc = solve(source, problem, bundle, goal, w)
    except LaplaceError as gone:
        said = {k: _math(v) if isinstance(v, Expr) else v for k, v in gone.params.items()}
        doc = unsolved(source, problem, bundle, _own_key(gone.key), said)
    doc["assumptions"] = [definition(problem, bundle, two_sided=w.two_sided)]
    return doc


def definition(problem: Problem, bundle: Bundle, *, two_sided: bool = False) -> AssumptionDoc:
    """The sum that the solution uses, said with every answer"""
    key = "assume-z-two-sided" if two_sided else "assume-z-one-sided"
    said = bundle.format(key, {})
    return AssumptionDoc(id=key, message_key=key, message=said, chosen=problem.task)


def _own_key(key: str) -> str:
    return {"laplace-no-letter": "z-no-letter"}.get(key, key)


# -- the transform -----------------------------------------------------------------------------
def _forward(
    source: str, problem: Problem, bundle: Bundle, goal: Transform, w: Work
) -> SolutionDoc:
    n, z, given = w.t, w.s, tuple(problem.given)
    w.two_sided = is_two_sided(w, goal.expr)
    try:
        if w.two_sided:
            sides = two_sided(w, goal.expr)
            found = sides.found
            where = between(w, sides.right, sides.left)
        else:
            found = transform(w, goal.expr)
            where = _where(w, goal.expr, found.value)
    except ZError as gone:
        checker = Checker(goal.kind, n, z, given, two_sided=w.two_sided)
        if gone.key == "z-unknown" and checker.none(goal):
            raise ZError("z-none-growth", {"f": goal.expr}) from gone
        raise
    if where is None:
        raise ZError("z-unknown")
    checker = Checker(
        goal.kind,
        n,
        z,
        (*given, *w.needs),
        dict(w.names),
        w.given,
        two_sided=w.two_sided,
        causal=w.causal,
    )
    if has_unknown(goal.expr):
        own = checker.holds(goal, found.value)
    else:
        own = checker.answer(goal, found.value, where)
    notes: list[Note] = []
    if w.causal:
        notes.append(("z-note-causal", {}))
    return _document(source, problem, bundle, (found, own, checker), (where, w, notes))


def _where(w: Work, f: Expr, value: Expr) -> tuple[Expr, ...] | None:
    """Where a one-sided transform exists"""
    if has_unknown(f):
        return ()
    rest = lasting(w, f)
    if rest is f:
        return outside(w, value)
    late = (Ne(w.s, ZERO),) if depends(value, w.s) else ()
    return late if rest == ZERO else outside(w, transform(w, rest).value) or late


# -- the inverse transform -----------------------------------------------------------------------
def _inverse(
    source: str, problem: Problem, bundle: Bundle, goal: Transform, w: Work
) -> SolutionDoc:
    n, z, given = w.t, w.s, tuple(problem.given)
    ring = _ring(problem.exists, z)
    if ring is not None:
        w.two_sided = True
        w.circles = ring.circles
        ring = _check_ring(w, goal.expr, ring)
        w.circles = ring.circles
    checker = Checker(goal.kind, n, z, given)
    try:
        found = invert(w, goal.expr)
    except ZError as gone:
        if gone.key == "z-none-grows" and not checker.none(goal):
            raise ZError("z-unknown-inverse") from gone
        raise
    checker = Checker(
        goal.kind,
        n,
        z,
        (*given, *w.needs),
        {small: big for big, small in w.names.items()},
        two_sided=w.two_sided,
        region=None if ring is None else (ring.low, ring.high),
    )
    own = checker.holds(goal, found.value)
    where: tuple[Expr, ...] = (Ge(n, ZERO),)
    if ring is not None:
        size = Apply("abs", (z,))
        added = ring.low == ZERO and ring.high is not None
        where = (
            (And((Lt(ZERO, size), Lt(size, ring.high))),) if added and ring.high else problem.exists
        )
    return _document(source, problem, bundle, (found, own, checker), (where, w, []))


def _ring(said: tuple[Expr, ...], z: Sym) -> Ring | None:
    """``1 < |z| < 2`` as its two circles; ``None`` when no region is given"""
    if not said:
        return None
    size = Apply("abs", (z,))
    low: Expr | None = None
    high: Expr | None = None
    for item in said:
        for x in item.items if isinstance(item, And) else (item,):
            if not isinstance(x, (Lt, Le, Gt, Ge)):
                raise ZError("z-region-form")
            small, large = (x.rhs, x.lhs) if isinstance(x, (Gt, Ge)) else (x.lhs, x.rhs)
            if large == size and low is None and z not in free_letters(small):
                low = small
            elif small == size and high is None and z not in free_letters(large):
                high = large
            else:
                raise ZError("z-region-form")
    return Ring(low, high)


def _check_ring(w: Work, f: Expr, ring: Ring) -> Ring:
    """No singular place lies between the two circles; ``0 < |z| < 2`` for ``|z| < 2`` when
    there is a pole at 0"""
    if has_unknown(f):
        raise ZError("z-unknown-inverse")
    for r in (ring.low, ring.high):  # a circle has a positive radius
        if r is not None and free_letters(r) and not _is_size(r) and not w.is_positive_now(r):
            w.needs.append(Gt(r, ZERO))
    if ring.low is not None and ring.high is not None:
        need_ring(w, ring.low, ring.high)
    places = singular(w, f) or []
    if ring.low is None and ZERO in places:
        ring = replace(ring, low=ZERO)
    for r in places:
        inner = ring.low is not None and _is_at_most(w, r, ring.low)
        outer = ring.high is not None and _is_at_most(w, ring.high, r)
        if not inner and not outer:
            if free_letters(r):
                raise ZError("z-unknown-inverse")
            raise ZError("z-region-pole", {"r": r})
    return ring


def _is_size(r: Expr) -> bool:
    """``|a|``, ``\\frac{1}{|a|}``"""
    if isinstance(r, Frac):
        return all(_is_size(x) or rational_value(x) is not None for x in (r.num, r.den))
    return isinstance(r, Apply) and r.fn == "abs"


def _is_at_most(w: Work, a: Expr, b: Expr) -> bool:
    gap = neat(less(b, a))
    if gap == ZERO:
        return True
    if not free_letters(gap):
        found = number_sign(gap)
        return found is not None and found[0] >= 0
    return w.is_positive_now(gap)


# -- the document ---------------------------------------------------------------------------------
def _document(
    source: str,
    problem: Problem,
    bundle: Bundle,
    solved: tuple[Found, Verification, Checker],
    more: tuple[tuple[Expr, ...], Work, list[Note]],
) -> SolutionDoc:
    from incal.pipeline_series import _document as document  # noqa: PLC0415 - imports this
    from incal.pipeline_transforms import minimal  # noqa: PLC0415 - imports this module

    found, own, checker = solved
    where, w, notes = more
    d = checker.derivation(Derivation(found.start, found.value, _merged(found.steps), 0.0))
    every = (s.verification for top in d.steps for s in top.walk())
    if not all(v is not None and v.status in _SHOWN for v in (own, *every)):
        goal = problem.goal
        assert isinstance(goal, Transform)
        raise ZError("z-unknown-inverse" if is_inverse(goal.kind) else "z-unknown")
    if problem.answer_lhs is not None:
        d = Derivation(d.start, Eq(problem.answer_lhs, d.result), d.steps, d.cost)
    doc = document(source, problem, bundle, d, own, None)
    needs = [c for c in minimal(w.needs) if not _is_clear(w, c)]
    doc["conditions"] = [math_doc(c) for c in (*where, *problem.given, *needs) if c != Int(1)]
    if notes and doc["answer"] is not None:
        doc["answer"]["note"] = " ".join(bundle.format(key, said) for key, said in notes)
        doc["answer"]["note_key"] = notes[0][0]
    return doc


def _is_clear(w: Work, c: Expr) -> bool:
    """``a \\ne \\frac{1}{a}`` where ``|a| < 1`` is known"""
    if not isinstance(c, Ne) or neat(product(c.lhs, c.rhs)) != ONE:
        return False
    known = (*w.conditions, *w.needs)
    a = c.lhs
    return Lt(Apply("abs", (a,)), ONE) in known or (Lt(a, ONE) in known and w.is_positive_now(a))


def _merged(steps: tuple[Step, ...]) -> tuple[Step, ...]:
    """Two simplifications in a row are one."""
    out: list[Step] = []
    for s in steps:
        new = replace(s, children=_merged(s.children))
        last = out[-1] if out else None
        if last is not None and last.rule_id == s.rule_id == "z.simplify":
            out[-1] = replace(new, before=last.before)
        else:
            out.append(new)
    return tuple(out)


def _math(e: Expr) -> MathValue:
    return MathValue(to_latex(e), to_text(e))


__all__ = ["definition", "solve_z_transform"]
