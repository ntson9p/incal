r"""Verification of identity proofs and of their answers (ADR-0018 §7).

**Steps.** A rewriting step ``a = b`` gets the exact certificate of
:func:`incal.verify.trig.identity_check` (``a`` and ``b`` one rational
function of ``t = \tan\frac{w}{2}``) where both sides are in its class, and
the usual check of :func:`incal.verify.check.equivalent` (exact rational
points, 50-digit points, the oracle) elsewhere. A step between numbers is
compared exactly in ``\mathbb{Q}(\sqrt{2}, \sqrt{3})`` where it can be. A
group (one side rewritten, the difference of the sides) holds by its
verified steps, which must lead from its left side to its right side.

**The answer** ``L \equiv R`` must name the problem's two sides. It holds
by the exact certificate on ``L`` and ``R`` themselves; outside its class,
by the proof: a chain from one side to the other, two chains that end at
the same form, or the difference ``L - R`` brought to 0, each step verified.
``L \not\equiv R`` needs its counterexample (:func:`incal.verify.trig.counterexample_check`).
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import replace
from itertools import pairwise
from typing import Final

from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.nodes import Add, Claim, Expr, Int, Neg, Sym, Tuple
from incal.verify.trig import counterexample_check, exact_value, identity_check

Compare = Callable[[Expr, Expr, tuple[Expr, ...]], Verification]
_ORDER: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)
GROUPS: Final = frozenset({"id.side", "id.difference"})
"""Steps that hold by their children."""
ANSWERS: Final = frozenset({"id.proved", "id.counterexample"})
"""Steps that state the answer."""


def _worst(*statuses: VStatus) -> VStatus:
    return min(statuses, key=_ORDER.index)


def _ok(v: Verification | None) -> bool:
    return v is not None and v.status in (VStatus.PASSED, VStatus.NUMERIC)


def _numbers_check(a: Expr, b: Expr, x: Sym) -> Verification | None:
    """Two numbers compared exactly, where both lie in ``Q(√2, √3)``."""
    if a.free_symbols() or b.free_symbols():
        return None
    try:
        va, vb = exact_value(a, x, None), exact_value(b, x, None)
    except ValueError:
        return Verification(VStatus.FAILED, "a number is undefined")
    if va is None or vb is None:
        return None
    if (va - vb).is_zero():
        return Verification(VStatus.PASSED, "exact values in Q(√2, √3)")
    return Verification(VStatus.FAILED, "the numbers differ")


def rewrite_check(a: Expr, b: Expr, x: Sym, compare: Compare) -> Verification:
    """``a = b`` wherever both are defined."""
    own = _numbers_check(a, b, x) or identity_check(a, b, x)
    if own is not None:
        return own
    return compare(a, b, ())


def chained(step: Step, children: tuple[Step, ...]) -> Verification | None:
    """The children lead from the step's left side to its right side, each verified."""
    if not children or children[0].before != step.before or children[-1].after != step.after:
        return None
    if any(p.after != q.before for p, q in pairwise(children)):
        return None
    if not all(_ok(c.verification) for c in children):
        return None
    statuses = [c.verification.status for c in children if c.verification is not None]
    return Verification(_worst(*statuses), "its verified steps")


def verify_identity(
    derivation: Derivation, lhs: Expr, rhs: Expr, x: Sym, compare: Compare
) -> Derivation:
    """Verify every step of an identity proof (or of a counterexample)."""

    def check(step: Step) -> Step:
        if step.verification is not None:
            return step
        children = tuple(check(c) for c in step.children)
        step = replace(step, children=children)
        if step.rule_id in GROUPS:
            v = chained(step, children) or rewrite_check(step.before, step.after, x, compare)
        else:
            v = rewrite_check(step.before, step.after, x, compare)
            if v.status is VStatus.UNKNOWN and children:
                v = chained(step, children) or v
        return replace(step, verification=v)

    work: list[Step] = []
    out: list[Step] = []
    for step in derivation.steps:
        if step.rule_id in ANSWERS:
            # the conclusion: the answer, by the steps before it
            v = answer_check(step.after, lhs, rhs, x, steps=tuple(work), compare=compare)
            out.append(replace(step, verification=v))
            continue
        checked = check(step)
        work.append(checked)
        out.append(checked)
    return replace(derivation, steps=tuple(out))


def _sides(e: Expr) -> tuple[Expr, Expr] | None:
    if isinstance(e, Claim) and len(e.items) == 2:
        return e.items[0], e.items[1]
    return None


def _proof_reaches(
    steps: tuple[Step, ...], lhs: Expr, rhs: Expr, compare: Compare
) -> Verification | None:
    """The proof's verified steps lead from one side to the other."""
    work = [s for s in steps if s.rule_id not in ANSWERS]
    if not work or not all(_ok(s.verification) for s in work):
        return None
    statuses = [s.verification.status for s in work if s.verification is not None]
    status = _worst(*statuses)
    first, last = work[0], work[-1]
    if first.rule_id == "id.difference" and len(work) == 1:
        if first.before == Add((lhs, Neg(rhs))) and first.after == Int(0):
            return Verification(status, "the difference of the sides is 0 by verified steps")
        return None
    if all(s.rule_id == "id.side" for s in work) and len(work) == 2:
        if {first.before, last.before} != {lhs, rhs}:
            return None
        same = compare(first.after, last.after, ())
        if not _ok(same):
            return None
        return Verification(
            _worst(status, same.status), "both sides reach one form by verified steps"
        )
    if any(p.after != q.before for p, q in pairwise(work)):
        return None
    if (first.before, last.after) in ((lhs, rhs), (rhs, lhs)):
        return Verification(status, "a chain of verified steps from one side to the other")
    return None


def answer_check(
    answer: Expr,
    lhs: Expr,
    rhs: Expr,
    x: Sym,
    *,
    steps: tuple[Step, ...] = (),
    compare: Compare | None = None,
) -> Verification:
    """``L \\equiv R`` or ``L \\not\\equiv R;\\ \\text{counterexample: } …``."""
    if isinstance(answer, Claim) and answer.kind == "identity":
        sides = _sides(answer)
        if sides != (lhs, rhs):
            return Verification(VStatus.FAILED, "the identity names other sides")
        own = identity_check(lhs, rhs, x)
        if own is not None:
            return own
        if compare is not None:
            reached = _proof_reaches(steps, lhs, rhs, compare)
            if reached is not None:
                return reached
        return Verification(VStatus.UNKNOWN, "no exact certificate and no verified proof")
    if isinstance(answer, Tuple) and len(answer.items) == 2:
        claim, witness = answer.items
        if not (isinstance(claim, Claim) and claim.kind == "not_identity"):
            return Verification(VStatus.FAILED, "not an answer to an identity")
        if _sides(claim) != (lhs, rhs):
            return Verification(VStatus.FAILED, "the claim names other sides")
        own = identity_check(lhs, rhs, x)
        if own is not None and own.status is VStatus.PASSED:
            return Verification(VStatus.FAILED, f"it is an identity: {own.method}")
        return counterexample_check(witness, lhs, rhs, x)
    return Verification(VStatus.FAILED, "not an answer to an identity")


__all__ = ["ANSWERS", "GROUPS", "answer_check", "chained", "rewrite_check", "verify_identity"]
