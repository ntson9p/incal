r"""The pipeline of identity proofs (ADR-0018 §7): ``L = R`` with ``prove``,
or ``L \equiv R``, from the router's claim to a Solution document.

1. Where both sides are rational functions of ``\tan\frac{w}{2}``
   (:mod:`incal.verify.trig`), that decides at once whether the identity
   holds. One that does not is answered ``L \not\equiv R`` with a
   counterexample (:mod:`incal.solvers.identity.counter`).
2. Otherwise (or to prove one that holds), the sides are rewritten toward
   each other (:func:`incal.solvers.identity.prove.prove`); when they do not
   meet, ``L - R`` is brought to 0 (``difference``, the last resort).
3. Outside that class, a proof is checked step by step numerically (and by
   the oracle); without one, a counterexample at a familiar angle or a
   whole number may still answer it.

The steps and the answer are checked by
:func:`incal.verify.identities.verify_identity`; an answer is given only
when every check passes.
"""

from __future__ import annotations

from typing import TYPE_CHECKING, Final

from incal import engine_version
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Msg, Step, StepKind, Verification, VStatus
from incal.ir.nodes import Claim, Eq, Expr, Meta, Ne, Sym, Tuple
from incal.ir.subst import substitute
from incal.present.document import steps_doc
from incal.present.latex import to_latex
from incal.present.schema import SCHEMA_ID, AnswerDoc, SolutionDoc
from incal.present.text import to_text
from incal.solvers.analysis.common import fact
from incal.solvers.identity.counter import counterexample
from incal.solvers.identity.prove import Proof, difference, prove
from incal.verify.check import equivalent
from incal.verify.identities import verify_identity
from incal.verify.trig import same_function

if TYPE_CHECKING:
    from incal.present.messages import Bundle
    from incal.router import Problem

_ORDER: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)
METHODS: Final = {
    "one_side": "id-proved",
    "both_sides": "id-proved-common",
    "difference": "id-proved-difference",
}
"""The conclusion of each method (it says which method was used)."""


def _conclusion(proof: Proof, lhs: Expr, rhs: Expr) -> Step:
    claim = Claim("identity", (lhs, rhs))
    params: dict[str, Expr | str | int] = {}
    if proof.method == "both_sides":
        params["form"] = proof.steps[0].after
    return Step(
        rule_id="id.proved",
        kind=StepKind.INFO,
        level=Level.MAJOR,
        title=Msg.of(f"{METHODS[proof.method]}.title"),
        explanation=Msg.of(METHODS[proof.method], params),
        before=Eq(lhs, rhs),
        after=claim,
    )


def _proof_steps(lhs: Expr, rhs: Expr, x: Sym, ctx: Context) -> tuple[Step, ...] | None:
    proof = prove(lhs, rhs, x, ctx) or difference(lhs, rhs, x, ctx)
    if proof is None:
        return None
    return (*proof.steps, _conclusion(proof, lhs, rhs))


def _counter_steps(
    lhs: Expr, rhs: Expr, x: Sym, ctx: Context
) -> tuple[Expr, tuple[Step, ...]] | None:
    claim = counterexample(lhs, rhs, x, ctx)
    if claim is None:
        return None
    assert isinstance(claim, Claim)
    point, values = claim.items
    assert isinstance(point, Eq) and isinstance(values, Ne)
    at = point.rhs
    answer = Tuple(
        (Claim("not_identity", (lhs, rhs)), claim),
        Meta(hints=("parts",)),
    )
    values_at = [
        fact("id.value", f"id-value-{side}", written, value, {"point": point})
        for side, written, value in (
            ("left", substitute(lhs, {x: at}), values.lhs),
            ("right", substitute(rhs, {x: at}), values.rhs),
        )
        if written != value
    ]
    steps = (
        *values_at,
        fact(
            "id.counterexample",
            "id-counterexample",
            Eq(lhs, rhs),
            answer,
            {"point": point, "left": values.lhs, "right": values.rhs},
        ),
    )
    return answer, steps


def _status(steps: tuple[Step, ...]) -> VStatus:
    statuses = [s.verification.status for s in steps if s.verification is not None]
    if len(statuses) != len(steps) or not statuses:
        return VStatus.UNKNOWN
    return min(statuses, key=_ORDER.index)


def solve_identity_problem(
    source: str, problem: Problem, bundle: Bundle, use_oracle: bool = True
) -> SolutionDoc:
    """The Solution document of an identity to prove."""
    from incal.pipeline import _symbolic_check  # noqa: PLC0415 - imports this module
    from incal.pipeline_analysis import _unsolved  # noqa: PLC0415 - imports this module

    goal, x = problem.goal, problem.variable
    if not (isinstance(goal, Claim) and goal.kind == "identity" and len(goal.items) == 2):
        return _unsolved(source, problem, bundle, "analysis-not-yet")
    if x is None:
        return _unsolved(source, problem, bundle, "route-prove-variables")
    lhs, rhs = goal.items
    ctx = Context(variable=x, locale=bundle.locale)
    symbolic = _symbolic_check() if use_oracle else None

    def compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
        return equivalent(a, b, symbolic, where)

    def checked(
        answer: Expr, steps: tuple[Step, ...]
    ) -> tuple[Expr, tuple[Step, ...], VStatus] | None:
        verified = verify_identity(
            Derivation(goal, answer, steps, float(len(steps))), lhs, rhs, x, compare
        )
        status = _status(verified.steps)
        if status not in (VStatus.PASSED, VStatus.NUMERIC):
            return None
        return answer, verified.steps, status

    verdict = same_function(lhs, rhs, x)
    found = None
    if verdict is not False:
        steps = _proof_steps(lhs, rhs, x, ctx)
        if steps is not None:
            found = checked(Claim("identity", (lhs, rhs)), steps)
    if found is None and verdict is not True:
        counter = _counter_steps(lhs, rhs, x, ctx)
        if counter is not None:
            found = checked(*counter)
    if found is None:
        return _unsolved(source, problem, bundle, "id-not-proved")
    answer, steps, status = found
    return _document(source, problem, bundle, answer=answer, steps=steps, status=status)


def _document(
    source: str,
    problem: Problem,
    bundle: Bundle,
    *,
    answer: Expr,
    steps: tuple[Step, ...],
    status: VStatus,
) -> SolutionDoc:
    from incal.pipeline import _problem_doc, _vdoc  # noqa: PLC0415 - imports this module

    method = next((s.verification.method for s in reversed(steps) if s.verification), "")
    return SolutionDoc(
        schema=SCHEMA_ID,
        status="full_steps",
        engine_version=engine_version(),
        problem=_problem_doc(source, problem),
        assumptions=[],
        answer=AnswerDoc(latex=to_latex(answer), text=to_text(answer), alt_forms=[]),
        conditions=[],
        verification=_vdoc(status, f"steps; {method}"),
        steps=steps_doc(steps, bundle),
    )


__all__ = ["METHODS", "solve_identity_problem"]
