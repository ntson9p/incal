"""Turn steps and answers into the Solution document (docs/09 §1.2)."""

from __future__ import annotations

from collections.abc import Iterable, Mapping

from incal.core.steps import Msg, Param, Step, Verification
from incal.ir.nodes import Expr, Path
from incal.ir.normal import canonical_key
from incal.present.latex import to_latex
from incal.present.messages import Bundle, MathValue, Value
from incal.present.schema import MathDoc, StepDoc, VerificationDoc
from incal.present.text import to_text

HIGHLIGHT = 1
"""Class number for the changed part (``hl-1``); before and after use the
same number so the reader sees which part became which."""


def math_doc(expr: Expr) -> MathDoc:
    """LaTeX and text of an expression."""
    return MathDoc(latex=to_latex(expr), text=to_text(expr))


def math_value(param: Param) -> Value:
    """A message parameter ready for formatting."""
    if isinstance(param, Expr):
        return MathValue(to_latex(param), to_text(param))
    return param


def format_msg(bundle: Bundle, msg: Msg, text: bool = False) -> str:
    """Localize a message."""
    params: Mapping[str, Value] = {k: math_value(v) for k, v in msg.params}
    return bundle.format(msg.key, params, text=text)


def verification_doc(v: Verification | None) -> VerificationDoc:
    """The JSON form of a verification result."""
    if v is None:
        return VerificationDoc(status="unknown", method="not-checked")
    return VerificationDoc(status=v.status.value, method=v.method)


def _highlights(paths: tuple[Path, ...]) -> dict[Path, int]:
    # Highlighting the whole expression tells the reader nothing.
    return {p: HIGHLIGHT for p in paths if p}


def step_doc(step: Step, step_id: str, bundle: Bundle) -> StepDoc:
    """One step and its children."""
    expl = step.explanation
    return StepDoc(
        id=step_id,
        rule_id=step.rule_id,
        kind=step.kind.value,
        level=step.level.value,
        title=format_msg(bundle, step.title),
        title_text=format_msg(bundle, step.title, text=True),
        title_key=step.title.key,
        explanation=format_msg(bundle, expl) if expl else "",
        explanation_text=format_msg(bundle, expl, text=True) if expl else "",
        explanation_key=expl.key if expl else "",
        method_note=step.method_note,
        before=to_latex(step.before, _highlights(step.focus_before)),
        after=to_latex(step.after, _highlights(step.focus_after)),
        before_text=to_text(step.before),
        after_text=to_text(step.after),
        bindings={name: to_latex(e) for name, e in step.bindings},
        conditions=[to_latex(c) for c in step.conditions_added],
        verification=verification_doc(step.verification),
        children=steps_doc(step.children, bundle, f"{step_id}."),
    )


def steps_doc(steps: Iterable[Step], bundle: Bundle, prefix: str = "s") -> list[StepDoc]:
    """Number steps ``s1``, ``s2``, … and children ``s1.1``, ``s1.2``, …"""
    return [step_doc(s, f"{prefix}{i}", bundle) for i, s in enumerate(steps, start=1)]


def collect_conditions(steps: Iterable[Step]) -> list[MathDoc]:
    """Every condition added by any step of the solution (not by a check
    derivation), once, in order of appearance."""
    seen: set[str] = set()
    out: list[MathDoc] = []
    for top in steps:
        for s in top.walk_solution():
            for c in s.conditions_added:
                key = canonical_key(c)
                if key not in seen:
                    seen.add(key)
                    out.append(math_doc(c))
    return out
