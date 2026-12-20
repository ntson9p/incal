"""L'Hôpital's rule and the standard limits added with it (Phase 3 P3.5,
docs/06 §3).

Each problem gets verified steps that use the rules named, and its value is
the oracle's: SymPy's limit (``oracle.limit``), computed at test time.
"""

from __future__ import annotations

import pytest

from incal import oracle
from incal.core.steps import VStatus
from incal.ir.nodes import Limit
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.schema import StepDoc
from incal.solvers.limit import methods
from incal.verify import equivalent


def _rules(steps: list[StepDoc]) -> list[str]:
    out: list[str] = []
    for s in steps:
        out.append(s["rule_id"])
        out.extend(_rules(s["children"]))
    return out


def _statuses(steps: list[StepDoc]) -> list[str]:
    out: list[str] = []
    for s in steps:
        out.append(s["verification"]["status"])
        out.extend(_statuses(s["children"]))
    return out


def _find(steps: list[StepDoc], rule: str) -> StepDoc | None:
    for s in steps:
        if s["rule_id"] == rule:
            return s
        found = _find(s["children"], rule)
        if found is not None:
            return found
    return None


def _limit(latex: str) -> Limit:
    goal = parse_latex(latex).expr
    assert isinstance(goal, Limit)
    return goal


CASES = [
    # L'Hôpital's rule, then the new quotient simplified
    (r"\lim_{x\to 0}\frac{x-\arctan x}{x^3}", ["lim.lhopital", "lim.simplify_quotient"]),
    (r"\lim_{x\to 0}\frac{e^{x}-\cos x}{x}", ["lim.lhopital", "lim.simplify_quotient"]),
    (r"\lim_{x\to 0}\frac{\sin x - x\cos x}{x^3}", ["lim.lhopital", "lim.standard_sin"]),
    (r"\lim_{x\to 0}\frac{\tan x - x}{x^3}", ["lim.lhopital", "lim.standard_tan"]),
    # the standard limits of cosh and arsinh
    (r"\lim_{x\to 0}\frac{\cosh x-1}{x^2}", ["lim.standard_cosh"]),
    (r"\lim_{x\to 0}\frac{\operatorname{arsinh} x}{x}", ["lim.standard_arsinh"]),
    (r"\lim_{x\to 0}\frac{\sinh^{-1} 2x}{x}", ["lim.standard_form", "lim.standard_arsinh"]),
    # split the fraction: one piece is bounded over an infinite one
    (r"\lim_{x\to\infty}\frac{x+\sin x}{x}", ["lim.split_fraction", "lim.squeeze"]),
]


@pytest.mark.parametrize(("latex", "rules"), CASES)
def test_lhopital_and_standard_limits_give_verified_steps(latex: str, rules: list[str]) -> None:
    doc = solve(latex)
    assert doc["status"] == "full_steps", doc["verification"]
    used = _rules(doc["steps"])
    assert all(r in used for r in rules), used
    assert VStatus.FAILED.value not in _statuses(doc["steps"])
    goal = _limit(latex)
    expected = oracle.limit(goal.expr, goal.var, goal.point, goal.side)
    assert doc["answer"] is not None
    answer = parse_latex(doc["answer"]["latex"]).expr
    assert equivalent(answer, expected).status in (VStatus.PASSED, VStatus.NUMERIC)


def test_the_derivatives_are_shown_as_subproblems() -> None:
    doc = solve(r"\lim_{x\to 0}\frac{x-\arctan x}{x^3}")
    step = _find(doc["steps"], "lim.lhopital")
    assert step is not None
    assert len(step["children"]) == 2
    assert all(c["children"] for c in step["children"])


@pytest.mark.parametrize(
    ("latex", "form"),
    [
        (r"\lim_{x\to 0}\frac{e^{x}-1-x}{x^2}", "0/0"),
        (r"\lim_{x\to\infty}\frac{x^2+\ln x}{e^{x}}", "∞/∞"),
    ],
)
def test_lhopital_names_the_indeterminate_form(latex: str, form: str) -> None:
    d = methods.lhopital(_limit(latex))
    assert d is not None
    step = d.steps[0]
    assert step.rule_id == "lim.lhopital"
    assert step.explanation is not None
    assert dict(step.explanation.params)["form"] == form


@pytest.mark.parametrize(
    "latex",
    [
        # not indeterminate: the limit is the value at the point
        r"\lim_{x\to 0}\frac{\sin x}{x+1}",
        # 0 over a nonzero number
        r"\lim_{x\to 0}\frac{x^2}{\cos x}",
        # ∞ over a finite limit
        r"\lim_{x\to\infty}\frac{x}{\arctan x}",
    ],
)
def test_lhopital_needs_an_indeterminate_quotient(latex: str) -> None:
    assert methods.lhopital(_limit(latex)) is None
