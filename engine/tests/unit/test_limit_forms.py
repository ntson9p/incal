"""Rewrites for ``0 · ∞`` and ``∞ - ∞`` (Phase 3 P3.5b, docs/06 §3).

Each problem gets verified steps that use the rules named, and its value is
the oracle's: SymPy's limit (``oracle.limit``), computed at test time.
"""

from __future__ import annotations

import pytest

from incal import oracle
from incal.core.steps import VStatus
from incal.ir.nodes import Frac, Limit
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.schema import StepDoc
from incal.solvers.limit import forms
from incal.solvers.limit.methods import Method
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


def _limit(latex: str) -> Limit:
    goal = parse_latex(latex).expr
    assert isinstance(goal, Limit)
    return goal


CASES = [
    # a product as one quotient
    (r"\lim_{x\to 0}\left(e^{x}+x\right)^{1/x}", ["lim.as_quotient", "lim.lhopital"]),
    (r"\lim_{x\to\infty}x\left(\frac{\pi}{2}-\arctan x\right)", ["lim.as_quotient"]),
    (r"\lim_{x\to\infty}xe^{-x^2}", ["lim.as_quotient"]),
    # sines and cosines
    (r"\lim_{x\to 0}x\cot 2x", ["lim.sin_cos", "lim.standard_form"]),
    (r"\lim_{x\to 1^{-}}(1-x)\tan\frac{\pi x}{2}", ["lim.sin_cos", "lim.as_quotient"]),
    (r"\lim_{x\to\frac{\pi}{2}^{-}}\left(\sec x-\tan x\right)", ["lim.sin_cos"]),
    # a common denominator of quotients that are not rational (where it
    # leads to L'Hôpital's rule twice, Taylor series take over: below)
    (r"\lim_{x\to 0}\left(\csc x-\cot x\right)", ["lim.sin_cos", "lim.common_denominator"]),
    (r"\lim_{x\to 0}\left(\frac{e^{x}}{x}-\frac{1}{x}\right)", ["lim.common_denominator"]),
    # logarithms combined
    (r"\lim_{x\to\infty}\left(\ln(2x+1)-\ln(x+3)\right)", ["lim.log_combine"]),
    (r"\lim_{n\to\infty}n\left(\ln(n+1)-\ln n\right)", ["lim.log_combine"]),
    # the dominant term
    (r"\lim_{x\to\infty}\left(x-\ln x\right)", ["lim.factor_dominant"]),
    (r"\lim_{x\to\infty}\left(\sqrt{x}-\ln x\right)", ["lim.factor_dominant"]),
    # a root with a variable index
    (r"\lim_{n\to\infty}\sqrt[n]{n}", ["lim.root_as_power", "lim.exp_log"]),
    (r"\lim_{n\to\infty}\sqrt[n]{5}", ["lim.root_as_power"]),
]


@pytest.mark.parametrize(("latex", "rules"), CASES)
def test_the_forms_give_verified_steps(latex: str, rules: list[str]) -> None:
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


@pytest.mark.parametrize(
    ("rewrite", "latex"),
    [
        # x \cos x is not 0 · ∞: \frac{\cos x}{1/x} is not indeterminate
        (forms.as_quotient, r"\lim_{x\to 0}x\cos x"),
        # x < 0 near 0 from the left: \ln x - \ln(x+1) cannot be combined
        (forms.log_combine, r"\lim_{x\to 0^{-}}\left(\ln x-\ln(x+1)\right)"),
        # x and \sqrt{x^2+1} grow alike: neither dominates
        (forms.factor_dominant, r"\lim_{x\to\infty}\left(x-\sqrt{x^2+1}\right)"),
        # no root with a variable index
        (forms.root_as_power, r"\lim_{x\to\infty}\sqrt[3]{x}"),
        # nothing to write with sines and cosines
        (forms.sin_cos, r"\lim_{x\to 0}\frac{\sin x}{x}"),
        # quotients of polynomials are the other method's
        (forms.one_fraction, r"\lim_{x\to 1}\left(\frac{1}{x-1}-\frac{2}{x^2-1}\right)"),
    ],
)
def test_a_form_that_does_not_apply_gives_nothing(rewrite: Method, latex: str) -> None:
    assert rewrite(_limit(latex)) is None


@pytest.mark.parametrize(
    "latex",
    [
        r"\lim_{x\to 0}\left(\frac{1}{x}-\frac{1}{\sin x}\right)",
        r"\lim_{x\to 1}\left(\frac{1}{\ln x}-\frac{1}{x-1}\right)",
    ],
)
def test_one_fraction_of_quotients_that_are_not_rational(latex: str) -> None:
    # the solution takes Taylor series here (the fraction needs L'Hôpital's
    # rule twice), but the rewrite itself still holds
    goal = _limit(latex)
    d = forms.one_fraction(goal)
    assert d is not None
    assert [s.rule_id for s in d.steps] == ["lim.common_denominator"]
    new = d.result
    assert isinstance(new, Limit) and isinstance(new.expr, Frac)
    assert equivalent(new.expr, goal.expr).status in (VStatus.PASSED, VStatus.NUMERIC)
    doc = solve(latex)
    assert doc["status"] == "full_steps"
    assert "lim.series" in _rules(doc["steps"])


def test_sin_cos_states_its_identities() -> None:
    d = forms.sin_cos(_limit(r"\lim_{x\to 0}\left(\csc x-\cot x\right)"))
    assert d is not None
    step = d.steps[0]
    assert step.explanation is not None
    identities = dict(step.explanation.params)["identities"]
    assert not isinstance(identities, (str, int))
    assert len(identities.children()) == 2
