"""Algebraic methods for limits (Phase 3 P3.3, docs/06 §3): each problem
gets verified steps that use the method, and the value SymPy gives
(SymPy 1.14, ``sympy.limit``, recorded 2026-12-20)."""

from __future__ import annotations

import pytest

from incal.core.steps import VStatus
from incal.ir.build import sym
from incal.ir.nodes import Limit
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.schema import StepDoc
from incal.solvers.limit import methods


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


CASES = [
    (r"\lim_{x\to 1}\frac{x^2-1}{x-1}", "2", ["lim.factor", "lim.cancel"]),
    (r"\lim_{x\to 2}\frac{x^2-5x+6}{x^2-4}", r"-\frac{1}{4}", ["lim.factor", "lim.cancel"]),
    (r"\lim_{x\to -1}\frac{x^3+1}{x+1}", "3", ["lim.factor", "lim.cancel"]),
    (r"\lim_{x\to 3}\frac{2x-6}{x^2-9}", r"\frac{1}{3}", ["lim.factor", "lim.cancel"]),
    (
        r"\lim_{x\to 0}\frac{\sqrt{x+4}-2}{x}",
        r"\frac{1}{4}",
        ["lim.conjugate", "lim.difference_of_squares", "lim.cancel"],
    ),
    (
        r"\lim_{x\to 9}\frac{x-9}{\sqrt{x}-3}",
        "6",
        ["lim.conjugate", "lim.difference_of_squares", "lim.cancel"],
    ),
    (
        r"\lim_{x\to\infty}\left(\sqrt{x^2+x}-x\right)",
        r"\frac{1}{2}",
        ["lim.conjugate", "lim.highest_power", "lim.divide_terms_root"],
    ),
    (
        r"\lim_{x\to\infty}\left(\sqrt{x^2+3x}-\sqrt{x^2-x}\right)",
        "2",
        ["lim.conjugate", "lim.highest_power"],
    ),
    (
        r"\lim_{x\to\infty}\frac{\sqrt{4x^2+1}}{x+3}",
        "2",
        ["lim.highest_power", "lim.divide_terms_root"],
    ),
    (
        r"\lim_{x\to-\infty}\frac{\sqrt{4x^2+1}}{x+3}",
        "-2",
        ["lim.highest_power", "lim.divide_terms_root"],
    ),
    (r"\lim_{x\to\infty}\frac{3x-\sqrt{x^2-2x}}{2x+1}", "1", ["lim.highest_power"]),
    (
        r"\lim_{x\to 1}\left(\frac{1}{x-1}-\frac{2}{x^2-1}\right)",
        r"\frac{1}{2}",
        ["lim.common_denominator", "lim.factor", "lim.cancel"],
    ),
    # a fact read off directly wins over a rewrite: the quotient at its pole
    (r"\lim_{x\to 2^{+}}\frac{x^2-4}{(x-2)^2}", r"\infty", ["lim.rational_pole"]),
]


@pytest.mark.parametrize(("latex", "value", "rules"), CASES)
def test_a_method_gives_verified_steps(latex: str, value: str, rules: list[str]) -> None:
    doc = solve(latex)
    assert doc["status"] == "full_steps", doc["verification"]
    assert doc["answer"] is not None and doc["answer"]["latex"] == value
    used = _rules(doc["steps"])
    assert all(r in used for r in rules), used
    assert VStatus.FAILED.value not in _statuses(doc["steps"])


def _limit(latex: str) -> Limit:
    goal = parse_latex(latex).expr
    assert isinstance(goal, Limit)
    return goal


@pytest.mark.parametrize(
    ("method", "latex"),
    [
        # not 0/0 at the point: nothing to cancel
        (methods.factor_and_cancel, r"\lim_{x\to 2}\frac{x^2-1}{x-1}"),
        # at infinity there is no factor x - p
        (methods.factor_and_cancel, r"\lim_{x\to\infty}\frac{x^2-1}{x-1}"),
        # the difference with the root does not tend to 0
        (methods.conjugate, r"\lim_{x\to 0}\frac{\sqrt{x+4}-1}{x}"),
        # ∞ + ∞ is not indeterminate
        (methods.conjugate, r"\lim_{x\to\infty}\left(\sqrt{x^2+x}+x\right)"),
        # the highest power is for limits at ±∞
        (methods.highest_power, r"\lim_{x\to 0}\frac{\sqrt{4x^2+1}}{x+3}"),
        # one term only: nothing to put over a common denominator
        (methods.common_denominator, r"\lim_{x\to 1}\frac{1}{x-1}"),
    ],
)
def test_a_method_that_does_not_apply_gives_nothing(method: methods.Method, latex: str) -> None:
    assert method(_limit(latex)) is None


def test_the_methods_keep_the_approach() -> None:
    goal = _limit(r"\lim_{x\to 2^{-}}\frac{x^2-4}{x-2}")
    d = methods.factor_and_cancel(goal)
    assert d is not None and isinstance(d.result, Limit)
    assert (d.result.var, d.result.point, d.result.side) == (sym("x"), goal.point, "-")
