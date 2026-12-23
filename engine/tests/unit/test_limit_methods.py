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


@pytest.mark.parametrize(
    ("latex", "answer"),
    [
        # sympy.limit, 2026-12-23
        (r"\lim_{x\to\infty}\cos\frac{\pi x}{3x+1}", r"\frac{1}{2}"),
        (r"\lim_{x\to 0}\ln\left(\frac{\sin 3x}{x}\right)", r"\ln 3"),
        (r"\lim_{x\to\infty}\arcsin\left(\frac{\sqrt{x^2+1}}{2x}\right)", r"\frac{\pi}{6}"),
        (r"\lim_{x\to 0}\tan\left(\frac{\pi\sin x}{4x}\right)", "1"),
        (r"\lim_{x\to 0}\sqrt{\frac{\pi\sin x}{x}}", r"\sqrt{\pi}"),
        (r"\lim_{x\to 1}\cos\left(\frac{\pi(x^2-1)}{3(x-1)}\right)", r"-\frac{1}{2}"),
    ],
)
def test_the_limit_goes_inside_a_continuous_function(latex: str, answer: str) -> None:
    doc = solve(latex)
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == answer
    assert _rules(doc["steps"])[0] == "lim.continuous"
    assert set(_statuses(doc["steps"])) <= {"passed", "numeric"}


def test_no_limit_goes_inside_where_the_function_jumps_or_has_a_pole() -> None:
    # the tangent has a pole at pi/2; SymPy: zoo
    doc = solve(r"\lim_{x\to 0}\tan\left(\frac{\pi\sin x}{2x}\right)", use_oracle=False)
    assert "lim.continuous" not in _rules(doc["steps"])
