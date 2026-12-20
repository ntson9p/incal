"""Standard limits and indeterminate powers (Phase 3 P3.4, docs/06 §3).

Each problem gets verified steps that use the rules named, and its value is
the oracle's: SymPy's limit (``oracle.limit``), computed at test time.
"""

from __future__ import annotations

import pytest

from incal import oracle
from incal.core.rules import Context
from incal.core.steps import VStatus
from incal.ir.build import sym
from incal.ir.nodes import Frac, Int, Limit
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.schema import StepDoc
from incal.solvers.limit import methods
from incal.solvers.limit.analysis import Approach, analyze
from incal.solvers.limit.solver import solve_limit
from incal.solvers.limit.standard import standard, together
from incal.verify import equivalent
from incal.verify.limits import NO_LIMIT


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
    # the body is the quotient of a standard limit
    (r"\lim_{x\to 0}\frac{\sin x}{x}", ["lim.standard_sin"]),
    (r"\lim_{x\to 0}\frac{x}{\tan x}", ["lim.standard_tan"]),
    (r"\lim_{x\to 0}\frac{1-\cos x}{x^2}", ["lim.standard_cos"]),
    (r"\lim_{x\to 0}\frac{e^{x}-1}{x}", ["lim.standard_exp"]),
    (r"\lim_{x\to 0}\frac{3^x-1}{x}", ["lim.standard_exp_base"]),
    (r"\lim_{x\to 1}\frac{\ln x}{x-1}", ["lim.standard_ln"]),
    (r"\lim_{x\to 0^{+}}\frac{\sin\sqrt{x}}{\sqrt{x}}", ["lim.standard_sin"]),
    # multiply and divide by u
    (r"\lim_{x\to 0}\frac{\sin 5x}{2x}", ["lim.standard_form", "lim.simplify_rest"]),
    (r"\lim_{x\to 0}\frac{\sin 4x}{\sin 7x}", ["lim.standard_form_many", "lim.standard_sin"]),
    (r"\lim_{x\to 0}\frac{1-\cos 4x}{x\sin x}", ["lim.standard_cos", "lim.standard_sin"]),
    (r"\lim_{x\to 0}\frac{\cos 2x-1}{\cos x-1}", ["lim.standard_cos"]),
    (r"\lim_{x\to 0}\frac{\arctan 2x}{\arcsin x}", ["lim.standard_arctan", "lim.standard_arcsin"]),
    (r"\lim_{x\to 1}\frac{\sin(x-1)}{x^2-1}", ["lim.standard_sin", "lim.simplify_rest"]),
    # (written as the quotient \frac{\sin(1/x)}{1/x}, P3.5b)
    (r"\lim_{x\to\infty}x\sin\frac{1}{x}", ["lim.as_quotient", "lim.standard_sin"]),
    (r"\lim_{x\to\infty}x^2\left(1-\cos\frac{1}{x}\right)", ["lim.standard_cos"]),
    (r"\lim_{x\to 0}\frac{\ln\cos x}{x^2}", ["lim.standard_ln", "lim.standard_cos"]),
    (r"\lim_{x\to 0}\frac{e^{\sin x}-1}{x}", ["lim.standard_exp", "lim.standard_sin"]),
    # split the fraction first
    (r"\lim_{x\to 0}\frac{\sin x-\sin 2x}{x}", ["lim.split_fraction", "lim.standard_sin"]),
    (r"\lim_{x\to 0}\frac{\ln(1+x)-\ln(1-x)}{x}", ["lim.split_fraction", "lim.standard_ln"]),
    # indeterminate powers through e^{g ln f}
    (r"\lim_{x\to\infty}\left(1+\frac{2}{x}\right)^{x}", ["lim.exp_log", "lim.exp_continuous"]),
    (r"\lim_{x\to 0}(1+\sin x)^{1/x}", ["lim.exp_log", "lim.standard_ln", "lim.standard_sin"]),
    (r"\lim_{x\to 0}(\cos x)^{1/x^2}", ["lim.exp_log", "lim.standard_ln", "lim.standard_cos"]),
    (r"\lim_{x\to\infty}\left(\frac{x+1}{x-1}\right)^{x}", ["lim.exp_log", "lim.standard_ln"]),
    (r"\lim_{x\to 0^{+}}x^{x}", ["lim.exp_log", "lim.growth_log"]),
    (r"\lim_{x\to 0^{+}}\left(e^{x}-1\right)^{x}", ["lim.exp_log", "lim.growth_log"]),
    (r"\lim_{x\to\infty}\left(1+\frac{1}{x}\right)^{x^2}", ["lim.exp_log", "lim.exp_of_infinity"]),
    # a constant base
    (r"\lim_{x\to 2}2^{x}", ["lim.substitute"]),
    (r"\lim_{x\to\infty}\left(\frac{1}{2}\right)^{x}", ["lim.exp_minus_infinity"]),
]


@pytest.mark.parametrize(("latex", "rules"), CASES)
def test_standard_limits_give_verified_steps(latex: str, rules: list[str]) -> None:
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


def test_a_two_sided_limit_needs_the_same_steps_from_both_sides() -> None:
    """``\\frac{1}{x}`` tends to ``∞`` from the right and ``-∞`` from the
    left: no two-sided value; comparing the sides (P3.6) shows that the
    limit does not exist, as SymPy says."""
    t = sym("x")
    goal = Limit(Frac(Int(1), t), t, Int(0))
    with pytest.raises(oracle.NoLimitError):
        oracle.limit(goal.expr, goal.var, goal.point, goal.side)
    d = solve_limit(goal, Context(variable=t))
    assert d is not None
    assert d.result == NO_LIMIT
    assert [s.rule_id for s in d.steps] == ["lim.sides_differ"]
    assert solve_limit(Limit(Frac(Int(1), t), t, Int(0), "+"), Context(variable=t)) is not None


def test_factor_and_cancel_is_shown_rather_than_the_compressed_fact() -> None:
    doc = solve(r"\lim_{x\to 2}\frac{x^2-5x+6}{x^2-4}")
    used = _rules(doc["steps"])
    assert "lim.factor" in used and "lim.cancel" in used
    assert "lim.rational_cancel" not in used


@pytest.mark.parametrize(
    ("latex", "point"),
    [
        # u = x does not tend to 0 at 1: not a standard limit there
        (r"\frac{\sin x}{x}", Int(1)),
        # the denominator is not u
        (r"\frac{\sin 2x}{x}", Int(0)),
    ],
)
def test_a_quotient_that_is_not_standard_there(latex: str, point: Int) -> None:
    g = parse_latex(latex).expr
    t = sym("x")
    for d in (1, -1):
        fact = analyze(g, Approach(t, point, d))
        assert fact is None or not fact.rule.startswith("lim.standard_")


@pytest.mark.parametrize(
    ("latex", "key", "u"),
    [
        (r"\sin 3x", "sin", "3x"),
        (r"1-\cos x", "cos", "x"),
        (r"\cos 2x-1", "cos", "2x"),
        (r"e^{-x}-1", "exp", "-x"),
        (r"1-e^{x}", "exp", "x"),
        (r"2^x-1", "exp_base", "x"),
        (r"\ln(1-2x)", "ln", "-2x"),
        (r"\ln\frac{x+1}{x-1}", "ln", r"\frac{2}{x-1}"),
    ],
)
def test_the_numerators_of_the_table(latex: str, key: str, u: str) -> None:
    t = sym("x")
    s = standard(parse_latex(latex).expr, t)
    assert s is not None and s.key == key
    assert equivalent(s.u, parse_latex(u).expr).status in (VStatus.PASSED, VStatus.NUMERIC)


@pytest.mark.parametrize("latex", [r"1+\cos x", r"e^{x}+1", r"\sin 2", r"\cos x", r"x"])
def test_not_numerators_of_the_table(latex: str) -> None:
    assert standard(parse_latex(latex).expr, sym("x")) is None


def test_together_writes_one_quotient_in_lowest_terms() -> None:
    t = sym("x")
    e = parse_latex(r"\frac{2x+3}{2x+1}-1").expr
    one = together(e, t)
    assert isinstance(one, Frac)
    assert equivalent(one, e).status in (VStatus.PASSED, VStatus.NUMERIC)
    assert one == parse_latex(r"\frac{2}{2x+1}").expr


def test_standard_form_keeps_the_approach() -> None:
    goal = _limit(r"\lim_{x\to 0^{-}}\frac{\sin 3x}{x}")
    d = methods.standard_form(goal)
    assert d is not None and isinstance(d.result, Limit)
    assert (d.result.var, d.result.point, d.result.side) == (sym("x"), Int(0), "-")
