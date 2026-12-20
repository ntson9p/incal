"""Limits with symbolic parameters (Phase 3 P3.8, docs/06 §3).

Values are the oracle's (SymPy's limit, ``oracle.limit``, computed at test
time). Where a limit depends on the sign of a parameter, or on whether it
is 0, the rules must find nothing rather than guess.
"""

from __future__ import annotations

import pytest

from incal import oracle
from incal.algebra.terms import normalize
from incal.core.search import Context
from incal.core.steps import VStatus
from incal.ir.build import add, mul
from incal.ir.nodes import Int, Limit, Neg, Sym
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.schema import StepDoc
from incal.solvers.integral.common import FULL
from incal.solvers.limit import solve_limit
from incal.solvers.limit.analysis import Approach, analyze
from incal.solvers.limit.parametric import as_ppoly, divide_linear, ppoly_expr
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
    # L'Hôpital's rule holds for every value of the parameter (also 0)
    (r"\lim_{x\to 0}\frac{\sin(ax)}{x}", ["lim.lhopital"]),
    (r"\lim_{x\to 0}\frac{e^{ax}-1}{x}", ["lim.lhopital"]),
    (r"\lim_{x\to 0}\frac{\ln(1+kx)}{x}", ["lim.lhopital"]),
    (r"\lim_{x\to 0}\frac{1-\cos(ax)}{x^2}", ["lim.lhopital"]),
    (r"\lim_{x\to 0}\frac{\tan(kx)}{x}", ["lim.lhopital"]),
    (r"\lim_{x\to 0}\frac{e^{ax}-e^{bx}}{x}", ["lim.lhopital"]),
    (r"\lim_{h\to 0}\frac{\sin(x+h)-\sin x}{h}", ["lim.lhopital"]),
    # a parameter in the exponent
    (r"\lim_{x\to 1}\frac{x^{n}-1}{x-1}", ["lim.lhopital"]),
    (r"\lim_{x\to 0}\frac{(1+x)^{m}-1}{x}", ["lim.lhopital"]),
    # factor and cancel, with the point or the coefficients holding parameters
    (r"\lim_{x\to a}\frac{x^2-a^2}{x-a}", ["lim.factor", "lim.cancel"]),
    (r"\lim_{x\to a}\frac{x^{3}-a^{3}}{x-a}", ["lim.factor", "lim.cancel"]),
    (r"\lim_{h\to 0}\frac{(x+h)^2-x^2}{h}", ["lim.factor", "lim.cancel"]),
    (r"\lim_{h\to 0}\frac{(x+h)^{3}-x^{3}}{h}", ["lim.factor", "lim.cancel"]),
    (r"\lim_{x\to 0}\frac{x^2-ax}{x}", ["lim.factor", "lim.cancel"]),
    # indeterminate powers; the highest power with a parameter coefficient
    (r"\lim_{x\to\infty}\left(1+\frac{a}{x}\right)^{x}", ["lim.exp_log", "lim.highest_power"]),
    (r"\lim_{x\to\infty}\left(1+\frac{1}{x}\right)^{kx}", ["lim.exp_log"]),
]


@pytest.mark.parametrize(("latex", "rules"), CASES)
def test_limits_with_parameters_give_verified_steps(latex: str, rules: list[str]) -> None:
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
    "latex",
    [
        # the sign of a decides ∞ or -∞
        r"\lim_{x\to\infty}\frac{ax^2+1}{x}",
        r"\lim_{x\to 0^+}\frac{a}{x}",
        # 0 for a = 0, ∞ otherwise; b = 0 makes the problem undefined
        r"\lim_{x\to 0}\frac{\sin(ax)}{\sin(bx)}",
        r"\lim_{x\to\infty}\frac{x}{ax+1}",
        # a parameter that may be 0 in a denominator, or outside a domain
        r"\lim_{x\to 0}\frac{1}{x+a}",
        r"\lim_{x\to a}\frac{1}{x}",
        r"\lim_{x\to 0}\ln(x+a)",
        r"\lim_{x\to 1}\sqrt{x+a}",
        # the sign of n decides
        r"\lim_{x\to 0^+}x^{n}",
        r"\lim_{x\to\infty}e^{ax}",
    ],
)
def test_limits_that_depend_on_the_parameter_find_no_steps(latex: str) -> None:
    goal = _limit(latex)
    assert solve_limit(goal, Context(variable=goal.var)) is None


def test_a_parameter_times_a_vanishing_part_has_no_known_order() -> None:
    # a x tends to 0, but for a = 0 it is 0 near the point: neither its side
    # nor its speed is known
    a, x = Sym("a"), Sym("x")
    fact = analyze(mul(a, x), Approach(x, Int(0), 1))
    assert fact is not None and fact.value == Int(0)
    assert fact.side == 0 and fact.order is None


def test_continuous_functions_at_a_parameter() -> None:
    h = Sym("h")
    fact = analyze(parse_latex(r"\sin(x+h)").expr, Approach(h, Int(0), 1))
    assert fact is not None and fact.value is not None
    expected = oracle.limit(parse_latex(r"\sin(x+h)").expr, h, Int(0), "+")
    assert equivalent(fact.value, expected).status is VStatus.PASSED
    assert fact.continuous


def test_one_to_any_power_is_one() -> None:
    one = parse_latex("1^{n}").expr
    assert normalize(one, FULL) == Int(1)
    assert equivalent(one, Int(1)).status in (VStatus.PASSED, VStatus.NUMERIC)


@pytest.mark.parametrize(
    ("latex", "var", "point"),
    [
        ("x^2-a^2", "x", "a"),
        ("x^{3}-a^{3}", "x", "a"),
        ("(x+h)^2-x^2", "h", "0"),
        ("(x+h)^{3}-x^{3}", "h", "0"),
        ("x^2+bx+c", "x", "b"),
        (r"\frac{x^2}{a}+3", "x", "1"),
    ],
)
def test_parametric_division_by_t_minus_p(latex: str, var: str, point: str) -> None:
    t = Sym(var)
    e = parse_latex(latex).expr
    p = parse_latex(point).expr
    poly = as_ppoly(e, t)
    assert poly is not None
    assert equivalent(ppoly_expr(poly, t), e).status in (VStatus.PASSED, VStatus.NUMERIC)
    q, r = divide_linear(poly, p)
    rebuilt = add(mul(add(t, Neg(p)), ppoly_expr(q, t)), r)
    assert equivalent(rebuilt, e).status in (VStatus.PASSED, VStatus.NUMERIC)


def test_parametric_polynomials_stop_at_other_expressions() -> None:
    x = Sym("x")
    assert as_ppoly(parse_latex(r"\sin x + a").expr, x) is None
    assert as_ppoly(parse_latex(r"\frac{a}{x}").expr, x) is None
    assert as_ppoly(parse_latex("x^{n}").expr, x) is None
