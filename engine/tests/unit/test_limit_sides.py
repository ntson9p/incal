"""One-sided limits and limits that do not exist (Phase 3 P3.6, docs/06 §3).

Values are the oracle's (SymPy's limit, ``oracle.limit``, computed at test
time); "does not exist" is expected only where SymPy says so
(:class:`incal.oracle.NoLimitError`).
"""

from __future__ import annotations

import pytest

from incal import oracle
from incal.core.rules import Context
from incal.core.steps import VStatus
from incal.ir.build import num
from incal.ir.nodes import Add, Apply, Const, ConstKind, Expr, Frac, Int, Limit, Mul, Pow, Sym
from incal.parse import parse_latex
from incal.pipeline import ORACLE_NAME, _decide, _Found, solve
from incal.present.latex import to_latex
from incal.present.schema import StepDoc
from incal.present.text import to_text
from incal.solvers.limit import forms, sides, solve_limit
from incal.verify import equivalent, verify_derivation
from incal.verify.limits import NO_LIMIT, WITNESS_INDEX, witnessed_no_limit

DOES_NOT_EXIST = r"\text{does not exist}"
X = Sym("x")
K = WITNESS_INDEX
PI = Const(ConstKind.PI)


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


VALUES = [
    # |u| written without bars on one side of the point
    (r"\lim_{x\to 0^{+}}\frac{|x|}{x}", ["lim.abs_sign"]),
    (r"\lim_{x\to 0^{-}}\frac{|x|}{x}", ["lim.abs_sign"]),
    (r"\lim_{x\to 2^{-}}\frac{x^2-4}{|x-2|}", ["lim.abs_sign"]),
    (r"\lim_{x\to 0^{-}}\frac{x^2+|x|}{x}", ["lim.abs_sign"]),
    # \sqrt{u^2} = |u|
    (r"\lim_{x\to 0^{-}}\frac{\sqrt{x^2}}{x}", ["lim.sqrt_square", "lim.abs_sign"]),
    # the one-sided limits agree
    (r"\lim_{x\to 0}\frac{|x|}{x^2+|x|}", ["lim.sides_agree", "lim.abs_sign"]),
]


@pytest.mark.parametrize(("latex", "rules"), VALUES)
def test_one_sided_limits_get_verified_steps(latex: str, rules: list[str]) -> None:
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


NO_LIMITS = [
    # the one-sided limits differ
    (r"\lim_{x\to 0}\frac{|x|}{x}", "lim.sides_differ"),
    (r"\lim_{x\to 0}\frac{1}{x}", "lim.sides_differ"),
    (r"\lim_{x\to 1}\frac{|x-1|}{x^2-1}", "lim.sides_differ"),
    (r"\lim_{x\to 0}\frac{x^2+|x|}{x}", "lim.sides_differ"),
    (r"\lim_{x\to 0}\frac{\sqrt{x^2}}{x}", "lim.sides_differ"),
    (r"\lim_{x\to 0}e^{1/x}", "lim.sides_differ"),
    # the values oscillate
    (r"\lim_{x\to 0}\sin\frac{1}{x}", "lim.oscillates"),
    (r"\lim_{x\to 0^{+}}\cos\frac{1}{x}", "lim.oscillates"),
    (r"\lim_{x\to\infty}\sin x", "lim.oscillates"),
    (r"\lim_{x\to\infty}\cos 2x", "lim.oscillates"),
    (r"\lim_{x\to\infty}x\sin x", "lim.oscillates"),
    (r"\lim_{x\to 0}\frac{1}{x}\sin\frac{1}{x}", "lim.oscillates"),
]


@pytest.mark.parametrize(("latex", "rule"), NO_LIMITS)
def test_limits_that_do_not_exist_get_verified_steps(latex: str, rule: str) -> None:
    goal = _limit(latex)
    with pytest.raises(oracle.NoLimitError):
        oracle.limit(goal.expr, goal.var, goal.point, goal.side)
    doc = solve(latex)
    assert doc["status"] == "full_steps", doc["verification"]
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == DOES_NOT_EXIST
    assert rule in _rules(doc["steps"])
    statuses = _statuses(doc["steps"])
    assert VStatus.FAILED.value not in statuses
    assert doc["steps"][0]["verification"]["status"] in ("passed", "numeric")


@pytest.mark.parametrize(
    "latex",
    [r"\lim_{x\to 0}\frac{|x|}{x}", r"\lim_{x\to 1}\frac{|x-1|}{x^2-1}"],
)
def test_lhopital_never_concludes_there_is_no_limit(latex: str) -> None:
    # L'Hôpital's rule says nothing when the new quotient has no limit.
    goal = _limit(latex)
    d = solve_limit(goal, Context(variable=goal.var))
    assert d is not None
    assert d.result == NO_LIMIT
    rules: list[str] = []
    stack = list(d.steps)
    while stack:
        step = stack.pop()
        rules.append(step.rule_id)
        stack.extend(step.children)
    assert "lim.lhopital" not in rules


def test_a_fraction_that_cancels_is_not_continuous() -> None:
    # 2x + x/x reads as the polynomial 2x + 1, but x/x is undefined at 0:
    # the point cannot be put in.
    latex = r"\lim_{x\to 0}\left(2x+\frac{x}{x}\right)"
    goal = _limit(latex)
    d = solve_limit(goal, Context(variable=goal.var))
    assert d is None or d.steps[0].rule_id != "lim.substitute"
    doc = solve(latex)
    assert VStatus.FAILED.value not in _statuses(doc["steps"])
    expected = oracle.limit(goal.expr, goal.var, goal.point, goal.side)
    assert doc["answer"] is not None
    answer = parse_latex(doc["answer"]["latex"]).expr
    assert equivalent(answer, expected).status in (VStatus.PASSED, VStatus.NUMERIC)


# -- the rewrites ------------------------------------------------------------------------------
def test_abs_sign_needs_one_side() -> None:
    assert forms.abs_sign(_limit(r"\lim_{x\to 0}\frac{|x|}{x}")) is None
    assert forms.abs_sign(_limit(r"\lim_{x\to 0^{+}}\frac{x}{x+1}")) is None


def test_sqrt_square_writes_an_absolute_value() -> None:
    d = forms.sqrt_square(_limit(r"\lim_{x\to 0^{-}}\frac{\sqrt{x^2}}{x}"))
    assert d is not None
    result = d.result
    assert isinstance(result, Limit)
    assert any(isinstance(n, Apply) and n.fn == "abs" for _, n in result.expr.walk())


@pytest.mark.parametrize(
    "latex",
    [
        # x \sin(1/x) → 0: the factor in front tends to 0
        r"\lim_{x\to 0}x\sin\frac{1}{x}",
        # \sin(x) at 0 does not oscillate
        r"\lim_{x\to 0}\sin x",
        # \frac{\sin x}{x} at ∞ tends to 0
        r"\lim_{x\to\infty}\frac{\sin x}{x}",
    ],
)
def test_no_oscillation_where_the_limit_exists(latex: str) -> None:
    assert sides.oscillation(_limit(latex)) is None


def test_the_oscillation_step_names_two_sequences() -> None:
    goal = _limit(r"\lim_{x\to 0}\sin\frac{1}{x}")
    d = sides.oscillation(goal)
    assert d is not None
    step = d.steps[0]
    assert step.rule_id == "lim.oscillates"
    assert step.after == NO_LIMIT
    assert [name for name, _ in step.bindings] == ["a_k", "b_k"]
    assert witnessed_no_limit(goal, step.bindings).status is VStatus.NUMERIC


# -- the verifier ------------------------------------------------------------------------------
def _over(a: Expr, b: Expr) -> Expr:
    return Frac(a, b)


def _seq(base: Expr, period: int) -> Expr:
    """``\\frac{1}{base + period π k}``."""
    return _over(Int(1), Add((base, Mul((Int(period), PI, K)))))


SIN_INVERSE = Limit(Apply("sin", (_over(Int(1), X),)), X, Int(0), None)


def test_witnesses_that_give_two_values_verify() -> None:
    witnesses = (("a_k", _seq(_over(PI, Int(2)), 2)), ("b_k", _seq(PI, 2)))
    assert witnessed_no_limit(SIN_INVERSE, witnesses).status is VStatus.NUMERIC


def test_witnesses_that_give_one_value_fail() -> None:
    # sin(1/x) is 1 along both: they do not show there is no limit
    witnesses = (("a_k", _seq(_over(PI, Int(2)), 2)), ("b_k", _seq(_over(PI, Int(2)), 4)))
    assert witnessed_no_limit(SIN_INVERSE, witnesses).status is VStatus.FAILED


def test_a_witness_that_does_not_tend_to_the_point_fails() -> None:
    # k/(k+1) tends to 1, not to 0
    wrong = _over(K, Add((K, Int(1))))
    witnesses = (("a_k", _seq(_over(PI, Int(2)), 2)), ("b_k", wrong))
    assert witnessed_no_limit(SIN_INVERSE, witnesses).status is VStatus.FAILED


def test_a_witness_on_the_wrong_side_fails() -> None:
    from_right = Limit(SIN_INVERSE.expr, X, Int(0), "+")
    negative = Mul((Int(-1), _seq(PI, 2)))
    witnesses = (("a_k", _seq(_over(PI, Int(2)), 2)), ("b_k", negative))
    assert witnessed_no_limit(from_right, witnesses).status is VStatus.FAILED


def test_a_witness_that_is_not_a_sequence_is_not_checked() -> None:
    witnesses = (("a_k", _seq(_over(PI, Int(2)), 2)), ("b_k", Pow(X, Int(2))))
    assert witnessed_no_limit(SIN_INVERSE, witnesses).status is VStatus.UNKNOWN


def test_no_limit_against_a_value_fails() -> None:
    assert equivalent(num(1), NO_LIMIT).status is VStatus.FAILED
    assert equivalent(NO_LIMIT, Const(ConstKind.INF)).status is VStatus.FAILED
    assert equivalent(NO_LIMIT, NO_LIMIT).status is VStatus.PASSED


def test_no_limit_of_a_limit_is_checked_from_both_sides() -> None:
    jump = _limit(r"\lim_{x\to 0}\frac{|x|}{x}")
    assert equivalent(jump, NO_LIMIT).status is VStatus.NUMERIC
    smooth = _limit(r"\lim_{x\to 0}\frac{x^2}{|x|}")
    assert equivalent(smooth, NO_LIMIT).status is VStatus.FAILED


# -- the pipeline and the printers -------------------------------------------------------------
def test_the_oracles_no_limit_never_overrides_steps_with_a_value() -> None:
    goal = _limit(r"\lim_{x\to 0}(x+1)")
    d = solve_limit(goal, Context(variable=goal.var))
    assert d is not None
    d = verify_derivation(d, None)
    outcome = _decide(goal, d, _Found(NO_LIMIT, ORACLE_NAME), None)
    assert outcome.status == "full_steps"
    assert outcome.answer == d.result


def test_no_limit_prints_as_does_not_exist() -> None:
    assert to_latex(NO_LIMIT) == DOES_NOT_EXIST
    assert to_text(NO_LIMIT) == "does not exist"
