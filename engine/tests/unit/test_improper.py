"""Improper integrals and the limit layer under them (docs/06 §2.2, §3).

Every expected value comes from the oracle (SymPy) at test time: integrals
from ``oracle.integrate_definite`` (``∞``/``-∞`` for a divergent one, an
error when it has no value), limits from ``oracle.limit``. The solver's own
steps are verified one by one (CLAUDE.md)."""

from __future__ import annotations

import mpmath
import pytest

from incal import oracle
from incal.core.rules import Context
from incal.core.steps import VStatus
from incal.ir.build import add
from incal.ir.nodes import Const, ConstKind, Expr, Int, Integral, Limit, Neg, Sym
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.solvers.integral.definite import continuous_on
from incal.solvers.integral.improper import DIVERGES
from incal.solvers.limit import solve_limit
from incal.verify import equivalent, verify_derivation, worst_status
from incal.verify.evaluate import mp_value
from incal.verify.limits import NO_LIMIT

x, t = Sym("x"), Sym("t")
INF = Const(ConstKind.INF)
NEG_INF = Const(ConstKind.NEG_INF)


def _integral(problem: str) -> Integral:
    goal = parse_latex(problem).expr
    assert isinstance(goal, Integral)
    assert goal.lower is not None and goal.upper is not None
    return goal


def _value(problem: str) -> Expr:
    goal = _integral(problem)
    assert goal.lower is not None and goal.upper is not None
    return oracle.integrate_definite(goal.expr, goal.var, goal.lower, goal.upper)


def _rules(steps: list[dict[str, object]]) -> list[str]:
    out: list[str] = []
    for s in steps:
        out.append(str(s["rule_id"]))
        children = s.get("children")
        assert isinstance(children, list)
        out.extend(_rules(children))
    return out


def _statuses(steps: list[dict[str, object]]) -> list[str]:
    out: list[str] = []
    for s in steps:
        verification = s["verification"]
        assert isinstance(verification, dict)
        out.append(verification["status"])
        children = s.get("children")
        assert isinstance(children, list)
        out.extend(_statuses(children))
    return out


# -- integrals that converge -------------------------------------------------------------------
CONVERGENT = [
    (r"\int_1^{\infty}\frac{dx}{x^2}", "int.improper_infinite"),
    (r"\int_{-\infty}^{0}e^{x}\,dx", "int.improper_infinite"),
    (r"\int_0^{\infty}x e^{-x}\,dx", "int.improper_infinite"),
    (r"\int_0^{\infty}e^{-2x}\sin x\,dx", "int.improper_infinite"),
    (r"\int_2^{\infty}\frac{dx}{x^2-1}", "int.improper_infinite"),
    (r"\int_{-\infty}^{\infty}\frac{dx}{1+x^2}", "int.improper_split"),
    (r"\int_0^{\infty}\frac{\sin x}{x}\,dx", "int.improper_split"),
    (r"\int_0^1 \ln x\,dx", "int.improper_endpoint"),
    (r"\int_0^1 \frac{dx}{\sqrt{1-x^2}}", "int.improper_endpoint"),
    (r"\int_0^1 x\ln x\,dx", "int.improper_endpoint"),
    (r"\int_0^{\pi/2}\frac{\cos x}{\sqrt{\sin x}}\,dx", "int.improper_endpoint"),
    (r"\int_{-1}^1 \frac{dx}{\sqrt{1-x^2}}", "int.improper_split"),
    (r"\int_{-1}^{8}\frac{dx}{\sqrt[3]{x}}", "int.improper_split"),
    (r"\int_0^3 \frac{dx}{\sqrt[3]{(x-1)^2}}", "int.improper_split"),
    (r"\int_{-1}^{1}\frac{dx}{\sqrt{|x|}}", "int.abs_split"),
]


@pytest.mark.parametrize(("problem", "first"), CONVERGENT)
def test_convergent_improper_integrals(problem: str, first: str) -> None:
    doc = solve(problem)
    assert doc["status"] == "full_steps"
    assert doc["verification"]["status"] in ("passed", "numeric")
    assert doc["steps"][0]["rule_id"] == first
    assert "failed" not in _statuses(doc["steps"])  # type: ignore[arg-type]
    answer = parse_latex(doc["answer"]["latex"]).expr
    assert equivalent(answer, _value(problem)).status in (VStatus.PASSED, VStatus.NUMERIC)


def test_without_an_oracle_value() -> None:
    """SymPy cannot do ``\\int_0^1 \\frac{\\ln x}{\\sqrt{x}}\\,dx``; the steps
    can, and quadrature checks the answer."""
    problem = r"\int_0^1 \frac{\ln x}{\sqrt{x}}\,dx"
    doc = solve(problem)
    assert doc["status"] == "full_steps"
    assert doc["verification"]["status"] in ("passed", "numeric")
    answer = parse_latex(doc["answer"]["latex"]).expr
    assert equivalent(_integral(problem), answer).status is VStatus.NUMERIC


def test_the_definition_comes_first() -> None:
    """``\\int_1^\\infty = \\lim_{t\\to\\infty} \\int_1^t``, then the
    fundamental theorem on ``[1, t]``, the values and the limit."""
    doc = solve(r"\int_1^{\infty}\frac{dx}{x^2}")
    rules = [s["rule_id"] for s in doc["steps"]]
    assert rules[:3] == ["int.improper_infinite", "int.ftc", "int.evaluate_bounds"]
    assert any(r.startswith("lim.") for r in rules)
    first = doc["steps"][0]
    assert first["after"] == r"\lim_{t\to \infty} \left(\int_{1}^{t} \frac{1}{x^{2}}\,dx\right)"
    assert first["verification"]["status"] == "passed"


# -- integrals that diverge --------------------------------------------------------------------
DIVERGENT = [
    r"\int_1^{\infty}\frac{dx}{x}",
    r"\int_0^1\frac{dx}{x^2}",
    r"\int_0^{\infty}e^{x}\,dx",
    r"\int_0^{\pi/2}\tan x\,dx",
    r"\int_0^1\frac{\ln x}{x}\,dx",
    r"\int_2^{\infty}\frac{dx}{x\ln x}",
    r"\int_{-1}^{1}\frac{dx}{x^2}",
    r"\int_0^{1} \frac{\cos x}{x}\,dx",
]


@pytest.mark.parametrize("problem", DIVERGENT)
def test_divergent_integrals(problem: str) -> None:
    """The steps end in ``∞`` or ``-∞``, as the oracle says, and state that
    the integral diverges; no naive ``F(b) - F(a)``."""
    doc = solve(problem)
    assert doc["status"] == "full_steps"
    assert doc["verification"]["status"] in ("passed", "numeric")
    answer = parse_latex(doc["answer"]["latex"]).expr
    expected = _value(problem)
    assert isinstance(expected, (Const, Neg))
    assert equivalent(answer, expected).status in (VStatus.PASSED, VStatus.NUMERIC)
    rules = _rules(doc["steps"])  # type: ignore[arg-type]
    assert "int.improper_diverges" in rules
    assert doc["steps"][0]["rule_id"] != "int.ftc"
    assert "failed" not in _statuses(doc["steps"])  # type: ignore[arg-type]


def test_divergent_with_no_value() -> None:
    """``\\int_{-1}^{1}\\frac{dx}{x}``: the parts diverge to ``-∞`` and ``∞``;
    the oracle finds no value either."""
    problem = r"\int_{-1}^{1}\frac{dx}{x}"
    with pytest.raises(oracle.OracleError):
        _value(problem)
    doc = solve(problem)
    assert doc["answer"]["latex"] == r"\text{diverges}"
    assert doc["steps"][0]["rule_id"] == "int.improper_split"
    last = doc["steps"][-1]
    assert last["rule_id"] == "int.improper_no_value"
    assert last["verification"]["status"] == "passed"
    assert "failed" not in _statuses(doc["steps"])  # type: ignore[arg-type]


def test_divergent_parts_of_an_absolute_value_split() -> None:
    """``\\int_{-1}^{2}\\frac{x}{|x|^3}dx``: splitting at the zero of ``|x|``
    leaves parts that diverge to ``-∞`` and ``∞``, so we never add them as
    numbers; the oracle finds no value either."""
    problem = r"\int_{-1}^{2}\frac{x}{|x|^{3}}\,dx"
    with pytest.raises(oracle.OracleError):
        _value(problem)
    doc = solve(problem)
    assert doc["answer"]["latex"] == r"\text{diverges}"
    assert doc["steps"][0]["rule_id"] == "int.abs_split"
    last = doc["steps"][-1]
    assert last["rule_id"] == "int.improper_no_value"
    assert last["verification"]["status"] == "passed"
    assert "failed" not in _statuses(doc["steps"])  # type: ignore[arg-type]


def test_continuity_certificate_finds_exact_zeros() -> None:
    """Zeros the sampling grid misses: an odd root inside the interval and
    ``\\cos x`` at a bound."""
    root = parse_latex(r"\frac{1}{\sqrt[3]{(x-1)^2}}").expr
    assert not continuous_on((root,), x, Int(0), Int(3))
    tangent = parse_latex(r"\tan x").expr
    half_pi = parse_latex(r"\frac{\pi}{2}").expr
    assert not continuous_on((tangent,), x, Int(0), half_pi)
    assert continuous_on((tangent,), x, Int(0), Int(1))


# -- limits ----------------------------------------------------------------------------------------
LIMITS = [
    (r"1-\frac{1}{t}", INF, None),
    (r"t^2 e^{-t}", INF, None),
    (r"\frac{\ln t}{t}", INF, None),
    (r"\frac{3t^2+1}{t^2-4}", INF, None),
    (r"\frac{\sin t}{t}", INF, None),
    (r"\frac{1}{5}-\frac{e^{-2t}(2\sin t+\cos t)}{5}", INF, None),
    (r"\arctan t", NEG_INF, None),
    (r"\operatorname{erf}(t)", INF, None),
    (r"\ln\left|\ln t\right|", INF, None),
    (r"t\ln t", Int(0), "+"),
    (r"\sqrt{t}\ln t", Int(0), "+"),
    (r"\frac{1}{(t-1)^2}", Int(1), "+"),
    (r"\frac{1}{t-1}", Int(1), "-"),
    (r"-\ln\left|\cos t\right|", parse_latex(r"\frac{\pi}{2}").expr, "-"),
    (r"\arcsin t", Int(1), "-"),
    (r"\frac{t^2-1}{t-1}", Int(1), "+"),
    (r"\sinh t", NEG_INF, None),
    (r"\cosh(2t)e^{-t}", INF, None),
    (r"\arctan(\sinh t)", INF, None),
    (r"\operatorname{erfc}(t)", INF, None),
    (r"\operatorname{Ei}(t)", Int(0), "+"),
    (r"\operatorname{Ei}(t)", NEG_INF, None),
    (r"\operatorname{Ci}(t)", INF, None),
    (r"\operatorname{li}(t)", Int(1), "-"),
    (r"\sqrt{t^2+t}-t", INF, None),  # ∞ - ∞: the conjugate (P3.3)
    (r"\frac{1}{t}-\frac{1}{\sin t}", Int(0), None),  # one fraction, L'Hôpital (P3.5b)
]


@pytest.mark.parametrize(("body", "point", "side"), LIMITS)
def test_limit_steps(body: str, point: Expr, side: str | None) -> None:
    e = parse_latex(body).expr
    goal = Limit(e, t, point, side)
    d = solve_limit(goal, Context(variable=t))
    assert d is not None
    d = verify_derivation(d)
    assert worst_status(d.steps) in (VStatus.PASSED, VStatus.NUMERIC)
    expected = oracle.limit(e, t, point, side)
    assert equivalent(d.result, expected).status in (VStatus.PASSED, VStatus.NUMERIC)


@pytest.mark.parametrize(
    ("body", "point"),
    [
        (r"\sin t", INF),  # it oscillates (P3.6)
    ],
)
def test_limits_that_do_not_exist(body: str, point: Expr) -> None:
    e = parse_latex(body).expr
    with pytest.raises(oracle.NoLimitError):
        oracle.limit(e, t, point, None)
    goal = Limit(e, t, point)
    d = solve_limit(goal, Context(variable=t))
    assert d is not None
    assert d.result == NO_LIMIT
    d = verify_derivation(d)
    assert worst_status(d.steps) in (VStatus.PASSED, VStatus.NUMERIC)


# -- numerical limits -----------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("body", "point", "side"),
    [
        (r"\sqrt{t^2+t}-t", INF, None),
        (r"\left(1+\frac{1}{t}\right)^t", INF, None),
        (r"\operatorname{Si}(t)", INF, None),
        (r"\frac{\sin t}{t}", Int(0), None),
        (r"t\ln t", Int(0), "+"),
        (r"\frac{1}{\ln t}", INF, None),
    ],
)
def test_numerical_limit_agrees_with_the_oracle(body: str, point: Expr, side: str | None) -> None:
    e = parse_latex(body).expr
    expected = oracle.limit(e, t, point, side)
    with mpmath.workdps(50):  # the verifier's precision
        v = mp_value(Limit(e, t, point, side), {})
        w = mp_value(expected, {})
        assert v is not None and w is not None
        assert abs(v - w) <= mpmath.mpf(10) ** -25


@pytest.mark.parametrize(
    ("body", "point", "side"),
    [
        # the terms cancel to t^4/24: at t = 10^{-128}, 512 digits go
        (r"\frac{\cos t-1+\frac{t^2}{2}}{t^4}", Int(0), None),
        (r"\frac{\ln(1+t)-t+\frac{t^2}{2}-\frac{t^3}{3}}{t^4}", Int(0), None),
        (r"\frac{\sin(\tan t)-\tan(\sin t)}{t^7}", Int(0), None),
        # 1 + t^8 rounds to 1, so the numerator is exactly 0 when short of
        # digits
        (r"\frac{(1+t^8)-1}{t^8}", Int(0), None),
        (r"t^2\left(\sqrt{t^4+1}-t^2\right)", INF, None),
        (r"\frac{t^4}{\cos t-1+\frac{t^2}{2}}", Int(0), None),
        # ... and division by that 0 has no value
        (r"\frac{t^8}{(1+t^8)-1}", Int(0), None),
        # exactly 0 at every stage
        (r"t-t", INF, None),
    ],
)
def test_numerical_limit_survives_cancellation(body: str, point: Expr, side: str | None) -> None:
    """Each stage is evaluated with more digits until two evaluations agree.
    One evaluation with 3 extra digits per digit of ``10^{2^k}`` (before
    H5) gave no value for the first two and the last but one, and about 0
    for the four others before ``t - t``."""
    e = parse_latex(body).expr
    expected = oracle.limit(e, t, point, side)
    with mpmath.workdps(50):
        v = mp_value(Limit(e, t, point, side), {})
        w = mp_value(expected, {})
        assert v is not None and w is not None
        assert abs(v - w) <= mpmath.mpf(10) ** -25


@pytest.mark.parametrize(
    ("body", "point", "side", "sign"),
    [
        (r"\ln\ln t", INF, None, 1),
        (r"\ln t", Int(0), "+", -1),
        (r"e^{t}", INF, None, 1),
    ],
)
def test_numerical_limit_tells_divergence(
    body: str, point: Expr, side: str | None, sign: int
) -> None:
    e = parse_latex(body).expr
    assert mp_value(oracle.limit(e, t, point, side), {}) == sign * mpmath.inf
    with mpmath.workdps(50):
        v = mp_value(Limit(e, t, point, side), {})
    assert v == sign * mpmath.inf


@pytest.mark.parametrize(
    ("body", "point", "side"),
    [
        (r"\sin t", INF, None),  # oscillates
        (r"\frac{1}{t}", Int(0), None),  # the two sides disagree
        (r"\frac{1}{\ln\ln t}", INF, None),  # too slow to settle
    ],
)
def test_numerical_limit_refuses(body: str, point: Expr, side: str | None) -> None:
    with mpmath.workdps(50):
        assert mp_value(Limit(parse_latex(body).expr, t, point, side), {}) is None


# -- verifying steps about improper integrals ------------------------------------------------------
def test_definition_of_an_improper_integral_is_checked() -> None:
    f = parse_latex(r"\frac{1}{x}").expr
    whole = Integral(f, x, Int(1), INF)
    assert equivalent(whole, Limit(Integral(f, x, Int(1), t), t, INF)).status is VStatus.PASSED
    # not the definition: another integrand, or the limit point is not the bound
    other = Limit(Integral(Int(1), x, Int(1), t), t, INF)
    assert equivalent(whole, other).status is not VStatus.PASSED
    near_zero = Integral(f, x, Int(0), Int(1))
    wrong_side = Limit(Integral(f, x, t, Int(1)), t, Int(0), "-")
    assert equivalent(near_zero, wrong_side).status is not VStatus.PASSED
    right_side = Limit(Integral(f, x, t, Int(1)), t, Int(0), "+")
    assert equivalent(near_zero, right_side).status is VStatus.PASSED


def test_additivity_and_no_value_are_checked() -> None:
    f = parse_latex(r"\frac{1}{x^2}").expr
    whole = Integral(f, x, Int(-1), Int(1))
    parts = add(Integral(f, x, Int(-1), Int(0)), Integral(f, x, Int(0), Int(1)))
    assert equivalent(whole, parts).status is VStatus.PASSED
    gap = add(Integral(f, x, Int(-1), Int(0)), Integral(f, x, Int(1), Int(2)))
    assert equivalent(whole, gap).status is not VStatus.PASSED
    assert equivalent(add(NEG_INF, INF), DIVERGES).status is VStatus.PASSED
    assert equivalent(add(INF, INF), DIVERGES).status is not VStatus.PASSED


def test_limits_with_different_values_fail() -> None:
    a = Limit(parse_latex(r"2-\frac{1}{t}").expr, t, INF)
    b = Limit(parse_latex(r"1-\frac{1}{t}").expr, t, INF)
    c = Limit(parse_latex(r"\frac{t-1}{t}").expr, t, INF)
    assert equivalent(a, b).status is VStatus.FAILED
    assert equivalent(b, c).status in (VStatus.PASSED, VStatus.NUMERIC)
