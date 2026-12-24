"""Limits by Taylor series (Phase 3 P3.5d, docs/06 §3).

Expected values are the oracle's: SymPy's limit (``oracle.limit``) for the
limits, SymPy's series for every coefficient the expansions claim to know,
and SymPy's limit again for each expansion a step shows (the function minus
the terms shown, over the power in its ``O(·)``, must have a finite limit).
"""

from __future__ import annotations

from fractions import Fraction

import pytest
import sympy

from incal import oracle
from incal.core.search import Context
from incal.core.steps import Derivation, VStatus
from incal.ir.nodes import Add, Apply, Eq, Expr, Frac, Int, Limit, Neg, Sym, Tuple
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.schema import StepDoc
from incal.solvers.limit import solve_limit
from incal.solvers.limit.series import (
    MAX_EXPONENT,
    SERIES_COST,
    Expansions,
    Series,
    _int_root,
    series_limit,
)
from incal.solvers.limit.solver import LHOPITAL, SERIES, SERIES_AFTER, _applications
from incal.verify import equivalent
from incal.verify.limits import infinity_sign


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


def _agrees(value: Expr, goal: Limit) -> bool:
    expected = oracle.limit(goal.expr, goal.var, goal.point, goal.side)
    return equivalent(value, expected).status in (VStatus.PASSED, VStatus.NUMERIC)


# -- the method in the pipeline ---------------------------------------------------------------
SERIES_CASES = [
    # L'Hôpital's rule would be needed twice or more
    r"\lim_{x\to 0}\frac{\tan x-\sin x}{x^3}",
    r"\lim_{x\to 0}\frac{e^{x}-e^{\sin x}}{x^3}",
    r"\lim_{x\to 0}\frac{\sqrt{1+2x}-1-x}{x^{2}}",
    r"\lim_{x\to 0}\frac{\ln(1+x)-\sin x}{x^2}",
    r"\lim_{x\to 0}\frac{\operatorname{arsinh} x-x}{x^3}",
    # nothing else finds them
    r"\lim_{x\to 0}\frac{\cos x-1+\frac{x^2}{2}}{x^4}",
    r"\lim_{x\to 0}\frac{x-\sin x}{x\left(1-\cos x\right)}",
    r"\lim_{x\to 0}\left(\frac{1}{x^2}-\frac{1}{x\sin x}\right)",
    r"\lim_{x\to 0}\left(\frac{1}{\sin^2 x}-\frac{1}{x^2}\right)",
    r"\lim_{x\to 0}\left(\frac{1}{x}-\frac{1}{\ln(1+x)}\right)",
    r"\lim_{x\to 0}\frac{\csc x-\cot x}{x}",
    r"\lim_{x\to 0}\frac{\sin x}{x+\tan x}",
    # at infinity, in powers of 1/x
    r"\lim_{x\to\infty}x^{2}\left(1-x\sin\frac{1}{x}\right)",
    r"\lim_{x\to\infty}\left(\sqrt[3]{x^3+x^2}-x\right)",
    # the limit in the exponent of an indeterminate power
    r"\lim_{x\to 0}\left(\frac{\sin x}{x}\right)^{1/x^2}",
]


@pytest.mark.parametrize("latex", SERIES_CASES)
def test_series_limits_give_verified_steps(latex: str) -> None:
    doc = solve(latex)
    assert doc["status"] == "full_steps", doc["verification"]
    assert SERIES in _rules(doc["steps"])
    statuses = _statuses(doc["steps"])
    assert VStatus.FAILED.value not in statuses
    # every step is checked, numerically at least: \frac{\cos x-1+x^2/2}{x^4}
    # needs 512 extra digits at x = 10^{-128} (H5)
    assert VStatus.UNKNOWN.value not in statuses
    assert doc["answer"] is not None
    assert _agrees(parse_latex(doc["answer"]["latex"]).expr, _limit(latex))


VALUE_CASES = [
    *SERIES_CASES[:-1],
    # one L'Hôpital step (and a simplification or a standard limit) do it
    # in the pipeline, or taking out the highest powers
    r"\lim_{x\to\infty}\frac{\sqrt[3]{x^3+2x}}{x+1}",
    r"\lim_{x\to 1}\frac{\ln x-x+1}{(x-1)^2}",
    r"\lim_{x\to 0}\frac{\tanh x-x}{x^3}",
    r"\lim_{x\to 0}\frac{\sin x}{x^3}",
    r"\lim_{x\to 0}\frac{x^2}{\sin^2 x-x^2}",
    r"\lim_{x\to 0^+}\frac{\sin x-x}{x^4}",
    r"\lim_{x\to 0^-}\frac{\sin x-x}{x^4}",
    r"\lim_{x\to 0^+}\frac{\sqrt{x^2+x^4}}{x}",
    r"\lim_{x\to 0}\frac{\sqrt[3]{x^3+x^4}}{x}",
    r"\lim_{x\to 0}\frac{\sqrt[3]{x^3-8}+2}{x^3}",
    r"\lim_{x\to 0}\frac{\sqrt{x^4+x^6}}{x^2}",
    r"\lim_{x\to -\infty}\left(x+\sqrt{x^2+x}\right)",
    r"\lim_{x\to\infty}\left(x-\sqrt{x^2+x}\right)",
    r"\lim_{x\to -\infty}x^3\left(\sin\frac{1}{x}-\frac{1}{x}\right)",
    r"\lim_{x\to 0}\left(\cot x-\frac{1}{x}\right)",
    r"\lim_{x\to 0}\frac{\sec x-1}{x^2}",
    r"\lim_{x\to 0}\frac{\operatorname{artanh} x-x}{x^3}",
    r"\lim_{x\to 0}\frac{\arcsin x-x}{x^3}",
    r"\lim_{x\to 0}\frac{\arctan x-x}{x^3}",
    r"\lim_{x\to 0}\frac{\ln(\cos x)}{x^2}",
    r"\lim_{x\to 0}\frac{\tan(\tan x)-\sin(\sin x)}{\tan x-\sin x}",
    r"\lim_{x\to 0}\frac{\cosh x-1-\frac{x^2}{2}}{x^4}",
    r"\lim_{x\to 0}\frac{\operatorname{sech} x-1}{x^2}",
    r"\lim_{x\to 2}\frac{\sin(x-2)}{x^2-4}",
    r"\lim_{x\to 0}\frac{\sqrt{x^4}}{x^2}",
    r"\lim_{x\to 0}\frac{(8+x)^{\frac{1}{3}}-2}{x}",
]


@pytest.mark.parametrize("latex", VALUE_CASES)
def test_series_values_agree_with_the_oracle(latex: str) -> None:
    goal = _limit(latex)
    d = series_limit(goal)
    assert d is not None
    assert d.cost == SERIES_COST
    assert [s.rule_id for s in d.steps] == [SERIES]
    assert _agrees(d.result, goal)


@pytest.mark.parametrize(
    "latex",
    [
        r"\lim_{x\to 0}\frac{\coth x-\frac{1}{x}}{x}",
        r"\lim_{x\to 0}\frac{x\operatorname{csch} x-1}{x^2}",
    ],
)
def test_series_values_where_sympys_limit_is_wrong(latex: str) -> None:
    # SymPy 1.14's limit answers -∞ for both (its series, Giac and mpmath at
    # 60 digits agree on 1/3 and -1/6), so the oracle here is SymPy's series:
    # its constant term, with no negative power before it
    goal = _limit(latex)
    d = series_limit(goal)
    assert d is not None
    x = oracle.to_sympy(goal.var)
    expansion = sympy.series(oracle.to_sympy(goal.expr), x, 0, 2).removeO()
    terms = sympy.Add.make_args(expansion)
    assert all(not term.has(x) or sympy.degree(term, x) > 0 for term in terms)
    expected = oracle.from_sympy(expansion.subs(x, 0))
    assert equivalent(d.result, expected).status is VStatus.PASSED
    doc = solve(latex)
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None
    assert equivalent(parse_latex(doc["answer"]["latex"]).expr, expected).status is VStatus.PASSED


@pytest.mark.parametrize(
    "latex",
    [
        # the one-sided limits differ: ∞ and -∞, or |x|/x
        r"\lim_{x\to 0}\frac{\sin x}{x^2}",
        r"\lim_{x\to 0}\frac{\sqrt{x^2+x^4}}{x}",
        # an irrational point or coefficient
        r"\lim_{x\to\pi}\frac{\sin x}{x-\pi}",
        r"\lim_{x\to 0}\frac{e^{x+1}-e}{x}",
        r"\lim_{x\to 1}\frac{\sin x-\sin 1}{x-1}",
        r"\lim_{x\to 0}\frac{\ln(2+x)-\ln 2}{x}",
        # a fractional power of x, an absolute value, a variable exponent
        r"\lim_{x\to 0^+}\frac{\sin x}{\sqrt{x}}",
        r"\lim_{x\to 0}\frac{|x|}{\sin x}",
        r"\lim_{x\to 0^+}x^{x}",
        # a parameter; a function of a quantity that grows
        r"\lim_{x\to 0}\frac{\sin(ax)}{x}",
        r"\lim_{x\to\infty}\frac{\sin x}{x}",
        r"\lim_{x\to\infty}\frac{e^{x}}{x}",
        r"\lim_{x\to 0^+}x\ln x",
        # nothing to expand: the algebraic methods' work
        r"\lim_{x\to 0}\frac{x^2-x}{x}",
        r"\lim_{x\to 0}\frac{(1+x)^{64}-1}{x}",
        # an exponent too large to expand
        r"\lim_{x\to 0}\frac{(2+x)^{1000}\sin x}{x}",
    ],
)
def test_series_refuses(latex: str) -> None:
    assert series_limit(_limit(latex)) is None


# -- which method wins ------------------------------------------------------------------------
def _solved(latex: str) -> Derivation:
    goal = _limit(latex)
    d = solve_limit(goal, Context(variable=goal.var))
    assert d is not None
    assert _agrees(d.result, goal)
    return d


@pytest.mark.parametrize(
    "latex",
    [
        r"\lim_{x\to 0}\frac{e^x-e^{-x}}{x}",
        r"\lim_{x\to 0}\frac{\sin x-x}{x^3}",
        r"\lim_{x\to 0}\left(e^{x}+x\right)^{1/x}",
        r"\lim_{x\to 0}\frac{1-\cos x\cos 2x}{x^2}",
    ],
)
def test_one_lhopital_step_is_kept(latex: str) -> None:
    d = _solved(latex)
    assert _applications(d.steps, SERIES) == 0
    assert 0 < _applications(d.steps, LHOPITAL) < SERIES_AFTER


@pytest.mark.parametrize(
    "latex", [r"\lim_{x\to 0}\frac{\sin x}{x}", r"\lim_{x\to 0}(1+\tan 2x)^{\cot x}"]
)
def test_standard_limits_are_kept(latex: str) -> None:
    d = _solved(latex)
    assert _applications(d.steps, SERIES) == 0
    assert _applications(d.steps, LHOPITAL) == 0


def test_series_replace_lhopital_twice() -> None:
    latex = r"\lim_{x\to 0}\frac{\sqrt{1+2x}-1-x}{x^{2}}"
    d = _solved(latex)
    assert [s.rule_id for s in d.steps] == [SERIES]


def test_series_are_taken_at_the_top_rather_than_after_rewrites() -> None:
    # the common denominator and a standard form would lead to the same series
    d = _solved(r"\lim_{x\to 0}\left(\frac{1}{x}-\frac{1}{\tan x}\right)")
    assert [s.rule_id for s in d.steps] == [SERIES]


# -- the expansions shown ---------------------------------------------------------------------
def _without_o(e: Expr) -> tuple[Expr, Expr | None]:
    """The terms of a printed expansion, and the power in its ``O(·)``."""
    terms = e.terms if isinstance(e, Add) else (e,)
    last = terms[-1]
    if isinstance(last, Apply) and last.fn == "O":
        rest = terms[:-1]
        shown: Expr = rest[0] if len(rest) == 1 else Add(rest)
        return shown, last.args[0]
    return e, None


def _check_expansion(f: Expr, printed: Expr, goal: Limit) -> None:
    shown, order = _without_o(printed)
    if order is None:
        assert equivalent(f, shown).status in (VStatus.PASSED, VStatus.NUMERIC)
        return
    rest = Frac(Add((f, Neg(shown))), order)
    value = oracle.limit(rest, goal.var, goal.point, goal.side)
    assert value.free_symbols() == () and not infinity_sign(value), (f, printed, value)


EXPANSION_CASES = [
    r"\lim_{x\to 0}\frac{\tan(\tan x)-\sin(\sin x)}{\tan x-\sin x}",
    r"\lim_{x\to 0}\frac{\csc x-\cot x}{x}",
    r"\lim_{x\to -\infty}\left(x+\sqrt{x^2+x}\right)",
    r"\lim_{x\to -\infty}x^3\left(\sin\frac{1}{x}-\frac{1}{x}\right)",
    r"\lim_{x\to\infty}\frac{\sqrt[3]{x^3+2x}}{x+1}",
    r"\lim_{x\to 1}\frac{\ln x-x+1}{(x-1)^2}",
    r"\lim_{x\to 0}\frac{\ln(\cos x)}{x^2}",
    r"\lim_{x\to 0}\frac{\sqrt[3]{x^3-8}+2}{x^3}",
    r"\lim_{x\to 0^+}\frac{\sqrt{x^2+x^4}}{x}",
]


@pytest.mark.parametrize("latex", EXPANSION_CASES)
def test_the_expansions_shown_hold(latex: str) -> None:
    goal = _limit(latex)
    d = series_limit(goal)
    assert d is not None
    explanation = d.steps[0].explanation
    assert explanation is not None
    params = dict(explanation.params)
    known = params["known"]
    for eq in known.items if isinstance(known, Tuple) else (known,):
        assert isinstance(eq, Eq)
        _check_expansion(eq.lhs, eq.rhs, goal)
    if "expansion" in params:
        eq = params["expansion"]
        assert isinstance(eq, Eq) and eq.lhs == goal.expr
        _check_expansion(eq.lhs, eq.rhs, goal)
    else:
        assert isinstance(goal.expr, Frac)
        _check_expansion(goal.expr.num, params["top"], goal)
        _check_expansion(goal.expr.den, params["bottom"], goal)


# -- the series against SymPy's ---------------------------------------------------------------
SERIES_EXPRESSIONS = [
    (r"\sin x", "0", None),
    (r"\cos x", "0", None),
    (r"\tan x", "0", None),
    (r"\cot x", "0", None),
    (r"\sec x", "0", None),
    (r"\csc x", "0", None),
    (r"\sinh x", "0", None),
    (r"\cosh x", "0", None),
    (r"\tanh x", "0", None),
    (r"\coth x", "0", None),
    (r"\operatorname{sech} x", "0", None),
    (r"\operatorname{csch} x", "0", None),
    (r"\arctan x", "0", None),
    (r"\arcsin x", "0", None),
    (r"\operatorname{artanh} x", "0", None),
    (r"\operatorname{arsinh} x", "0", None),
    (r"e^{x}", "0", None),
    (r"\ln(1+x)", "0", None),
    (r"\sqrt{1+x}", "0", None),
    (r"(1+x)^{-\frac{1}{3}}", "0", None),
    (r"\sqrt{9-x}", "0", None),
    (r"e^{\sin x}", "0", None),
    (r"\ln(\cos x)", "0", None),
    (r"\tan(\tan x)", "0", None),
    (r"\frac{1}{x^2}-\frac{1}{x\sin x}", "0", None),
    (r"\frac{x^3}{1+x+x^2}", "0", None),
    (r"\sqrt{x^2+x^4}", "0", "+"),
    (r"\sqrt{x^4+x^6}", "0", None),
    (r"\ln x", "1", None),
    (r"\sin(x-2)", "2", None),
    (r"\frac{1}{x-3}+\sqrt{x-2}", "3", None),
    (r"x\sin\frac{1}{x}", r"\infty", None),
    (r"e^{\frac{1}{x}}", r"\infty", None),
    (r"\sqrt{x^2+x}", r"\infty", None),
    (r"\sqrt{x^2+x}", r"-\infty", None),
    (r"x^3\left(\sin\frac{1}{x}-\frac{1}{x}\right)", r"-\infty", None),
    (r"\sqrt[3]{x^3+2x}", r"\infty", None),
]


def _sympy_coefficients(e: Expr, t: Sym, point: Expr, low: int, high: int) -> list[Fraction]:
    """The coefficients of ``u^low … u^{high-1}`` of SymPy's series of ``e``
    in ``u = t - point`` (``u = 1/|t|`` at ``±∞``)."""
    x, u = oracle.to_sympy(t), sympy.Symbol("u", positive=True)
    sign = infinity_sign(point)
    if sign:
        f = oracle.to_sympy(e).subs(x, sign / u)
    else:
        f = oracle.to_sympy(e).subs(x, oracle.to_sympy(point) + u)
    shifted = sympy.expand(sympy.series(f, u, 0, high).removeO() * u**-low)
    out = []
    for k in range(low, high):
        c = shifted.coeff(u, k - low)
        assert c.is_Rational, (e, k, c)
        out.append(Fraction(int(c.p), int(c.q)))
    return out


@pytest.mark.parametrize(("latex", "point", "side"), SERIES_EXPRESSIONS)
def test_series_coefficients_are_sympys(latex: str, point: str, side: str | None) -> None:
    t = Sym("x")
    e, p = parse_latex(latex).expr, parse_latex(point).expr
    s = Expansions(t, p, side, 10).expand(e)
    assert s.known
    assert s.o - s.v >= 3  # enough terms to be worth checking
    expected = _sympy_coefficients(e, t, p, s.v, min(s.o, s.v + 10))
    assert [s.coef(k) for k in range(s.v, s.v + len(expected))] == expected


def test_series_keeps_exact_polynomials_exact() -> None:
    x = Sym("x")
    s = Expansions(x, Int(0), None, 6).expand(parse_latex("x^4+2x^5").expr)
    assert s == Series(4, (Fraction(1), Fraction(2)), 10**9)
    inverse = Expansions(x, Int(0), None, 6).expand(parse_latex(r"\frac{1}{3x^2}").expr)
    assert inverse == Series(-2, (Fraction(1, 3),), 10**9)


def test_series_make_cuts_long_polynomials_at_the_precision() -> None:
    s = Series.make(0, [Fraction(1)] * 9, 10**9, 6)
    assert s == Series(0, (Fraction(1),) * 6, 6)
    assert Series.make(2, [Fraction(0), Fraction(0)], 5, 6) == Series(5, (), 5)


def test_integer_roots_are_exact_for_large_numbers() -> None:
    assert _int_root(10**400, 2) == 10**200
    assert _int_root(10**400 + 1, 2) is None
    assert _int_root(3**300, 3) == 3**100
    assert _int_root(2**MAX_EXPONENT, MAX_EXPONENT) == 2
    assert [_int_root(n, 2) for n in (0, 1, 2, 4, 15, 16)] == [0, 1, None, 2, None, 4]
