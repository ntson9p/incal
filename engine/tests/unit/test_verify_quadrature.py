"""Verifier fixes made for the oracle portfolio (P2.2): edges of the real
domain in the derivative check, quadrature that must agree on two node
sets, ``-∞`` written ``Neg(∞)``, and constant comparisons evaluated once.

Correct values come from the SymPy oracle at test time; wrong ones are
deliberate perturbations.
"""

from __future__ import annotations

import time

import pytest

from incal import oracle
from incal.core.steps import VStatus
from incal.ir.build import INF, add, sym
from incal.ir.nodes import Expr, Int, Integral, Mul, Neg
from incal.parse import parse_latex
from incal.verify import antiderivative, equivalent

x = sym("x")
OK = (VStatus.PASSED, VStatus.NUMERIC)


def p(latex: str) -> Expr:
    return parse_latex(latex).expr


@pytest.mark.parametrize(
    "integrand",
    [r"x^3\sqrt{1-x^2}", r"x\arcsin x", r"\sqrt{1-x^2}"],
)
def test_edges_of_the_real_domain_are_not_failures(integrand: str) -> None:
    # sample points such as x = 1 are real for the integrand, but a
    # two-sided numeric derivative there leaves the real domain
    f = p(integrand)
    v = antiderivative(f, oracle.integrate(f, x), x)
    assert v.status in OK, v.method


def test_edges_do_not_hide_wrong_answers() -> None:
    f = p(r"x^3\sqrt{1-x^2}")
    wrong = Mul((Int(2), oracle.integrate(f, x)))
    assert antiderivative(f, wrong, x).status is VStatus.FAILED


@pytest.mark.parametrize(
    ("integrand", "lo", "hi"),
    [
        (r"\cos(x^2)", "0", r"\infty"),
        (r"\frac{\sin x}{\sqrt{x}}", "0", r"\infty"),
    ],
)
def test_untrustworthy_quadrature_is_unknown_not_failed(integrand: str, lo: str, hi: str) -> None:
    # tanh-sinh returns ~1e37..1e73 with a small error estimate here; the
    # second node set exposes it
    f, a, b = p(integrand), p(lo), p(hi)
    value = oracle.integrate_definite(f, x, a, b)
    assert equivalent(Integral(f, x, a, b), value).status is VStatus.UNKNOWN


def test_quadrature_across_a_pole_is_not_a_value() -> None:
    v = equivalent(Integral(p(r"\tan x"), x, Int(0), p(r"\pi")), Int(0))
    assert v.status is VStatus.UNKNOWN


def test_minus_infinity_as_neg_infinity() -> None:
    f = p(r"e^{-x^2}")
    value = oracle.integrate_definite(f, x, Neg(INF), INF)
    assert equivalent(Integral(f, x, Neg(INF), INF), value).status in OK
    wrong = Integral(f, x, Neg(INF), INF)
    start = time.monotonic()
    assert equivalent(wrong, Int(2)).status is VStatus.FAILED
    assert time.monotonic() - start < 10  # no second quadrature at more digits


def test_bound_variable_of_a_definite_integral_is_not_sampled() -> None:
    f = p(r"\frac{\sin x}{x}")
    v = equivalent(Integral(f, x, Int(1), Int(2)), Integral(f, x, Int(1), Int(2)))
    assert v.status is VStatus.PASSED
    value = oracle.integrate_definite(f, x, Int(1), Int(2))
    start = time.monotonic()
    v = equivalent(Integral(f, x, Int(1), Int(2)), value)
    assert v.status in OK and time.monotonic() - start < 5
    v = equivalent(Integral(f, x, Int(1), Int(2)), Mul((Int(2), value)))
    assert v.status is VStatus.FAILED and " at " not in v.method


@pytest.mark.parametrize(
    "problem",
    [
        # undefined at a single point inside (a node of the quadrature unless
        # it is split there), defined and bounded around it
        r"\int_0^2 \frac{x^2-1}{x-1}\,dx",
        r"\int_{0}^{4}\frac{x-2}{\sqrt{x}-\sqrt{2}}\,dx",
        # an integrable infinite discontinuity
        r"\int_{-1}^{8}\frac{dx}{\sqrt[3]{x}}",
    ],
)
def test_quadrature_splits_where_a_denominator_is_zero(problem: str) -> None:
    goal = p(problem)
    assert isinstance(goal, Integral)
    assert goal.lower is not None and goal.upper is not None
    value = oracle.integrate_definite(goal.expr, goal.var, goal.lower, goal.upper)
    assert equivalent(goal, value).status in OK
    assert equivalent(goal, add(value, Int(1))).status is VStatus.FAILED


@pytest.mark.parametrize(
    "problem",
    [
        r"\int_0^2\frac{dx}{x-1}",
        r"\int_{-1}^{1}\frac{dx}{x}",  # the two halves cancel: still no value
        r"\int_{-1}^{1}\frac{dx}{x^2}",
        r"\int_{-1}^{1}x^{-2}\,dx",
        r"\int_0^3\frac{dx}{(x-1)^2}",
    ],
)
def test_split_at_a_pole_is_still_not_a_value(problem: str) -> None:
    v = equivalent(p(problem), Int(0))
    assert v.status is VStatus.UNKNOWN, v.method
