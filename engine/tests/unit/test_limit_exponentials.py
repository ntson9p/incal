"""Exponentials with other bases (Phase 3 P3.5c, docs/06 §3).

Values are the oracle's (SymPy's limit, ``oracle.limit``, computed at test
time); comparisons of exponential rates are checked against mpmath.
"""

from __future__ import annotations

from fractions import Fraction

import mpmath
import pytest

from incal import oracle
from incal.core.steps import VStatus
from incal.ir.nodes import Limit
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.latex import to_latex
from incal.present.schema import StepDoc
from incal.solvers.limit.analysis import Approach, Rate, analyze
from incal.solvers.limit.exponentials import divide_dominant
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
    # the growth hierarchy with other bases
    (r"\lim_{x\to\infty}\frac{2^{x}}{x^{10}}", ["lim.growth_exp"]),
    (r"\lim_{n\to\infty}\frac{2^{n}}{3^{n}+1}", ["lim.growth_exp"]),
    # divided by the dominant exponential
    (r"\lim_{x\to\infty}\frac{3^{x}+2^{x}}{3^{x}-2^{x}}", ["lim.divide_dominant"]),
    (r"\lim_{x\to\infty}\frac{4^{x}+5}{2^{2x+1}}", ["lim.divide_terms_exp"]),
    (r"\lim_{x\to\infty}\frac{e^{x}+x}{e^{x}-x^2}", ["lim.divide_dominant"]),
    (r"\lim_{n\to\infty}\frac{3^{n}+2^{n}}{3^{n+1}}", ["lim.divide_terms_exp"]),
    (r"\lim_{n\to\infty}\frac{4^{n}-1}{2^{2n}+n}", ["lim.divide_dominant"]),
    (r"\lim_{x\to -\infty}\frac{2^{-x}+1}{2^{-x}-x}", ["lim.divide_dominant"]),
    (r"\lim_{x\to\infty}\frac{e^{x+1}+x}{e^{x}+1}", ["lim.divide_dominant"]),
    # constants in the denominator, fractional exponents, e and \exp
    (r"\lim_{x\to\infty}\frac{3^{x}+2^{x}}{3^{x}+1}", ["lim.divide_dominant"]),
    (r"\lim_{x\to\infty}\frac{2^{x}+2^{x/2}}{2^{x}+1}", ["lim.divide_dominant"]),
    (r"\lim_{x\to\infty}\frac{2^{x+1/2}+1}{2^{x}+1}", ["lim.divide_dominant"]),
    (r"\lim_{x\to\infty}\frac{e^{x+2}+1}{e^{x}+1}", ["lim.divide_dominant"]),
    (r"\lim_{x\to\infty}\frac{\exp(2x)+x}{\exp(2x)+1}", ["lim.divide_dominant"]),
    # after L'Hôpital's rule
    (r"\lim_{x\to\infty}\left(2^x+3^x\right)^{1/x}", ["lim.lhopital", "lim.divide_dominant"]),
]


@pytest.mark.parametrize(("latex", "rules"), CASES)
def test_exponentials_give_verified_steps(latex: str, rules: list[str]) -> None:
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


def test_quotients_of_exponentials_become_one_power() -> None:
    d = divide_dominant(_limit(r"\lim_{x\to\infty}\frac{3^{x}+2^{x}}{3^{x}-2^{x}}"))
    assert d is not None
    assert to_latex(d.result) == (
        r"\lim_{x\to \infty} \frac{1 + \left(\frac{2}{3}\right)^{x}}"
        r"{1 - \left(\frac{2}{3}\right)^{x}}"
    )


def test_one_exponential_in_the_denominator_divides_each_term() -> None:
    goal = _limit(r"\lim_{x\to\infty}\frac{4^{x}+5}{2^{2x+1}}")
    d = divide_dominant(goal)
    assert d is not None
    assert [s.rule_id for s in d.steps] == ["lim.divide_terms_exp"]
    assert to_latex(d.result) == (
        r"\lim_{x\to \infty} \left(\frac{1}{2} + \frac{5}{2 \cdot 4^{x}}\right)"
    )


@pytest.mark.parametrize(
    "latex",
    [
        # a polynomial leads: the highest power is the other method's
        r"\lim_{x\to\infty}\frac{x^2+2^{-x}}{x^2+1}",
        # the numerator has a finite limit
        r"\lim_{x\to\infty}\frac{\arctan x}{3^{x}+1}",
        # two terms grow alike in the denominator
        r"\lim_{x\to\infty}\frac{4^{x}}{4^{x}+2^{2x}}",
        # not at infinity
        r"\lim_{x\to 0}\frac{3^{x}-2^{x}}{x}",
        # the fastest term is not an exponential alone
        r"\lim_{x\to\infty}\frac{2^{x}}{x2^{x}+1}",
        # an exponential inside another function
        r"\lim_{x\to\infty}\frac{\ln(2^{x}+1)+3^{x}}{3^{x}+1}",
    ],
)
def test_divide_dominant_needs_one_fastest_exponential(latex: str) -> None:
    assert divide_dominant(_limit(latex)) is None


# -- exponential rates -------------------------------------------------------------------------
def _numeric(r: Rate) -> mpmath.mpf:
    with mpmath.workdps(50):
        v = mpmath.mpf(r.q.numerator) / r.q.denominator
        for p, k in r.logs:
            v += mpmath.mpf(k.numerator) / k.denominator * mpmath.log(p)
        return v


def _log(a: Fraction) -> Rate:
    r = Rate.log(a)
    assert r is not None
    return r


RATES = [
    _log(Fraction(3)),
    _log(Fraction(2)) * 2,
    _log(Fraction(4)),
    Rate.of(1),
    _log(Fraction(2, 3)),
    _log(Fraction(6)) + -_log(Fraction(2)),
    Rate.of(Fraction(11, 10)),
]


@pytest.mark.parametrize("a", range(len(RATES)))
@pytest.mark.parametrize("b", range(len(RATES)))
def test_rates_compare_as_their_values(a: int, b: int) -> None:
    x, y = RATES[a], RATES[b]
    gap = _numeric(x) - _numeric(y)
    if abs(gap) < mpmath.mpf(10) ** -40:
        assert x == y
    else:
        assert x != y
        assert (x < y) == (gap < 0)
        assert (x > y) == (gap > 0)


def test_a_rate_is_zero_only_when_every_coefficient_is() -> None:
    zero = _log(Fraction(6)) + -_log(Fraction(2)) + -_log(Fraction(3))
    assert abs(_numeric(zero)) < mpmath.mpf(10) ** -40
    assert not zero
    assert zero.sign() == 0
    other = _log(Fraction(3)) + -Rate.of(1)  # ln 3 - 1
    assert abs(_numeric(other)) > mpmath.mpf(10) ** -3
    assert other
    assert other.sign() == (1 if _numeric(other) > 0 else -1)


def test_an_exponential_with_another_base_has_an_order() -> None:
    goal = _limit(r"\lim_{x\to\infty}3^{x}")
    fact = analyze(goal.expr, Approach(goal.var, goal.point, 1))
    assert fact is not None and fact.order is not None
    with mpmath.workdps(50):
        assert abs(_numeric(fact.order.a) - mpmath.log(3)) < mpmath.mpf(10) ** -40
