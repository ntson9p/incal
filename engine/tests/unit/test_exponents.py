r"""Series with a letter in an exponent, ``\sum \frac{1}{n^p}`` (P5.4): the
certificate of :mod:`incal.verify.exponents` accepts the numbers of the
textbook (Stewart, *Calculus*, 11.3 and 11.5) and refuses others."""

from __future__ import annotations

import pytest

from incal.core.steps import VStatus
from incal.ir.nodes import REALS, Claim, Expr, In, Int, Limit, Sum, Sym
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.exponents import (
    check_comparison,
    check_exponents,
    exponent_region,
    read_size,
)

P = Sym("p")


def series(latex: str) -> Sum:
    found = parse_latex(latex).expr
    assert isinstance(found, Sum)
    return found


def claim(text: str) -> Expr:
    if text == "all":
        return Claim("converges_everywhere", (P,))
    if text == "none":
        return Claim("diverges", ())
    return Claim("converges_for", (parse_latex(text).expr,))


@pytest.mark.parametrize(
    ("latex", "right", "wrong"),
    [
        (r"\sum_{n=1}^{\infty} \frac{1}{n^p}", "p > 1", ["p \\ge 1", "p > 0", "p < 1", "all"]),
        (r"\sum_{n=1}^{\infty} \frac{1}{n^{2p+1}}", "p > 0", ["2p > 1", "p \\ge 0", "none"]),
        (r"\sum_{n=2}^{\infty} \frac{1}{n(\ln n)^p}", "p > 1", ["p \\ge 1", "p > 0", "all"]),
        (r"\sum_{n=1}^{\infty} n(1+n^2)^p", "p < -1", ["p \\le -1", "p < 0", "p > -1"]),
        (r"\sum_{n=1}^{\infty} \frac{\ln n}{n^p}", "p > 1", ["p \\ge 1", "p > 2", "p > 0.99"]),
        (r"\sum_{n=2}^{\infty} \frac{1}{n^p(\ln n)^2}", "p \\ge 1", ["p > 1", "p \\ge 2"]),
        (r"\sum_{n=1}^{\infty} \frac{(-1)^n}{n^p}", "p > 0", ["p > 1", "p \\ge 0", "all"]),
        (r"\sum_{n=2}^{\infty} \frac{(-1)^n(\ln n)^p}{n}", "all", ["p > 0", "p < 0", "none"]),
        (r"\sum_{n=1}^{\infty} \frac{n^p}{2^n}", "all", ["p > 0", "none"]),
        (r"\sum_{n=1}^{\infty} \frac{2^n}{n^p}", "none", ["all", "p > 100"]),
        (r"\sum_{n=2}^{\infty} \frac{(\ln n)^p}{\sqrt{n}}", "none", ["p < -100", "all"]),
    ],
)
def test_only_the_right_numbers_are_accepted(latex: str, right: str, wrong: list[str]) -> None:
    goal = series(latex)
    good = check_exponents(goal, claim(right), P)
    assert good.status is VStatus.PASSED, good.method
    for text in wrong:
        found = check_exponents(goal, claim(text), P)
        assert found.status is VStatus.FAILED, (text, found.method)


def test_the_numbers_as_a_statement() -> None:
    assert exponent_region(series(r"\sum_{n=1}^{\infty} \frac{n^p}{n!}"), P) == In(P, REALS)
    assert exponent_region(series(r"\sum_{n=1}^{\infty} \frac{2^n}{n^p}"), P) is None


@pytest.mark.parametrize(
    ("quotient", "right", "wrong"),
    [
        (r"\frac{n(1+n^2)^p}{n^{2p+1}}", "1", "2"),
        (r"\frac{(3n+1)^p}{n^p}", "3^p", "3"),
        (r"\frac{(\sqrt{n+1}-\sqrt{n})^p}{n^{-p/2}}", "2^{-p}", "2^p"),
    ],
)
def test_the_comparison_has_the_right_limit(quotient: str, right: str, wrong: str) -> None:
    n = series(r"\sum_{n=1}^{\infty} n").var
    a = series(rf"\sum_{{n=1}}^{{\infty}} {quotient}").expr
    limit = Limit(a, n, parse_latex(r"\sum_{n=1}^{\infty} n").expr.upper)  # type: ignore[attr-defined]
    shown = (VStatus.PASSED, VStatus.NUMERIC)
    assert check_comparison(limit, parse_latex(right).expr, P).status in shown
    assert check_comparison(limit, parse_latex(wrong).expr, P).status is VStatus.FAILED


def test_a_quotient_that_does_not_tend_to_a_number() -> None:
    goal = series(r"\sum_{n=1}^{\infty} \frac{(1+n^2)^p}{n^p}")
    limit = Limit(goal.expr, goal.var, goal.upper)
    assert check_comparison(limit, Int(1), P).status is VStatus.FAILED


@pytest.mark.parametrize(
    "latex",
    [
        r"\sum_{n=2}^{\infty} \frac{1}{n^p - 1}",
        r"\sum_{n=1}^{\infty} \frac{1}{n^{p^2}}",
        r"\sum_{n=1}^{\infty} \frac{1}{n^{pn}}",
        r"\sum_{n=1}^{\infty} \frac{1}{(n+p)^2}",
        r"\sum_{n=1}^{\infty} (\sin n)^p",
        r"\sum_{n=1}^{\infty} (-n)^p",
    ],
)
def test_other_forms_are_not_read(latex: str) -> None:
    goal = series(latex)
    with pytest.raises((UndecidedError, UnsupportedError)):
        read_size(goal.expr, goal.var, P)
    assert check_exponents(goal, claim("p > 1"), P).status is VStatus.UNKNOWN


@pytest.mark.parametrize(
    ("latex", "answer"),
    [
        (r"\sum_{n=1}^{\infty} \frac{1}{n^x}", r"\text{converges for } x > 1"),
        (r"\sum_{n=1}^{\infty} n^{-s}", r"\text{converges for } s > 1"),
        (r"\sum_{n=2}^{\infty} \frac{1}{n^p(\ln n)^2}", r"\text{converges for } p \ge 1"),
        (r"\sum_{n=1}^{\infty} \frac{2^n}{n^p}", r"\text{diverges}"),
        (r"\sum_{n=1}^{\infty} \frac{1}{n^p\ln(n+1)}", r"\text{converges for } p > 1"),
        (r"\sum_{n=0}^{\infty} \frac{1}{(n+2)^p(\ln(n+2))^2}", r"\text{converges for } p \ge 1"),
    ],
)
def test_the_answer_is_the_same_for_both_tasks(latex: str, answer: str) -> None:
    for task in ("auto", "convergence"):
        doc = solve(latex, task=task)
        assert doc["status"] == "full_steps"
        assert doc["answer"] is not None
        assert doc["answer"]["latex"] == answer


@pytest.mark.parametrize(
    ("latex", "key"),
    [
        (r"\sum_{n=1}^{\infty} \frac{1}{n(\ln n)^p}", "series-letters-unknown"),
        (r"\sum_{n=1}^{\infty} \frac{(\ln n)^p}{n^2}", "series-letters-unknown"),
        (r"\sum_{n=0}^{\infty} \frac{n^p}{2^n}", "series-letters-unknown"),
        (r"\sum_{n=2}^{\infty} \frac{1}{n^p - 1}", "series-letters-unknown"),
        (r"\sum_{n=1}^{\infty} \frac{1}{(n+p)^2}", "series-letters-unknown"),
        (r"\sum_{n=1}^{\infty} \frac{x^n}{n^p}", "series-letters-unknown"),
    ],
)
def test_refusals(latex: str, key: str) -> None:
    doc = solve(latex)
    assert doc["status"] == "unsolved"
    assert doc["error_key"] == key
