r"""The check that an infinite sum or product has a value (ADR-0019 §6, work
package P5.3): right equalities pass, wrong ones never do."""

from __future__ import annotations

from dataclasses import replace

import pytest

from incal.core.rules import Context
from incal.core.steps import VStatus
from incal.ir.nodes import Claim, Product, Sum
from incal.parse import parse_latex
from incal.solvers.series.products import solve_product
from incal.verify.check import equivalent
from incal.verify.convergence import Verdict
from incal.verify.series_tests import check_claim, verify_series
from incal.verify.series_values import (
    exact_series,
    product_verdict,
    value_of,
    vanishes,
    zero_product,
)


def status(a: str, b: str) -> VStatus:
    return equivalent(parse_latex(a).expr, parse_latex(b).expr).status


PROVEN = [
    # the exact value of a polynomial times a power
    (r"\sum_{n=0}^{\infty} \frac{1}{2^n}", "2"),
    (r"\sum_{n=1}^{\infty} \frac{n^2}{3^n}", r"\frac{3}{2}"),
    (r"\sum_{n=0}^{\infty} \frac{(-1)^n}{4^{n+1}}", r"\frac{1}{5}"),
    (r"\sum_{n=1}^{\infty} \frac{1+2^n}{3^n}", r"\frac{5}{2}"),
    # term by term
    (
        r"\sum_{n=1}^{\infty} \left(\frac{1}{n^2} - \frac{3}{n^4}\right)",
        r"\sum_{n=1}^{\infty} \frac{1}{n^2} - 3\sum_{n=1}^{\infty} \frac{1}{n^4}",
    ),
    (r"\sum_{n=3}^{\infty} \frac{1}{(n-2)^2}", r"\sum_{n=1}^{\infty} \frac{1}{n^2}"),
    (r"\sum_{n=1}^{\infty} \frac{1}{n^3}", r"1 + \frac{1}{8} + \sum_{n=3}^{\infty} \frac{1}{n^3}"),
    # the definition
    (r"\sum_{n=1}^{\infty} \frac{1}{n^3}", r"\lim_{N \to \infty} \sum_{n=1}^{N} \frac{1}{n^3}"),
    # products with the value 0
    (r"\prod_{n=1}^{\infty} \frac{1}{2}", "0"),
    (r"\prod_{n=2}^{\infty} \left(1-\frac{1}{n}\right)", "0"),
    (r"\prod_{n=1}^{\infty} \left(1-\frac{9}{n^2}\right)", "0"),
]

ENCLOSED = [
    (r"\sum_{n=1}^{\infty} \frac{1}{n^2}", r"\frac{\pi^2}{6}"),
    (r"\sum_{n=0}^{\infty} \frac{1}{n!}", "e"),
    (r"\sum_{n=1}^{\infty} \frac{(-1)^{n+1}}{n}", r"\ln 2"),
    (r"2 + \sum_{n=1}^{\infty} \frac{1}{n(n+1)}", "3"),
    (r"\prod_{n=2}^{\infty} \left(1-\frac{1}{n^2}\right)", r"\frac{1}{2}"),
    (r"\prod_{n=1}^{\infty} e^{1/n^2}", r"e^{\pi^2/6}"),
    # an integral on the other side
    (r"\sum_{n=0}^{\infty} \frac{(-1)^n}{3n+1}", r"\int_0^1 \frac{1}{1+t^3} dt"),
    # a series in front of a series
    (
        r"\sum_{n=1}^{\infty} \left(\frac{1}{n^2} \sum_{k=1}^{\infty} \frac{1}{k^2}\right)",
        r"\frac{\pi^4}{36}",
    ),
]

WRONG = [
    (r"\sum_{n=0}^{\infty} \frac{1}{2^n}", "1"),
    (r"\sum_{n=1}^{\infty} \frac{1}{n^2}", "1.6449340668482264"),
    (r"\sum_{n=1}^{\infty} \frac{1}{n^2}", r"\sum_{n=2}^{\infty} \frac{1}{n^2}"),
    (r"\sum_{n=1}^{\infty} \frac{(-1)^n}{n}", r"\ln 2"),
    (r"\prod_{n=2}^{\infty} \left(1-\frac{1}{n^2}\right)", "0"),
    (r"\prod_{n=1}^{\infty} \left(1+\frac{1}{n^3}\right)", "2.42818979"),
    # series without a value: "= -1/12" and rearranged ones
    (r"\sum_{n=1}^{\infty} n", r"-\frac{1}{12}"),
    (r"\sum_{n=0}^{\infty} (-1)^n", r"\frac{1}{2}"),
    (r"\sum_{n=0}^{\infty} 2^n", "-1"),
    (r"\prod_{n=1}^{\infty} \left(1+\frac{1}{n}\right)", "0"),
    (r"\prod_{n=1}^{\infty} \left(1+\frac{1}{n^2}\right)", "0"),
    (
        r"\sum_{n=1}^{\infty} \frac{1}{n(n+1)}",
        r"\sum_{n=1}^{\infty} \frac{1}{n} - \sum_{n=1}^{\infty} \frac{1}{n+1}",
    ),
    # a term without a value
    (r"\sum_{n=0}^{\infty} \frac{1}{n^2}", r"\frac{\pi^2}{6}"),
]


@pytest.mark.parametrize(("a", "b"), PROVEN)
def test_what_is_proven_passes(a: str, b: str) -> None:
    assert status(a, b) is VStatus.PASSED
    assert status(b, a) is VStatus.PASSED


@pytest.mark.parametrize(("a", "b"), ENCLOSED)
def test_enclosures_confirm_the_other_values(a: str, b: str) -> None:
    assert status(a, b) is VStatus.NUMERIC
    assert status(b, a) is VStatus.NUMERIC


@pytest.mark.parametrize(("a", "b"), WRONG)
def test_a_wrong_value_never_passes(a: str, b: str) -> None:
    assert status(a, b) not in (VStatus.PASSED, VStatus.NUMERIC)
    assert status(b, a) not in (VStatus.PASSED, VStatus.NUMERIC)


def test_a_wrong_value_far_off_fails() -> None:
    found = equivalent(
        parse_latex(r"\sum_{n=1}^{\infty} \frac{1}{n^2}").expr, parse_latex("1.6449").expr
    )
    assert found.status is VStatus.FAILED
    assert "do not meet" in found.method


def test_divergent_parts_may_not_be_written_apart() -> None:
    a = r"\sum_{n=1}^{\infty} \left(\frac{1}{n} - \frac{1}{n+1}\right)"
    b = r"\sum_{n=1}^{\infty} \frac{1}{n} - \sum_{n=1}^{\infty} \frac{1}{n+1}"
    assert status(a, b) is VStatus.UNKNOWN


@pytest.mark.parametrize(
    ("a", "b", "expected"),
    [
        # inside the terms of a sum, with its index m
        (
            r"\sum_{n=1}^{\infty} \frac{1}{m^2 n^3}",
            r"\frac{1}{m^2}\sum_{n=1}^{\infty} \frac{1}{n^3}",
            VStatus.PASSED,
        ),
        (r"\sum_{n=m}^{\infty} \frac{1}{2^n}", r"\frac{2}{2^m}", VStatus.PASSED),
        (r"\sum_{n=1}^{\infty} \frac{1}{m n^2}", r"\frac{\pi^2}{6m}", VStatus.NUMERIC),
        (r"\sum_{n=1}^{\infty} \frac{1}{m n^2}", r"\frac{\pi^2}{7m}", VStatus.FAILED),
    ],
)
def test_a_series_in_the_terms_of_a_sum(a: str, b: str, expected: VStatus) -> None:
    # \sum_m binds m: its term is an expression in the whole number m
    whole = [parse_latex(rf"\sum_{{m=1}}^{{4}} \left({t}\right)").expr for t in (a, b)]
    inner = [w.expr for w in whole if isinstance(w, Sum)]
    assert equivalent(*inner).status is expected


def test_the_exact_value_of_a_series() -> None:
    s = parse_latex(r"\sum_{n=2}^{\infty} \frac{n^3}{5^n}").expr
    assert isinstance(s, Sum)
    value = exact_series(s)
    assert value is not None
    assert not value.free_symbols()
    # SymPy 1.14: summation(n**3/5**n, (n, 2, oo)) = 447/640
    assert equivalent(value, parse_latex(r"\frac{447}{640}").expr).status is VStatus.PASSED


@pytest.mark.parametrize(
    ("latex", "reason"),
    [
        (r"\prod_{n=1}^{\infty} \left(1-\frac{4}{n^2}\right)", "a factor that is 0"),
        (r"\prod_{n=2}^{\infty} \frac{n-1}{n}", "a divergent series of negative logarithms"),
        (r"\prod_{n=1}^{\infty} \left(1-\frac{1}{2n^2}\right)", None),
        (r"\prod_{n=1}^{\infty} \left(1+\frac{1}{n}\right)", None),
        (r"\prod_{n=1}^{\infty} \frac{n+(-1)^n}{n}", "a factor that is 0"),
        (r"\prod_{n=0}^{\infty} \frac{1}{n}", None),
    ],
)
def test_products_that_are_zero(latex: str, reason: str | None) -> None:
    op = parse_latex(latex).expr
    assert isinstance(op, Product)
    assert zero_product(op) == reason


@pytest.mark.parametrize(
    ("latex", "found"),
    [
        (r"\prod_{n=1}^{\infty} \left(1+\frac{1}{n^2}\right)", Verdict.ABSOLUTE),
        (r"\prod_{n=2}^{\infty} \left(1+\frac{(-1)^n}{n}\right)", Verdict.CONDITIONAL),
        (r"\prod_{n=1}^{\infty} \left(1+\frac{1}{n}\right)", Verdict.DIVERGENT),
        # the sizes have a limit that is not 0, the products do not
        (r"\prod_{n=1}^{\infty} (-1)\left(1+\frac{1}{n^2}\right)", Verdict.DIVERGENT),
    ],
)
def test_whether_a_product_converges(latex: str, found: Verdict) -> None:
    op = parse_latex(latex).expr
    assert isinstance(op, Product)
    assert product_verdict(op) is found
    kind = "diverges" if found is Verdict.DIVERGENT else "converges"
    other = "converges" if kind == "diverges" else "diverges"
    assert check_claim(op, Claim(kind, ())).status is VStatus.PASSED
    assert check_claim(op, Claim(other, ())).status is VStatus.FAILED


def test_value_of_a_divergent_sum() -> None:
    assert value_of(parse_latex(r"\sum_{n=1}^{\infty} \frac{1}{n}").expr) is None


def test_two_numbers_that_differ_in_one_part() -> None:
    # SymPy: integrate(t**4/(1 + t), (t, 0, 1)) = log(2) - 7/12
    other = r"\sum_{n=1}^{\infty} \frac{1}{n^3}"
    a = rf"2 + 3\left(\sum_{{n=5}}^{{\infty}} \frac{{(-1)^{{n+1}}}}{{n}} + {other}\right)"
    b = rf"2 + 3\left(\int_0^1 \frac{{t^4}}{{t+1}}\,dt + {other}\right)"
    wrong = b.replace("t^4", "t^5")
    assert status(a, b) in (VStatus.PASSED, VStatus.NUMERIC)
    assert status(a, wrong) not in (VStatus.PASSED, VStatus.NUMERIC)


@pytest.mark.parametrize(
    ("latex", "zero"),
    [
        (r"\cos\frac{\pi}{2}", True),
        (r"1 - \tan\frac{\pi}{4}", True),
        (r"\sqrt{8} - 2\sqrt{2}", True),
        (r"\cos\frac{\pi}{3} - \frac{1}{2}", True),
        (r"\cos\frac{47\pi}{24} - \cos\frac{\pi}{24}", True),
        (r"\sin\frac{11\pi}{24} - \cos\frac{\pi}{24}", True),
        (r"\cos\frac{25\pi}{24} - \cos\frac{\pi}{24}", False),
        (r"\ln 2", False),
        (r"\pi - 3.14159265358979", False),
    ],
)
def test_whether_a_number_is_zero(latex: str, zero: bool) -> None:
    assert vanishes(parse_latex(latex).expr) is zero


@pytest.mark.parametrize(
    ("latex", "rule", "wrong"),
    [
        # another limit; a limit that would be 1
        (r"\prod_{n=1}^{\infty} \frac{2n^2+n}{n^2+3n+1}", "conv.factors", {"L": "3"}),
        (r"\prod_{n=1}^{\infty} \frac{2n^2+n}{n^2+3n+1}", "conv.factors", {"L": "1"}),
        # another series, and one with undefined terms
        (
            r"\prod_{n=2}^{\infty} \frac{n^2+2n}{n^2-3n-1}",
            "conv.product",
            {"series": r"\sum_{n=4}^{\infty} \ln\frac{n^2+3n}{n^2-3n-1}"},
        ),
        (
            r"\prod_{n=2}^{\infty} \frac{n^2+2n}{n^2-3n-1}",
            "conv.product",
            {"series": r"\sum_{n=2}^{\infty} \ln\frac{n^2+2n}{n^2-3n-1}"},
        ),
    ],
)
def test_a_wrong_reason_for_a_product_is_refused(
    latex: str, rule: str, wrong: dict[str, str]
) -> None:
    op = parse_latex(latex).expr
    assert isinstance(op, Product)
    d = solve_product(op, Context(variable=op.var), lambda _: None)
    assert d is not None
    (step,) = d.steps
    assert step.rule_id == rule
    assert verify_series(d).steps[0].verification.status in (VStatus.PASSED, VStatus.NUMERIC)
    named = tuple((k, parse_latex(v).expr) for k, v in wrong.items())
    changed = replace(step, bindings=named, children=())
    other = replace(d, steps=(changed,))
    assert verify_series(other).steps[0].verification.status is VStatus.FAILED
