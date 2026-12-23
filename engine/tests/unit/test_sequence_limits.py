r"""Limits of sequences (work package P5.2d): ``n`` in ``\lim_{n\to\infty}``
runs through the whole numbers.

The values are checked against SymPy's limit over the real numbers where it
exists, and against the terms themselves, worked out with mpmath, where the
sequence has one only because ``n`` is whole or has none.
"""

from __future__ import annotations

from typing import Any

import mpmath
import pytest
import sympy

from incal.ir.nodes import Domain, Limit, Sym
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.verify.evaluate import mp_value

NONE = r"\text{does not exist}"


def limit(body: str) -> str:
    return rf"\lim_{{n\to\infty}} {body}"


def statuses(steps: list[Any]) -> set[str]:
    out: set[str] = set()
    for s in steps:
        out |= {s["verification"]["status"], *statuses(s.get("children") or [])}
    return out


def answered(source: str) -> tuple[str, list[str]]:
    """The answer and the rules of its steps, all of them verified."""
    doc = solve(source)
    assert doc["status"] == "full_steps", doc.get("error")
    assert doc["answer"] is not None
    assert doc["verification"]["status"] in ("passed", "numeric")
    assert statuses(doc["steps"]) <= {"passed", "numeric"}
    return doc["answer"]["latex"], [s["rule_id"] for s in doc["steps"]]


def term(body: str, n: int) -> Any:
    e = parse_latex(limit(body)).expr
    assert isinstance(e, Limit)
    with mpmath.workdps(40):
        return mp_value(e.expr, {e.var: mpmath.mpf(n)})


def real_limit(source: str) -> Any:
    """SymPy's limit, with a real variable."""
    e = parse_latex(source).expr
    assert isinstance(e, Limit)
    y = sympy.Symbol("y", positive=True)
    body = to_sympy(e.expr).subs(to_sympy(e.var), y)
    return sympy.limit(body, y, to_sympy(e.point), "+")


# -- the reading -----------------------------------------------------------------------------
@pytest.mark.parametrize("letter", ["n", "m", "k"])
def test_whole_numbers_are_assumed_for_the_letters_of_sequences(letter: str) -> None:
    parsed = parse_latex(rf"\lim_{{{letter}\to\infty}} \sin({letter}\pi)")
    assert isinstance(parsed.expr, Limit)
    assert parsed.expr.var == Sym(letter, Domain.INTEGER)
    assert "sequence" in [a.id for a in parsed.assumptions]


@pytest.mark.parametrize("source", [r"\lim_{x\to\infty} \sin(x\pi)", r"\lim_{n\to 0} \sin(n\pi)"])
def test_other_letters_and_other_points_are_real(source: str) -> None:
    parsed = parse_latex(source)
    assert isinstance(parsed.expr, Limit)
    assert parsed.expr.var.domain is Domain.REAL
    assert "sequence" not in [a.id for a in parsed.assumptions]


def test_the_reading_can_be_changed() -> None:
    parsed = parse_latex(limit(r"\sin(n\pi)"), {"sequence": "real"})
    assert isinstance(parsed.expr, Limit)
    assert parsed.expr.var.domain is Domain.REAL


def test_whole_numbers_make_a_difference() -> None:
    assert answered(limit(r"\sin(n\pi)"))[0] == "0"
    doc = solve(r"\lim_{x\to\infty} \sin(x\pi)")
    assert doc["answer"] is None or doc["answer"]["latex"] == NONE
    notes = solve(limit(r"\sin(n\pi)"))["assumptions"]
    assert "assume-sequence" in [a["message_key"] for a in notes]
    # and none where they make none
    assert solve(limit(r"\frac{1}{n}"))["assumptions"] == []


# -- values ------------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("body", "rule"),
    [
        (r"\frac{n^2+1}{3n^2-n}", "lim.rational_infinity"),
        (r"\left(1+\frac{3}{n}\right)^{n}", None),
        (r"\sqrt[n]{n}", None),
        (r"\pi", "lim.constant"),
        (r"\left(\sqrt{n^2+n}-n\right)", None),
        # quotients of sums of powers
        (r"\frac{2^n+3^n}{3^n-n}", "lim.divide_dominant"),
        (r"\frac{(2^n+3^n)5^n}{(4^n+5^n)3^n}", "lim.take_exponentials"),
        # one part with a limit of its own, or a sum of such parts
        (r"\frac{1}{\sqrt[n]{n}}", "lim.one_factor"),
        (r"\left(\sqrt[n]{n}-1\right)", "lim.sum_of_limits"),
        # logarithms with another base, irrational exponents
        (r"\frac{\log_{10} n}{n}", "lim.growth_log"),
        (r"\frac{1}{n^{\sqrt{2}}}", "lim.quotient_zero"),
        (r"\frac{n^3}{n^{\pi}}", "lim.growth_power"),
        # 0 times infinity with a constant divisor
        (r"\frac{n(\pi-2\arctan n)}{2}", "lim.as_quotient"),
        # factorials
        (r"\frac{2^n}{n!}", "lim.growth_order"),
        (r"\frac{n!}{n^n}", "lim.growth_order"),
    ],
)
def test_values_are_those_of_sympy(body: str, rule: str | None) -> None:
    latex, used = answered(limit(body))
    if rule is not None:
        assert rule in used
    assert to_sympy(parse_latex(latex).expr) == real_limit(limit(body))


@pytest.mark.parametrize(
    "body",
    [
        r"\frac{(-1)^n}{n}",
        r"\left(-\frac{2}{3}\right)^n",
        r"\frac{1}{1+\left(-\frac{2}{3}\right)^n}",
        r"\frac{n+(-1)^n}{n}",
        r"\frac{\sin n}{n}",
        r"\cos(2n\pi)",
        r"n\sin(n\pi)",
        r"\frac{3^n+(-2)^n}{3^{n+1}+(-2)^{n+1}}",
    ],
)
def test_values_are_those_of_the_far_terms(body: str) -> None:
    doc = solve(limit(body))
    assert doc["answer"] is not None
    value = mp_value(parse_latex(doc["answer"]["latex"]).expr, {})
    assert value is not None
    for n in (10**6, 10**6 + 1, 10**6 + 2):
        assert abs(term(body, n) - value) < 1e-5


@pytest.mark.parametrize("source", [r"\lim_{x\to 2} 5", r"\lim_{x\to\infty} \sin 3"])
def test_a_constant_is_its_own_limit(source: str) -> None:
    latex, used = answered(source)
    assert used == ["lim.constant"]
    assert to_sympy(parse_latex(latex).expr) == real_limit(source)


def test_infinity_as_a_body_is_no_error() -> None:
    assert solve(r"\lim_{x\to\infty} \infty")["status"] in ("answer_only", "unsolved")


# -- no limit -----------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("body", "rule", "places"),
    [
        (r"(-1)^n", "lim.alternating_none", (0, 1)),
        (r"\left(2+(-1)^n\right)", "lim.subsequences", (0, 1)),
        (r"\cos\frac{n\pi}{3}", "lim.subsequences", (0, 3)),
        (r"\frac{(-1)^n n}{n+1}", None, (0, 1)),
        (r"\frac{(-1)^n}{\sqrt[n]{n}}", None, (0, 1)),
        (r"\sin n", "lim.dense_values", (11, 14)),
        (r"\cos^2 n", "lim.dense_values", (0, 11)),
        (r"e^{\sin n}", "lim.dense_values", (11, 14)),
    ],
)
def test_sequences_without_a_limit(body: str, rule: str | None, places: tuple[int, int]) -> None:
    latex, used = answered(limit(body))
    assert latex == NONE
    assert rule is None or rule in used
    # the terms themselves: two places, far out, stay apart
    even = 10**6 // 12 * 12
    a, b = (term(body, even + i) for i in places)
    assert abs(a - b) > 0.1


@pytest.mark.parametrize("body", [r"n(-1)^n", r"(-2)^n", r"n\sin\frac{n\pi}{2}"])
def test_growing_signs_have_no_limit_either(body: str) -> None:
    assert answered(limit(body))[0] == NONE
    assert max(term(body, 100 + i) for i in range(4)) > 50
    assert min(term(body, 100 + i) for i in range(4)) < -50


# -- real variables ------------------------------------------------------------------------------
@pytest.mark.parametrize(
    "source",
    [
        r"\lim_{x\to\infty} \sin(\pi x)",
        r"\lim_{x\to 0} \sin\frac{\pi}{x}",
        r"\lim_{x\to\infty} \cos(2\pi x)",
        r"\lim_{x\to\infty} x\cos^2(\pi x)",
    ],
)
def test_waves_that_vanish_at_powers_of_ten_have_no_limit(source: str) -> None:
    # the samples 10^{2^k} alone would see only 0 or 1
    doc = solve(source)
    assert doc["answer"] is None or doc["answer"]["latex"] == NONE


@pytest.mark.parametrize(
    ("source", "expected"),
    [
        (r"\lim_{x\to\infty} x^{\sqrt{2}}", sympy.oo),
        (r"\lim_{x\to 0^{+}} x^{\sqrt{2}}", 0),
        (r"\lim_{x\to 0^{+}} \left(1+x^{\ln 2}\right)", 1),
        (r"\lim_{x\to 0^{+}} \frac{1}{x^{\pi}}", sympy.oo),
        (r"\lim_{x\to\infty} \frac{x^{\pi}}{e^{x}}", 0),
        (r"\lim_{x\to\infty} \frac{x^{\sqrt{2}} x^{2-\sqrt{2}}}{x^{2}}", 1),
        (r"\lim_{x\to\infty} \log_{2} x", sympy.oo),
        (r"\lim_{x\to 0^{+}} x\log_{10} x", 0),
        (r"\lim_{x\to\infty} \log_{\frac{1}{2}} x", -sympy.oo),
    ],
)
def test_irrational_exponents_and_other_bases(source: str, expected: Any) -> None:
    latex, _ = answered(source)
    assert to_sympy(parse_latex(latex).expr) == expected == real_limit(source)
