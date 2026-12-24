r"""Methods that the problem collections of P5.8 asked for: signs taken into an
angle or out of it, series split at the end of an interval, powers whose
exponents grow faster than ``n``, and one bound for every ``x``.

The expected verdicts come from the numbers: the sums of the terms over the
blocks ``2^k \le n < 2^{k+1}`` get smaller when the series converges, and so
do the sums of the sizes when it converges absolutely."""

from __future__ import annotations

import math
from collections.abc import Callable
from fractions import Fraction
from typing import Any

import pytest

from incal.core.steps import Derivation, VStatus
from incal.ir.nodes import And, Apply, Claim, Expr, Int, Le, Lt, Sum, Sym, Tuple
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.solvers.integral.common import rewrite_step
from incal.verify.convergence import sequence_limit
from incal.verify.evaluate import mp_value
from incal.verify.letter_terms import bound_everywhere, read_gaps
from incal.verify.power_series import check_region, verify_power
from incal.verify.tendency import bound

X = Sym("x")
Term = Callable[[int], float]


def series(term: str, first: int = 1) -> Sum:
    e = parse_latex(rf"\sum_{{n={first}}}^{{\infty}} {term}").expr
    assert isinstance(e, Sum)
    return e


def statuses(steps: list[Any]) -> set[str]:
    out: set[str] = set()
    for s in steps:
        out.add(s["verification"]["status"])
        out |= statuses(s.get("children") or [])
    return out


def rules(doc: Any) -> list[str]:
    return [s["rule_id"] for s in doc["steps"]]


def shrinks(term: Term) -> bool:
    """Whether the sums over blocks get smaller: compared 6 blocks apart."""
    if abs(term(8191)) > 2 * max(abs(term(n)) for n in range(16, 32)):
        return False
    sizes = [abs(math.fsum(term(n) for n in range(2**k, 2 ** (k + 1)))) for k in (4, 5, 11, 12)]
    return max(sizes[2:]) < max(sizes[:2]) / 2 or max(sizes) < 1e-9


def sign(n: int) -> int:
    return -1 if n % 2 else 1


NUMBERS: list[tuple[str, Term, str]] = [
    # (-1)^n cos 2n = cos((pi + 2)n), and the double-angle formula
    (r"\frac{(-1)^n\cos(2n)}{n}", lambda n: sign(n) * math.cos(2 * n) / n, "turned_wave"),
    (r"\frac{(-1)^n\sin^2 n}{n}", lambda n: sign(n) * math.sin(n) ** 2 / n, "power_reduction"),
    (r"\frac{(-1)^n\cos^2 n}{\sqrt n}", lambda n: sign(n) * math.cos(n) ** 2 / n**0.5, "split"),
    (r"\frac{(-1)^n\sin^2 n}{n^2}", lambda n: sign(n) * math.sin(n) ** 2 / n**2, "comparison"),
    # whole half turns taken out of the angle
    (
        r"\sin\left(\pi\sqrt{n^2+1}\right)",
        lambda n: sign(n) * math.sin(math.pi / (math.hypot(n, 1) + n)),
        "half_turns",
    ),
    (
        r"\cos\left(\pi\sqrt{n^2+n}\right)",
        lambda n: sign(n) * math.cos(math.pi * n / (math.sqrt(n * n + n) + n)),
        "half_turns",
    ),
    (
        r"\sin^2\left(\pi\sqrt{n^2+1}\right)",
        lambda n: math.sin(math.pi / (math.hypot(n, 1) + n)) ** 2,
        "half_turns",
    ),
    # two series, of which one converges conditionally
    (
        r"\frac{(-1)^n\left(3^n+(-2)^n\right)}{n3^n}",
        lambda n: (sign(n) + (2 / 3) ** n) / n,
        "split",
    ),
    # a bound of a power with n in the exponent
    (r"\frac{(2+(-1)^n)^n}{4^n}", lambda n: ((2 + sign(n)) / 4) ** n, "comparison"),
    (r"\frac{(2+\sin n)^n}{4^n}", lambda n: ((2 + math.sin(n)) / 4) ** n, "comparison"),
    # the logarithm of 1 with a sign that alternates
    (
        r"\ln\left(1+\frac{(-1)^{n+1}}{\sqrt{n+1}}\right)",
        lambda n: math.log1p(-sign(n) / math.sqrt(n + 1)),
        "log_of_signs",
    ),
    (r"\ln\left(1+\frac{(-1)^n}{n+1}\right)", lambda n: math.log1p(sign(n) / (n + 1)), "split"),
    # signs that are the same from some n on
    (r"\frac{(-1)^{n!}}{n}", lambda n: (1 if n > 1 else -1) / n, "growth"),
    (r"\frac{(-1)^{n!}}{n^2}", lambda n: (1 if n > 1 else -1) / n**2, "growth"),
]


@pytest.mark.parametrize(("latex", "term", "rule"), NUMBERS, ids=[r[0] for r in NUMBERS])
def test_the_verdict_is_that_of_the_numbers(latex: str, term: Term, rule: str) -> None:
    doc = solve(rf"\sum_{{n=1}}^{{\infty}} {latex}", task="convergence")
    assert doc["status"] == "full_steps", doc.get("error")
    assert statuses(doc["steps"]) <= {"passed", "numeric"}
    kind = "diverges"
    if shrinks(term):
        absolute = shrinks(lambda n: abs(term(n)))
        kind = "converges absolutely" if absolute else "converges conditionally"
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == rf"\text{{{kind}}}"
    assert any(rule in r for r in rules(doc))


def test_the_terms_of_the_list_have_the_values_of_the_formulas() -> None:
    n = Sym("n")
    for latex, term, _rule in NUMBERS:
        s = series(latex)
        for k in (2, 3, 7):
            found = mp_value(s.expr, {s.var: k})
            assert found is not None, latex
            assert abs(float(found.real) - term(k)) < 1e-9, (latex, n, k)


def far(power: Callable[[int], int], factor: Term, x: float, rows: range) -> float:
    """The largest size of the terms ``factor(n) x^{power(n)}`` far out."""
    return max(math.log(abs(factor(n))) + power(n) * math.log(abs(x)) for n in rows)


def reciprocal(n: int) -> float:
    return 1 / math.factorial(n) if n < 170 else 0.0


GAPS: list[tuple[str, int, Callable[[int], int], Term, str]] = [
    (r"\frac{x^{n^2}}{n}", 1, lambda n: n * n, lambda n: 1 / n, "-1 <= x < 1"),
    (r"x^{n!}", 1, math.factorial, lambda n: 1, "-1 < x < 1"),
    (r"2^n x^{n^2}", 0, lambda n: n * n, lambda n: 2.0 ** min(n, 900), "-1 < x < 1"),
    (
        r"\frac{(-1)^n}{n}x^{n(n+1)}",
        1,
        lambda n: n * (n + 1),
        lambda n: sign(n) / n,
        "-1 <= x <= 1",
    ),
    (r"x^{2^n}", 0, lambda n: 2**n, lambda n: 1, "-1 < x < 1"),
    (r"\frac{x^{n^2}}{n!}", 0, lambda n: n * n, reciprocal, "-1 <= x <= 1"),
]


@pytest.mark.parametrize(("latex", "first", "power", "factor", "text"), GAPS)
def test_powers_with_larger_and_larger_gaps(
    latex: str, first: int, power: Callable[[int], int], factor: Term, text: str
) -> None:
    doc = solve(rf"\sum_{{n={first}}}^{{\infty}} {latex}", task="convergence")
    assert doc["status"] == "full_steps", doc.get("error")
    assert statuses(doc["steps"]) <= {"passed", "numeric"}
    assert doc["answer"] is not None
    assert doc["answer"]["text"] == f"converges for {text}; radius of convergence: 1"
    # inside the terms vanish, outside they grow
    assert far(power, factor, 0.9, range(60, 64)) < -10
    assert far(power, factor, 1.1, range(60, 64)) > 3
    # at the ends the numbers decide
    low, high = (("<= x" in text), ("x <=" in text))
    assert shrinks(factor) is high
    assert shrinks(lambda n: factor(n) * (-1) ** (power(n % 4 + 4) % 2)) is low


@pytest.mark.parametrize(
    ("latex", "wrong"),
    [
        (r"\frac{x^{n^2}}{n}", And((Le(Int(-1), X), Le(X, Int(1))))),
        (r"\frac{x^{n^2}}{n}", And((Lt(Int(-1), X), Lt(X, Int(1))))),
        (r"\frac{x^{n^2}}{n}", And((Le(Int(-2), X), Lt(X, Int(2))))),
        (r"\frac{x^{n^2}}{2^{n^2}}", And((Lt(Int(-1), X), Lt(X, Int(1))))),
        (r"x^{n!}", And((Le(Int(-1), X), Lt(X, Int(1))))),
        (r"\frac{\cos(nx)}{n^2}", And((Le(Int(-1), X), Le(X, Int(1))))),
    ],
)
def test_a_wrong_interval_is_refused(latex: str, wrong: Expr) -> None:
    claim = Claim("converges_for", (wrong,))
    assert check_region(series(latex), claim, X).status is VStatus.FAILED


def test_a_wrong_radius_is_refused() -> None:
    s = series(r"\frac{x^{n^2}}{2^{n^2}}")
    inside = Claim("converges_for", (And((Lt(Int(-2), X), Lt(X, Int(2)))),))
    right, wrong = (Tuple((inside, Claim("radius", (Int(r),)))) for r in (2, 4))
    assert check_region(s, right, X).status in (VStatus.PASSED, VStatus.NUMERIC)
    assert check_region(s, wrong, X).status is VStatus.FAILED


def test_exponents_that_do_not_grow_faster_than_n_are_not_read_as_gaps() -> None:
    for latex in (r"x^{2n+1}", r"x^{\sqrt n}", r"x^{-n^2}", r"x^{n^2/3}", r"x^{n^2}(1+x)^{n}"):
        s = series(latex)
        assert read_gaps(s.expr, s.var) is None, latex
    s = series(r"x^{n(n+1)/2}")
    assert read_gaps(s.expr, s.var) is not None


@pytest.mark.parametrize(
    ("latex", "first"),
    [
        (r"\frac{\sin(nx)}{n!}", 1),
        (r"\frac{\cos(nx)}{n^2}", 1),
        (r"\frac{1}{n^2+x^2}", 1),
        (r"\frac{\arctan(nx)}{n^2}", 1),
        (r"\frac{e^{-nx^2}\cos(nx)}{n^2+x^4}", 1),
        (r"\frac{\sin^3(nx)-\cos(x)}{3^n}", 0),
    ],
)
def test_one_bound_for_every_x(latex: str, first: int) -> None:
    s = series(latex, first)
    above = bound_everywhere(s.expr, s.var, X, first)
    assert above is not None
    for k in range(first, first + 6):
        most = mp_value(above, {s.var: k})
        assert most is not None
        for q in (-7, Fraction(-9, 4), Fraction(-1, 3), 0, Fraction(1, 5), 1, Fraction(22, 7), 40):
            value = mp_value(s.expr, {s.var: k, X: q})
            assert value is not None
            assert abs(value) <= most * (1 + 1e-12)
    doc = solve(rf"\sum_{{n={first}}}^{{\infty}} {latex}", task="convergence")
    assert doc["status"] == "full_steps", doc.get("error")
    assert doc["answer"] is not None
    assert doc["answer"]["text"] == "converges for all x"
    assert statuses(doc["steps"]) <= {"passed", "numeric"}


def test_no_bound_where_a_term_has_no_value_or_grows() -> None:
    for latex, first in (
        (r"\frac{1}{n^2+x^2}", 0),  # no value at n = 0, x = 0
        (r"\frac{x}{n^2}", 1),
        (r"\frac{1}{n^2+x}", 1),
        (r"\frac{1}{n^2-x^2}", 1),
        (r"\frac{e^{nx^2}}{n^2}", 1),
        (r"\frac{\sin\frac{1}{x}}{n^2}", 1),
    ):
        s = series(latex, first)
        assert bound_everywhere(s.expr, s.var, X, first) is None, latex


def test_a_bound_that_is_too_small_is_refused() -> None:
    s = series(r"\frac{\cos(nx)}{n^2}")
    for below, status in ((r"\frac{1}{n^2}", VStatus.PASSED), (r"\frac{1}{n^3}", VStatus.UNKNOWN)):
        said = Le(Apply("abs", (s.expr,)), series(below).expr)
        step = rewrite_step("pow.bound", "pow-bound", s, said, {"n": s.var, "x": X, "b": said.rhs})
        (checked,) = verify_power(Derivation(s, said, (step,)), X).steps
        assert checked.verification is not None
        assert checked.verification.status is status


def test_the_largest_limit_decides_the_root_test() -> None:
    doc = solve(r"\sum_{n=0}^{\infty} (3+2(-1)^n)^n x^n", task="convergence")
    assert doc["answer"] is not None
    text = "converges for -1/5 < x < 1/5; radius of convergence: 1/5"
    assert doc["answer"]["text"] == text
    assert rules(doc)[:4] == ["pow.root", "pow.limit", "pow.limit", "pow.inside"]


def test_a_binomial_coefficient_is_a_polynomial_in_n() -> None:
    for latex, value in (
        (r"\binom{n+3}{3}x^n", lambda x: 1 / (1 - x) ** 4),
        (r"\binom{n+2}{n}x^n", lambda x: 1 / (1 - x) ** 3),
    ):
        doc = solve(rf"\sum_{{n=0}}^{{\infty}} {latex}")
        assert doc["status"] == "full_steps"
        assert doc["answer"] is not None
        found = mp_value(parse_latex(doc["answer"]["latex"]).expr, {X: Fraction(1, 4)})
        s = series(latex, 0)
        terms = [mp_value(s.expr, {s.var: k, X: Fraction(1, 4)}) for k in range(60)]
        assert found is not None
        assert abs(found - sum(terms)) < 1e-12
        assert abs(found - value(0.25)) < 1e-12


def test_signs_far_out() -> None:
    n = Sym("n")
    for latex, limit in ((r"(-1)^{n!}", 1), (r"(-1)^{2^n}", 1), (r"(-1)^{3^n}", -1)):
        e = series(latex).expr
        s = series(latex).var
        found = sequence_limit(e, s)
        assert found is not None, (latex, n)
        assert found[1].rational == limit


def test_the_bound_of_a_power_with_a_wave_in_the_base() -> None:
    s = series(r"(2+(-1)^n)^n")
    up, low = (bound(s.expr, s.var, 1, up=way) for way in (True, False))
    assert up is not None
    assert low is not None
    for k in range(1, 9):
        value = (2 + sign(k)) ** k
        assert mp_value(low, {s.var: k}) <= value <= mp_value(up, {s.var: k})
    swings = series(r"(1+2(-1)^n)^n")  # the base may be negative: no bound
    assert bound(swings.expr, swings.var, 1, up=True) is None
