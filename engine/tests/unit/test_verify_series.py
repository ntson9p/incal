r"""The certificates for infinite series (ADR-0019 §6): growth of terms,
verdicts, theorems with checked hypotheses, statements for every ``n``.

What a verdict or a limit should be comes from SymPy
(``Sum.is_convergent``, ``Sum.is_absolutely_convergent``, ``limit``) or
from values by mpmath at large ``n``, computed here.
"""

from __future__ import annotations

from collections.abc import Callable
from itertools import pairwise
from typing import Any

import mpmath
import pytest
import sympy
from mpmath import iv

from incal.core.steps import Level, Msg, Step, StepKind, Verification, VStatus
from incal.ir.nodes import Apply, Claim, Domain, Expr, Limit, Sum, Sym
from incal.ir.subst import substitute
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.verify.check import equivalent
from incal.verify.constants import ZERO, UndecidedError, UnsupportedError
from incal.verify.convergence import Verdict, sequence_limit, verdict
from incal.verify.evaluate import mp_value
from incal.verify.growth import UNIT, Mono, answered
from incal.verify.intervals import derivative, enclose, precision
from incal.verify.series_tests import (
    check_claim,
    check_conclusion,
    check_size,
    check_statement,
    check_sums,
    sign_pattern,
)
from incal.verify.tendency import bound

N = Sym("n", Domain.INTEGER)
GOOD = (VStatus.PASSED, VStatus.NUMERIC)


def series(body: str, first: int = 1) -> Sum:
    found = parse_latex(rf"\sum_{{n={first}}}^{{\infty}} \left({body}\right)").expr
    assert isinstance(found, Sum)
    return found


def term(body: str) -> Expr:
    return series(body).expr


def step(rule: str, before: Expr, after: Expr, **named: Expr) -> Step:
    message = Msg.of("conv-test")
    return Step(
        rule_id=rule,
        kind=StepKind.REWRITE,
        level=Level.MAJOR,
        title=message,
        explanation=message,
        before=before,
        after=after,
        bindings=tuple(named.items()),
    )


def concluded(rule: str, body: str, kind: str, first: int = 1, **named: str) -> Verification:
    terms = {k: term(v) for k, v in named.items()}
    return check_conclusion(step(f"conv.{rule}", series(body, first), Claim(kind, ()), **terms))


# -- growth ------------------------------------------------------------------------------------
GROWTH = [
    r"\frac{n^2+1}{2n^3-n}",
    r"\left(1+\frac{1}{n}\right)^{n}",
    r"\left(1-\frac{2}{n}\right)^{n^2}",
    r"\sqrt{n^2+n}-n",
    r"n\ln\left(1+\frac{3}{n}\right)-3",
    r"\frac{n!}{n^n}",
    r"\frac{(2n)!}{4^n (n!)^2}",
    r"\binom{2n}{n}",
    r"\sqrt[n]{n}-1",
    r"\frac{\ln(n+1)}{\ln n}-1",
    r"1-\cos\frac{1}{n}",
    r"\sin\frac{1}{n}-\frac{1}{n}",
    r"\arctan n-\frac{\pi}{2}",
    r"e^{1/n}-1-\frac{1}{n}",
    r"\frac{3^n+n^2}{4^n-n}",
    r"n^{\ln n}2^{-n}",
    r"\ln\left(\frac{n+1}{n-1}\right)",
    r"\tanh n-1",
    r"\frac{\sqrt{n+1}-\sqrt{n}}{\sqrt{n}}",
]


def size(m: Mono, n: mpmath.mpf) -> mpmath.mpf:
    """The value of a monomial of the expansions at ``n``."""
    if m == UNIT:
        return mpmath.mpf(1)
    if m.depth:  # \\ln\\ln\\ln\\ln n
        return mpmath.log(mpmath.log(mpmath.log(mpmath.log(n))))
    return mpmath.exp(mpmath.fsum(c.value() * size(g, n) for g, c in m.log))


@pytest.mark.parametrize("latex", GROWTH)
def test_the_expansion_has_the_values_of_the_expression(latex: str) -> None:
    e = term(latex)
    c, m = answered(N, lambda x: x.of(e).leading)
    with mpmath.workdps(1500):  # \tanh 1600 - 1 is about 10^{-1390}
        ratios = []
        for n in (400, 1600):
            value = mp_value(e, {N: mpmath.mpf(n)})
            expected = c.value() * size(m, mpmath.mpf(n))
            ratios.append(abs(value / expected - 1))
    assert ratios[1] < 0.2
    assert ratios[1] < ratios[0] or ratios[1] < 1e-20


LIMITS = [
    r"\frac{3n^2-1}{n^2+n}",
    r"\left(1+\frac{2}{n}\right)^{n}",
    r"\sqrt{n^2+3n}-n",
    r"n\sin\frac{1}{n}",
    r"\sqrt[n]{n}",
    r"\frac{\ln n}{\sqrt{n}}",
    r"\frac{2^n}{n!}",
    r"\left(\frac{n}{n+1}\right)^{n}",
    r"n^2\left(1-\cos\frac{1}{n}\right)",
    r"\arctan(2n)",
    r"\frac{n^3}{2^n}",
    r"\ln(2n+1)-\ln n",
]


@pytest.mark.parametrize("latex", LIMITS)
def test_limits_of_sequences_are_those_of_sympy(latex: str) -> None:
    e = term(latex)
    n = sympy.Symbol("n", integer=True)
    x = sympy.Symbol("x", positive=True)
    expected = sympy.limit(to_sympy(e).subs(n, x), x, sympy.oo)
    found = sequence_limit(e, N)
    assert found is not None
    assert found[0] == 0
    with mpmath.workdps(30):
        assert abs(found[1].value() - mpmath.mpf(str(expected.evalf(30)))) < 1e-25


@pytest.mark.parametrize(
    ("latex", "sign"),
    [("n^2-n", 1), (r"-\sqrt{n}", -1), (r"\frac{2^n}{n^5}", 1), (r"n!-3^n", 1), (r"\ln n", 1)],
)
def test_infinite_limits(latex: str, sign: int) -> None:
    found = sequence_limit(term(latex), N)
    assert found is not None
    assert found[0] == sign


@pytest.mark.parametrize(
    "latex", ["(-1)^n", r"\sin n", r"\cos\frac{n\pi}{3}", r"\frac{(-1)^n n}{n+1}", "(-2)^n"]
)
def test_no_limit(latex: str) -> None:
    assert sequence_limit(term(latex), N) is None


# -- verdicts ----------------------------------------------------------------------------------
VERDICTS = [
    r"\frac{1}{n^2}",
    r"\frac{1}{n}",
    r"\frac{1}{\sqrt{n}+1}",
    r"\frac{n^2+1}{n^4-n+3}",
    r"\frac{n}{n+1}",
    r"\frac{2^n}{3^n}",
    r"\frac{3^n}{2^n}",
    r"\frac{n!}{n^n}",
    r"\frac{1}{n!}",
    r"\frac{n^5}{2^n}",
    r"\frac{(-1)^n}{n}",
    r"\frac{(-1)^n}{n^2}",
    r"\frac{(-1)^n}{\sqrt{n}}",
    r"\ln\left(1+\frac{1}{n^2}\right)",
    r"\sin\frac{1}{n}",
]


@pytest.mark.parametrize("latex", VERDICTS)
def test_verdicts_are_those_of_sympy(latex: str) -> None:
    goal = series(latex)
    reference = to_sympy(goal)
    converges = reference.is_convergent()
    if converges == sympy.false:
        expected = Verdict.DIVERGENT
    elif reference.is_absolutely_convergent() == sympy.true:
        expected = Verdict.ABSOLUTE
    else:
        expected = Verdict.CONDITIONAL
    assert verdict(goal.expr, N) is expected


# -- theorems: a wrong hypothesis or a wrong conclusion never passes ---------------------------
RIGHT = [
    ("p_series", r"\frac{1}{n^2}", "converges_absolutely", {"p": "2", "c": "1"}),
    ("geometric", r"\frac{1}{2^n}", "converges_absolutely", {"r": r"\frac{1}{2}"}),
    ("comparison", r"\frac{1}{n^2+1}", "converges_absolutely", {"b_n": r"\frac{1}{n^2}"}),
    ("comparison", r"\frac{1}{n-\frac12}", "diverges", {"b_n": r"\frac{1}{n}"}),
    ("alternating", r"\frac{(-1)^n}{n}", "converges", {"b_n": r"\frac{1}{n}"}),
    ("ratio_test", r"\frac{1}{n!}", "converges_absolutely", {"L": "0"}),
    ("root_test", r"\left(\frac{n}{2n+1}\right)^n", "converges_absolutely", {"L": r"\frac12"}),
    ("dirichlet", r"\frac{\sin n}{n}", "converges", {"w_n": r"\sin n", "b_n": r"\frac{1}{n}"}),
    ("term_test", r"\frac{n}{n+1}", "diverges", {"L": "1"}),
]
WRONG = [
    # the claim is false
    ("p_series", r"\frac{1}{n}", "converges_absolutely", {"p": "1", "c": "1"}),
    ("p_series", r"\frac{1}{n^2}", "diverges", {"p": "2", "c": "1"}),
    ("geometric", "2^n", "converges_absolutely", {"r": "2"}),
    # the claim is true, but this theorem does not show it
    ("p_series", r"\frac{1}{n^2+1}", "converges_absolutely", {"p": "2", "c": "1"}),
    ("comparison", r"\frac{1}{n^2}", "converges_absolutely", {"b_n": r"\frac{1}{n^3}"}),
    ("comparison", r"\frac{1}{n}", "diverges", {"b_n": r"\frac{2}{n}"}),
    ("comparison", r"-\frac{1}{n}", "diverges", {"b_n": r"\frac{1}{n}"}),
    ("comparison", r"\frac{(-1)^n}{n^2}", "converges_absolutely", {"b_n": r"\frac{1}{n^2}"}),
    (
        "limit_comparison",
        r"\frac{1}{n^3}",
        "converges_absolutely",
        {"b_n": r"\frac{1}{n^2}", "L": "0"},
    ),
    (
        "limit_comparison",
        r"\frac{1}{n^2+1}",
        "converges_absolutely",
        {"b_n": r"\frac{1}{n^2}", "L": "2"},
    ),
    ("alternating", r"\frac{\cos n}{n}", "converges", {"b_n": r"\frac{1}{n}"}),
    ("alternating", r"\frac{(-1)^n}{n}", "converges", {"b_n": r"\frac{2}{n}"}),
    # sizes that tend to 0 without decreasing: the series is the sum of an
    # alternating one and the harmonic series, and diverges
    ("alternating", r"\frac{(-1)^n(2+(-1)^n)}{n}", "converges", {"b_n": r"\frac{2+(-1)^n}{n}"}),
    ("term_test", r"\frac{1}{n}", "diverges", {"L": "0"}),
    ("term_test", r"\frac{1}{n}", "diverges", {"L": "1"}),
    ("ratio_test", r"\frac{1}{n^2}", "converges_absolutely", {"L": "1"}),
    ("ratio_test", r"\frac{1}{2^n}", "converges_absolutely", {"L": r"\frac13"}),
    ("root_test", r"\left(1+\frac{1}{n}\right)^{n}", "diverges", {"L": "1"}),
    ("integral_test", r"\frac{(-1)^n}{n}", "converges_absolutely", {"I": "1"}),
    (
        "dirichlet",
        r"\frac{\cos(2\pi n)}{n}",
        "converges",
        {"w_n": r"\cos(2\pi n)", "b_n": r"\frac{1}{n}"},
    ),
    ("dirichlet", r"\frac{\sin n}{n}", "converges", {"w_n": r"\sin n", "b_n": r"\frac{1}{n^2}"}),
    (
        "split",
        r"\frac{1}{n}-\frac{1}{n+1}",
        "diverges",
        {"part1": r"\frac{1}{n}", "part2": r"-\frac{1}{n+1}"},
    ),
    ("conditional", r"\frac{(-1)^n}{n^2}", "converges_conditionally", {}),
    ("absolute", r"\frac{(-1)^n}{n}", "converges_absolutely", {}),
    ("multiple", r"\frac{1}{n^2}", "diverges", {"c": "0", "b_n": r"\frac{1}{n}"}),
]


@pytest.mark.parametrize(("rule", "body", "kind", "named"), RIGHT)
def test_a_right_conclusion_passes(rule: str, body: str, kind: str, named: dict[str, str]) -> None:
    assert concluded(rule, body, kind, **named).status is VStatus.PASSED


@pytest.mark.parametrize(("rule", "body", "kind", "named"), WRONG)
def test_a_wrong_conclusion_never_passes(
    rule: str, body: str, kind: str, named: dict[str, str]
) -> None:
    assert concluded(rule, body, kind, **named).status not in GOOD


def test_an_unknown_theorem_is_not_accepted() -> None:
    assert concluded("magic", r"\frac{1}{n^2}", "converges_absolutely").status not in GOOD


@pytest.mark.parametrize(
    ("body", "kind", "good"),
    [
        (r"\frac{1}{n^2}", "converges_absolutely", True),
        (r"\frac{1}{n^2}", "converges_conditionally", False),
        (r"\frac{1}{n}", "converges_absolutely", False),
        (r"\frac{(-1)^n}{n}", "diverges", False),
        (r"\frac{(-1)^n}{n}", "converges_conditionally", True),
    ],
)
def test_the_answer_is_checked_on_its_own(body: str, kind: str, good: bool) -> None:
    assert (check_claim(series(body), Claim(kind, ())).status in GOOD) is good


# -- statements for every n --------------------------------------------------------------------
def stated(statement: str, first: str = "1") -> Verification:
    before = series(r"\frac{1}{n}")
    after = parse_latex(statement).expr
    after = substitute(after, {s: Sym(s.name, Domain.INTEGER) for s in after.free_symbols()})
    return check_statement(step("conv.bound", before, after, N=parse_latex(first).expr))


@pytest.mark.parametrize(
    ("statement", "first"),
    [
        (r"\frac{1}{n^2+1} \le \frac{1}{n^2}", "1"),
        (r"0 \le \frac{1}{n(n+1)} \le \frac{1}{n^2}", "1"),
        (r"\frac{1}{n+1} \le \frac{1}{n}", "1"),
        (r"\ln n \le n", "1"),
        (r"n^2 \le 2^n", "4"),
        (r"\frac{\ln(n+1)}{n+1} \le \frac{\ln n}{n}", "3"),
    ],
)
def test_true_inequalities_pass(statement: str, first: str) -> None:
    assert stated(statement, first).status is VStatus.PASSED


def test_an_inequality_without_a_proof_is_checked_by_values_and_growth() -> None:
    assert stated(r"\frac{n!}{n^n} \le \frac{2}{n^2}").status is VStatus.NUMERIC


@pytest.mark.parametrize(
    ("statement", "first"),
    [
        # A constant on the right: neighbours of n = 1 agree, large n do not.
        (r"n \le 10", "1"),
        (r"\ln n \le 100", "1"),
        (r"n^2 \le 2^n", "3"),
        (r"\frac{1}{n} \le \frac{1}{n+1}", "1"),
        (r"\frac{\ln(n+1)}{n+1} \le \frac{\ln n}{n}", "1"),
        (r"0 \le \frac{1}{n-2} \le \frac{2}{n}", "3"),
        (r"2^n \le n^{50}", "2"),
    ],
)
def test_false_inequalities_never_pass(statement: str, first: str) -> None:
    assert stated(statement, first).status not in GOOD


def test_bounded_sums_of_a_sine() -> None:
    head = r"\left|\sum_{n=1}^{N} \sin n\right|"
    right = parse_latex(rf"{head} \le \frac{{1}}{{\left|\sin\frac12\right|}}").expr
    small = parse_latex(rf"{head} \le 1").expr
    goal = series(r"\frac{\sin n}{n}")
    assert check_sums(step("conv.sums", goal, right)).status is VStatus.PASSED
    assert check_sums(step("conv.sums", goal, small)).status not in GOOD


def test_bounded_sums_of_signs() -> None:
    # - - + + - - + + …
    head = r"\left|\sum_{n=1}^{N} (-1)^{\frac{n(n+1)}{2}}\right|"
    goal = series(r"\frac{(-1)^{n(n+1)/2}}{n}")
    signs = [int(mp_value(term(r"(-1)^{\frac{n(n+1)}{2}}"), {N: k}).real) for k in range(1, 41)]
    largest = max(abs(sum(signs[:k])) for k in range(1, 41))
    right = parse_latex(rf"{head} \le {largest}").expr
    small = parse_latex(rf"{head} \le {largest - 1}").expr
    assert check_sums(step("conv.sums", goal, right)).status is VStatus.PASSED
    assert check_sums(step("conv.sums", goal, small)).status not in GOOD
    # the signs + + + - do not add up to 0, so their sums grow
    assert sign_pattern(term(r"(-1)^{\frac{n(n-1)(n-2)}{6}}"), N) is None


def test_the_size_of_a_sine_does_not_help_to_converge() -> None:
    assert verdict(term(r"\frac{|\sin n|}{n}"), N) is Verdict.DIVERGENT
    assert verdict(term(r"\frac{|\sin n|}{n^2}"), N) is Verdict.ABSOLUTE
    # the sines of 1, 2, … on average: the sum of |sin n|/n up to 10^k grows
    # like (2/\pi) ln 10^k
    with mpmath.workdps(20):
        sums = [mpmath.fsum(abs(mpmath.sin(k)) / k for k in range(1, 10**j)) for j in (2, 3, 4)]
    assert min(b - a for a, b in pairwise(sums)) > 1.4


@pytest.mark.parametrize(
    ("body", "far"),
    [
        (r"\sin(\ln n)", lambda k: mpmath.exp(mpmath.pi * k / 2)),
        (r"2+\cos\sqrt{n}", lambda k: (mpmath.pi * (k + 10)) ** 2),
        (r"n\cos(\ln n)", lambda k: mpmath.exp(mpmath.pi * k)),
        (r"e^{\sin n}", lambda k: mpmath.pi * k + mpmath.pi / 2),
        (r"\frac{n|\sin n|}{n+1}", lambda k: mpmath.pi * k / 2 + 100 * mpmath.pi),
    ],
)
def test_waves_that_come_close_to_every_number(body: str, far: Callable[[int], Any]) -> None:
    assert sequence_limit(term(body), N) is None
    assert verdict(term(body), N) is Verdict.DIVERGENT
    # the terms themselves stay apart at places far out
    values = [mp_value(term(body), {N: mpmath.floor(far(k))}).real for k in range(8, 16)]
    assert max(values) - min(values) > 0.5


@pytest.mark.parametrize("body", [r"\frac{\sin(\ln n)}{\ln n}", r"\sin\frac{1}{\ln n}"])
def test_waves_that_settle(body: str) -> None:
    assert sequence_limit(term(body), N) == (0, ZERO)


@pytest.mark.parametrize("body", [r"\sin(n^2)", r"\frac{1}{n^2\sin n}"])
def test_open_questions_stay_open(body: str) -> None:
    with pytest.raises((UndecidedError, UnsupportedError)):
        verdict(term(body), N)
    with pytest.raises((UndecidedError, UnsupportedError)):
        sequence_limit(term(body), N)


def test_an_inequality_with_irrational_powers() -> None:
    assert stated(r"\frac{\ln^3 n}{n^{\pi}} \le \frac{1}{n^2}").status is VStatus.PASSED
    assert stated(r"\frac{\ln n}{n^{\sqrt{2}}} \le \frac{2}{n^{\frac{6}{5}}}").status in GOOD
    assert stated(r"\frac{\ln^3 n}{n^{\pi}} \le \frac{1}{n^3}").status not in GOOD


@pytest.mark.parametrize(
    ("body", "largest"),
    [
        (r"\frac{\sin n+\cos n}{n^2}", r"\frac{2}{n^2}"),
        (r"\frac{\sin n}{(-2)^n}", r"\frac{1}{2^n}"),
        (r"\frac{e^{\sin n}}{n}", r"\frac{e}{n}"),
        (r"\frac{\left(\frac{1}{2}\right)^{\cos n}}{n}", r"\frac{2}{n}"),
        (r"\left|\frac{|\sin n|}{n}\right|", r"\frac{1}{n}"),
    ],
)
def test_bounds_of_waves(body: str, largest: str) -> None:
    high = bound(Apply("abs", (term(body),)), N, 1, up=True)
    assert high is not None
    assert equivalent(high, term(largest)).status in GOOD
    for k in range(1, 40):
        size, top = (mp_value(e, {N: k}).real for e in (term(body), high))
        assert abs(size) <= top + 1e-12


def test_an_arcsine_near_its_ends_has_an_interval() -> None:
    e = term(r"\arcsin\frac{1}{n\sqrt{n}}")
    for k in (1, 2, 50):
        with precision():
            slope = enclose(derivative(e, N), N, iv.mpf([k, k + 1]))
            value = enclose(e, N, iv.mpf(k))
            assert value is not None
            exact = mpmath.asin(mpmath.mpf(k) ** -1.5)
            room = mpmath.mpf(10) ** -12
            assert mpmath.mpf(value.a) - room <= exact <= mpmath.mpf(value.b) + room
        assert slope is None or k == 1 or slope.b < 0


def test_a_size_holds_from_its_first_index_on() -> None:
    before = term(r"\left|\frac{(-1)^n}{n-\frac52}\right|")
    after = term(r"\frac{1}{n-\frac52}")
    late = step("conv.size", before, after, N=parse_latex("3").expr)
    early = step("conv.size", before, after, N=parse_latex("1").expr)
    assert check_size(late).status in GOOD
    assert check_size(early).status not in GOOD
    other = step("conv.size", before, term(r"\frac{2}{n-\frac52}"), N=parse_latex("3").expr)
    assert check_size(other).status not in GOOD


def test_a_limit_of_a_sequence_is_not_a_limit_of_a_function() -> None:
    whole = parse_latex(r"\lim_{n\to\infty}\sin(n\pi)").expr
    real = parse_latex(r"\lim_{x\to\infty}\sin(\pi x)").expr
    zero = parse_latex("0").expr
    assert isinstance(whole, Limit)
    assert equivalent(whole, zero).status is VStatus.PASSED
    assert equivalent(real, zero).status not in GOOD
