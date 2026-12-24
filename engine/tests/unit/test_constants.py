r"""Exact constants of the verifier: equal numbers get the same form, and a
number whose form hides that it is 0 is never taken for a number that is not 0
(work package P5.6). The values are those of mpmath."""

from __future__ import annotations

import random
from fractions import Fraction
from itertools import product

import mpmath
import pytest

from incal.ir.nodes import Sum
from incal.parse import parse_latex
from incal.present.latex import to_latex
from incal.verify.constants import (
    ONE,
    PI,
    ZERO,
    Num,
    UndecidedError,
    inverse,
    number_expr,
    of,
    power,
    sine_cosine,
)
from incal.verify.convergence import Verdict, constant_value, verdict
from incal.verify.evaluate import mp_value


def exact(latex: str) -> Num:
    """The constant as the verifier reads it."""
    found = constant_value(parse_latex(latex).expr)
    assert found is not None and found[0] == 0
    return found[1]


def by_mpmath(latex: str) -> mpmath.mpf:
    return mpmath.re(mp_value(parse_latex(latex).expr, {}))


def close(p: object, q: object) -> bool:
    return bool(abs(p - q) <= mpmath.mpf(10) ** -25 * (1 + abs(q)))  # type: ignore[operator]


@pytest.mark.parametrize(
    ("one", "other"),
    [
        (r"\sin^2 1 + \cos^2 1", "1"),
        (r"\sin^4 2 - \cos^4 2", r"1 - 2\cos^2 2"),
        (r"\frac{1}{\cos^2 1} - \tan^2 1", "1"),
        (r"\frac{1}{\sin^2 3} - \cot^2 3", "1"),
        (r"(1+\pi)^2", r"1 + 2\pi + \pi^2"),
        (r"(1+\sqrt{2})^{-3}", r"5\sqrt{2} - 7"),
        (r"\frac{4}{1+\sqrt{5}}", r"\sqrt{5} - 1"),
        (r"\sin^2\frac{\pi}{5} + \cos^2\frac{\pi}{5}", "1"),
        (r"\sqrt{\pi - \pi\cos^2 1}", r"\sqrt{\pi}\sin 1"),
        (r"(2 - 2\cos^2 3)^{-\frac32}", r"\frac{1}{2\sqrt{2}\sin^3 3}"),
        (r"\frac{\tan^2 1}{(1 - \sin^2 1)\cos^4 1}", r"\frac{\tan^2 1}{\cos^6 1}"),
        (r"(\sin 1 + \cos 1)^2", r"1 + 2\sin 1\cos 1"),
        (r"(e+1)(e-1)", "e^2 - 1"),
    ],
)
def test_equal_numbers_have_one_form(one: str, other: str) -> None:
    with mpmath.workdps(40):
        assert close(by_mpmath(one), by_mpmath(other))
    assert exact(one) == exact(other)


@pytest.mark.parametrize(
    "zero",
    [
        r"\frac{1}{1+\pi} + \frac{\pi}{1+\pi} - 1",
        r"\frac{\pi^2}{(1+\pi)^2} + \frac{1+2\pi}{(1+\pi)^2} - 1",
        r"\frac{\ln 2}{\pi+\ln 2} + \frac{\pi}{\pi+\ln 2} - 1",
        r"\frac{1}{1+\pi} - \frac{1}{2+\pi} - \frac{1}{(1+\pi)(2+\pi)}",
        r"\frac{\pi^3}{(1+\pi)^3} - 1 + \frac{3\pi^2+3\pi+1}{(1+\pi)^3} + \frac{e}{e+1}"
        r" + \frac{1}{e+1} - 1",
        r"\frac{\sin^2 1}{e+1} + \frac{\cos^2 1}{e+1} - \frac{1}{e+1}",
        r"\frac{1+\sqrt[3]{2}}{(1+\sqrt[3]{2})^{\frac13}} - (1+\sqrt[3]{2})^{\frac23}",
    ],
)
def test_a_zero_is_recognised(zero: str) -> None:
    with mpmath.workdps(40):
        assert abs(by_mpmath(zero)) < mpmath.mpf(10) ** -35
    assert exact(zero).is_nothing


@pytest.mark.parametrize(
    "number",
    [r"\frac{1}{1+\pi} + \frac{\pi}{1+\pi} - 2", r"\pi - \frac{22}{7}", r"\frac{1}{1+\pi} - 0.24"],
)
def test_a_number_that_is_not_zero(number: str) -> None:
    c = exact(number)
    assert not c.is_nothing
    assert c.sign() == mpmath.sign(by_mpmath(number))
    assert c.settled() is c


@pytest.mark.parametrize(
    "hidden",
    [
        r"\sqrt{3+2\sqrt{2}} - 1 - \sqrt{2}",
        r"\sin 2 - 2\sin 1\cos 1",
        r"\arctan 2 + \arctan\frac12 - \frac{\pi}{2}",
    ],
)
def test_a_zero_that_is_not_proved_is_undecided(hidden: str) -> None:
    """It is neither 0 nor a number that is not 0, and no verdict follows
    from it: ``\\sum \\frac{c}{n} + \\frac{1}{n^2}`` converges for ``c = 0`` only."""
    with mpmath.workdps(40):
        assert abs(by_mpmath(hidden)) < mpmath.mpf(10) ** -35
    c = exact(hidden)
    assert not c.is_nothing
    for use in (c.sign, c.settled):
        with pytest.raises(UndecidedError):
            use()
    series = parse_latex(
        rf"\sum_{{n=1}}^{{\infty}} \left(\frac{{{hidden}}}{{n}} + \frac{{1}}{{n^2}}\right)"
    ).expr
    assert isinstance(series, Sum)
    with pytest.raises(UndecidedError):
        verdict(series.expr, series.var)


@pytest.mark.parametrize(
    ("body", "expected"),
    [
        # ((-1)^n + φ^{-2n})/n, the series of \ln(1-x-x^2) at the left end
        (
            r"\frac{\left(\left(\frac{1+\sqrt{5}}{2}\right)^n + (-1)^n\left(\frac{\sqrt{5}-1}{2}"
            r"\right)^n\right)\left(\frac{1-\sqrt{5}}{2}\right)^n}{n}",
            Verdict.CONDITIONAL,
        ),
        (r"\frac{\frac{1}{1+\pi}+\frac{\pi}{1+\pi}-1}{n}+\frac{1}{n^2}", Verdict.ABSOLUTE),
        (r"\frac{\sin^2 1+\cos^2 1-1}{n}+\frac{1}{n^2}", Verdict.ABSOLUTE),
        (r"\frac{\sin^2 1+\cos^2 1-2}{n}+\frac{1}{n^2}", Verdict.DIVERGENT),
        (r"\frac{\frac{1}{1+\pi}+\frac{\pi}{1+\pi}}{n}+\frac{1}{n^2}", Verdict.DIVERGENT),
    ],
)
def test_a_hidden_zero_does_not_change_the_verdict(body: str, expected: Verdict) -> None:
    series = parse_latex(rf"\sum_{{n=1}}^{{\infty}} \left({body}\right)").expr
    assert isinstance(series, Sum)
    assert verdict(series.expr, series.var) is expected


def test_numbers_are_printed_with_their_value() -> None:
    """Also with ``\\tan`` and ``\\cot`` for the quotients of sine and
    cosine."""
    sine, cosine = sine_cosine(ONE)
    rng = random.Random(56)
    for i, j in product(range(-3, 4), repeat=2):
        c = power(sine, Fraction(i)) * power(cosine, Fraction(j)) if i or j else ONE
        c = c.scaled(Fraction(rng.randint(1, 9), rng.randint(1, 9))) * (PI + of(2))
        shown = number_expr(c, named=True)
        assert shown is not None
        with mpmath.workdps(40):
            assert close(by_mpmath(to_latex(shown)), c.value()), to_latex(shown)


def test_the_arithmetic_agrees_with_mpmath() -> None:
    """Sums, products and inverses of random numbers from sines, roots, π and
    e; equal forms for ``(a + b)c`` and ``ac + bc``."""
    names = [r"\sin 1", r"\cos 1", r"\sqrt{2}", r"\sqrt{3}", r"\pi", "e", r"\ln 2", "1"]
    rng = random.Random(561)
    with mpmath.workdps(50):
        for _ in range(60):
            a, b, c = (
                exact(f"{rng.randint(1, 5)}{rng.choice(names)} - {rng.randint(1, 5)}")
                for _ in range(3)
            )
            assert close((a * b + c).value(), a.value() * b.value() + c.value())
            assert (a + b) * c == a * c + b * c
            assert close(inverse(a).value(), 1 / a.value())
            assert (inverse(a) * a + -ONE).is_nothing
            assert (a * inverse(b) + -(a * inverse(b))) == ZERO
