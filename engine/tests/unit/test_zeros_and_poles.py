r"""Numerical values of trigonometric functions exactly at their zeros and
poles: ``\sin\pi`` is 0 and ``\sec\frac{3\pi}{2}`` has no value, although
rounding gives ``10^{-51}`` and ``10^{50}``."""

from __future__ import annotations

from fractions import Fraction

import mpmath
import pytest
import sympy

from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.verify.evaluate import mp_value

NAMES = ("sin", "cos", "tan", "cot", "sec", "csc")


@pytest.mark.parametrize("dps", [30, 50, 150])
@pytest.mark.parametrize("fn", NAMES)
def test_multiples_of_pi(fn: str, dps: int) -> None:
    for top in range(-13, 14):
        for below in (1, 2, 3, 4, 6):
            latex = rf"\{fn}\left(\frac{{{top}\pi}}{{{below}}}\right)"
            e = parse_latex(latex).expr
            exact = getattr(sympy, fn)(sympy.Rational(top, below) * sympy.pi)
            with mpmath.workdps(dps):
                found = mp_value(e, {})
                if exact.is_finite is False:
                    assert found is None, latex
                    continue
                assert found is not None, latex
                wanted = mpmath.mpf(str(exact.evalf(dps + 5)))
                assert abs(found - wanted) < mpmath.mpf(10) ** (3 - dps), latex
                assert (found == 0) is (exact == 0), latex


@pytest.mark.parametrize("fn", NAMES)
@pytest.mark.parametrize("k", [6, 12, 20])
def test_near_a_zero_or_a_pole_the_value_stays(fn: str, k: int) -> None:
    """``10^{-k}`` from the zero or the pole there is a value."""
    for quarter in range(5):
        latex = rf"\{fn}\left(\frac{{{quarter}\pi}}{{2}}+\frac{{1}}{{10^{{{k}}}}}\right)"
        e = parse_latex(latex).expr
        exact = to_sympy(e).evalf(40)
        with mpmath.workdps(50):
            found = mp_value(e, {})
            wanted = mpmath.mpf(str(exact))
            assert found is not None
            assert found != 0
            assert abs(found - wanted) < abs(wanted) * mpmath.mpf(10) ** -25


def test_a_tiny_argument_is_no_zero() -> None:
    e = parse_latex(r"\sin x").expr
    x = next(iter(e.free_symbols()))
    with mpmath.workdps(50):
        tiny = mpmath.mpf(10) ** -400
        assert abs(mp_value(e, {x: tiny}) / tiny - 1) < mpmath.mpf(10) ** -40


@pytest.mark.parametrize(
    "f",
    [
        r"\sec(\pi x)",
        r"\csc(\pi x)",
        r"\cot(\pi x)",
        r"\tan(\pi x)",
        r"\frac{1}{\sin(\pi x)}",
        r"\frac{1}{1+\cos(\pi x)}",
        r"\sec\left(\frac{\pi x}{2}\right)",
        r"\csc^2\left(\frac{\pi x}{3}\right)",
        r"x\sec(2\pi x)",
    ],
)
def test_derivatives_with_poles_at_whole_numbers(f: str) -> None:
    doc = solve(rf"\frac{{d}}{{dx}}\left({f}\right)")
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None
    x = sympy.Symbol("x", real=True)
    wanted = to_sympy(parse_latex(f).expr).diff(x)
    found = to_sympy(parse_latex(doc["answer"]["latex"]).expr)
    for q in (Fraction(1, 7), Fraction(5, 11), Fraction(-13, 9), Fraction(29, 8)):
        at = sympy.Rational(q.numerator, q.denominator)
        assert abs((wanted - found).subs(x, at).evalf(30)) < sympy.Float("1e-25", 30)
