r"""Answers of differential equations that can be read: no page-long formulas, and formulas that
use the conditions given for the letters (docs/04 §4.8, ADR-0020).

An answer ``y = f(x)`` is put into the equation with mpmath: the letters and the constant are
numbers, and the derivative of ``f`` is compared with the right side."""

from __future__ import annotations

from typing import Any

import mpmath
import pytest
import sympy
from by_numbers import At, numbers, statuses, with_numbers

from incal.ir.nodes import Eq, Sym
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.solvers.integral.rational import is_beyond_roots

READABLE = 1200
"""Characters of LaTeX; a formula with the roots of a cubic had more than 20,000."""

LONG = [
    r"y'=y^3+y+1,\ y(0)=0",
    r"y'=\frac{1}{x^3+x+1}",
    r"y'=\frac{1}{x^3+x+1},\ y(0)=0",
    r"y'=\frac{1}{y}-y^2-1,\ y(1)=1",
    r"y'=y^3-3y+1",
    r"y'+\frac{y}{x^3+x+1}=0",
]


@pytest.mark.parametrize("latex", LONG)
def test_no_page_long_formula(latex: str) -> None:
    d = solve(latex)
    assert d["status"] == "full_steps"
    assert set(statuses(d["steps"])) <= {"passed", "numeric"}
    assert 0 < len(d["answer"]["latex"]) < READABLE


@pytest.mark.parametrize(
    ("latex", "beyond"),
    [
        (r"\frac{1}{x^3+x+1}", True),
        (r"-\frac{1}{x^3+x+1}", True),
        (r"-\frac{1}{x}-\frac{1}{x^3+x+1}", True),
        (r"\frac{1}{x^3+x+1}-\frac{2}{2x^3+2x+2}+\frac{1}{x}", False),  # it cancels
        (r"\frac{1}{x}+\frac{1}{x-1}+x^2", False),
        (r"\frac{\sin x}{x^3+x+1}", False),
        (r"\frac{x}{x^4+x^2+x}", True),  # x (x^3 + x + 1)
        (r"\frac{x^3+x+1}{x(x^3+x+1)}", False),
        (r"\frac{1}{x^3+2}", False),
        (r"\frac{1}{(x+1)^3-5}", False),
        (r"\frac{1}{x^3-1}", False),
        (r"\frac{1}{x^4+1}", False),
        (r"\frac{1}{x^2+x+1}", False),
        (r"x^3+x+1", False),
    ],
)
def test_cubics_without_a_short_root(latex: str, beyond: bool) -> None:
    e = parse_latex(latex).expr
    assert is_beyond_roots(e, Sym("x")) is beyond


def test_the_factors_are_sympys() -> None:
    """The cubics above that are said to have no short root have no factor with fractions."""
    x = sympy.Symbol("x")
    assert sympy.factor_list(x**3 + x + 1)[1] == [(x**3 + x + 1, 1)]
    assert [sympy.degree(f) for f, _ in sympy.factor_list(x**4 + x**2 + x)[1]] == [1, 3]


@pytest.mark.parametrize(
    ("latex", "start"),
    [
        (r"y'=\frac{1}{y}-y^2-1,\ y(1)=1", "y = 1 - (x - 1) + "),
        (r"y'=x^2-y^2,\ y(1)=0", "y = x - 1 + (x - 1)^{2} - "),
        (r"y''+(x-1)y'+y^2=0,\ y(1)=0,\ y'(1)=2", "y = 2(x - 1) - "),
    ],
)
def test_series_about_1_keep_their_brackets(latex: str, start: str) -> None:
    assert solve(latex)["answer"]["latex"].startswith(start)


GIVEN = [
    (r"y'=y^2+c,\ c>0", "c=3", "y^2+c"),
    (r"y'=y^2+c,\ c<0", "c=-3", "y^2+c"),
    (r"y'=y^2+2y+c,\ c<1", "c=-2", "y^2+2y+c"),
    (r"y'=y^2+2y+c,\ c>1", "c=2", "y^2+2y+c"),
    (r"y'=ay^2+by+c,\ b^2<4ac", "a=-1 b=1 c=-1", "ay^2+by+c"),
    (r"y'=ay^2+by+c,\ b^2>4ac", "a=-1 b=1 c=2", "ay^2+by+c"),
    (r"y'=a^2-y^2,\ a>0", "a=2", "a^2-y^2"),
    (r"y'=\sqrt{a^2-y^2},\ a>0", "a=2", r"\sqrt{a^2-y^2}"),
    (r"y'=\frac{1}{x^2+c},\ c<0", "c=-3", r"\frac{1}{x^2+c}"),
    (r"y'=\frac{1}{\sqrt{c-x^2}},\ c>0", "c=3", r"\frac{1}{\sqrt{c-x^2}}"),
    (r"y'=g-ky^2,\ g>0,\ k>0,\ y(0)=0", "g=3 k=2", "g-ky^2"),
]


@pytest.mark.parametrize(("latex", "values", "right"), GIVEN)
def test_conditions_on_letters_give_a_formula(latex: str, values: str, right: str) -> None:
    d = solve(latex)
    assert d["status"] == "full_steps"
    assert set(statuses(d["steps"])) <= {"passed", "numeric"}
    places = 0
    for part in d["answer"]["latex"].split(r" \text{ or } "):
        solution = parse_latex(part).expr
        assert isinstance(solution, Eq)
        assert solution.lhs == Sym("y")
        places += _fits(solution.rhs, right, numbers(values))
    assert places >= 6


def _fits(formula: Any, right: str, at: At) -> int:
    """How many places were compared; the equation holds at each of them."""
    x, y = sympy.symbols("x y", real=True)
    f, compared = with_numbers(formula, {**at, "C": sympy.Rational(1, 7)}), 0
    slope = with_numbers(parse_latex(right).expr, at)

    def value(v: Any) -> Any:
        return mpmath.mpmathify(f.subs(x, sympy.Float(v, 40)).evalf(40))

    for v in (mpmath.mpf(k) / 13 for k in range(-9, 10, 2)):
        near = [value(v + h) for h in (-0.05, 0, 0.05)]
        if any(abs(mpmath.im(w)) > 0 or abs(w) > 50 for w in near):
            continue
        expected = slope.subs({x: sympy.Float(v, 40), y: sympy.Float(near[1], 30)}).evalf(20)
        with mpmath.workdps(15):  # the values have twice as many digits, as ``diff`` needs
            found = mpmath.diff(value, v)
        assert abs(found - mpmath.mpmathify(expected)) < mpmath.mpf(10) ** -6
        compared += 1
    return compared
