r"""Decimal values of a solution: ``y(1) \approx 1.5341`` for ``y' = \sin(xy)`` with ``y(0) =
1`` (ADR-0020 §4).

The references are values of ``mpmath.odefun``, which follows the solution with its Taylor
series, and closed forms."""

from __future__ import annotations

import re
from collections.abc import Callable
from fractions import Fraction
from typing import Any

import mpmath
import pytest

from incal.core.steps import VStatus
from incal.ir.nodes import Apply, Approx, Dec, Expr, Int, Neg, Sym
from incal.parse import parse_latex
from incal.router.odes import ode_problem
from incal.verify.intervals import UnsupportedError
from incal.verify.ode_numbers import check_values, values_at
from incal.verify.odes import Ode

Slopes = Callable[[Any, list[Any]], list[Any]]


def equation(source: str) -> Ode:
    problem = ode_problem(parse_latex(source).expr, "solve")
    assert problem.ode is not None
    return problem.ode


def claims(said: str) -> tuple[Expr, ...]:
    """``y(1) = 1.5341, y(2) = 1.8224`` as claims of decimal values"""
    out = []
    for name, place, value in re.findall(r"(\w)\((.*?)\) = ([-.\w]*)", said):
        out.append(Approx(Apply(name, (number(place),)), number(value)))
    return tuple(out)


def number(text: str) -> Expr:
    inner = Sym(text) if text.isalpha() else Dec(text) if "." in text else Int(int(text))
    if not text.startswith("-"):
        return inner
    return Neg(number(text[1:]))


def _damped(_: Any, y: list[Any]) -> list[Any]:
    return [y[1], (y[1] - mpmath.exp(-y[0])) / 2]


def _hunters(_: Any, z: list[Any]) -> list[Any]:
    return [z[0] - z[0] * z[1], z[0] * z[1] - z[1]]


FOLLOWED: list[tuple[str, Slopes, Any, list[Any]]] = [
    (r"y'=\sin(xy),\ y(0)=1", lambda x, y: [mpmath.sin(x * y[0])], 0, [1]),
    (r"y'+y\cos x=x^2,\ y(0)=1", lambda x, y: [x**2 - y[0] * mpmath.cos(x)], 0, [1]),
    (r"y''=xy,\ y(0)=1,\ y'(0)=0", lambda x, y: [y[1], x * y[0]], 0, [1, 0]),
    (r"y''+\sin y=0,\ y(0)=1,\ y'(0)=0", lambda x, y: [y[1], -mpmath.sin(y[0])], 0, [1, 0]),
    (
        r"2y''=y'-e^{-y},\ y(1)=0,\ y'(1)=1",
        lambda x, y: [y[1], (y[1] - mpmath.exp(-y[0])) / 2],
        1,
        [0, 1],
    ),
    (r"xy'=\cos y,\ y(\pi)=2", lambda x, y: [mpmath.cos(y[0]) / x], mpmath.pi, [2]),
    (
        r"x'=x-xy,\ y'=xy-y,\ x(0)=2,\ y(0)=1",
        lambda t, z: [z[0] - z[0] * z[1], z[0] * z[1] - z[1]],
        0,
        [2, 1],
    ),
]


@pytest.mark.parametrize(
    ("source", "slopes", "start", "values"), FOLLOWED, ids=[f[0] for f in FOLLOWED]
)
def test_values_agree_with_another_method(
    source: str, slopes: Slopes, start: Any, values: list[Any]
) -> None:
    places = [Fraction(7, 2), Fraction(4)] if start == mpmath.pi else [Fraction(3, 2), Fraction(2)]
    found = values_at(equation(source), places)
    assert [p for p, _ in found] == places
    with mpmath.workdps(25):
        reference = mpmath.odefun(slopes, start, values)
        for place, z in found:
            wanted = reference(mpmath.mpf(place.numerator) / place.denominator)
            for a, b in zip(z, wanted, strict=True):
                assert abs(a - b) < mpmath.mpf(10) ** -13 * max(1, abs(b))


@pytest.mark.parametrize(
    ("source", "reached"),
    [
        (r"y'=y^2,\ y(0)=1", ["0.25", "0.5", "0.9"]),  # 1/(1 - x)
        (r"y'=1+y^2,\ y(0)=0", ["0.25", "0.5", "0.9", "1"]),  # tan x
        (r"y'=-\frac{x}{y},\ y(0)=1", ["0.25", "0.5", "0.9"]),  # sqrt(1 - x^2)
        (r"y'=\frac{y}{x-1},\ y(0)=1", ["0.25", "0.5", "0.9"]),  # the equation has no value at 1
        (r"y'=\ln y,\ y(0)=\frac{1}{2}", ["0.25"]),  # y is 0 at -li(1/2) = 0.3787
        (r"y'=\sqrt{x},\ y(0)=1", ["0.25", "0.5", "0.9", "1", "2"]),
    ],
)
def test_no_value_is_given_behind_the_end_of_a_solution(source: str, reached: list[str]) -> None:
    places = [Fraction(p) for p in ("0.25", "0.5", "0.9", "1", "2")]
    assert [p for p, _ in values_at(equation(source), places)] == [Fraction(p) for p in reached]


def test_values_before_the_starting_place() -> None:
    found = values_at(equation(r"y'=y,\ y(0)=1"), [Fraction(-1), Fraction(-3)])
    with mpmath.workdps(25):
        for place, (v,) in found:
            assert abs(v - mpmath.exp(int(place))) < mpmath.mpf(10) ** -14


@pytest.mark.parametrize(
    ("source", "said", "status"),
    [
        (r"y'=y,\ y(0)=1", r"y(1) = 2.7183", VStatus.NUMERIC),
        (r"y'=y,\ y(0)=1", r"y(1) = 2.7182", VStatus.FAILED),
        (
            r"y'=y,\ y(0)=1",
            r"y(1) = 2.718282, y(2) = 7.3891",
            VStatus.NUMERIC,
        ),
        (
            r"y'=y,\ y(0)=1",
            r"y(1) = 2.718282, y(2) = 7.3890",
            VStatus.FAILED,
        ),
        (r"y'=y,\ y(0)=1", r"y(-1) = 0.3679", VStatus.NUMERIC),
        (r"y'=-y,\ y(0)=-1", r"y(1) = -0.3679", VStatus.NUMERIC),
        (r"y'=-y,\ y(0)=-1", r"y(1) = 0.3679", VStatus.FAILED),
        (
            r"y'=y^2,\ y(0)=1",
            r"y(2) = -1.0000",
            VStatus.FAILED,
        ),  # not -1/(x - 1)
        (r"y'=\frac{1}{x-1},\ y(0)=0", r"y(2) = 0.0000", VStatus.FAILED),
    ],
)
def test_checks_of_decimal_values(source: str, said: str, status: VStatus) -> None:
    assert check_values(equation(source), claims(said)).status is status


@pytest.mark.parametrize(
    ("source", "said"),
    [
        (r"y'=ky,\ y(0)=1", r"y(1) = 1.0000"),  # a letter
        (r"y''=y,\ y(0)=1", r"y(1) = 1.0000"),  # y'(0) is not known
        (r"y''=y,\ y(0)=1,\ y(1)=2", r"y(1) = 2.0000"),  # two places
        (r"(y')^2=y,\ y(0)=1", r"y(1) = 2.2500"),  # two slopes
        (r"y'=y,\ y(0)=1", r"y(1) = e"),
    ],
)
def test_other_questions_are_not_judged(source: str, said: str) -> None:
    with pytest.raises(UnsupportedError):
        check_values(equation(source), claims(said))
