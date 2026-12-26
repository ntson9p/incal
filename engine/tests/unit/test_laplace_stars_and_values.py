r"""Two textbook forms of Laplace problems (ADR-0021 §2 and §3): the star of a convolution,
``\mathcal{L}\{e^t * \sin t\}``, and values at 0 next to a transform,
``\mathcal{L}\{y'' - 3y' + 2y\},\ y(0) = 1,\ y'(0) = 2``.

The expected numbers are integrals of the written functions (mpmath). For a function
without a formula the test takes one that has the given values."""

from __future__ import annotations

from collections.abc import Callable
from typing import Any

import mpmath
import pytest

from incal.ir.nodes import Apply, Eq, Integral, Transform
from incal.ir.subst import substitute
from incal.oracle.sympy_adapter import to_sympy
from incal.parse import parse_latex
from incal.parse.errors import ParseError
from incal.pipeline import solve
from incal.verify.odes import Given
from incal.verify.transforms import Checker

Function = Callable[[Any], Any]


def value(latex: str, **at: float) -> Any:
    """The number that a printed formula has at ``s = …``."""
    found: Any = to_sympy(parse_latex(latex).expr)
    put = {x: at[x.name] for x in found.free_symbols if x.name in at}
    return mpmath.mpf(str(found.subs(put).evalf(25)))


def integral(f: Function, s: float, cuts: tuple[float, ...] = ()) -> Any:
    with mpmath.workdps(20):
        return mpmath.quad(lambda t: mpmath.exp(-s * t) * f(t), [0, *cuts, 2, 10, mpmath.inf])


def same(a: Any, b: Any) -> bool:
    return bool(abs(a - b) <= 1e-9 * max(1, abs(b)))


# -- convolutions --------------------------------------------------------------------------
E, SIN, COS = mpmath.exp, mpmath.sin, mpmath.cos
STARS: list[tuple[str, list[tuple[Function, tuple[float, ...]]]]] = [
    (r"\mathcal{L}\{e^{t}*\sin t\}", [(E, ()), (SIN, ())]),
    (r"\mathcal{L}\{(t*e^{-2t})\}", [(lambda t: t, ()), (lambda t: E(-2 * t), ())]),
    (r"\mathcal{L}\{3t^2 \ast \cos 2t\}", [(lambda t: 3 * t * t, ()), (lambda t: COS(2 * t), ())]),
    (r"\mathcal{L}\{t*t*t\}", [(lambda t: t, ())] * 3),
    (r"\mathcal{L}\{1*\cos t\}", [(lambda _: 1, ()), (COS, ())]),
    (r"\mathcal{L}\{-t*\cos t\}", [(lambda t: -t, ()), (COS, ())]),
    (r"\mathcal{L}\{(f*g)(t)\},\ f(t)=t,\ g(t)=e^{-t}", [(lambda t: t, ()), (lambda t: E(-t), ())]),
    (r"\mathcal{L}\{e^{-t}*u(t-1)\}", [(lambda t: E(-t), ()), (lambda t: 1.0 * (t > 1), (1,))]),
    (r"\mathcal{L}\{\ln t * e^{t}\}", [(mpmath.log, ()), (E, ())]),
    (r"\mathcal{L}\{\frac{\sin t}{t}*e^{t}\}", [(mpmath.sinc, ()), (E, ())]),
    (r"\mathcal{L}\{(1+t)*(1-t)\}", [(lambda t: 1 + t, ()), (lambda t: 1 - t, ())]),
]


@pytest.mark.parametrize(("latex", "factors"), STARS)
def test_the_transform_of_a_convolution_is_the_product(
    latex: str, factors: list[tuple[Function, tuple[float, ...]]]
) -> None:
    doc = solve(latex)
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None
    for s in (2.3, 3.9):
        wanted = mpmath.fprod(integral(f, s, cuts) for f, cuts in factors)
        assert same(value(doc["answer"]["latex"], s=s, gamma=float(mpmath.euler)), wanted)


def test_the_star_belongs_to_the_nearest_product_and_binds_more_than_a_sum() -> None:
    doc = solve(r"\mathcal{L}\{2t*\sin 3t+t^2\}")
    assert doc["answer"] is not None
    for s in (1.4, 2.6):
        wanted = integral(lambda t: 2 * t, s) * integral(lambda t: SIN(3 * t), s)
        wanted += integral(lambda t: t * t, s)
        assert same(value(doc["answer"]["latex"], s=s), wanted)


@pytest.mark.parametrize("latex", [r"(f*g)(t)", r"f*g", r"f(t)*g(t)", r"(f\ast g)(t)"])
def test_functions_without_a_formula(latex: str) -> None:
    doc = solve(rf"\mathcal{{L}}\{{{latex}\}}")
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == "F(s)G(s)"


def test_the_letter_of_the_integral_is_a_new_one() -> None:
    expr = parse_latex(r"\mathcal{L}\{\tau t*e^{t}\}").expr
    assert isinstance(expr, Transform)
    assert isinstance(expr.expr, Integral)
    assert expr.expr.var.name == "v"


@pytest.mark.parametrize(
    "latex", [r"2*3", r"\int x*x\,dx", r"\mathcal{L}^{-1}\{\frac{1}{s}*\frac{1}{s}\}", "x*y=4"]
)
def test_a_star_somewhere_else_is_refused_with_a_reason(latex: str) -> None:
    with pytest.raises(ParseError) as caught:
        parse_latex(latex)
    assert caught.value.key == "parse-unsupported"
    assert r"\cdot" in str(caught.value)


@pytest.mark.parametrize("latex", [r"\mathcal{L}\{*t\}", r"\mathcal{L}\{t*\}"])
def test_a_star_without_a_function_is_refused(latex: str) -> None:
    with pytest.raises(ParseError):
        parse_latex(latex)


def test_only_the_largest_number_is_shown() -> None:
    for latex in (r"\mathcal{L}\{\ln t+e^{t}\}", r"\mathcal{L}\{\ln t * e^{t}\}"):
        assert [c["latex"] for c in solve(latex)["conditions"]] == ["s > 1"]


# -- values at 0 -----------------------------------------------------------------------------
def one(t: Any) -> Any:  # one(0) = 1, one'(0) = 2, one''(0) = -4
    return 1 + 2 * SIN(t) - 2 * t * t * E(-t)


def one_1(t: Any) -> Any:
    return 2 * COS(t) + (2 * t * t - 4 * t) * E(-t)


def one_2(t: Any) -> Any:
    return -2 * SIN(t) + (-2 * t * t + 8 * t - 4) * E(-t)


VALUES: list[tuple[str, Function]] = [
    (
        r"\mathcal{L}\{y''-3y'+2y\},\ y(0)=1,\ y'(0)=2",
        lambda t: one_2(t) - 3 * one_1(t) + 2 * one(t),
    ),
    (r"\mathcal{L}\{y''\} \text{ with } y(0)=1,\ y'(0)=2", one_2),
    (r"\mathcal{L}\{y'\},\ y(0)=1", one_1),
    (r"\mathcal{L}\{y'(t)+4y(t)\},\ 1=y(0)", lambda t: one_1(t) + 4 * one(t)),
    (r"\mathcal{L}\{\frac{d^2y}{dt^2}+y\},\ y(0)=1,\ y'(0)=2", lambda t: one_2(t) + one(t)),
    (r"\mathcal{L}\{e^{2t}y'\},\ y(0)=1", lambda t: E(2 * t) * one_1(t)),
    (r"\mathcal{L}\{ty''\},\ y(0)=1,\ y'(0)=2", lambda t: t * one_2(t)),
    (r"\mathcal{L}\{y'+e^{-t}\},\ y(0)=1", lambda t: one_1(t) + E(-t)),
]


@pytest.mark.parametrize(("latex", "function"), VALUES)
def test_the_given_values_are_put_in(latex: str, function: Function) -> None:
    doc = solve(latex)
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None
    printed = doc["answer"]["latex"]
    assert "y(0)" not in printed and "y'(0)" not in printed
    for s in (3.1, 4.6):
        put = {
            "Y(s - 2)": integral(one, s - 2),
            "Y(s)": integral(one, s),
            "Y'(s)": -integral(lambda t: t * one(t), s),
        }
        text = printed
        for name, number in put.items():
            text = text.replace(name, rf"\left({mpmath.nstr(number, 18)}\right)")
        assert same(value(text, s=s), integral(function, s)), printed


def test_a_value_that_is_not_given_stays() -> None:
    doc = solve(r"\mathcal{L}\{y''+4y\},\ y'(0)=2")
    assert doc["answer"] is not None
    assert "y(0)" in doc["answer"]["latex"]
    assert "y'(0)" not in doc["answer"]["latex"]


def test_the_task_laplace_reads_the_same_values() -> None:
    a = solve(r"y''+y,\ y(0)=1,\ y'(0)=2", "laplace")
    b = solve(r"\mathcal{L}\{y''+y\},\ y(0)=1,\ y'(0)=2")
    assert a["answer"] == b["answer"]
    assert [x["after"] for x in a["steps"]] == [x["after"] for x in b["steps"]]


def test_letters_and_two_functions() -> None:
    doc = solve(r"\mathcal{L}\{x'+y'\},\ x(0)=a,\ y(0)=2")
    assert doc["answer"] is not None
    printed = doc["answer"]["latex"].replace("X(s)", "(3.5)").replace("Y(s)", "(1.25)")
    assert same(value(printed, s=3.0, a=0.7), 3 * 3.5 - 0.7 + 3 * 1.25 - 2)


@pytest.mark.parametrize(
    "latex",
    [
        r"\mathcal{L}\{y'\},\ y(1)=5",
        r"\mathcal{L}\{y'\},\ y(0)=t",
        r"\mathcal{L}\{y'\},\ y(0)=s",
        r"\mathcal{L}\{y'\},\ y(0)=1,\ y(0)=2",
        r"\mathcal{L}\{f'(t)\},\ f(t)=t^2,\ f(0)=0",
    ],
)
def test_values_that_do_not_fit_are_refused(latex: str) -> None:
    doc = solve(latex)
    assert doc["answer"] is None
    assert doc["error_key"] == "route-transform-form"


@pytest.mark.parametrize("change", ["other value", "other sign", "forgotten"])
def test_a_wrong_value_is_not_accepted(change: str) -> None:
    from incal.pipeline_transforms import with_first_values  # noqa: PLC0415

    goal = parse_latex(r"\mathcal{L}\{y''-3y'+2y\},\ y(0)=1,\ y'(0)=2").expr.items[0]  # type: ignore[attr-defined]
    y0, y1 = parse_latex("1").expr, parse_latex("2").expr
    given = (Given("y", 0, y0, y0), Given("y", 1, y0, y1))
    checker = with_first_values(Checker(goal.var, goal.target, names={"Y": "y"}), given)
    name = Apply("Y", (goal.target,))
    letter = parse_latex("Y").expr
    texts = {
        "right": "(s^2-3s+2)Y - s + 1",
        "other value": "(s^2-3s+2)Y - s + 2",
        "other sign": "(s^2-3s+2)Y + s + 1",
        "forgotten": "(s^2-3s+2)Y - s - 2",
    }
    right, wrong = (
        substitute(parse_latex(texts[k]).expr, {letter: name}) for k in ("right", change)
    )
    assert checker.holds(goal, right).status.value in ("passed", "numeric")
    assert checker.holds(goal, wrong).status.value == "failed"
    assert not isinstance(right, Eq)
