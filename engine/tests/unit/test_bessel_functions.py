r"""``J_n(x)`` as a function (work package P5.16): how it is read, and what is found with it.

A name with brackets after it can be a product, too. The numbers of the answers are compared
with mpmath's Bessel functions."""

from __future__ import annotations

import mpmath
import pytest

from incal.ir.nodes import Apply, Int, Mul, Sym
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.verify.evaluate import mp_value
from incal.verify.mellin_values import _turned, _value  # one digit loss is tested here

T = mpmath.mpf(7) / 10


def answer(problem: str, task: str = "auto") -> str:
    document = solve(problem, task)
    assert document["answer"] is not None, document["error"]
    return str(document["answer"]["latex"])


def test_a_bessel_function_is_stated_as_an_assumption() -> None:
    parsed = parse_latex(r"J_0(3t)")
    assert isinstance(parsed.expr, Apply)
    assert parsed.expr.args[0] == Int(0)
    assert [(a.id, a.chosen) for a in parsed.assumptions] == [("bessel", "function")]
    text = solve(r"\frac{d}{dt}J_0(3t)")["assumptions"]
    assert any("Bessel" in a["message"] for a in text)


def test_the_reading_can_be_changed() -> None:
    parsed = parse_latex(r"J_0(3t)", {"bessel": "product"})
    assert isinstance(parsed.expr, Mul)
    assert Sym("J_0") in parsed.expr.factors


@pytest.mark.parametrize(
    ("problem", "value"),
    [
        (r"\frac{d}{dx}J_0(3x)", lambda x: -3 * mpmath.besselj(1, 3 * x)),
        (r"\frac{d}{dx}J_2(x)", lambda x: mpmath.diff(lambda v: mpmath.besselj(2, v), x)),
        (r"\frac{d}{dx}J_1^2(x)", lambda x: mpmath.diff(lambda v: mpmath.besselj(1, v) ** 2, x)),
        (r"J_0'(x)", lambda x: -mpmath.besselj(1, x)),
        (r"\frac{d}{dx}\left(J_1x+J_2\right)", None),  # letters
    ],
)
def test_derivatives(problem: str, value: object) -> None:
    printed = answer(problem)
    if value is None:
        assert printed == "J_{1}"
        return
    assert callable(value)
    with mpmath.workdps(30):
        found = mp_value(parse_latex(printed).expr, {Sym("x"): T})
        assert mpmath.almosteq(found, value(T), 1e-20)


def test_a_wave_with_another_phase() -> None:
    """``J_n(u)`` turned by a quarter is ``Y_n(u)``, and turned by nothing it is itself."""
    for digits in (30, 45):
        with mpmath.workdps(digits):
            near = mpmath.mpf(10) ** (5 - digits)
            for n in (mpmath.mpf(0), mpmath.mpf(3), mpmath.mpf("1.37")):
                for u in (mpmath.mpf(8), mpmath.mpf(60), mpmath.mpf(200)):
                    assert abs(_turned(n, u, u) - mpmath.besselj(n, u)) < near
                    turned = _turned(n, u, u - mpmath.pi / 2)
                    assert abs(turned - mpmath.bessely(n, u)) < near


def test_functions_that_are_too_small_for_a_number() -> None:
    x = Sym("x")
    far = {x: mpmath.mpf(10) ** 160}
    assert _value(parse_latex(r"x\operatorname{erfc}(x)").expr, far) == 0
    assert _value(parse_latex("1+e^{-2x^3}").expr, far) == 1
