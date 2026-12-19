from __future__ import annotations

import pytest

from incal.ir.build import E, add, apply, frac, mul, power, sin, sqrt, sym
from incal.ir.nodes import (
    Derivative,
    Eq,
    Expr,
    Frac,
    Int,
    Integral,
    Limit,
    Meta,
    Ne,
    Neg,
    Pow,
    Root,
)
from incal.parse import parse_latex
from incal.present.latex import to_latex
from incal.present.text import to_text

x = sym("x")

CASES: list[tuple[Expr, str, str]] = [
    (
        add(mul(Int(3), power(x, 2)), mul(Int(5), x), Neg(Int(7))),
        "3x^{2} + 5x - 7",
        "3*x^2 + 5*x - 7",
    ),
    (frac(add(x, Int(1)), mul(Int(2), x)), "\\frac{x + 1}{2x}", "(x + 1)/(2*x)"),
    (sqrt(x), "\\sqrt{x}", "sqrt(x)"),
    (Root(x, Int(3)), "\\sqrt[3]{x}", "root(x, 3)"),
    (apply("log", Int(2), x), "\\log_{2}(x)", "log(2, x)"),
    (apply("abs", x), "\\left|x\\right|", "abs(x)"),
    (mul(Int(2), Pow(E, x)), "2e^{x}", "2*e^x"),
    (Eq(x, Int(1)), "x = 1", "x = 1"),
    (Derivative(power(x, 3), x, 2), "\\frac{d^{2}}{dx^{2}}(x^{3})", "d^2/dx^2(x^3)"),
    (mul(Int(2), Int(3)), "2 \\cdot 3", "2*3"),
    (power(add(x, Int(1)), 2), "(x + 1)^{2}", "(x + 1)^2"),
    (Neg(power(x, 2)), "-x^{2}", "-x^2"),
    (add(x, Int(-3)), "x - 3", "x - 3"),
    (Pow(sin(x), Int(2)), "(\\sin x)^{2}", "sin(x)^2"),
    (Neg(Frac(Int(1), Int(2))), "-\\frac{1}{2}", "-(1/2)"),
]


@pytest.mark.parametrize(("expr", "latex", "text"), CASES)
def test_printers(expr: Expr, latex: str, text: str) -> None:
    assert to_latex(expr) == latex
    assert to_text(expr) == text


def test_cdot_between_number_and_derivative() -> None:
    e = mul(Int(3), Derivative(power(x, 2), x))
    assert to_latex(e) == "3 \\cdot \\frac{d}{dx}(x^{2})"


def test_highlights_wrap_paths() -> None:
    e = add(mul(Int(3), power(x, 2)), Int(1))
    out = to_latex(e, {(0,): 1, (0, 1, 1): 2})
    assert out == "\\htmlClass{hl-1}{3x^{\\htmlClass{hl-2}{2}}} + 1"


def test_highlights_do_not_change_cdot_decisions() -> None:
    e = mul(Int(2), Int(3))
    assert to_latex(e, {(1,): 1}) == "2 \\cdot \\htmlClass{hl-1}{3}"


def test_calculus_nodes_and_relations() -> None:
    assert to_latex(Integral(x, x)) == "\\int x\\,dx"
    assert to_latex(Integral(power(x, 2), x, Int(0), Int(1))) == "\\int_{0}^{1} x^{2}\\,dx"
    assert to_latex(Limit(frac(Int(1), x), x, Int(0), "+")) == "\\lim_{x\\to 0^{+}} \\frac{1}{x}"
    assert to_latex(Ne(x, Int(0))) == "x \\neq 0"
    assert to_text(Ne(x, Int(0))) == "x != 0"


def test_function_forms() -> None:
    assert to_latex(Pow(sin(x), Int(2), Meta(hints=("fn_power",)))) == "\\sin^{2} x"
    assert to_latex(apply("f", x)) == "f(x)"
    assert to_latex(mul(sin(x), x)) == "\\sin(x)x"
    assert to_latex(sin(add(x, Int(1)))) == "\\sin(x + 1)"
    assert to_latex(apply("exp", x)) == "e^{x}"
    assert to_latex(sym("theta")) == "\\theta"
    assert to_latex(sym("speed")) == "\\mathrm{speed}"


def test_color_mode() -> None:
    out = to_latex(add(x, Int(1)), {(1,): 1}, color=True)
    assert out.startswith("x + {\\color{")


def test_negative_factors_get_parentheses() -> None:
    assert to_latex(mul(Int(3), Neg(x))) == "3(-x)"
    assert to_latex(add(x, Neg(add(x, Int(1))))) == "x - (x + 1)"


def test_function_power_minus_one_is_not_inverse_notation() -> None:
    e = Pow(sin(x), Neg(Int(1)), Meta(hints=("fn_power",)))
    assert to_latex(e) == "(\\sin x)^{-1}"
    assert parse_latex(to_latex(e)).expr == e
