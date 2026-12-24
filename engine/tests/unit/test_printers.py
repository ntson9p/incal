from __future__ import annotations

import pytest

from incal.ir.build import E, add, apply, frac, mul, power, sin, sqrt, sym
from incal.ir.nodes import (
    EMPTY_SET,
    INTEGERS,
    REALS,
    And,
    Apply,
    Const,
    ConstKind,
    Dec,
    Derivative,
    Eq,
    Expr,
    FiniteSet,
    Frac,
    Ge,
    In,
    Int,
    Integral,
    Interval,
    Limit,
    Meta,
    Ne,
    Neg,
    Or,
    Pow,
    Rat,
    Root,
    Union,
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
    (Neg(Frac(Int(1), Int(2))), "-\\frac{1}{2}", "-1/2"),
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


FN_POWER = Meta(hints=("fn_power",))


def _fn_power(fn: str, arg: Expr, n: int) -> Expr:
    return Pow(apply(fn, arg), Int(n), FN_POWER)


def _round_trips(e: Expr) -> None:
    assert parse_latex(to_latex(e)).expr == e, to_latex(e)


def test_fraction_base_gets_brackets() -> None:
    # On a bare \frac the exponent would sit on the denominator.
    base = frac(add(x, Int(1)), add(Int(1), Neg(x)))
    e = Pow(base, Neg(frac(Int(1), Int(2))))
    assert to_latex(e) == "\\left(\\frac{x + 1}{1 - x}\\right)^{-\\frac{1}{2}}"
    assert to_latex(Pow(Rat(1, 2), x)) == "\\left(\\frac{1}{2}\\right)^{x}"
    assert to_latex(Pow(Rat(-1, 2), x)) == "\\left(-\\frac{1}{2}\\right)^{x}"
    assert to_text(Pow(Rat(1, 2), x)) == "(1/2)^x"
    assert to_text(Pow(x, Rat(1, 2))) == "x^(1/2)"
    assert to_text(Frac(x, Rat(1, 2))) == "x/(1/2)"
    for e in (Pow(base, Int(2)), Pow(frac(x, Int(2)), x)):
        _round_trips(e)


def test_function_power_argument_brackets_like_the_function() -> None:
    # One rule for f(u) and f^n(u): no brackets for a symbol or a number.
    assert to_latex(_fn_power("cos", power(x, 2), 2)) == "\\cos^{2}(x^{2})"
    assert to_latex(apply("cos", power(x, 2))) == "\\cos(x^{2})"
    assert to_latex(_fn_power("sech", frac(x, Int(2)), 2)) == (
        "\\operatorname{sech}^{2}\\left(\\frac{x}{2}\\right)"
    )
    assert to_latex(_fn_power("sec", mul(Int(5), x), 2)) == "\\sec^{2}(5x)"
    assert to_latex(_fn_power("sin", x, 2)) == "\\sin^{2} x"
    inner = power(add(x, Int(1)), 3)  # \sin^{2}(x+1)^{3} would read as (\sin^{2}(x+1))^{3}
    assert to_latex(_fn_power("sin", inner, 2)) == "\\sin^{2}((x + 1)^{3})"
    for e in (
        _fn_power("cos", power(x, 2), 2),
        _fn_power("sech", frac(x, Int(2)), 2),
        _fn_power("sin", inner, 2),
        mul(_fn_power("cos", power(x, 2), 2), sym("y")),
    ):
        _round_trips(e)


def test_products_of_functions_print_as_in_textbooks() -> None:
    # A function name ends a bare argument (docs/04 §2): \sin x\cos x is
    # \sin(x)\cos(x); any other factor would be absorbed (\sin x y = \sin(xy)).
    cos_x, ln_x = apply("cos", x), apply("ln", x)
    cases = [
        (mul(sin(x), cos_x), "\\sin x\\cos x"),
        (mul(apply("sec", x), apply("tan", x)), "\\sec x\\tan x"),
        (mul(Int(3), _fn_power("tan", x, 2), _fn_power("sec", x, 2)), "3\\tan^{2} x\\sec^{2} x"),
        (mul(x, cos_x, ln_x), "x\\cos x\\ln x"),
        (mul(apply("ln", Int(5)), cos_x), "\\ln 5\\cos x"),
        (mul(sin(x), apply("sech", x)), "\\sin x\\operatorname{sech} x"),
        (mul(sin(x), apply("log", Int(2), x)), "\\sin x\\log_{2}(x)"),
        (mul(_fn_power("cos", add(mul(Int(2), x), Int(1)), 3), sin(x)), "\\cos^{3}(2x + 1)\\sin x"),
        # brackets where the next factor would be absorbed
        (mul(sin(x), sym("y")), "\\sin(x)y"),
        (mul(sin(x), apply("abs", x)), "\\sin(x)\\left|x\\right|"),
        (mul(sin(x), Pow(E, x)), "\\sin(x)e^{x}"),
        (mul(sin(x), apply("exp", x)), "\\sin(x)e^{x}"),
        (mul(_fn_power("sin", x, 2), sym("y")), "\\sin^{2}(x)y"),
        (mul(sin(x), sqrt(x)), "\\sin(x)\\sqrt{x}"),
    ]
    for e, latex in cases:
        assert to_latex(e) == latex
        if not any(isinstance(n, Apply) and n.fn == "exp" for _, n in e.walk()):
            _round_trips(e)


def test_absolute_value_powers_use_bars() -> None:
    e = Pow(apply("abs", x), Int(2), FN_POWER)
    assert to_latex(e) == "\\left|x\\right|^{2}"
    s = add(apply("sec", x), apply("tan", x))
    bars = "\\left|\\sec x + \\tan x\\right|^{2}"
    assert to_latex(Pow(apply("abs", s), Int(2), FN_POWER)) == bars
    _round_trips(e)


def test_number_arguments_are_consistent() -> None:
    assert to_latex(apply("ln", Int(5))) == "\\ln 5"
    assert to_latex(apply("ln", Dec("1.5"))) == "\\ln 1.5"
    assert to_latex(apply("ln", Rat(1, 2))) == "\\ln\\left(\\frac{1}{2}\\right)"
    assert to_latex(apply("sin", Neg(Int(1)))) == "\\sin(-1)"
    growth = mul(Pow(Dec("1.5"), x), apply("ln", Dec("1.5")))
    assert to_latex(growth) == "1.5^{x}\\ln 1.5"
    for e in (apply("ln", Dec("1.5")), mul(apply("ln", Dec("1.5")), x), growth):
        _round_trips(e)


@pytest.mark.parametrize("fn", ["FresnelS", "FresnelC", "Si", "Ci", "erf", "Gamma"])
def test_special_functions_read_back(fn: str) -> None:
    e = Apply(fn, (sym("x"),))
    assert parse_latex(to_latex(e)).expr == e


# -- statements and sets (ADR-0017) -------------------------------------------------------
def test_statements_and_sets_print() -> None:

    roots = Or((Eq(x, Int(2)), Eq(x, Neg(Int(1)))))
    k = sym("k")
    cases: list[tuple[Expr, str, str]] = [
        (roots, "x = 2 \\text{ or } x = -1", "x = 2 or x = -1"),
        (
            And((roots, Ge(x, Int(0)))),
            "(x = 2 \\text{ or } x = -1) \\text{ and } x \\ge 0",
            "(x = 2 or x = -1) and x >= 0",
        ),
        (In(x, EMPTY_SET), "x \\in \\varnothing", "x in {}"),
        (In(x, REALS), "x \\in \\mathbb{R}", "x in R"),
        (In(k, INTEGERS), "k \\in \\mathbb{Z}", "k in Z"),
        (In(x, FiniteSet((Int(2), Int(3)))), "x \\in \\left\\{2, 3\\right\\}", "x in {2, 3}"),
        (
            In(
                x,
                Union(
                    (
                        Interval(Const(ConstKind.NEG_INF), Int(1), True, True),
                        Interval(Int(3), Const(ConstKind.INF), False, True),
                    )
                ),
            ),
            "x \\in \\left(-\\infty, 1\\right) \\cup \\left[3, \\infty\\right)",
            "x in (-oo, 1) U [3, oo)",
        ),
        (In(x, Interval(Int(1), Int(3), False, True)), "x \\in \\left[1, 3\\right)", "x in [1, 3)"),
    ]
    for expr, latex, text in cases:
        assert to_latex(expr) == latex
        assert to_text(expr) == text


def _with_both_signs(first: str, second: str) -> Or:
    e = [parse_latex(s).expr for s in (first, second)]
    return Or((e[0], e[1]), Meta(hints=("pm",)))


@pytest.mark.parametrize(
    ("first", "second", "latex", "text"),
    [
        (r"y=\sqrt{x}", r"y=-\sqrt{x}", r"y = \pm \sqrt{x}", "y = ±sqrt(x)"),
        (r"y=x+\sqrt{x}", r"y=x-\sqrt{x}", r"y = x \pm \sqrt{x}", "y = x ± sqrt(x)"),
        (
            r"y=\frac{1+\sqrt{x}}{2}",
            r"y=\frac{1-\sqrt{x}}{2}",
            r"y = \frac{1 \pm \sqrt{x}}{2}",
            "y = (1 ± sqrt(x))/2",
        ),
        (r"y=e^{\sqrt{x}}", r"y=e^{-\sqrt{x}}", r"y = e^{\pm \sqrt{x}}", "y = e^(±sqrt(x))"),
        (r"y=3", r"y=-3", r"y = \pm 3", "y = ±3"),
    ],
)
def test_two_equations_with_both_signs_print_as_one(
    first: str, second: str, latex: str, text: str
) -> None:
    both = _with_both_signs(first, second)
    assert to_latex(both) == latex
    assert to_text(both) == text
    assert " or " in to_text(Or(both.items))  # without the hint


@pytest.mark.parametrize(
    ("first", "second"),
    [
        (r"y=\sqrt{x}", r"y=-\sqrt{x+1}"),
        (r"y=\sqrt{x}", r"z=-\sqrt{x}"),
        (r"y=\sin x", r"y=\cos x"),
        (r"y=x+\sqrt{x}", r"y=-x-\sqrt{x}"),
    ],
)
def test_equations_that_differ_in_more_than_a_sign_stay_two(first: str, second: str) -> None:
    both = _with_both_signs(first, second)
    assert to_latex(both) == to_latex(Or(both.items))
    assert "\\pm" not in to_latex(both)


def test_both_signs_next_to_another_answer() -> None:
    both = _with_both_signs(r"y=\sqrt{x}", r"y=-\sqrt{x}")
    whole = Or((both, parse_latex("y=0").expr))
    assert to_latex(whole) == r"y = \pm \sqrt{x} \text{ or } y = 0"
    assert to_text(whole) == "y = ±sqrt(x) or y = 0"
