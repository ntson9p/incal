"""Specification tests for the Phase 0 LaTeX parser (docs/04-latex-input.md).

Expected trees are the readings fixed by the ambiguity table (docs/04 §2)
and the Phase 0 work package, written with :mod:`incal.ir.build`.
"""

from __future__ import annotations

import ast
import sys
from pathlib import Path

import pytest

import incal.parse
from incal.ir.build import (
    INF,
    PI,
    E,
    I,
    add,
    apply,
    cos,
    deriv,
    frac,
    ln,
    mul,
    neg,
    power,
    sin,
    sqrt,
    sub,
    sym,
)
from incal.ir.nodes import (
    ARITIES,
    COMBINATORIAL,
    KNOWN_FUNCTIONS,
    Add,
    Dec,
    Eq,
    Expr,
    Int,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.parse import MAX_DEPTH, Assumption, ParseError, ParseResult, parse_latex
from incal.parse.vocab import GREEK
from incal.present.latex import to_latex

x, y, a, b, c, n, t, d, f = (sym(s) for s in "xyabcntdf")


def p(source: str) -> Expr:
    """The IR of ``source``; asserts that no assumption was needed."""
    result = parse_latex(source)
    assert result.assumptions == (), result.assumptions
    return result.expr


def ids(source: str) -> tuple[str, ...]:
    return tuple(a.id for a in parse_latex(source).assumptions)


def err(source: str) -> ParseError:
    with pytest.raises(ParseError) as info:
        parse_latex(source)
    return info.value


# ---------------------------------------------------------------------------
# Public API
# ---------------------------------------------------------------------------
def test_result_types() -> None:
    result = parse_latex("e")
    assert isinstance(result, ParseResult)
    assert result.expr == E
    assert result.assumptions == (
        Assumption("const-e", "assume-const-e", "constant", (), alternatives=("variable",)),
    )
    assert result.assumptions[0].span == (0, 1)


def test_parse_error_is_a_value_error_with_key_span_and_message() -> None:
    e = err("x -")
    assert isinstance(e, ValueError)
    assert (e.key, e.span) == ("parse-trailing-operator", (2, 3))
    assert str(e) == e.message
    assert repr(e) == f"ParseError({e.message!r}, (2, 3), 'parse-trailing-operator')"


# ---------------------------------------------------------------------------
# Numbers, letters, constants
# ---------------------------------------------------------------------------
def test_integer() -> None:
    assert p("42") == Int(42)


def test_decimal_keeps_its_digits() -> None:
    assert p("2.50") == Dec("2.50")
    assert p("0.5x") == mul(Dec("0.5"), x)


def test_single_letter_is_a_real_symbol() -> None:
    assert p("x") == x
    assert p("x").free_symbols()[0].domain.value == "real"


@pytest.mark.parametrize("name", GREEK)
def test_greek_letters_are_symbols_and_print_back(name: str) -> None:
    expr = p(f"\\{name}")
    assert expr == sym(name)
    assert p(to_latex(expr)) == expr


def test_e_is_eulers_number_with_assumption() -> None:
    result = parse_latex("e")
    assert result.expr == E
    assert ids("e") == ("const-e",)


def test_i_is_the_imaginary_unit_with_assumption() -> None:
    assert parse_latex("i").expr == I
    assert ids("i") == ("const-i",)


def test_pi_and_infinity_need_no_assumption() -> None:
    assert p("\\pi") == PI
    assert p("\\infty") == INF


@pytest.mark.parametrize("source", ["\\mathrm{e}", "\\exponentialE", "\\operatorname{e}"])
def test_upright_e_is_the_constant_without_assumption(source: str) -> None:
    assert p(source) == E


@pytest.mark.parametrize("source", ["\\mathrm{i}", "\\imaginaryI"])
def test_upright_i_is_the_constant_without_assumption(source: str) -> None:
    assert p(source) == I


def test_assumptions_are_listed_once_in_first_use_order() -> None:
    assert ids("i + e^{i} + e") == ("const-i", "const-e")


# ---------------------------------------------------------------------------
# Arithmetic
# ---------------------------------------------------------------------------
def test_sum_and_difference_chain_is_one_add() -> None:
    assert p("a + b - c") == Add((a, b, neg(c)))


def test_subtraction() -> None:
    assert p("x-y") == sub(x, y)


def test_unary_minus() -> None:
    assert p("-x") == neg(x)
    assert p("-x + y") == add(neg(x), y)


def test_unary_minus_binds_the_whole_product_and_power() -> None:
    assert p("-2x") == neg(mul(Int(2), x))
    assert p("-x^2") == neg(power(x, 2))


def test_double_minus() -> None:
    assert p("x - -y") == add(x, neg(neg(y)))


def test_minus_after_cdot() -> None:
    assert p("2 \\cdot -3") == mul(Int(2), neg(Int(3)))


def test_juxtaposition_is_one_flat_product_in_written_order() -> None:
    assert p("2x y") == Mul((Int(2), x, y))
    assert p("xy") == mul(x, y)


@pytest.mark.parametrize("source", ["2 \\cdot x", "2\\times x", "2x"])
def test_explicit_and_implicit_products(source: str) -> None:
    assert p(source) == mul(Int(2), x)


def test_mixed_products_are_flat() -> None:
    assert p("2x \\cdot y") == Mul((Int(2), x, y))
    assert p("2 \\cdot 3x") == Mul((Int(2), Int(3), x))


def test_brackets_keep_nesting() -> None:
    assert p("(2x)y") == mul(mul(Int(2), x), y)
    assert p("(a+b)+c") == add(add(a, b), c)


def test_power() -> None:
    assert p("x^2") == power(x, 2)
    assert p("x^{n+1}") == power(x, add(n, Int(1)))
    assert p("2^{10}") == power(Int(2), 10)
    assert p("x^{-1}") == power(x, -1)


def test_power_binds_before_juxtaposition() -> None:
    assert p("x^2y") == mul(power(x, 2), y)
    assert p("2x^2") == mul(Int(2), power(x, 2))


def test_e_power() -> None:
    assert parse_latex("e^{x}").expr == power(E, x)
    assert parse_latex("e^x").expr == power(E, x)
    assert ids("e^{i\\pi}") == ("const-e", "const-i")
    assert parse_latex("e^{i\\pi}").expr == power(E, mul(I, PI))


def test_braced_base_power() -> None:
    assert p("{x^2}^3") == power(power(x, 2), 3)


def test_fraction() -> None:
    assert p("\\frac{a}{b}") == frac(a, b)
    assert p("\\frac{x+1}{x-1}") == frac(add(x, Int(1)), sub(x, Int(1)))


@pytest.mark.parametrize("source", ["\\frac12", "\\frac 1 2", "\\frac1{2}", "\\frac{1}2"])
def test_fraction_with_one_token_arguments(source: str) -> None:
    assert p(source) == frac(Int(1), Int(2))


def test_fraction_aliases() -> None:
    assert p("\\dfrac{1}{x}") == frac(Int(1), x)
    assert p("\\tfrac{1}{x}") == frac(Int(1), x)


def test_square_root() -> None:
    assert p("\\sqrt{x}") == sqrt(x)
    assert p("\\sqrt2") == sqrt(Int(2))


def test_nth_root() -> None:
    assert p("\\sqrt[3]{x}") == Root(x, Int(3))
    assert p("\\sqrt[n]{x+1}") == Root(add(x, Int(1)), n)


@pytest.mark.parametrize(
    "source",
    [
        "(x+1)",
        "[x+1]",
        "{x+1}",
        "\\left(x+1\\right)",
        "\\bigl(x+1\\bigr)",
        "\\Big[x+1\\Big]",
        "\\lbrack x+1\\rbrack",
        "\\left\\lbrack x+1\\right\\rbrack",
    ],
)
def test_groups_create_no_node(source: str) -> None:
    assert p(source) == add(x, Int(1))


def test_product_of_groups() -> None:
    assert p("(x+1)(x-1)") == mul(add(x, Int(1)), sub(x, Int(1)))
    assert p("\\left[x\\right]\\left(y\\right)") == mul(x, y)


def test_function_letters_before_brackets_are_calls_other_letters_products() -> None:
    # Phase 1 (docs/04 §2): f g h F G + bracket is a call; see test_parse_v1.py
    assert parse_latex("f(x)").expr == apply("f", x)
    assert ids("f(x)") == ("fn-call",)
    assert p("x(x+1)") == mul(x, add(x, Int(1)))


# ---------------------------------------------------------------------------
# Absolute value
# ---------------------------------------------------------------------------
@pytest.mark.parametrize(
    "source",
    [
        "|x|",
        "\\left|x\\right|",
        "\\lvert x\\rvert",
        "\\bigl|x\\bigr|",
        "\\big|x\\big|",
        "\\vert x\\vert",
        "\\left\\vert x\\right\\vert",
    ],
)
def test_absolute_value(source: str) -> None:
    assert p(source) == apply("abs", x)


def test_absolute_value_in_products_and_nested() -> None:
    assert p("2|x|") == mul(Int(2), apply("abs", x))
    assert p("|x||y|") == mul(apply("abs", x), apply("abs", y))
    assert p("|x-|y||") == apply("abs", sub(x, apply("abs", y)))
    assert p("|\\sin x|") == apply("abs", sin(x))


# ---------------------------------------------------------------------------
# Functions (docs/04 §2)
# ---------------------------------------------------------------------------
LATEX_FUNCTIONS = [
    "sin",
    "cos",
    "tan",
    "cot",
    "sec",
    "csc",
    "arcsin",
    "arccos",
    "arctan",
    "sinh",
    "cosh",
    "tanh",
    "coth",
    "ln",
    "exp",
]


@pytest.mark.parametrize("name", LATEX_FUNCTIONS)
def test_function_commands(name: str) -> None:
    assert p(f"\\{name} x") == apply(name, x)
    assert p(f"\\{name}(x)") == apply(name, x)


NAMED = KNOWN_FUNCTIONS - COMBINATORIAL  # n! and binomials are written with signs
ONE_ARGUMENT = {f for f in NAMED if 1 in ARITIES.get(f, (1,))}


@pytest.mark.parametrize(
    "name", sorted(ONE_ARGUMENT - set(LATEX_FUNCTIONS) - {"log", "polylog"}), ids=str
)
def test_operatorname_for_other_known_functions(name: str) -> None:
    assert p(f"\\operatorname{{{name}}} x") == apply(name, x)


@pytest.mark.parametrize(
    "name", sorted(f for f in NAMED - ONE_ARGUMENT - {"log", "polylog"} if f.isalpha())
)
def test_functions_of_several_arguments_need_them(name: str) -> None:
    with pytest.raises(ParseError) as err:
        parse_latex(f"\\operatorname{{{name}}} x")
    assert err.value.key == "parse-function-arity"


def test_argument_is_the_following_product() -> None:
    assert p("\\sin 2x") == sin(mul(Int(2), x))
    assert p("\\sin 2x^2") == sin(mul(Int(2), power(x, 2)))


def test_new_function_name_ends_the_argument() -> None:
    assert p("\\sin x\\cos x") == mul(sin(x), cos(x))


@pytest.mark.parametrize(
    ("source", "expected"),
    [
        ("\\sin x + 1", add(sin(x), Int(1))),
        ("\\sin x - 1", sub(sin(x), Int(1))),
        ("\\sin x = 0", Eq(sin(x), Int(0))),
        ("\\sin x \\cdot y", mul(sin(x), y)),
    ],
)
def test_operators_end_the_argument(source: str, expected: Expr) -> None:
    assert p(source) == expected


@pytest.mark.parametrize("source", ["\\sin x y", "\\sin xy", "\\sin{x}y"])
def test_argument_product_of_letters_is_an_assumption(source: str) -> None:
    result = parse_latex(source)
    assert result.expr == sin(mul(x, y))
    assert result.assumptions == (
        Assumption(
            "fn-arg-product",
            "assume-fn-arg-product",
            "argument",
            (("fn", "sin"),),
            alternatives=("factor",),
        ),
    )


def test_parenthesized_argument_is_the_whole_argument() -> None:
    assert p("\\sin(x+1)") == sin(add(x, Int(1)))
    assert p("\\sin(x)y") == mul(sin(x), y)
    assert p("\\sin\\left(\\frac{x}{2}\\right)") == sin(frac(x, Int(2)))


def test_power_after_parenthesized_call_applies_to_the_call() -> None:
    expr = p("\\sin(x)^2")
    assert expr == power(sin(x), 2)
    assert "fn_power" not in expr.hints()


@pytest.mark.parametrize("source", ["\\sin^2 x", "\\sin^{2}x", "\\sin^2(x)"])
def test_function_power(source: str) -> None:
    expr = p(source)
    assert expr == power(sin(x), 2)
    assert isinstance(expr, Pow)
    assert expr.hints() == ("fn_power",)


def test_function_power_then_product() -> None:
    assert p("\\sin^2(x)y") == mul(power(sin(x), 2), y)


def test_nested_functions_without_brackets() -> None:
    assert p("\\sin\\cos x") == sin(cos(x))
    assert p("\\ln\\ln x") == ln(ln(x))


def test_negative_argument() -> None:
    assert p("\\sin -x") == sin(neg(x))


def test_log_of_absolute_value() -> None:
    assert p("\\ln|x|") == ln(apply("abs", x))


@pytest.mark.parametrize(
    ("source", "inverse"),
    [
        ("\\sin^{-1} x", "arcsin"),
        ("\\cos^{-1}x", "arccos"),
        ("\\tan^{-1}(x)", "arctan"),
        ("\\cot^{-1} x", "arccot"),
        ("\\sec^{-1} x", "arcsec"),
        ("\\csc^{-1} x", "arccsc"),
        ("\\sinh^{-1} x", "arsinh"),
        ("\\cosh^{-1} x", "arcosh"),
        ("\\tanh^{-1} x", "artanh"),
    ],
)
def test_inverse_trig_notation(source: str, inverse: str) -> None:
    result = parse_latex(source)
    assert result.expr == apply(inverse, x)
    fn = source[1:].split("^", maxsplit=1)[0]
    assert result.assumptions == (
        Assumption(
            "inverse-trig-notation",
            "assume-inverse-trig-notation",
            "inverse",
            (("fn", fn), ("inverse", inverse)),
            alternatives=("reciprocal",),
        ),
    )


def test_other_negative_powers_are_powers() -> None:
    assert p("\\sin^{-2} x") == power(sin(x), -2)


@pytest.mark.parametrize(
    ("source", "base", "arg"),
    [
        ("\\log_2 8", Int(2), Int(8)),
        ("\\log_{b} x", b, x),
        ("\\log_{10}(x)", Int(10), x),
        ("\\log_e x", E, x),
    ],
)
def test_log_with_base(source: str, base: Expr, arg: Expr) -> None:
    assert parse_latex(source).expr == apply("log", base, arg)


def test_log_with_base_needs_no_assumption() -> None:
    assert ids("\\log_2 8") == ()


def test_plain_log_is_base_10_with_assumption() -> None:
    result = parse_latex("\\log x")
    assert result.expr == apply("log", Int(10), x)
    assert ids("\\log x") == ("log-base-10",)


def test_lg_is_base_10_without_assumption() -> None:
    assert p("\\lg x") == apply("log", Int(10), x)


@pytest.mark.parametrize(
    ("source", "order", "arg"),
    [
        ("\\operatorname{Li}_{2}(x)", Int(2), x),
        ("\\mathrm{Li}_2\\left(1-x\\right)", Int(2), sub(Int(1), x)),
        ("\\operatorname{Li}_{n}(x)", n, x),
    ],
)
def test_polylog_with_its_order(source: str, order: Expr, arg: Expr) -> None:
    assert p(source) == apply("polylog", order, arg)


def test_polylog_prints_and_reads_back() -> None:
    e = apply("polylog", Int(3), neg(power(E, x)))
    assert parse_latex(to_latex(e)).expr == e


def test_log_power_and_base_in_any_order() -> None:
    assert p("\\log_2^2 x") == power(apply("log", Int(2), x), 2)
    assert p("\\log^2_2 x") == power(apply("log", Int(2), x), 2)


def test_exp() -> None:
    assert p("\\exp x") == apply("exp", x)
    assert p("\\exp(x+1)") == apply("exp", add(x, Int(1)))


def test_product_with_function() -> None:
    assert p("2\\sin x") == mul(Int(2), sin(x))
    assert p("x^2\\sin x") == mul(power(x, 2), sin(x))


# ---------------------------------------------------------------------------
# Derivative operators
# ---------------------------------------------------------------------------
def test_derivative_of_next_factor() -> None:
    assert p("\\frac{d}{dx}x^2") == deriv(power(x, 2), x)


def test_derivative_of_group() -> None:
    expected = deriv(add(mul(Int(3), power(x, 2)), mul(Int(5), x), neg(Int(7))), x)
    assert p("\\frac{d}{dx}(3x^2+5x-7)") == expected
    assert p("\\frac{d}{dx}\\left(3x^2+5x-7\\right)") == expected


@pytest.mark.parametrize(
    "source",
    ["\\frac{d^2}{dx^2}x^3", "\\frac{d^{2}}{dx^{2}}x^3", "\\frac{d^2}{d x^2} x^3"],
)
def test_second_derivative(source: str) -> None:
    assert p(source) == deriv(power(x, 3), x, 2)


def test_derivative_variable_and_upright_d() -> None:
    assert p("\\frac{d}{dt}t^2") == deriv(power(t, 2), t)
    assert p("\\frac{\\mathrm{d}}{\\mathrm{d}x}x") == deriv(x, x)
    assert p("\\frac{\\operatorname{d}}{\\operatorname{d}x}x") == deriv(x, x)
    assert p("\\frac{\\differentialD}{\\differentialD x}x") == deriv(x, x)
    assert p("\\frac{d}{d\\theta}\\sin\\theta") == deriv(sin(sym("theta")), sym("theta"))


def test_derivative_operand_is_the_following_product() -> None:
    assert p("\\frac{d}{dx}x\\sin x") == deriv(mul(x, sin(x)), x)
    assert p("\\frac{d}{dx}\\sin x") == deriv(sin(x), x)


def test_derivative_operand_ends_at_plus_and_cdot() -> None:
    assert p("\\frac{d}{dx}x^2 + 1") == add(deriv(power(x, 2), x), Int(1))
    assert p("\\frac{d}{dx}(x) \\cdot y") == mul(deriv(x, x), y)


def test_derivative_of_negative_operand() -> None:
    assert p("\\frac{d}{dx}-x^2") == deriv(neg(power(x, 2)), x)


def test_derivative_inside_a_product() -> None:
    assert p("2\\frac{d}{dx}x") == mul(Int(2), deriv(x, x))


def test_derivative_of_power_of_group() -> None:
    assert p("\\frac{d}{dx}(x+1)^2") == deriv(power(add(x, Int(1)), 2), x)


def test_d_over_non_differential_is_a_fraction() -> None:
    assert p("\\frac{d}{2}") == frac(d, Int(2))


# ---------------------------------------------------------------------------
# Relations
# ---------------------------------------------------------------------------
def test_equation() -> None:
    assert p("x^2 = 4") == Eq(power(x, 2), Int(4))


def test_bracketed_equation_at_the_top() -> None:
    assert p("{x = 1}") == Eq(x, Int(1))


# ---------------------------------------------------------------------------
# Normalization
# ---------------------------------------------------------------------------
@pytest.mark.parametrize(
    "source",
    [
        "x\\,+\\;1",
        "x\\:+\\!1",
        "x\\quad+\\qquad 1",
        "x~+~1",
        "\\displaystyle x+1",
        "x\\ +1",
        "\\mathbf{x}+1",
        "\\htmlClass{hl-1}{x}+1",
        "{\\color{#1565c0}x}+1",
        "\\color{red} x+1",
        "\\textcolor{red}{x}+1",
        "\\left. x+1 \\right.",
    ],
)
def test_presentation_markup_is_dropped(source: str) -> None:
    assert p(source) == add(x, Int(1))


@pytest.mark.parametrize(
    ("source", "expected"),
    [
        ("2\u2212x", sub(Int(2), x)),
        ("2×x", mul(Int(2), x)),
        ("2·x", mul(Int(2), x)),
        ("2⋅x", mul(Int(2), x)),
        ("2π", mul(Int(2), PI)),
        ("∞", INF),
        ("√x", sqrt(x)),
        ("α+β", add(sym("alpha"), sym("beta"))),
    ],
)
def test_unicode_math(source: str, expected: Expr) -> None:
    assert p(source) == expected


def test_mathrm_letters() -> None:
    assert p("\\mathrm{d}") == d
    assert p("\\mathrm x") == x
    assert p("\\mathrm{sin} x") == sin(x)
    assert p("\\mathrm{2}") == Int(2)  # a font change only


def test_highlight_markup_round_trips() -> None:
    expr = add(mul(Int(3), power(x, 2)), mul(Int(5), x), neg(Int(7)))
    for path, _ in expr.walk():
        assert p(to_latex(expr, {path: 1})) == expr
        assert p(to_latex(expr, {path: 2}, color=True)) == expr


def test_spans_point_into_the_original_string() -> None:
    source = "\\dfrac{x}{2} + 12"
    expr = parse_latex(source).expr
    assert isinstance(expr, Add)
    assert expr.meta is not None and expr.meta.span == (0, len(source))
    first, second = expr.terms
    assert first.meta is not None and first.meta.span == (0, 12)
    assert second.meta is not None and second.meta.span == (15, 17)


def test_neg_term_span_includes_the_minus() -> None:
    expr = parse_latex("x - y").expr
    assert isinstance(expr, Add)
    term = expr.terms[1]
    assert isinstance(term, Neg) and term.meta is not None and term.meta.span == (2, 5)


def test_parsing_is_deterministic() -> None:
    source = "e^{i\\pi} + \\log x + \\sin x y"
    assert parse_latex(source) == parse_latex(source)
    assert ids(source) == ("const-e", "const-i", "log-base-10", "fn-arg-product")


# ---------------------------------------------------------------------------
# Errors: key and span (docs/04 §5)
# ---------------------------------------------------------------------------
def test_empty_input() -> None:
    assert (err("").key, err("").span) == ("parse-empty", (0, 0))
    assert err("  \\,").span == (0, 4)


def test_trailing_operator_message() -> None:
    e = err("x -")
    assert e.message == "The expression ends after `-`; something is missing after it."


def test_trailing_operator_keeps_the_written_minus() -> None:
    e = err("x \u2212")
    assert (e.key, e.span) == ("parse-trailing-operator", (2, 3))
    assert "`\u2212`" in e.message


def test_frac_second_group_not_closed() -> None:
    e = err("\\frac{1}{")
    assert (e.key, e.span) == ("parse-unclosed-argument", (8, 9))
    assert e.message == "`\\frac` needs two groups `{…}{…}`; the second one is not closed."


ERRORS = [
    ("x +", "parse-trailing-operator", (2, 3)),
    ("x =", "parse-trailing-operator", (2, 3)),
    ("2 \\cdot", "parse-trailing-operator", (2, 7)),
    ("+x", "parse-missing-operand", (0, 1)),
    ("x + = 1", "parse-missing-operand", (2, 5)),
    ("(x+)", "parse-missing-operand", (2, 3)),
    ("\\frac{1}", "parse-missing-argument", (0, 5)),
    ("\\frac{}{2}", "parse-empty-argument", (5, 7)),
    ("\\sqrt{x", "parse-unclosed-argument", (5, 6)),
    ("\\sqrt(x)", "parse-argument-needs-braces", (5, 6)),
    ("\\frac123", "parse-argument-needs-braces", (5, 8)),
    ("(x+1", "parse-unclosed-bracket", (0, 1)),
    ("\\left(x", "parse-unclosed-bracket", (0, 6)),
    ("|x", "parse-unclosed-bracket", (0, 1)),
    ("x+1)", "parse-unmatched-bracket", (3, 4)),
    ("(x]", "parse-mismatched-bracket", (2, 3)),
    ("|x)", "parse-mismatched-bracket", (2, 3)),
    ("\\left|x)", "parse-mismatched-bracket", (7, 8)),
    ("()", "parse-empty-group", (0, 2)),
    ("||", "parse-empty-group", (0, 2)),
    ("\\foo", "parse-unknown-command", (0, 4)),
    ("x\\sinx", "parse-unknown-command", (1, 6)),
    ("\\int x", "parse-integral-missing-differential", (0, 6)),
    ("1<x>2", "parse-chained-relation", (3, 4)),
    ("x!!", "parse-unsupported", (0, 3)),
    ("\\sum x", "parse-sum-subscript", (0, 4)),
    ("x^2'", "parse-prime-after-power", (0, 4)),
    ("x @ y", "parse-unexpected-character", (2, 3)),
    ("2.", "parse-unexpected-character", (1, 2)),
    ("x\\", "parse-lone-backslash", (1, 2)),
    ("x^", "parse-missing-script", (1, 2)),
    ("x^)", "parse-missing-script", (1, 2)),
    ("x^{}", "parse-empty-argument", (2, 4)),
    ("x^23", "parse-script-needs-braces", (1, 4)),
    ("x^-1", "parse-script-needs-braces", (1, 3)),
    ("\\log_10 x", "parse-script-needs-braces", (4, 7)),
    ("x^2^3", "parse-double-script", (3, 4)),
    ("\\sin^2^3 x", "parse-double-script", (6, 7)),
    ("(x)_a", "parse-unsupported-subscript", (3, 4)),
    ("x_12", "parse-script-needs-braces", (1, 4)),
    ("\\omega_12", "parse-script-needs-braces", (6, 9)),
    ("\\pi_0", "parse-unsupported-subscript", (3, 4)),
    ("\\alpha_n", "parse-unsupported-subscript", (6, 7)),
    ("\\sin_2 x", "parse-unsupported-subscript", (4, 5)),
    ("\\operatorname{Li}(x)", "parse-polylog-order", (0, 17)),
    ("2 3", "parse-adjacent-numbers", (0, 3)),
    ("1\\,000", "parse-adjacent-numbers", (0, 6)),
    ("a=b=c", "parse-chained-relation", (3, 4)),
    ("(a=b)+1", "parse-misplaced-relation", (2, 3)),
    ("\\sqrt{x=1}", "parse-misplaced-relation", (7, 8)),
    ("\\sin", "parse-missing-argument", (0, 4)),
    ("\\sin + x", "parse-missing-argument", (0, 4)),
    ("\\sqrt", "parse-missing-argument", (0, 5)),
    ("\\ln^{-1} x", "parse-inverse-function", (0, 3)),
    ("\\frac{\\partial f}{\\partial x}", "parse-leibniz-unsupported", (0, 29)),
    ("\\frac{d^2}{dx}x", "parse-derivative-order", (0, 14)),
    ("\\frac{d^n}{dx^n}x", "parse-derivative-order", (0, 16)),
    ("\\frac{d}{dxdy}x", "parse-derivative-form", (8, 14)),
    ("\\frac{d}{d2}x", "parse-derivative-form", (8, 12)),
    ("\\frac{d}{d\\pi}x", "parse-derivative-variable", (10, 13)),
    ("\\frac{d}{dx}", "parse-derivative-missing-operand", (0, 12)),
    ("\\frac{d}{dx} + x", "parse-derivative-missing-operand", (0, 12)),
    ("\\left x", "parse-bad-delimiter", (0, 5)),
    ("\\operatorname{foo} x", "parse-unknown-function", (0, 18)),
    ("\\operatorname{2} x", "parse-missing-argument", (0, 13)),
    ("\\mathrm{abc}", "parse-unsupported-name", (0, 12)),
    ("\\color{red", "parse-unclosed-argument", (6, 7)),
    ("\\htmlClass x", "parse-missing-argument", (0, 10)),
    ("\\{x\\}", "parse-unsupported", (0, 2)),
    ("x²", "parse-unexpected-character", (1, 2)),
]


@pytest.mark.parametrize(("source", "key", "span"), ERRORS, ids=[s for s, _, _ in ERRORS])
def test_error_key_and_span(source: str, key: str, span: tuple[int, int]) -> None:
    e = err(source)
    assert (e.key, e.span) == (key, span), e.message
    assert e.message


def test_unknown_command_is_named_with_a_suggestion() -> None:
    assert err("\\foo").message == "Unknown command `\\foo`."
    assert err("\\sinx").message == "Unknown command `\\sinx`. Did you mean `\\sin x`?"


def test_recursion_backstop_is_a_parse_error() -> None:
    frame, depth = sys._getframe(), 0
    while frame is not None:
        depth, frame = depth + 1, frame.f_back
    limit = sys.getrecursionlimit()
    sys.setrecursionlimit(depth + 60)
    try:
        e = err("(" * 150 + "x" + ")" * 150)
    finally:
        sys.setrecursionlimit(limit)
    assert (e.key, e.span) == ("parse-too-deep", (0, 301))


def test_too_long() -> None:
    e = err("x" * 4097)
    assert (e.key, e.span) == ("parse-too-long", (4096, 4097))
    assert parse_latex("x" * 4096).expr == Mul(tuple([x] * 4096))


def test_nesting_limit() -> None:
    assert p("(" * MAX_DEPTH + "x" + ")" * MAX_DEPTH) == x
    e = err("(" * (MAX_DEPTH + 1) + "x" + ")" * (MAX_DEPTH + 1))
    assert (e.key, e.span) == ("parse-too-deep", (MAX_DEPTH + 1, MAX_DEPTH + 2))


@pytest.mark.parametrize(
    "source",
    [
        "\\sin " * 1000 + "x",
        "-" * 4096,
        "{" * 4096,
        "|" * 4096,
        "\\sqrt{" * 800,
        "x^{" * 1300,
        "\\frac{" * 680,
        "\\left(" * 680,
    ],
)
def test_deep_or_pathological_input_is_a_parse_error(source: str) -> None:
    with pytest.raises(ParseError):
        parse_latex(source)


# ---------------------------------------------------------------------------
# Absolute rules (CLAUDE.md): no SymPy, no eval in the parser
# ---------------------------------------------------------------------------
def test_parser_never_imports_sympy_or_evaluates_strings() -> None:
    banned_calls = {"eval", "exec", "compile", "sympify", "parse_expr", "__import__"}
    for path in Path(incal.parse.__file__).parent.glob("*.py"):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                assert all(not al.name.startswith("sympy") for al in node.names), path
            elif isinstance(node, ast.ImportFrom):
                assert not (node.module or "").startswith("sympy"), path
            elif isinstance(node, ast.Call):
                fn = node.func
                name = fn.id if isinstance(fn, ast.Name) else getattr(fn, "attr", "")
                assert name not in banned_calls, (path, name)


@pytest.mark.parametrize(
    ("source", "name", "latex"),
    [
        ("x_0", "x_0", "x_{0}"),
        ("x_{1}", "x_1", "x_{1}"),
        ("t_{12}", "t_12", "t_{12}"),
        (r"\omega_0", "omega_0", r"\omega_{0}"),
        (r"\theta_{12}", "theta_12", r"\theta_{12}"),
    ],
)
def test_a_letter_with_a_number_index_is_one_letter(source: str, name: str, latex: str) -> None:
    # the start of an iteration, x_0 = 2 (ADR-0017 §9)
    e = parse_latex(source).expr
    assert e == Sym(name)
    assert to_latex(e) == latex
