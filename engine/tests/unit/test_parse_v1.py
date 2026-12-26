"""Specification tests for the Phase 1 LaTeX parser (docs/04-latex-input.md
§2-§5, §4.1, and the Phase 1 parser work package).

Expected trees are the readings fixed by the ambiguity table (docs/04 §2),
the derivative input conventions (§4.1) and the work package, written with
:mod:`incal.ir.build`. Phase 0 behaviour is specified in ``test_parse.py``.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from incal.corpus import load_corpus
from incal.ir.build import INF, PI, E, add, apply, cos, deriv, frac, ln, mul, neg, power, sin, sym
from incal.ir.nodes import (
    Apply,
    At,
    Const,
    ConstKind,
    Dec,
    Derivative,
    Eq,
    Expr,
    Frac,
    Int,
    Integral,
    Limit,
    Meta,
    Mul,
    Pow,
    Tuple,
)
from incal.parse import Assumption, ParseError, parse_latex
from incal.parse.interpret import ALL_RULES, RULES, RULES_BY_ID, RULES_V1
from incal.present.latex import to_latex

x, y, z, t, a, b, c, d, r, f, g, u = (sym(s) for s in "xyztabcdrfgu")
theta = sym("theta")
CORPORA = Path(__file__).parent.parent / "corpora"


def p(source: str, overrides: dict[str, str] | None = None) -> Expr:
    """The IR of ``source``; asserts that no assumption was needed."""
    result = parse_latex(source, overrides)
    assert result.assumptions == (), result.assumptions
    return result.expr


def ids(source: str, overrides: dict[str, str] | None = None) -> tuple[str, ...]:
    return tuple(a.id for a in parse_latex(source, overrides).assumptions)


def only(source: str, overrides: dict[str, str] | None = None) -> Assumption:
    """The one assumption made for ``source``."""
    (assumption,) = parse_latex(source, overrides).assumptions
    return assumption


def err(source: str, overrides: dict[str, str] | None = None) -> ParseError:
    with pytest.raises(ParseError) as info:
        parse_latex(source, overrides)
    return info.value


def dep(name: str = "y", var: Expr = x) -> Apply:
    """``y`` standing for ``y(x)``."""
    return Apply(name, (var,), Meta(hints=("dependent",)))


def hints(e: Expr) -> tuple[str, ...]:
    return e.hints()


# ---------------------------------------------------------------------------
# Public API: overrides, assumption spans and alternatives
# ---------------------------------------------------------------------------
def test_assumption_has_span_and_alternatives() -> None:
    a = only("2+e")
    assert a == Assumption("const-e", "assume-const-e", "constant", (), alternatives=("variable",))
    assert a.span == (2, 3)
    assert a.alternatives == ("variable",)


def test_span_is_not_part_of_assumption_equality() -> None:
    plain = Assumption("const-e", "assume-const-e", "constant", ())
    assert Assumption("const-e", "assume-const-e", "constant", (), (0, 1)) == plain


def test_assumptions_are_listed_once_in_input_order() -> None:
    result = parse_latex("f(x)+\\log x+e+e+f(y)")
    assert [(a.id, a.span) for a in result.assumptions] == [
        ("fn-call", (0, 4)),
        ("log-base-10", (5, 11)),
        ("const-e", (12, 13)),
    ]


def test_phase_0_rules_are_unchanged_and_new_rules_are_separate() -> None:
    assert [rule.id for rule in RULES] == [
        "const-e",
        "const-i",
        "log-base-10",
        "fn-arg-product",
        "inverse-trig-notation",
    ]
    assert [rule.id for rule in RULES_V1] == [
        "fn-call",
        "fn-power",
        "slash-scope",
        "mixed-number",
        "prime-variable",
        "comma-list",
        "abs-bars",
        "differential",
        "sequence",
        "sequence-call",
        "differential-form",
        "derivative-order",
        "value-product",
        "unit-step",
        "unit-impulse",
        "transform-function",
        "const-j",
        "bessel",
    ]
    assert len(RULES_BY_ID) == len(ALL_RULES) == 23


def test_every_rule_has_message_keys_for_each_reading() -> None:
    for rule in ALL_RULES:
        keys = rule.message_keys()
        assert keys[0] == rule.message_key
        assert all(k.startswith("assume-") for k in keys)
        if not rule.open_choice:
            assert len(keys) == 1 + len(rule.alternatives)


@pytest.mark.parametrize(
    ("source", "rule", "reading", "expected"),
    [
        ("e", "const-e", "variable", sym("e")),
        ("i", "const-i", "variable", sym("i")),
        ("\\log x", "log-base-10", "natural", ln(x)),
        ("\\sin x y", "fn-arg-product", "factor", mul(sin(x), y)),
        ("\\sin^{-1} x", "inverse-trig-notation", "reciprocal", power(sin(x), -1)),
        ("f(x+1)", "fn-call", "product", mul(f, add(x, Int(1)))),
        ("1/2x", "slash-scope", "product", frac(Int(1), mul(Int(2), x))),
        ("2\\frac{1}{2}", "mixed-number", "mixed", add(Int(2), frac(Int(1), Int(2)))),
        ("(xt)'", "prime-variable", "t", deriv(mul(x, t), t)),
        ("1,5", "comma-list", "decimal", Dec("1.5")),
        ("|a|b|c|", "abs-bars", "nested", apply("abs", mul(a, apply("abs", b), c))),
    ],
)
def test_override_takes_the_alternative_and_reports_it(
    source: str, rule: str, reading: str, expected: Expr
) -> None:
    result = parse_latex(source, {rule: reading})
    assert result.expr == expected
    (assumption,) = (a for a in result.assumptions if a.id == rule)
    assert assumption.chosen == reading
    assert RULES_BY_ID[rule].chosen in assumption.alternatives or rule == "prime-variable"
    if not RULES_BY_ID[rule].open_choice:
        assert assumption.message_key == f"{RULES_BY_ID[rule].message_key}.{reading}"


def test_override_of_a_rule_that_does_not_occur_has_no_effect() -> None:
    assert p("x^2", {"const-e": "variable", "fn-call": "product"}) == power(x, 2)


@pytest.mark.parametrize(
    ("source", "chosen"),
    [
        (r"hx+h(L-x)", ("value-product", "product")),
        (r"\frac{hx}{a}-\frac{h(L-x)}{L-a}", ("value-product", "product")),
        (r"g(1-t)+gt", ("value-product", "product")),
        # written as a function somewhere, or never as a factor
        (r"\frac{h(L-x)-h(x)}{2h}", ("fn-call", "call")),
        (r"\frac{f(x+h)-f(x)}{h}", ("fn-call", "call")),
        (r"h'(x)+xh(x+1)", ("fn-call", "call")),
        (r"h(L-x)", ("fn-call", "call")),
        (r"h(2)+3h", ("fn-call", "call")),
    ],
)
def test_a_letter_that_is_a_factor_elsewhere_stands_for_a_number(
    source: str, chosen: tuple[str, str]
) -> None:
    found = [(a.id, a.chosen) for a in parse_latex(source).assumptions]
    assert found[0] == chosen


def test_such_a_letter_can_still_be_read_as_a_function() -> None:
    source = "hx+h(L-x)"
    h = parse_latex(source, {"value-product": "call"}).expr
    assert any(isinstance(n, Apply) and n.fn == "h" for _, n in h.walk())
    assert not any(isinstance(n, Apply) for _, n in parse_latex(source).expr.walk())


def test_override_with_the_default_reading_changes_nothing() -> None:
    assert parse_latex("\\log x", {"log-base-10": "base-10"}) == parse_latex("\\log x")


def test_overrides_apply_to_every_occurrence() -> None:
    result = parse_latex("e^e", {"const-e": "variable"})
    assert result.expr == power(sym("e"), sym("e"))
    assert [a.chosen for a in result.assumptions] == ["variable"]


@pytest.mark.parametrize(
    ("overrides", "fragment"),
    [
        ({"foo": "bar"}, "Unknown assumption `foo`"),
        ({"log-base-10": "natural-ish"}, "`natural-ish` is not a reading of `log-base-10`"),
        ({"fn-power": "call"}, "not a reading"),
        ({"prime-variable": "1"}, "a variable name"),
    ],
)
def test_bad_overrides(overrides: dict[str, str], fragment: str) -> None:
    e = err("\\log x", overrides)
    assert (e.key, e.span) == ("parse-bad-override", (0, 6))
    assert fragment in e.message


def test_prime_variable_override_must_be_offered() -> None:
    e = err("(ab)'", {"prime-variable": "c"})
    assert (e.key, e.span) == ("parse-bad-override", (0, 5))
    assert "`a` or `b`" in e.message


# ---------------------------------------------------------------------------
# 1. Leibniz operators
# ---------------------------------------------------------------------------
@pytest.mark.parametrize(
    "source",
    [
        "\\frac{d}{dx}x^2",
        "\\frac{\\mathrm{d}}{\\mathrm{d}x}x^2",
        "\\dfrac{d}{dx}x^2",
        "\\tfrac{d}{dx}x^2",
        "\\frac{d}{dx}(x^2)",
        "\\frac{d}{dx}[x^2]",
        "\\frac{d}{dx}\\left[x^2\\right]",
        "\\frac{d(x^2)}{dx}",
        "\\frac{d x^2}{dx}",
    ],
)
def test_leibniz_forms(source: str) -> None:
    assert p(source) == deriv(power(x, 2), x)


def test_higher_order_leibniz() -> None:
    assert p("\\frac{d^3}{dx^3}x^5") == deriv(power(x, 5), x, 3)
    assert p("\\frac{d^2(x^3+x)}{dx^2}") == deriv(add(power(x, 3), x), x, 2)


def test_operand_in_the_numerator() -> None:
    assert p("\\frac{d(x^3+\\sin x)}{dx}") == deriv(add(power(x, 3), sin(x)), x)


def test_operand_is_the_whole_juxtaposed_product() -> None:
    assert p("\\frac{d}{dx}\\sin x") == deriv(sin(x), x)
    assert p("\\frac{d}{dx}x^2\\sin x") == deriv(mul(power(x, 2), sin(x)), x)
    assert p("\\frac{d}{dx}x + 1") == add(deriv(x, x), Int(1))
    assert p("\\frac{d}{dx}x \\cdot y") == mul(deriv(x, x), y)


def test_operand_includes_divisions() -> None:
    assert p("\\frac{d}{dx}x^2/2") == deriv(frac(power(x, 2), Int(2)), x)
    assert p("\\frac{d}{dx}x\\div 2") == deriv(frac(x, Int(2)), x)


def test_derivative_spans() -> None:
    e = parse_latex("\\frac{d}{dx}(x^2)+1").expr
    assert e.children()[0].meta is not None
    assert e.children()[0].meta.span == (0, 17)


def test_sum_in_the_numerator_needs_brackets() -> None:
    e = err("\\frac{dx^2+1}{dx}")
    assert (e.key, e.span) == ("parse-derivative-form", (0, 17))


# ---------------------------------------------------------------------------
# 2. Dependent variables
# ---------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "order"),
    [
        ("\\frac{dy}{dx}", 1),
        ("\\frac{d^2y}{dx^2}", 2),
        ("\\frac{\\mathrm{d}y}{\\mathrm{d}x}", 1),
        ("y'", 1),
        ("y''", 2),
        ("y'''", 3),
        ("y^{\\prime}", 1),
        ("y^\\prime", 1),
        ("y^{\\prime\\prime}", 2),
        ("y′", 1),
        ("y″", 2),
    ],
)
def test_dependent_derivative(source: str, order: int) -> None:
    e = p(source)
    assert e == Derivative(dep(), x, order)
    assert isinstance(e, Derivative)
    assert "dependent" in hints(e.expr)


def test_every_other_y_is_the_function() -> None:
    e = p("\\frac{dy}{dx} = x + y^2")
    assert e == Eq(deriv(dep(), x), add(x, power(dep(), 2)))
    assert isinstance(e, Eq)
    rhs = e.rhs.children()[1]
    assert "dependent" in hints(rhs.children()[0])


def test_any_letter_and_greek_variables() -> None:
    e = p("\\frac{dr}{d\\theta} = r\\sin\\theta")
    assert e == Eq(deriv(dep("r", theta), theta), mul(dep("r", theta), sin(theta)))


def test_independent_variable_comes_from_the_denominator() -> None:
    assert p("\\frac{dy}{dt} = ty") == Eq(deriv(dep("y", t), t), mul(t, dep("y", t)))


def test_prime_variable_is_x_then_t() -> None:
    assert p("y' = xy") == Eq(deriv(dep(), x), mul(x, dep()))
    assert p("y' = ty") == Eq(deriv(dep("y", t), t), mul(t, dep("y", t)))
    assert p("y'") == deriv(dep(), x)


def test_prime_variable_assumption_when_x_and_t_occur() -> None:
    result = parse_latex("y' = xt")
    assert result.expr == Eq(deriv(dep(), x), mul(x, t))
    (a,) = result.assumptions
    assert (a.id, a.chosen, a.params, a.alternatives, a.span) == (
        "prime-variable",
        "x",
        (("var", "x"),),
        ("t",),
        (0, 2),
    )
    chosen = parse_latex("y' = xt", {"prime-variable": "t"})
    assert chosen.expr == Eq(deriv(dep("y", t), t), mul(x, t))
    assert [(a.chosen, a.alternatives) for a in chosen.assumptions] == [("t", ("x",))]


def test_primed_x_depends_on_t() -> None:
    assert p("x'") == deriv(dep("x", t), t)


def test_dependent_conflicts() -> None:
    e = err("\\frac{dy}{dx}+\\frac{dy}{dt}")
    assert (e.key, e.span) == ("parse-dependent-conflict", (14, 27))
    assert err("\\frac{dy}{dx}+\\int y\\,dy").key == "parse-dependent-conflict"


def test_bare_equation_keeps_y_a_symbol() -> None:
    # the router decides what to do with an implicit equation
    assert p("x^2+y^2=25") == Eq(add(power(x, 2), power(y, 2)), Int(25))


# ---------------------------------------------------------------------------
# 3. Primes on expressions and functions
# ---------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "order"),
    [
        ("(x^3)'", 1),
        ("(x^3)''", 2),
        ("(x^3)'''", 3),
        ("(x^3)^{\\prime}", 1),
        ("\\left(x^3\\right)''", 2),
    ],
)
def test_prime_after_an_expression(source: str, order: int) -> None:
    assert p(source) == deriv(power(x, 3), x, order)


def test_prime_variable_choice() -> None:
    assert p("(t^2)'") == deriv(power(t, 2), t)
    assert p("(\\theta^2)'") == deriv(power(theta, 2), theta)
    assert p("(u^2+1)'") == deriv(add(power(u, 2), Int(1)), u)
    assert p("(3)'") == deriv(Int(3), x)
    a = only("(x^2y)'")
    assert (a.id, a.chosen, a.alternatives, a.span) == ("prime-variable", "x", ("y",), (0, 7))


def test_prime_without_a_main_variable_is_an_error() -> None:
    e = err("(ab)'")
    assert (e.key, e.span) == ("parse-prime-variable", (0, 5))
    assert "\\frac{d}{da}" in e.message


def test_prime_after_a_power_is_ambiguous() -> None:
    e = err("x^2'")
    assert (e.key, e.span) == ("parse-prime-after-power", (0, 4))


def test_function_primes() -> None:
    assert p("f'(x)") == deriv(apply("f", x), x)
    assert p("f''(x)") == deriv(apply("f", x), x, 2)
    assert p("f'(t)") == deriv(apply("f", t), t)
    assert p("f'(2)") == At(deriv(apply("f", x), x), x, Int(2))
    assert p("y'(0)") == At(deriv(dep(), x), x, Int(0))
    assert p("y'(x)") == deriv(dep(), x)


def test_primed_letter_before_an_expression_is_a_product() -> None:
    assert p("y'(1+x)") == mul(deriv(dep(), x), add(Int(1), x))


def test_function_definition_and_derivative_value() -> None:
    result = parse_latex("f(x)=x^2,\\ f'(3)")
    assert result.expr == Tuple(
        (Eq(apply("f", x), power(x, 2)), At(deriv(apply("f", x), x), x, Int(3)))
    )
    assert [a.id for a in result.assumptions] == ["fn-call"]


# ---------------------------------------------------------------------------
# 4. Partial derivatives
# ---------------------------------------------------------------------------
X2Y = mul(power(x, 2), y)


@pytest.mark.parametrize(
    ("source", "expected"),
    [
        ("\\frac{\\partial}{\\partial x}(x^2y)", deriv(X2Y, x)),
        ("\\frac{\\partial^2}{\\partial x^2}(x^2y)", deriv(X2Y, x, 2)),
        ("\\frac{\\partial^2}{\\partial x\\partial y}(x^2y)", deriv(deriv(X2Y, y), x)),
        ("\\frac{\\partial^2}{\\partial y\\,\\partial x}(x^2y)", deriv(deriv(X2Y, x), y)),
        ("\\frac{\\partial^3}{\\partial x^2\\partial y}(x^2y)", deriv(deriv(X2Y, y), x, 2)),
        ("\\frac{\\partial (x^2y)}{\\partial x}", deriv(X2Y, x)),
        ("\\frac{\\partial x^2y}{\\partial x}", deriv(X2Y, x)),
        ("\\partial_x (x^2y)", deriv(X2Y, x)),
        ("\\partial_x^2 (x^2y)", deriv(X2Y, x, 2)),
        ("\\frac{∂}{∂x}(x^2y)", deriv(X2Y, x)),
    ],
)
def test_partial_derivatives(source: str, expected: Expr) -> None:
    e = p(source)
    assert e == expected
    assert isinstance(e, Derivative)
    assert "partial" in hints(e)


def test_partial_problems_keep_y_a_symbol() -> None:
    e = p("\\frac{\\partial\\left(x^2y^3\\right)}{\\partial x}")
    assert e == deriv(mul(power(x, 2), power(y, 3)), x)


def test_partial_and_dependent_y_do_not_mix() -> None:
    e = err("\\frac{\\partial}{\\partial y}(x^2y) + y'")
    assert (e.key, e.span) == ("parse-dependent-conflict", (36, 38))


def test_named_function_partial_is_a_later_phase() -> None:
    e = err("\\frac{\\partial f}{\\partial x}")
    assert (e.key, e.span) == ("parse-leibniz-unsupported", (0, 29))


def test_bare_partial_is_an_error() -> None:
    e = err("\\partial (x^2)")
    assert (e.key, e.span) == ("parse-partial-form", (0, 8))
    assert err("\\frac{\\partial}{dx}x").key == "parse-derivative-form"


# ---------------------------------------------------------------------------
# 5. Evaluation at a point
# ---------------------------------------------------------------------------
D_X3_AT_2 = At(deriv(power(x, 3), x), x, Int(2))


@pytest.mark.parametrize(
    "source",
    [
        "\\left. \\frac{d}{dx}(x^{3}) \\right|_{x=2}",
        "\\left.\\frac{d}{dx}x^3\\right|_{x=2}",
        "\\frac{d}{dx}x^3\\Big|_{x=2}",
        "\\frac{d}{dx}x^3\\big|_{x=2}",
        "\\frac{d}{dx}x^3\\bigg|_{x=2}",
        "\\frac{d}{dx}x^3\\Bigg|_{x=2}",
        "\\frac{d}{dx}x^3|_{x=2}",
        "\\frac{d}{dx}x^3\\,\\Big|_{x=2}",
        "(x^3)'\\big|_{x=2}",
        "\\left.(x^3)'\\right|_{x=2}",
    ],
)
def test_evaluation_bar(source: str) -> None:
    e = p(source)
    assert e == D_X3_AT_2
    assert e.meta is not None
    assert e.meta.span == (0, len(source))


def test_bar_applies_to_everything_before_it() -> None:
    assert p("\\frac{d}{dx}(2x+1)^4|_{x=-1}") == At(
        deriv(power(add(mul(Int(2), x), Int(1)), 4), x), x, neg(Int(1))
    )
    assert p("x^2+1\\Big|_{x=1}") == At(add(power(x, 2), Int(1)), x, Int(1))


def test_bar_after_absolute_values() -> None:
    assert p("\\frac{d}{dx}|x|^3|_{x=-1}") == At(
        deriv(power(apply("abs", x), 3), x), x, neg(Int(1))
    )
    assert p("\\frac{d}{dx}x|x||_{x=1}") == At(deriv(mul(x, apply("abs", x)), x), x, Int(1))


def test_bar_with_higher_derivatives() -> None:
    assert p("\\frac{d^2}{dx^2}x^4\\Big|_{x=1}") == At(deriv(power(x, 4), x, 2), x, Int(1))


def test_dependent_derivative_at_a_point() -> None:
    assert p("\\left.\\frac{dy}{dx}\\right|_{x=1},\\ y=x^2") == Tuple(
        (At(deriv(dep(), x), x, Int(1)), Eq(dep(), power(x, 2)))
    )


def test_left_dot_right_dot_is_a_group() -> None:
    assert p("\\left. x^2 \\right.") == power(x, 2)


@pytest.mark.parametrize(
    ("source", "key", "span"),
    [
        ("x^2\\Big|_{2}", "parse-eval-point", (9, 12)),
        ("\\left. x \\right|", "parse-eval-point", (9, 16)),
        ("x^2\\Big|_{0}^{1}", "parse-unsupported", (3, 13)),
        ("|_{x=1}", "parse-missing-operand", (0, 1)),
        ("|x|_{x=1}", "parse-unclosed-bracket", (0, 1)),
    ],
)
def test_evaluation_bar_errors(source: str, key: str, span: tuple[int, int]) -> None:
    e = err(source)
    assert (e.key, e.span) == (key, span), e.message


# ---------------------------------------------------------------------------
# 6. Lists and points
# ---------------------------------------------------------------------------
def test_top_level_list_is_a_bare_tuple() -> None:
    e = p("x^2,\\ x=1")
    assert e == Tuple((power(x, 2), Eq(x, Int(1))))
    assert hints(e) == ("bare",)
    assert p("x^2, x=1") == e
    assert p("\\sqrt{x},\\; x=4") == Tuple((p("\\sqrt{x}"), Eq(x, Int(4))))


def test_points() -> None:
    e = p("(1, 2)")
    assert e == Tuple((Int(1), Int(2)))
    assert hints(e) == ()
    assert p("\\left(1, 2\\right)") == e
    assert p("\\sqrt{x},\\ (4, 2)") == Tuple(
        (parse_latex("\\sqrt{x}").expr, Tuple((Int(4), Int(2))))
    )
    assert p("((1, 2), (3, 4))") == Tuple((Tuple((Int(1), Int(2))), Tuple((Int(3), Int(4)))))


def test_implicit_lead_ins() -> None:
    assert p("\\frac{dy}{dx},\\ x^3+y^3=6xy") == Tuple(
        (deriv(dep(), x), Eq(add(power(x, 3), power(dep(), 3)), mul(Int(6), x, dep())))
    )
    lead = Eq(add(power(x, 2), power(dep(), 2)), Int(25))
    assert p("\\frac{d^2y}{dx^2},\\ x^2+y^2=25") == Tuple((deriv(dep(), x, 2), lead))
    assert p("y',\\ x^2+y^2=25") == Tuple((deriv(dep(), x), lead))
    assert p("y'',\\ x^2+y^2=25") == Tuple((deriv(dep(), x, 2), lead))


def test_digit_comma_digit_is_a_list_with_assumption() -> None:
    result = parse_latex("1,5")
    assert result.expr == Tuple((Int(1), Int(5)))
    (a,) = result.assumptions
    assert (a.id, a.chosen, a.params, a.span) == (
        "comma-list",
        "list",
        (("list", "1,5"), ("decimal", "1.5")),
        (0, 3),
    )
    assert p("1, 5") == result.expr
    assert p("(1,5)") == result.expr  # a point needs no assumption


@pytest.mark.parametrize(
    ("source", "key", "span"),
    [
        ("(1,2)+1", "parse-misplaced-list", (0, 5)),
        ("\\sqrt{(1,2)}", "parse-misplaced-list", (6, 11)),
        ("\\sqrt{1,2}", "parse-misplaced-comma", (7, 8)),
        ("|1,2|", "parse-misplaced-comma", (2, 3)),
        ("[1,2]", "parse-unsupported", (2, 3)),
        ("(x=1, 2)", "parse-misplaced-relation", (2, 3)),
        ("x^2,", "parse-trailing-operator", (3, 4)),
        (",x", "parse-missing-operand", (0, 1)),
        ("\\sin(1,2)", "parse-function-arity", (4, 9)),
    ],
)
def test_list_errors(source: str, key: str, span: tuple[int, int]) -> None:
    e = err(source)
    assert (e.key, e.span) == (key, span), e.message


# ---------------------------------------------------------------------------
# 7. Division with /
# ---------------------------------------------------------------------------
def test_slash_is_a_fraction() -> None:
    e = p("a/b")
    assert e == frac(a, b)
    assert hints(e) == ("slash",)
    assert p("(a+b)/(c+d)") == frac(add(a, b), add(c, d))


def test_slash_is_left_associative_with_cdot_precedence() -> None:
    assert p("a/b/c") == frac(frac(a, b), c)
    assert p("a/b \\cdot c") == mul(frac(a, b), c)
    assert p("a \\cdot b/c") == frac(mul(a, b), c)
    assert p("a+b/c") == add(a, frac(b, c))
    assert p("2x/3") == frac(mul(Int(2), x), Int(3))


def test_slash_divides_by_the_next_factor_only() -> None:
    result = parse_latex("1/2x")
    assert result.expr == mul(frac(Int(1), Int(2)), x)
    (a,) = result.assumptions
    assert (a.id, a.chosen, a.alternatives, a.params, a.span) == (
        "slash-scope",
        "factor",
        ("product",),
        (("written", "1/2x"),),
        (0, 4),
    )


def test_div_is_division() -> None:
    e = p("a \\div b")
    assert e == frac(a, b)
    assert hints(e) == ()
    assert ids("1\\div 2x") == ("slash-scope",)


def test_slash_inside_exponents() -> None:
    assert p("x^{1/2}") == power(x, frac(Int(1), Int(2)))
    assert parse_latex("e^{-x^2/2}").expr == power(E, neg(frac(power(x, 2), Int(2))))


def test_slash_after_a_function_divides_the_call() -> None:
    assert p("\\sin x/2") == frac(sin(x), Int(2))


def test_slash_span() -> None:
    e = parse_latex("6\\div 2(1+2)").expr
    assert isinstance(e, Mul)
    assert e.meta is not None and e.meta.span == (0, 12)
    assert e.factors[0].meta is not None and e.factors[0].meta.span == (0, 7)


# ---------------------------------------------------------------------------
# 8. Function calls
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("letter", ["f", "g", "h", "F", "G"])
def test_function_letters_before_a_bracket_are_calls(letter: str) -> None:
    result = parse_latex(f"{letter}(x+1)")
    assert result.expr == apply(letter, add(x, Int(1)))
    (a,) = result.assumptions
    assert (a.id, a.chosen, a.alternatives, a.params, a.span) == (
        "fn-call",
        "call",
        ("product",),
        (("fn", letter),),
        (0, 6),
    )


def test_other_letters_before_a_bracket_are_products() -> None:
    assert p("u(x)") == mul(u, x)
    assert p("x(x+1)") == mul(x, add(x, Int(1)))
    assert p("y(x+1)") == mul(y, add(x, Int(1)))


def test_calls_with_several_arguments() -> None:
    assert p("f(x, y)") == apply("f", x, y)


def test_function_power() -> None:
    result = parse_latex("f^2(x)")
    assert result.expr == power(apply("f", x), 2)
    assert [a.id for a in result.assumptions] == ["fn-call", "fn-power"]
    assert parse_latex("f(x)^2").expr == power(apply("f", x), 2)


def test_call_then_prime() -> None:
    assert parse_latex("f(x)'").expr == deriv(apply("f", x), x)


@pytest.mark.parametrize(
    ("source", "same"),
    [
        ("f^{(4)}(x)", "f''''(x)"),
        ("f^{(2)}(x)", "f''(x)"),
        ("g^{(3)}(t)", "g'''(t)"),
        ("f^{(4)}(0)", "f''''(0)"),
        ("f^{(4)}(x)+f(x)", "f''''(x)+f(x)"),
        ("2f^{(5)}(\\pi)", "2f'''''(\\pi)"),
        ("f^{(4)}(x)^2", "f''''(x)^2"),
    ],
)
def test_the_order_of_a_derivative_in_brackets(source: str, same: str) -> None:
    ours, theirs = parse_latex(source), parse_latex(same)
    assert ours.expr == theirs.expr
    assert [a.id for a in ours.assumptions] == [a.id for a in theirs.assumptions]


def test_a_power_is_not_an_order() -> None:
    assert parse_latex("f^{4}(x)").expr == Pow(apply("f", x), Int(4))
    assert parse_latex("x^{(4)}").expr == Pow(x, Int(4))


def test_dependent_letter_with_its_own_variable_is_a_call() -> None:
    result = parse_latex("y' = y(x)")
    assert result.expr == Eq(deriv(dep(), x), dep())
    assert [a.id for a in result.assumptions] == ["fn-call"]


@pytest.mark.parametrize(
    ("source", "key", "span"),
    [
        ("f^{-1}(x)", "parse-unsupported", (0, 9)),
        ("f^{(n)}(x)", "parse-unsupported", (2, 7)),
        ("f^{(0)}(x)", "parse-unsupported", (2, 7)),
        ("f^{(-1)}(x)", "parse-unsupported", (0, 11)),
        ("f^{(4)}(x, y)", "parse-unsupported", (0, 13)),
        ("f'(x, y)", "parse-unsupported", (0, 8)),
    ],
)
def test_function_errors(source: str, key: str, span: tuple[int, int]) -> None:
    e = err(source)
    assert (e.key, e.span) == (key, span), e.message


@pytest.mark.parametrize(
    ("source", "name"),
    [
        ("\\operatorname{arcsinh} x", "arsinh"),
        ("\\operatorname{arccosh} x", "arcosh"),
        ("\\operatorname{arctanh} x", "artanh"),
        ("\\operatorname{arsinh} x", "arsinh"),
        ("\\operatorname{arcosh} x", "arcosh"),
        ("\\operatorname{artanh} x", "artanh"),
        ("\\arcsinh x", "arsinh"),
        ("\\operatorname{sech} x", "sech"),
        ("\\operatorname{csch} x", "csch"),
        ("\\operatorname{arcsec} x", "arcsec"),
        ("\\operatorname{arccsc} x", "arccsc"),
        ("\\operatorname{arccot} x", "arccot"),
        ("\\operatorname{cosec} x", "csc"),
    ],
)
def test_function_spellings(source: str, name: str) -> None:
    assert p(source) == apply(name, x)


@pytest.mark.parametrize(
    ("source", "inverse"),
    [("\\sinh^{-1} x", "arsinh"), ("\\cosh^{-1} x", "arcosh"), ("\\tanh^{-1} x", "artanh")],
)
def test_inverse_hyperbolic_notation(source: str, inverse: str) -> None:
    result = parse_latex(source)
    assert result.expr == apply(inverse, x)
    assert [a.id for a in result.assumptions] == ["inverse-trig-notation"]


def test_space_ends_a_function_argument() -> None:
    e_x = power(E, x)
    assert parse_latex("\\sin x\\, e^x").expr == mul(sin(x), e_x)
    assert parse_latex("\\sin x\\; e^x").expr == mul(sin(x), e_x)
    assert parse_latex("\\sin x\\ e^x").expr == mul(sin(x), e_x)
    assert parse_latex("\\cos^2x\\,e^{\\sin x}").expr == mul(power(cos(x), 2), power(E, sin(x)))
    assert ids("\\sin x\\, e^x") == ("const-e",)


def test_without_a_space_the_argument_is_the_product() -> None:
    result = parse_latex("\\sin x e^x")
    assert result.expr == sin(mul(x, power(E, x)))
    assert [a.id for a in result.assumptions] == ["fn-arg-product", "const-e"]


# ---------------------------------------------------------------------------
# 9-10. Absolute value bars and mixed numbers
# ---------------------------------------------------------------------------
def test_ambiguous_bars_are_an_assumption() -> None:
    result = parse_latex("|a|b|c|")
    assert result.expr == mul(apply("abs", a), b, apply("abs", c))
    (assumption,) = result.assumptions
    assert (assumption.id, assumption.chosen, assumption.alternatives, assumption.span) == (
        "abs-bars",
        "separate",
        ("nested",),
        (2, 3),
    )


def test_bars_with_one_reading_need_no_assumption() -> None:
    assert p("|x||y|") == mul(apply("abs", x), apply("abs", y))
    assert p("||x|-1|") == apply("abs", add(apply("abs", x), neg(Int(1))))
    assert p("|x-|y||") == apply("abs", add(x, neg(apply("abs", y))))


def test_mixed_number_is_a_product_with_assumption() -> None:
    result = parse_latex("2\\frac{1}{2}")
    assert result.expr == mul(Int(2), frac(Int(1), Int(2)))
    (a,) = result.assumptions
    assert (a.id, a.chosen, a.params, a.span) == (
        "mixed-number",
        "product",
        (("whole", "2"), ("numerator", "1"), ("denominator", "2")),
        (0, 12),
    )
    assert p("2\\frac{x}{2}") == mul(Int(2), frac(x, Int(2)))
    assert p("x\\frac{1}{2}") == mul(x, frac(Int(1), Int(2)))


# ---------------------------------------------------------------------------
# 11. Integrals and limits
# ---------------------------------------------------------------------------
@pytest.mark.parametrize(
    "source",
    ["\\int x\\,dx", "\\int x dx", "\\int x\\,\\mathrm{d}x", "\\int x\\, d{x}", "∫ x dx"],
)
def test_indefinite_integral(source: str) -> None:
    assert p(source) == Integral(x, x)


def test_integrand_is_everything_before_the_differential() -> None:
    assert p("\\int x^2+1\\,dx") == Integral(add(power(x, 2), Int(1)), x)
    assert p("\\int x\\,dx + 1") == add(Integral(x, x), Int(1))


def test_differential_in_a_numerator() -> None:
    assert p("\\int \\frac{dx}{x}") == Integral(frac(Int(1), x), x)
    assert p("\\int \\frac{x\\,dx}{x^2+1}") == Integral(frac(x, add(power(x, 2), Int(1))), x)


def test_definite_integral() -> None:
    expected = Integral(power(x, 2), x, Int(0), Int(1))
    assert p("\\int_0^1 x^2\\,dx") == expected
    assert p("\\int_{0}^{1} x^2\\,dx") == expected
    assert p("\\int^1_0 x^2\\,dx") == expected


def test_iterated_integrals_innermost_first() -> None:
    xy = mul(x, y)
    assert p("\\int\\int xy\\,dy\\,dx") == Integral(Integral(xy, y), x)
    assert p("\\int_0^1\\int_0^x xy\\,dy\\,dx") == Integral(
        Integral(xy, y, Int(0), x), x, Int(0), Int(1)
    )
    assert p("\\iint xy\\,dy\\,dx") == Integral(Integral(xy, y), x)


def test_physics_order_and_empty_integrand() -> None:
    assert p("\\int dx\\, x^2") == Integral(power(x, 2), x)
    assert p("\\int dx") == Integral(Int(1), x)


def test_bound_e_is_a_variable() -> None:
    assert p("\\int e^2\\,de") == Integral(power(sym("e"), 2), sym("e"))


def test_d_as_a_variable_is_an_assumption() -> None:
    result = parse_latex("\\int d\\,dx")
    assert result.expr == Integral(d, x)
    (a,) = result.assumptions
    assert (a.id, a.params, a.span) == ("differential", (("var", "x"),), (8, 10))


@pytest.mark.parametrize(
    ("source", "key", "span", "fragment"),
    [
        ("\\int x", "parse-integral-missing-differential", (0, 6), "`\\int x\\,dx`"),
        ("\\int t^2", "parse-integral-missing-differential", (0, 8), "`\\int t^2\\,dt`"),
        ("\\int\\int x\\,dx", "parse-integral-missing-differential", (0, 14), "own differential"),
        ("\\int", "parse-integral-empty", (0, 4), "empty"),
        ("\\int_0 x\\,dx", "parse-integral-bounds", (0, 6), "both bounds"),
        ("\\iint_D f\\,dA", "parse-region-integral", (0, 7), "\\int_0^1\\int_0^x"),
        ("\\oint x\\,dx", "parse-unsupported", (0, 5), "Phase 6"),
    ],
)
def test_integral_errors(source: str, key: str, span: tuple[int, int], fragment: str) -> None:
    e = err(source)
    assert (e.key, e.span) == (key, span), e.message
    assert fragment in e.message


@pytest.mark.parametrize(
    ("source", "expected"),
    [
        ("\\lim_{x\\to 0}\\frac{\\sin x}{x}", Limit(frac(sin(x), x), x, Int(0))),
        ("\\lim_{x\\rightarrow 0} x^2", Limit(power(x, 2), x, Int(0))),
        ("\\lim_{x→0} x^2", Limit(power(x, 2), x, Int(0))),
        ("\\lim_{x\\to 0^+}\\frac{1}{x}", Limit(frac(Int(1), x), x, Int(0), "+")),
        ("\\lim_{x\\to 0^{-}}\\frac{1}{x}", Limit(frac(Int(1), x), x, Int(0), "-")),
        ("\\lim_{x\\to\\infty}\\frac{1}{x}", Limit(frac(Int(1), x), x, INF)),
        ("\\lim_{x\\to +\\infty}\\frac{1}{x}", Limit(frac(Int(1), x), x, INF)),
        ("\\lim_{x\\to -\\infty}\\frac{1}{x}", Limit(frac(Int(1), x), x, neg(INF))),
        ("\\lim_{x\\to 0}\\sin x/x", Limit(frac(sin(x), x), x, Int(0))),
        ("\\lim_{x\\to \\pi} x + 1", add(Limit(x, x, PI), Int(1))),
    ],
)
def test_limits(source: str, expected: Expr) -> None:
    assert p(source) == expected


@pytest.mark.parametrize(
    ("source", "key", "span"),
    [
        ("\\lim x", "parse-limit-missing-subscript", (0, 4)),
        ("\\lim_x x", "parse-limit-subscript", (0, 6)),
        ("\\lim_{x} x", "parse-limit-subscript", (6, 7)),
        ("\\lim_{x\\to} x", "parse-limit-subscript", (7, 10)),
        ("\\lim_{x\\to 0}", "parse-limit-missing-operand", (0, 13)),
        ("\\lim_{(x,y)\\to(0,0)} xy", "parse-unsupported", (5, 20)),
        ("x\\to 1", "parse-misplaced-arrow", (1, 4)),
    ],
)
def test_limit_errors(source: str, key: str, span: tuple[int, int]) -> None:
    e = err(source)
    assert (e.key, e.span) == (key, span), e.message


# ---------------------------------------------------------------------------
# 12. Later phases
# ---------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "span", "phase"),
    [
        ("\\begin{vmatrix} a & b \\\\ c & d \\end{vmatrix}", (0, 15), "Phase 6"),
    ],
)
def test_later_phases_are_named(source: str, span: tuple[int, int], phase: str) -> None:
    e = err(source)
    assert (e.key, e.span) == ("parse-unsupported", span)
    assert phase in e.message


# ---------------------------------------------------------------------------
# Constants next to bound variables
# ---------------------------------------------------------------------------
def test_e_and_i_bound_by_a_derivative_are_variables() -> None:
    assert p("\\frac{d}{de}e^2") == deriv(power(sym("e"), 2), sym("e"))


def test_limit_of_e_power_keeps_the_constant() -> None:
    result = parse_latex("\\lim_{x\\to 0} e^x")
    assert result.expr == Limit(power(E, x), x, Int(0))
    assert result.expr.children()[0].children()[0] == Const(ConstKind.E)


# ---------------------------------------------------------------------------
# Round trip of the printer forms named in the work package
# ---------------------------------------------------------------------------
@pytest.mark.parametrize(
    "latex",
    [
        "\\left. \\frac{d}{dx}(x^{3}) \\right|_{x=2}",
        "x^{2},\\ x = 1",
        "(1, 2)",
        "\\frac{\\partial}{\\partial x}(x^{2}y)",
        "\\frac{dy}{dx}",
        "\\frac{d^{2}y}{dx^{2}}",
        "2y\\frac{dy}{dx}",
        "\\int_{0}^{1} x^{2}\\,dx",
        "\\lim_{x\\to 0^{+}} \\frac{1}{x}",
        "f(x) = x^{2},\\ f'(3)",
    ],
)
def test_printer_output_reads_back(latex: str) -> None:
    e = parse_latex(latex).expr
    assert to_latex(e) == latex


def test_a_derivative_of_the_function_at_a_point_prints_with_a_prime() -> None:
    """The Leibniz form reads as the same tree, printed ``f'(3)`` (ADR-0018 §4)."""
    leibniz = parse_latex("f(x) = x^{2},\\ \\left. \\frac{d}{dx}(f(x)) \\right|_{x=3}").expr
    assert leibniz == parse_latex("f(x) = x^{2},\\ f'(3)").expr
    assert to_latex(leibniz) == "f(x) = x^{2},\\ f'(3)"


def test_product_reading_of_a_call_prints_unambiguously() -> None:
    e = parse_latex("f(x+1)", {"fn-call": "product"}).expr
    assert to_latex(e) == "f \\cdot (x + 1)"
    assert parse_latex(to_latex(e)).expr == e


def test_limit_followed_by_a_factor_prints_unambiguously() -> None:
    e = mul(Limit(x, x, Int(0)), y)
    assert parse_latex(to_latex(e)).expr == e


def test_power_of_an_evaluation_bar_prints_unambiguously() -> None:
    e = power(At(x, x, Int(1)), 2)
    assert parse_latex(to_latex(e)).expr == e


# ---------------------------------------------------------------------------
# The Phase 1 corpus is the test bench (docs/10, Phase 1)
# ---------------------------------------------------------------------------
@pytest.mark.parametrize("corpus", sorted(CORPORA.glob("*.toml")), ids=lambda p: p.name)
def test_every_corpus_input_parses(corpus: Path) -> None:
    failures = []
    for problem in load_corpus(corpus).problems:
        try:
            parse_latex(problem.latex)
        except ParseError as e:
            if problem.expect_status != "invalid_input":
                failures.append((problem.id, e.key, e.message))
    assert failures == []


def test_frac_hint_is_only_on_slash() -> None:
    e = p("\\frac{a}{b}")
    assert isinstance(e, Frac)
    assert hints(e) == ()


def test_plus_infinity() -> None:
    assert (
        parse_latex(r"\int_{0}^{+\infty} e^{-x}\,dx").expr
        == parse_latex(r"\int_{0}^{\infty} e^{-x}\,dx").expr
    )
    with pytest.raises(ParseError):
        parse_latex("+x")
