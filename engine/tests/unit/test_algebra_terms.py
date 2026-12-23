"""The algebra normal form (incal.algebra.terms) and the staged simplifier.

The display forms below are the presentation spec of docs/05 §4 (written by
a human designer, not computed answers); every case also checks that the
result is equivalent to the input with the independent verifier.
"""

from __future__ import annotations

import pytest
from hypothesis import HealthCheck, given, settings
from hypothesis import strategies as st

from incal import oracle
from incal.algebra import poly
from incal.algebra.simplify import CANCEL, IDENTITIES, registry, simplified, simplify, tidy
from incal.algebra.terms import Options, normalize
from incal.core.rules import Context
from incal.core.steps import VStatus
from incal.ir.build import add, frac, mul, num, power, sin, sqrt, sym
from incal.ir.nodes import (
    Apply,
    Const,
    ConstKind,
    Expr,
    Frac,
    Int,
    Neg,
    Pow,
    Root,
)
from incal.parse import parse_latex
from incal.present.latex import to_latex
from incal.verify import equivalent, verify_derivation, worst_status
from incal.verify.real_values import undefined_part

x, y = sym("x"), sym("y")
E = Const(ConstKind.E)
TERMS = Options()
FACTOR = Options(factor=True)
EXPAND = Options(factor=True, expand=True)
COMBINE = Options(factor=True, expand=True, combine=True)
HALF = Frac(Int(1), Int(2))

CASES: list[tuple[Expr, Options, str]] = [
    (mul(Int(2), x, Int(3), x), TERMS, "6x^{2}"),
    (power(x, Int(-2)), TERMS, "\\frac{1}{x^{2}}"),
    (Pow(x, HALF), TERMS, "\\sqrt{x}"),
    (mul(sin(x), sin(x)), TERMS, "\\sin^{2} x"),
    (mul(Pow(E, x), Pow(E, mul(Int(2), x))), TERMS, "e^{3x}"),
    (Pow(Root(x, Int(3)), Int(2)), TERMS, "\\sqrt[3]{x^{2}}"),
    (mul(frac(Int(2), Int(4)), x), TERMS, "\\frac{x}{2}"),
    (add(mul(x, Int(0)), Int(5)), TERMS, "5"),
    (frac(power(x, 2), x), TERMS, "x"),
    (frac(mul(Int(6), power(x, 3)), mul(Int(4), x)), TERMS, "\\frac{3x^{2}}{2}"),
    (mul(sqrt(x), sqrt(x)), TERMS, "x"),
    (Neg(Neg(x)), TERMS, "x"),
    # (x^2)^(1/2) = |x|, not x: the power law needs a nonnegative base.
    (Pow(power(x, 2), HALF), TERMS, "(x^{2})^{\\frac{1}{2}}"),
    (add(x, x), TERMS, "x + x"),  # combining is a later stage
    (add(mul(x, Pow(E, x)), Pow(E, x)), FACTOR, "e^{x}(x + 1)"),
    (add(mul(Int(2), x), mul(Int(3), x), Neg(power(x, 2)), Int(4)), COMBINE, "-x^{2} + 5x + 4"),
    (add(frac(Int(1), x), frac(Int(1), x)), COMBINE, "\\frac{2}{x}"),
    (add(Int(3), Neg(mul(Int(5), x)), power(x, 3)), COMBINE, "x^{3} - 5x + 3"),
]


@pytest.mark.parametrize(("expr", "opts", "expected"), CASES, ids=[c[2] for c in CASES])
def test_display_form(expr: Expr, opts: Options, expected: str) -> None:
    out = normalize(expr, opts)
    assert to_latex(out) == expected
    assert equivalent(expr, out).status != VStatus.FAILED
    assert normalize(out, opts) == out


# Later stages (docs/05 §4.1): roots, |u|, e^{ln w}, cancelling, identities.
# Inputs are LaTeX; expected strings are display choices, and every case is
# checked for equivalence (numerically, then by SymPy where it can) and
# idempotency.
LATER: list[tuple[str, Options, str]] = [
    # odd roots are multiplicative over the reals; even roots are principal
    (r"\sqrt[3]{x}\sqrt[3]{x^2}", TERMS, "x"),
    (r"\frac{x}{\sqrt[3]{x^8}}", TERMS, r"\frac{1}{x\sqrt[3]{x^{2}}}"),
    (r"\sqrt[5]{x^8}", TERMS, r"x\sqrt[5]{x^{3}}"),
    (r"\sqrt[3]{8x^2}", TERMS, r"2\sqrt[3]{x^{2}}"),
    (r"\sqrt[3]{2x}", TERMS, r"\sqrt[3]{2x}"),
    (r"\sqrt{2x}", TERMS, r"\sqrt{2x}"),
    (r"\sqrt{-x}\sqrt{-x}", TERMS, "-x"),
    (r"\frac{1}{3\sqrt{\frac{9-x^2}{9}}}", FACTOR, r"\frac{1}{\sqrt{9 - x^{2}}}"),
    (r"\frac{1}{(x^2+1)^{3/2}\sqrt{\frac{1}{x^2+1}}}", TERMS, r"\frac{1}{x^{2} + 1}"),
    # |u|^2 = u^2 only for real u; e^{R ln w} = w^R
    (r"\frac{x}{|x|^2}", TERMS, r"\frac{1}{x}"),
    (r"|\sqrt{x}|^2", TERMS, r"\left|\sqrt{x}\right|^{2}"),
    (r"|x|+\frac{x^2}{|x|}", COMBINE, r"2\left|x\right|"),
    (r"\frac{e^{\ln x}}{x}", TERMS, "1"),
    (r"e^{x\ln 2}", TERMS, "2^{x}"),
    # expanding powers of sums when the result is smaller
    (r"(x-1)^2+(x+1)^2", EXPAND, r"x^{2} - 2x + 1 + x^{2} + 2x + 1"),
    (r"(x+1)^2-1", COMBINE, r"x^{2} + 2x"),
    (r"1+(x^2+1)^3", COMBINE, r"1 + (x^{2} + 1)^{3}"),
    # cancelling: shared powers, then polynomial GCDs (also in sin x)
    (r"\frac{2(x^5+8x^3+16x)}{(x^2+4)^2}", CANCEL, "2x"),
    (r"\frac{2(x^3-3x^2+4)}{(x-2)^2}", CANCEL, "2(x + 1)"),
    (r"\frac{3x^6+2x^4+x^2}{x^4}", CANCEL, r"\frac{3x^{4} + 2x^{2} + 1}{x^{2}}"),
    (r"\frac{x-2x\ln x}{x^4}", CANCEL, r"\frac{1 - 2\ln x}{x^{3}}"),
    (r"\frac{x^2+2x}{x^2(x+1)}", CANCEL, r"\frac{x + 2}{x(x + 1)}"),
    (r"\frac{x}{x^2+x}", CANCEL, r"\frac{1}{x + 1}"),
    (r"\frac{(x+1)^2}{x^2-1}", CANCEL, r"\frac{x + 1}{x - 1}"),
    (r"\frac{x^2+1}{x^2-1}", CANCEL, r"\frac{x^{2} + 1}{x^{2} - 1}"),
    (r"\frac{x^2y+xy^2}{x^2}", CANCEL, r"\frac{xy + y^{2}}{x}"),
    # identities
    (r"\sin^2 x+\cos^2 x", IDENTITIES, "1"),
    (r"3\sin^2(2x)y+3y\cos^2(2x)", IDENTITIES, "3y"),
    (r"\sec^2x-1", IDENTITIES, r"\tan^{2} x"),
    (r"1-\csc^2 x", IDENTITIES, r"-\cot^{2} x"),
    (r"\cosh^2x-\sinh^2x", IDENTITIES, "1"),
    (r"\sin^2 x+\cos^2 y", IDENTITIES, r"\sin^{2} x + \cos^{2} y"),
    (r"-\frac{\sin x}{\cos x}", IDENTITIES, r"-\tan x"),
    (r"\cos x\tan x", IDENTITIES, r"\sin x"),
    (r"\sec x\cos x", IDENTITIES, "1"),
    (r"\frac{\sin x}{\cos^2 x}", IDENTITIES, r"\frac{\sin x}{\cos^{2} x}"),
    (r"\frac{1}{\cos^2 x}", IDENTITIES, r"\sec^{2} x"),
    (r"\frac{\sinh x}{\cosh x}", IDENTITIES, r"\tanh x"),
    (r"-\frac{\sin x+\sin^2x+\cos^2x}{(1+\sin x)^2}", IDENTITIES, r"-\frac{1}{\sin x + 1}"),
]


@pytest.mark.parametrize(("latex", "opts", "expected"), LATER, ids=[c[0] for c in LATER])
def test_later_stages(latex: str, opts: Options, expected: str) -> None:
    expr = parse_latex(latex).expr
    out = normalize(expr, opts)
    assert to_latex(out) == expected
    assert equivalent(expr, out, oracle.symbolic_equal).status != VStatus.FAILED
    assert normalize(out, opts) == out


def test_polynomials() -> None:
    f = poly.trim
    one, two = poly.Fraction(1), poly.Fraction(2)
    p = f([-4 * one, 0 * one, -3 * one, one])  # x^3 - 3x - 4 ... not (x-2)^2(x+1)
    q, r = poly.divide(f([4 * one, 0 * one, -3 * one, one]), f([-2 * one, one]))  # ÷ (x - 2)
    assert r == () and q == f([-2 * one, -one, one])  # x^2 - x - 2
    assert poly.gcd(f([-1 * one, 0 * one, one]), f([one, one])) == f([one, one])  # x + 1
    assert poly.gcd(p, f([-2 * one, one])) == (one,)  # coprime
    assert poly.degree(()) == -1 and poly.monic(f([two, two])) == f([one, one])
    with pytest.raises(ZeroDivisionError):
        poly.divide(p, ())


def test_simplify_strategy_is_a_verified_list_of_stages() -> None:
    expr = add(mul(Int(2), x, Pow(E, x)), mul(x, Pow(E, x)), Pow(E, x))
    d = verify_derivation(next(simplify.run(expr, Context(variable=x))), oracle.symbolic_equal)
    assert worst_status(d.steps) == VStatus.PASSED
    assert to_latex(d.result) == "e^{x}(3x + 1)"
    assert {s.rule_id for top in d.steps for s in top.walk()} <= {*registry.ids(), "group.simplify"}
    assert to_latex(simplified(expr)) == "e^{x}(3x + 1)"
    assert tidy(x) == x


def test_simplify_does_nothing_on_a_normal_form() -> None:
    expr = add(power(x, 2), Int(1))
    d = next(simplify.run(expr, Context(variable=x)))
    assert not d.steps and d.result == expr


# --- properties -------------------------------------------------------------

leaves = st.sampled_from([x, x, y, Int(1), Int(2), Int(3), Int(0), Const(ConstKind.PI), E, num(-2)])
exponents = st.sampled_from([Int(2), Int(3), Int(-1), HALF, Neg(HALF), x])


def _extend(children: st.SearchStrategy[Expr]) -> st.SearchStrategy[Expr]:
    pairs = st.lists(children, min_size=2, max_size=3).map(tuple)
    return st.one_of(
        pairs.map(lambda a: add(*a)),
        pairs.map(lambda a: mul(*a)),
        children.map(Neg),
        st.tuples(children, children).map(lambda a: Frac(a[0], a[1])),
        st.tuples(children, exponents).map(lambda a: Pow(a[0], a[1])),
        st.tuples(children, st.sampled_from([Int(2), Int(3)])).map(lambda a: Root(a[0], a[1])),
        st.tuples(st.sampled_from(["sin", "cos", "ln", "exp", "tan", "abs", "cosh"]), children).map(
            lambda a: Apply(a[0], (a[1],))
        ),
        children.map(lambda c: Pow(E, c)),
    )


expressions = st.recursive(leaves, _extend, max_leaves=8)


@settings(
    max_examples=300,
    derandomize=True,
    deadline=None,
    suppress_health_check=[HealthCheck.too_slow],
)
@given(expressions, st.sampled_from([TERMS, FACTOR, EXPAND, COMBINE]))
def test_normalize_is_equivalent_and_idempotent(expr: Expr, opts: Options) -> None:
    out = normalize(expr, opts)
    assert normalize(out, opts) == out
    assert equivalent(expr, out).status != VStatus.FAILED


@pytest.mark.parametrize(
    "latex",
    [r"\sin(-x)", r"\cos(-2x)", r"\tan^3(-x)", r"\left|-x\right|", r"\arctan(-x)", r"x\sin(-x)"],
)
def test_function_parity(latex: str) -> None:
    """``f(-u)`` becomes ``±f(u)``; SymPy confirms the two are equal."""
    e = parse_latex(latex).expr
    n = normalize(e, Options())
    assert not any(
        isinstance(m, Apply) and m.args and isinstance(m.args[0], Neg) for _, m in n.walk()
    )
    assert oracle.symbolic_equal(e, n)


@pytest.mark.parametrize("exponent", [r"\sqrt{2}", r"\pi", r"\ln 2", r"\frac{3}{2}"])
def test_zero_to_a_positive_power_is_zero(exponent: str) -> None:
    assert normalize(parse_latex(rf"0^{{{exponent}}}").expr, Options()) == num(0)


@pytest.mark.parametrize("exponent", [r"-\sqrt{2}", r"\ln\frac{1}{2}", "a"])
def test_zero_to_another_power_stays(exponent: str) -> None:
    assert normalize(parse_latex(rf"0^{{{exponent}}}").expr, Options()) != num(0)


@pytest.mark.parametrize("latex", [r"\frac{x}{x-x}", r"\frac{2x}{3(a-a)}", r"\frac{1}{x+y-x-y}"])
def test_a_denominator_without_terms_stays(latex: str) -> None:
    """Nothing to cancel with a sum that is 0, and no value to give."""
    e = normalize(parse_latex(latex).expr, Options())
    assert undefined_part(e) is not None
