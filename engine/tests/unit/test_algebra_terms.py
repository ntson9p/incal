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
from incal.algebra.simplify import registry, simplified, simplify, tidy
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
from incal.present.latex import to_latex
from incal.verify import equivalent, verify_derivation, worst_status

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
        st.tuples(st.sampled_from(["sin", "cos", "ln", "exp"]), children).map(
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
