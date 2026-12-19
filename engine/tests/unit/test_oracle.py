from __future__ import annotations

import pytest

from incal import oracle
from incal.ir.build import add, deriv, frac, mul, power, sin, sqrt, sym
from incal.ir.nodes import Dec, Expr, Int, Neg
from incal.present.latex import to_latex

x = sym("x")


def test_version_names_sympy() -> None:
    assert oracle.version().startswith("sympy ")


@pytest.mark.parametrize(
    ("expr", "expected"),
    [
        (add(mul(Int(3), power(x, 2)), mul(Int(5), x), Neg(Int(7))), "6x + 5"),
        (frac(Int(1), x), "-\\frac{1}{x^{2}}"),
        (sqrt(x), "\\frac{1}{2\\sqrt{x}}"),
        (power(x, -3), "-\\frac{3}{x^{4}}"),
    ],
)
def test_differentiate_readable_forms(expr: Expr, expected: str) -> None:
    assert to_latex(oracle.differentiate(expr, x)) == expected


def test_round_trip_through_sympy() -> None:
    e = add(mul(Int(3), power(x, 2)), sin(x))
    back = oracle.from_sympy(oracle.to_sympy(e))
    assert oracle.symbolic_equal(e, back) is True


def test_decimals_are_exact() -> None:
    assert oracle.symbolic_equal(Dec("0.5"), frac(Int(1), Int(2))) is True


def test_symbolic_equal_never_says_different() -> None:
    assert oracle.symbolic_equal(x, add(x, Int(1))) is None
    assert oracle.symbolic_equal(deriv(power(x, 2), x), mul(Int(2), x)) is True
