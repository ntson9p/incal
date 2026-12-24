from __future__ import annotations

import pytest

from incal import oracle
from incal.ir.build import add, apply, deriv, frac, mul, power, sin, sqrt, sym
from incal.ir.nodes import Apply, Dec, Expr, Int, Neg, Sym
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


def test_the_slope_of_a_logarithm_with_bars() -> None:
    """SymPy writes ``sign(u) u'/|u|`` for it and does not find ``u'/u``."""
    y = Sym("y")
    u = frac(add(mul(Int(2), y), Int(-3)), add(mul(Int(2), y), Int(3)))
    bars = Apply("ln", (Apply("abs", (u,)),))
    slope = frac(Int(12), add(mul(Int(4), power(y, 2)), Int(-9)))
    assert oracle.symbolic_equal(deriv(bars, y), slope) is True
    assert oracle.symbolic_equal(deriv(bars, y), mul(Int(-1), slope)) is None


def test_a_two_sided_limit_with_different_sides_is_an_oracle_error() -> None:
    """SymPy raises ``ValueError`` when the one-sided limits differ
    (``\\lim_{x\\to 0} \\frac{|x|}{x}``: ``-1`` and ``1``); the adapter
    reports it as :class:`oracle.OracleError` and keeps SymPy's text."""
    x = sym("x")
    with pytest.raises(oracle.OracleError, match="does not exist"):
        oracle.limit(frac(apply("abs", x), x), x, Int(0))
