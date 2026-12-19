from __future__ import annotations

from fractions import Fraction

from incal.core.steps import VStatus
from incal.ir.build import add, apply, cos, deriv, frac, ln, mul, power, sin, sqrt, sym
from incal.ir.nodes import Domain, Int, Neg, Pow, Root
from incal.verify import equivalent
from incal.verify.check import seed_for
from incal.verify.evaluate import exact_value, mp_value

x, y = sym("x"), sym("y")


def test_identical_is_passed() -> None:
    v = equivalent(x, x)
    assert v.status == VStatus.PASSED and v.method == "identical"


def test_polynomial_identity_passes_exactly() -> None:
    a = power(add(x, Int(1)), 2)
    b = add(power(x, 2), mul(Int(2), x), Int(1))
    assert equivalent(a, b).status == VStatus.PASSED


def test_polynomial_difference_fails() -> None:
    a = power(add(x, Int(1)), 2)
    b = add(power(x, 2), Int(1))
    assert equivalent(a, b).status == VStatus.FAILED


def test_derivatives_checked_numerically() -> None:
    assert equivalent(deriv(power(x, 3), x), mul(Int(3), power(x, 2))).status == VStatus.NUMERIC
    assert equivalent(deriv(sin(x), x), cos(x)).status == VStatus.NUMERIC
    assert equivalent(deriv(ln(x), x), frac(Int(1), x)).status == VStatus.NUMERIC
    assert equivalent(deriv(power(x, 3), x), mul(Int(2), power(x, 2))).status == VStatus.FAILED


def test_branch_cut_pitfall_is_caught() -> None:
    # sqrt(x^2) = |x|, not x (docs/07 §1.4)
    assert equivalent(sqrt(power(x, 2)), x).status == VStatus.FAILED
    assert equivalent(sqrt(power(x, 2)), apply("abs", x)).status != VStatus.FAILED


def test_a_numeric_derivative_at_a_domain_endpoint_proves_nothing() -> None:
    """x = ±1 is drawn: there d/dx(arcsin x/2 + x√(1−x²)/2) has no two-sided
    real neighbourhood, while √(1 − x²) = 0 is real. The point is skipped;
    sides without derivatives still fail where only one is real."""
    one_minus = add(Int(1), Neg(power(x, 2)))
    f = add(frac(apply("arcsin", x), Int(2)), frac(mul(x, sqrt(one_minus)), Int(2)))
    assert equivalent(deriv(f, x), sqrt(one_minus)).status == VStatus.NUMERIC
    assert equivalent(ln(power(x, 2)), mul(Int(2), ln(x))).status == VStatus.FAILED


def test_symbolic_check_upgrades_numeric() -> None:
    v = equivalent(deriv(sin(x), x), cos(x), symbolic=lambda _a, _b: True)
    assert v.status == VStatus.PASSED


def test_symbolic_check_cannot_override_a_failure() -> None:
    v = equivalent(deriv(sin(x), x), sin(x), symbolic=lambda _a, _b: True)
    assert v.status == VStatus.FAILED


def test_seed_is_order_independent_and_stable() -> None:
    a, b = add(x, y), mul(Int(2), x)
    assert seed_for(a, b) == seed_for(add(y, x), b)
    assert seed_for(a, b) == seed_for(a, b)


def test_exact_value() -> None:
    env = {x: Fraction(1, 2)}
    assert exact_value(add(power(x, 2), Int(1)), env) == Fraction(5, 4)
    assert exact_value(sin(x), env) is None
    # division by zero at the sample point
    assert exact_value(frac(Int(1), add(x, Neg(frac(Int(1), Int(2))))), env) is None


def test_mp_value_real_odd_root_of_negative() -> None:
    v = mp_value(Root(x, Int(3)), {x: -8})
    assert v is not None and abs(v - (-2)) < 1e-40


def test_positive_domain_symbols() -> None:
    p = sym("p", Domain.POSITIVE)
    assert equivalent(sqrt(power(p, 2)), p).status != VStatus.FAILED


def test_zero_to_nonpositive_powers_are_undefined() -> None:
    assert exact_value(Pow(Int(0), Int(0)), {}) is None
    assert exact_value(Pow(Int(0), Int(-1)), {}) is None
    assert mp_value(Pow(Int(0), Int(0)), {}) is None


# -- equations (docs/07 §1) ------------------------------------------------------


def test_equations_each_side_difference_and_swap() -> None:
    from incal.ir.nodes import Eq  # noqa: PLC0415

    two_x = mul(Int(2), x)
    # each side
    assert equivalent(Eq(y, add(x, x)), Eq(y, two_x)).status == VStatus.PASSED
    # same difference: y - 2x = 0 and y = 2x
    assert equivalent(Eq(add(y, Neg(two_x)), Int(0)), Eq(y, two_x)).status == VStatus.PASSED
    # sides swapped
    assert equivalent(Eq(two_x, y), Eq(y, two_x)).status == VStatus.PASSED
    # an equation is not an expression
    assert equivalent(Eq(y, two_x), two_x).status == VStatus.FAILED
    # different solution sets
    assert equivalent(Eq(y, two_x), Eq(y, add(two_x, Int(1)))).status == VStatus.FAILED


def test_equation_solved_for_an_unknown() -> None:
    from incal.ir.nodes import Eq  # noqa: PLC0415

    # 3y + x = 0  ⇔  y = -x/3 (linear in y, coefficient 3 ≠ 0)
    a = Eq(add(mul(Int(3), y), x), Int(0))
    assert equivalent(a, Eq(y, Neg(frac(x, Int(3))))).status == VStatus.PASSED
    assert equivalent(a, Eq(y, frac(x, Int(3)))).status == VStatus.FAILED
    # xy = 1  ⇔  y = 1/x (coefficient x; the step states x ≠ 0)
    assert equivalent(Eq(mul(x, y), Int(1)), Eq(y, frac(Int(1), x))).status != VStatus.FAILED


def test_solved_form_needs_an_equation_linear_in_the_unknown() -> None:
    from incal.ir.nodes import Eq  # noqa: PLC0415

    # y^2 = 4 has two solutions: y = 2 alone is not equivalent to it
    assert equivalent(Eq(power(y, 2), Int(4)), Eq(y, Int(2))).status == VStatus.FAILED
    # y^3 - 3y^2 + 2 = 0 has the roots 1 and 1 ± √3; its second difference
    # at y = 0, 1, 2 is zero, so sampling three points would call it linear
    cubic = add(power(y, 3), mul(Int(-3), power(y, 2)), Int(2))
    assert equivalent(Eq(cubic, Int(0)), Eq(y, Int(1))).status == VStatus.FAILED


# -- unknown functions -------------------------------------------------------------


def test_dependent_variable_algebraic_view() -> None:
    from incal.ir.nodes import Apply, Derivative  # noqa: PLC0415
    from incal.verify.check import algebraic_view  # noqa: PLC0415

    yx = Apply("y", (x,))
    dy = Derivative(yx, x)
    # 2y y' + 2x = 2(x + y y')
    a = add(mul(Int(2), yx, dy), mul(Int(2), x))
    b = mul(Int(2), add(x, mul(yx, dy)))
    assert equivalent(a, b).status == VStatus.PASSED
    assert equivalent(a, mul(Int(2), add(x, dy))).status == VStatus.FAILED
    assert algebraic_view(dy) == sym("y'(x)")


def test_derivatives_of_unknown_functions_use_test_functions() -> None:
    from incal.ir.nodes import Apply, Derivative  # noqa: PLC0415

    yx = Apply("y", (x,))
    dy = Derivative(yx, x)
    # d/dx(y^2) = 2y y' holds for every y(x); d/dx(y^2) = 0 does not
    v = equivalent(Derivative(power(yx, 2), x), mul(Int(2), yx, dy))
    assert v.status == VStatus.NUMERIC
    assert "test functions for y" in v.method
    assert equivalent(Derivative(power(yx, 2), x), Int(0)).status == VStatus.FAILED
    # d/dx sin(y) = cos(y) y'
    v = equivalent(Derivative(sin(yx), x), mul(cos(yx), dy))
    assert v.status == VStatus.NUMERIC
    assert equivalent(Derivative(sin(yx), x), cos(yx)).status == VStatus.FAILED
