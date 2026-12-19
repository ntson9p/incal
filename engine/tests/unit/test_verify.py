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
