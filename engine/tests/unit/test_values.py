"""Exact values (incal.algebra.values) and substitution (incal.ir.subst).

Every value the tables produce is confirmed by SymPy (CLAUDE.md: expected
answers come from an oracle), and every step by the verifier.
"""

from __future__ import annotations

from fractions import Fraction

import pytest
import sympy

from incal import oracle
from incal.algebra.values import (
    VALUE_RULES,
    evaluate,
    log_ratio,
    one_root,
    pi_multiple,
    prime_exponents,
    surd_expr,
    surd_of,
)
from incal.core.rules import Context
from incal.core.steps import VStatus
from incal.ir.build import add, deriv, frac, mul, num, power, sqrt, sym
from incal.ir.nodes import Apply, At, Const, ConstKind, Expr, Frac, Int, Neg, Pow, Root
from incal.ir.subst import substitute
from incal.parse import parse_latex
from incal.verify import verify_derivation, worst_status

PI = Const(ConstKind.PI)
E = Const(ConstKind.E)
x, y = sym("x"), sym("y")

ANGLES = [Fraction(k, d) for d in (1, 2, 3, 4, 6) for k in range(-2 * d, 2 * d + 1)]
TRIG = ("sin", "cos", "tan", "cot", "sec", "csc")


def _pi_times(k: Fraction) -> Expr:
    return mul(num(k), PI) if k != 0 else Int(0)


def _value(e: Expr) -> Expr | None:
    for r in VALUE_RULES:
        step = r.apply(e, Context())
        if step is not None:
            return step.after
    return None


@pytest.mark.parametrize("fn", TRIG)
def test_trigonometric_values_agree_with_sympy(fn: str) -> None:
    found = 0
    for k in sorted(set(ANGLES)):
        e = Apply(fn, (_pi_times(k),))
        v = _value(e)
        if v is None:
            continue  # undefined there (tan π/2, csc 0)
        found += 1
        assert oracle.symbolic_equal(e, v), f"{fn}({k}π) = {v}"
    assert found >= 20


SPECIAL = [
    num(0),
    num(Fraction(1, 2)),
    num(Fraction(-1, 2)),
    frac(sqrt(Int(2)), Int(2)),
    frac(sqrt(Int(3)), Int(2)),
    Neg(frac(sqrt(Int(3)), Int(2))),
    Int(1),
    Int(-1),
    sqrt(Int(3)),
    frac(Int(1), sqrt(Int(3))),
    Neg(sqrt(Int(3))),
    Int(2),
    frac(Int(2), sqrt(Int(3))),
    sqrt(Int(2)),
]


@pytest.mark.parametrize("fn", ["arcsin", "arccos", "arctan", "arccot", "arcsec", "arccsc"])
def test_inverse_trigonometric_values_agree_with_sympy(fn: str) -> None:
    found = 0
    for a in SPECIAL:
        e = Apply(fn, (a,))
        v = _value(e)
        if v is None:
            continue
        found += 1
        assert oracle.symbolic_equal(e, v), f"{fn}({a}) = {v}"
    assert found >= 4


@pytest.mark.parametrize(
    "e",
    [
        Apply("ln", (Int(1),)),
        Apply("ln", (E,)),
        Apply("ln", (Pow(E, Int(3)),)),
        Apply("log", (Int(2), Int(8))),
        Apply("log", (Int(10), num(Fraction(1, 100)))),
        Apply("log", (Int(3), Int(3))),
        Pow(E, Apply("ln", (Int(5),))),
        Apply("cosh", (Int(0),)),
        Apply("sinh", (Int(0),)),
        Apply("arcosh", (Int(1),)),
        Apply("abs", (Neg(frac(sqrt(Int(2)), Int(2))),)),
        Apply("abs", (Neg(PI),)),
        Apply("EllipticF", (Int(0), sym("m"))),
        Apply("EllipticE", (Int(0), Int(2))),
        Apply("EllipticPi", (sym("n"), Int(0), Int(-1))),
    ],
    ids=str,
)
def test_other_values_agree_with_sympy(e: Expr) -> None:
    v = _value(e)
    assert v is not None
    assert oracle.symbolic_equal(e, v)


@pytest.mark.parametrize("a", [Fraction(1), Fraction(-3, 4), Fraction(5, 12), Fraction(2, 3)])
def test_the_cosine_of_an_inverse_sine(a: Fraction) -> None:
    v = _value(Apply("cosh", (Apply("arsinh", (num(a),)),)))
    assert v is not None
    expected = sympy.cosh(sympy.asinh(sympy.Rational(a.numerator, a.denominator)))
    assert abs(oracle.to_sympy(v).evalf(50) - expected.evalf(50)) < sympy.Float("1e-45")


def test_values_that_do_not_exist_or_are_not_special() -> None:
    for e in (
        Apply("tan", (frac(PI, Int(2)),)),
        Apply("csc", (PI,)),
        Apply("sin", (frac(PI, Int(5)),)),
        Apply("sin", (x,)),
        Apply("arcsin", (Int(2),)),
        Apply("ln", (Int(2),)),
        Apply("log", (x, Int(8))),
        Pow(E, Apply("ln", (x,))),  # e^{ln x} = x needs x > 0
        Apply("EllipticE", (Int(0),)),  # complete: E(0) = π/2
        Apply("EllipticPi", (Int(0), Int(2))),  # complete
        Apply("EllipticF", (x, Int(0))),
    ):
        assert _value(e) is None, str(e)


@pytest.mark.parametrize(
    "latex",
    [
        r"\frac{7+2\sqrt{2}}{4\sqrt{2}}",
        r"\frac{55+16\cdot 2^{\frac{3}{2}}}{24\cdot 2^{\frac{3}{2}}}",
        r"\frac{1}{3}-2^{-\frac{1}{2}}",
        r"\left(\frac{2}{3}\right)^{\frac{5}{2}}+1",
        r"-\frac{1}{2}-\frac{\sqrt{3}}{4}",
        r"8^{-\frac{3}{2}}",
        r"(1+\sqrt{5})\frac{1}{1-\sqrt{5}}",
        r"\frac{\sqrt{12}}{6}-\frac{5}{\sqrt{3}}",
        r"\frac{\sqrt{2}}{1+\sqrt{2}}+\sqrt{2}",
    ],
)
def test_a_number_with_one_root_as_one_fraction(latex: str) -> None:
    e = parse_latex(latex).expr
    found = one_root(e)
    assert found is not None
    assert sympy.radsimp(oracle.to_sympy(found) - oracle.to_sympy(e)).equals(0)
    top = found.arg if isinstance(found, Neg) else found
    if isinstance(top, Frac):  # a whole number below, without a factor in common
        assert isinstance(top.den, Int)
        assert sympy.fraction(sympy.together(oracle.to_sympy(top)))[1] == top.den.value
        assert not isinstance(top.num, Frac)


@pytest.mark.parametrize("latex", [r"\sqrt{2}+\sqrt{3}", r"\sqrt{2}x", r"\cos 1", r"\pi"])
def test_other_numbers_have_no_such_form(latex: str) -> None:
    assert one_root(parse_latex(latex).expr) is None


def test_surds_and_pi_multiples() -> None:
    assert surd_of(frac(Int(1), sqrt(Int(3)))) == (Fraction(1, 3), 3)
    assert surd_of(mul(Int(2), sqrt(Int(8)))) == (Fraction(4), 2)
    assert surd_of(sqrt(x)) is None and surd_of(PI) is None
    assert pi_multiple(mul(Int(2), frac(PI, Int(4)))) == Fraction(1, 2)
    assert pi_multiple(add(PI, x)) is None and pi_multiple(Int(3)) is None
    for s in [(Fraction(-1, 2), 1), (Fraction(3, 2), 2), (Fraction(1), 3), (Fraction(-2, 3), 6)]:
        assert surd_of(surd_expr(s)) == s


def test_evaluate_works_out_a_value_with_verified_steps() -> None:
    # cos(2·π/4) and sec²(π/3)
    for e in (
        Apply("cos", (mul(Int(2), frac(PI, Int(4))),)),
        Pow(Apply("sec", (frac(PI, Int(3)),)), Int(2)),
        add(Apply("ln", (E,)), Int(1)),
    ):
        d = verify_derivation(next(evaluate.run(e, Context())), oracle.symbolic_equal)
        assert d.result.free_symbols() == ()
        assert _value(d.result) is None
        assert worst_status(d.steps) != VStatus.FAILED
        assert oracle.symbolic_equal(e, d.result)


def test_substitute_replaces_free_occurrences_only() -> None:
    e = add(power(x, 2), deriv(power(x, 3), x), At(power(x, 2), x, y))
    out = substitute(e, {x: Int(2), y: Int(5)})
    assert out == add(power(Int(2), 2), deriv(power(x, 3), x), At(power(x, 2), x, Int(5)))
    assert substitute(e, {}) is e
    assert substitute(Root(x, Int(3)), {Root(x, Int(3)): y}) == y


@pytest.mark.parametrize("v", [Fraction(12, 5), Fraction(1), Fraction(1, 1024), Fraction(98, 45)])
def test_prime_exponents(v: Fraction) -> None:
    found = prime_exponents(v)
    assert found is not None
    product = Fraction(1)
    for p, e in found.items():
        product *= Fraction(p) ** e
    assert product == v  # the defining property, checked exactly
    assert list(found) == sorted(found) and all(found.values())


@pytest.mark.parametrize(
    ("a", "b"),
    [(4, 2), (Fraction(1, 8), 4), (27, 9), (6, 2), (2, 1), (Fraction(4, 9), Fraction(8, 27))],
)
def test_log_ratio(a: Fraction | int, b: Fraction | int) -> None:
    a, b = Fraction(a), Fraction(b)
    r = log_ratio(a, b)
    if r is None:
        # no rational r: then a^q = b^p fails for every small p, q
        assert all(a**q != b**p for p in range(-6, 7) for q in range(1, 7) if b != 1)
        return
    # a = b^r, checked exactly as a^q = b^p for r = p/q
    assert a**r.denominator == b**r.numerator


# -- the sign of a number inside an absolute value -----------------------------------
ONE, TWO, THREE = Int(1), Int(2), Int(3)


@pytest.mark.parametrize(
    "inside",
    [
        E,  # \ln|e| from \int_1^e \frac{1}{x}\,dx
        add(sqrt(TWO), ONE),
        add(ONE, E),
        add(TWO, Neg(sqrt(THREE))),
        add(sqrt(TWO), Neg(ONE)),
        add(ONE, Neg(sqrt(TWO))),
        add(frac(ONE, TWO), Neg(frac(sqrt(THREE), TWO))),
        Neg(mul(TWO, E)),
        Pow(E, TWO),
        add(Int(-7), mul(Int(5), sqrt(TWO))),  # 5√2 ≈ 7.07: positive
        add(Int(7), mul(Int(-5), sqrt(TWO))),
    ],
    ids=str,
)
def test_an_absolute_value_of_a_number_of_known_sign_agrees_with_sympy(inside: Expr) -> None:
    e = Apply("abs", (inside,))
    v = _value(e)
    assert v is not None
    assert not any(isinstance(n, Apply) and n.fn == "abs" for _, n in v.walk())
    assert oracle.symbolic_equal(e, v)


def test_an_absolute_value_is_kept_when_the_sign_is_not_shown() -> None:
    for inside in (
        add(ONE, Neg(E)),  # needs e > 1: not an exact argument here
        add(PI, Neg(THREE)),
        add(sqrt(TWO), sqrt(THREE), Int(-4)),  # two different roots
        add(x, ONE),
    ):
        assert _value(Apply("abs", (inside,))) is None, str(inside)


def test_logarithms_of_absolute_values_work_out() -> None:
    for e, expected in (
        (Apply("ln", (Apply("abs", (E,)),)), ONE),
        (Apply("ln", (Apply("abs", (Pow(E, TWO),)),)), TWO),
    ):
        d = verify_derivation(next(evaluate.run(e, Context())), oracle.symbolic_equal)
        assert worst_status(d.steps) in (VStatus.PASSED, VStatus.NUMERIC)
        assert d.result == expected
        assert oracle.symbolic_equal(e, expected)
