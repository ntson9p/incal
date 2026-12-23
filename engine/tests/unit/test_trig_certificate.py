"""The exact certificate of trigonometric identities (incal.verify.trig).

Whether a pair of sides is an identity comes from SymPy (``simplify`` of
the difference, confirmed at seeded random points); exact values at
multiples of π/12 are compared with SymPy's values to 40 digits.
"""

from __future__ import annotations

import random
from fractions import Fraction

import pytest
import sympy

from incal.core.steps import VStatus
from incal.ir.nodes import Claim, Eq, Expr, Ne, Sym
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.verify import trig
from incal.verify.trig import (
    counterexample_check,
    exact_value,
    identity_check,
    rational_forms,
    same_function,
    special,
)

X = Sym("x")
SEED = 20261222

IN_CLASS = [
    (r"\sin^2 x+\cos^2 x", "1"),
    (r"\tan x", r"\frac{\sin x}{\cos x}"),
    (r"\frac{1-\cos 2x}{\sin 2x}", r"\tan x"),
    (r"\sin 3x", r"3\sin x-4\sin^3 x"),
    (r"\tan(x+\frac{\pi}{4})", r"\frac{1+\tan x}{1-\tan x}"),
    (r"\sin(\frac{\pi}{2}-x)", r"\cos x"),
    (r"\tan\frac{x}{2}", r"\frac{1-\cos x}{\sin x}"),
    (r"\sec x-\cos x", r"\sin x\tan x"),
    (r"\cos^4 x-\sin^4 x", r"\cos 2x"),
    (r"\frac{1}{1-\sin x}+\frac{1}{1+\sin x}", r"2\sec^2 x"),
    (r"\cot(\pi-x)", r"-\cot x"),
    (r"\cos^4 x", r"\frac{3+4\cos 2x+\cos 4x}{8}"),
    (r"\frac{\cos x-\cos 3x}{\sin 3x-\sin x}", r"\tan 2x"),
    (r"\sin 2x", r"2\sin x"),
    (r"\cos 2x", r"2\cos x"),
    (r"(\sin x+\cos x)^2", "1"),
    (r"\sec x", r"\frac{1}{\sin x}"),
    (r"\sin^2 x-\cos^2 x", "1"),
    (r"\tan 2x", r"\frac{2\tan x}{1+\tan^2 x}"),
]
OUTSIDE = [
    (r"\sin(x+\frac{\pi}{3})", r"\sin x"),  # coefficients in Q(√3)
    (r"x\sin x", r"\sin x"),  # the variable itself
    (r"\sin x", r"\sqrt{1-\cos^2 x}"),  # a root
    (r"\sin(x^2)", r"\sin x"),  # not a multiple of one angle
]


def _side(latex: str) -> Expr:
    return parse_latex(latex).expr


def _transforms(d: sympy.Expr) -> list[sympy.Expr]:
    expanded = sympy.expand_trig(d)
    return [d, expanded, expanded.rewrite(sympy.sin), expanded.rewrite(sympy.tan)]


def _oracle_identity(lhs: Expr, rhs: Expr) -> bool:
    """SymPy: the difference simplifies to 0 (after one of its trigonometric
    rewrites), and SymPy finds it 0 at random points exactly when it does."""
    d = to_sympy(lhs) - to_sympy(rhs)
    if d == 0:
        return True
    (t,) = d.free_symbols
    zero = any(sympy.simplify(f) == 0 for f in _transforms(d))
    rng = random.Random(SEED)
    values = []
    for _ in range(8):
        v = d.subs(t, sympy.Rational(rng.randint(-3000, 3000), 1000)).evalf(40)
        if v.is_finite:
            values.append(abs(complex(v)))
    assert len(values) >= 6
    assert zero == all(v < 1e-30 for v in values)
    return bool(zero)


@pytest.mark.parametrize(("lhs", "rhs"), IN_CLASS)
def test_the_certificate_agrees_with_sympy(lhs: str, rhs: str) -> None:
    a, b = _side(lhs), _side(rhs)
    holds = _oracle_identity(a, b)
    v = identity_check(a, b, X)
    assert v is not None
    assert v.status is (VStatus.PASSED if holds else VStatus.FAILED)
    assert same_function(a, b, X) is holds
    assert identity_check(b, a, X) == v


@pytest.mark.parametrize(("lhs", "rhs"), OUTSIDE)
def test_outside_the_class_the_certificate_says_nothing(lhs: str, rhs: str) -> None:
    a, b = _side(lhs), _side(rhs)
    assert rational_forms((a, b), X) is None
    assert identity_check(a, b, X) is None
    assert same_function(a, b, X) is None


def test_another_symbol_is_outside_the_class() -> None:
    assert identity_check(_side(r"\sin(x+y)"), _side(r"\sin x"), X) is None


@pytest.mark.parametrize("fn", ["sin", "cos", "tan", "cot", "sec", "csc"])
def test_exact_values_at_twelfths_of_pi(fn: str) -> None:
    f = getattr(sympy, fn)
    for n in range(-24, 25):
        r = Fraction(n, 12)
        reference = f(sympy.pi * sympy.Rational(n, 12))
        try:
            value = special(fn, r)
        except trig._UndefinedError:
            assert reference.has(sympy.zoo) or not reference.is_finite, (fn, n)
            continue
        assert reference.is_finite, (fn, n)
        approx = float(value.a + value.b * 2**0.5 + value.c * 3**0.5 + value.d * 6**0.5)
        assert abs(approx - float(reference.evalf(40))) < 1e-12, (fn, n)
        assert (
            sympy.simplify(
                reference
                - (
                    value.a
                    + value.b * sympy.sqrt(2)
                    + value.c * sympy.sqrt(3)
                    + value.d * sympy.sqrt(6)
                )
            )
            == 0
        ), (fn, n)


@pytest.mark.parametrize(
    ("latex", "r"),
    [
        (r"\sin^2 x+\frac{\sqrt{3}}{2}\cos x", Fraction(1, 6)),
        (r"\frac{1}{\cos x}+\tan 2x", Fraction(1, 12)),
        (r"\sec^2 x-\cot 3x", Fraction(5, 12)),
    ],
)
def test_exact_value_of_an_expression(latex: str, r: Fraction) -> None:
    e = _side(latex)
    value = exact_value(e, X, r)
    assert value is not None
    t = next(iter(to_sympy(e).free_symbols))
    reference = to_sympy(e).subs(t, sympy.pi * sympy.Rational(r.numerator, r.denominator))
    mine = value.a + value.b * sympy.sqrt(2) + value.c * sympy.sqrt(3) + value.d * sympy.sqrt(6)
    assert sympy.simplify(reference - mine) == 0
    assert abs(float(reference.evalf(40)) - float(mine.evalf(40))) < 1e-12


def test_an_undefined_value_is_an_error() -> None:
    with pytest.raises(ValueError):
        exact_value(_side(r"\tan x"), X, Fraction(1, 2))
    with pytest.raises(ValueError):
        exact_value(_side(r"\frac{1}{\sin x}"), X, Fraction(0))


def _claim(at: str, a: str, b: str) -> Expr:
    return Claim("counterexample", (Eq(X, _side(at)), Ne(_side(a), _side(b))))


@pytest.mark.parametrize(
    ("lhs", "rhs", "claim", "status"),
    [
        (r"\sin 2x", r"2\sin x", (r"\frac{\pi}{2}", "0", "2"), VStatus.PASSED),
        (
            r"\sec x",
            r"\frac{1}{\sin x}",
            (r"\frac{\pi}{6}", r"\frac{2\sqrt{3}}{3}", "2"),
            VStatus.PASSED,
        ),
        (
            r"\sin x",
            r"\sqrt{1-\cos^2 x}",
            (r"-\frac{\pi}{6}", r"-\frac{1}{2}", r"\frac{1}{2}"),
            VStatus.PASSED,
        ),
        # a wrong value, equal values, a side undefined at the point
        (r"\sin 2x", r"2\sin x", (r"\frac{\pi}{2}", "0", "3"), VStatus.FAILED),
        (r"\sin 2x", r"2\sin x", ("0", "0", "0"), VStatus.FAILED),
        (r"\tan x", r"1", (r"\frac{\pi}{2}", "0", "1"), VStatus.FAILED),
        # away from the familiar angles: interval arithmetic
        (r"\sin x", "x", ("1", r"\sin 1", "1"), VStatus.NUMERIC),
        (r"\sin x", "x", ("1", "0.8414", "1"), VStatus.FAILED),
    ],
)
def test_counterexamples(lhs: str, rhs: str, claim: tuple[str, str, str], status: VStatus) -> None:
    assert counterexample_check(_claim(*claim), _side(lhs), _side(rhs), X).status is status


def test_a_counterexample_must_name_the_variable() -> None:
    claim = Claim("counterexample", (Eq(Sym("y"), _side("0")), Ne(_side("1"), _side("2"))))
    assert (
        counterexample_check(claim, _side(r"\cos 2x"), _side(r"2\cos x"), X).status
        is VStatus.FAILED
    )
