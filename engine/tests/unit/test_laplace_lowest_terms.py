r"""Coefficients with ``\pi`` as one fraction in lowest terms, against SymPy's ``cancel``."""

from __future__ import annotations

import random

import mpmath
import pytest
import sympy

from incal.ir.nodes import Expr, Frac, Neg
from incal.oracle.sympy_adapter import to_sympy
from incal.parse import parse_latex
from incal.present.latex import to_latex
from incal.solvers.laplace.lowest_terms import one_fraction

PLACES = {"a": sympy.Rational(13, 7), "b": sympy.Rational(-5, 3)}


def expression(latex: str) -> Expr:
    return parse_latex(latex).expr


def value(e: Expr) -> mpmath.mpf:
    found = to_sympy(e)
    found = found.subs({s: PLACES[s.name] for s in found.free_symbols})
    with mpmath.workdps(40):
        return mpmath.mpf(str(sympy.N(found, 35)))


def part(r: random.Random, letters: tuple[str, ...], depth: int) -> str:
    if not depth:
        return r.choice([*letters, r"\pi", r"\pi^2", "2", "3", "5", r"\frac{1}{2}"])
    a, b, c = (part(r, letters, depth - 1) for _ in range(3))
    shape = r.choice([0, 1, 2, 3])
    if shape == 0:
        return rf"\left({a}+{b}\right)\left({c}-7\right)"
    if shape == 1:
        return rf"\frac{{{a}}}{{\left({b}\right)^2+1}}"
    if shape == 2:
        return rf"\left({a}-{b}\cdot {c}\right)"
    return rf"\left({a}\right)^2"


@pytest.mark.parametrize("letters", [(), ("a",), (r"\sqrt{2}",), (r"\sqrt{\frac{3}{4}}", "b")])
@pytest.mark.parametrize("seed", range(12))
def test_the_same_number_in_lowest_terms(seed: int, letters: tuple[str, ...]) -> None:
    r = random.Random(f"{seed} {letters}")
    latex = r"\pi+" + "+".join(part(r, letters, 2) for _ in range(2))
    e = expression(latex)
    found = one_fraction(e)
    assert found is not None
    a, b = value(e), value(found)
    assert abs(a - b) <= 1e-25 * (1 + abs(a)), latex
    if not any("sqrt" in x for x in letters):
        # no common divisor is left: the same degree of the denominator as SymPy's
        x = sympy.Symbol("x")
        wanted = sympy.denom(sympy.cancel(to_sympy(e).subs(sympy.pi, x)))
        front = found.arg if isinstance(found, Neg) else found
        below = to_sympy(front.den) if isinstance(front, Frac) else sympy.Integer(1)
        below = below.subs(sympy.pi, x)
        assert sympy.degree(below, x) == sympy.degree(wanted, x), latex


@pytest.mark.parametrize(
    "latex",
    [
        r"\pi+\sqrt{2}+\sqrt{3}",  # two roots
        r"\pi+\sqrt{\pi}",
        r"\pi+\sqrt{a}",
        r"\pi+e^{2}",
        r"\pi+\ln 2",
        r"\pi^{a}",
        r"\pi^{\frac{1}{3}}",
        r"\frac{\pi}{\sqrt{8}-2\sqrt{2}}",  # not a number
        r"\pi+\sqrt{123456789012345678901}",
        r"(1+\pi)^{50}",
    ],
)
def test_other_kinds_are_left_alone(latex: str) -> None:
    assert one_fraction(expression(latex)) is None


@pytest.mark.parametrize(
    "latex",
    [r"\frac{\pi^2-4}{\pi-2}", r"\frac{1}{1+\frac{1}{\pi}}-\frac{\pi}{\pi+1}", r"\pi-\pi"],
)
def test_short_ones(latex: str) -> None:
    e = expression(latex)
    found = one_fraction(e)
    assert found is not None
    assert "frac" not in to_latex(found)
    assert abs(value(found) - value(e)) < 1e-25
