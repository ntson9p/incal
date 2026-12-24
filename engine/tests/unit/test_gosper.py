r"""Gosper's algorithm: the quotient of two terms, and which sums have no
formula, against SymPy's ``gosper_sum``."""

from __future__ import annotations

from fractions import Fraction

import pytest
import sympy
from sympy.concrete.gosper import gosper_sum

from incal.ir.nodes import Sum
from incal.oracle.sympy_adapter import to_sympy
from incal.parse import parse_latex
from incal.solvers.sums.gosper import exact_ratio, has_no_formula, neighbours


def a_sum(term: str, upper: str = "n") -> Sum:
    s = parse_latex(rf"\sum_{{k=1}}^{{{upper}}} {term}").expr
    assert isinstance(s, Sum)
    return s


def term_of(s: Sum) -> tuple[sympy.Expr, sympy.Symbol]:
    t = to_sympy(s.expr)
    (k,) = t.free_symbols
    return t, k


WITHOUT = [
    r"\frac{2^k}{k}",
    r"\frac{1}{k!}",
    r"\binom{2k}{k}",
    r"k!",
    r"\frac{3^k}{(k+1)(k+4)}",
    r"\frac{k^5}{(k+1)(k+2)(k+9)}\binom{2k}{k}2^{-k}",
    r"\frac{\binom{2k}{k}}{(k^2+k+1)(2k+1)}",
    r"(k^2+1)\binom{3k}{k}",
    r"-\frac{k!}{4^k}",
]
WITH = [
    r"k\cdot k!",
    r"k\cdot 2^k",
    r"(k^2+3k)3^k",
    r"\frac{k}{(k+1)!}",
    r"\frac{1}{4^k}\binom{2k}{k}",
    r"\frac{(k-1)2^k}{k(k+1)}",
    r"(k^2+1)k!",
    r"-k\cdot 5^{-k}",
]


@pytest.mark.parametrize("term", WITHOUT + WITH)
def test_the_quotient_of_two_terms(term: str) -> None:
    s = a_sum(term)
    found = exact_ratio(s.expr, s.var)
    assert found is not None
    t, k = term_of(s)
    for i in range(2, 9):
        above, below = (
            sympy.Add(*(sympy.Rational(c.numerator, c.denominator) * i**j for j, c in enumerate(p)))
            for p in found
        )
        assert sympy.simplify(t.subs(k, i + 1) / t.subs(k, i) - above / below) == 0


@pytest.mark.parametrize("term", WITHOUT)
def test_sums_without_a_formula(term: str) -> None:
    s = a_sum(term)
    t, k = term_of(s)
    assert gosper_sum(t, (k, 1, sympy.Symbol("n"))) is None
    assert has_no_formula(s)
    assert neighbours(s) is None


@pytest.mark.parametrize("term", WITH)
def test_sums_with_a_formula(term: str) -> None:
    s = a_sum(term)
    t, k = term_of(s)
    assert gosper_sum(t, (k, 1, sympy.Symbol("n"))) is not None
    assert not has_no_formula(s)
    assert neighbours(s) is not None


@pytest.mark.parametrize(
    ("term", "upper"),
    [
        (r"\binom{n}{k}", "n"),  # the terms change with n: the row has a sum
        (r"\frac{1}{k!}", "10"),  # numbers are added up
        (r"\frac{1}{k(k+1)}", "n"),  # partial fractions say this
        (r"\sqrt{k}2^k", "n"),
        (r"(k!+2^k)", "n"),
    ],
)
def test_where_nothing_is_said(term: str, upper: str) -> None:
    assert not has_no_formula(a_sum(term, upper))


def test_a_term_with_two_parts() -> None:
    s = a_sum(r"(3\cdot 2^k + k2^{k+1})")
    assert exact_ratio(s.expr, s.var) == ((Fraction(10), Fraction(4)), (Fraction(3), Fraction(2)))
