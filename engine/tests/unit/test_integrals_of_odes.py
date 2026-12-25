r"""Integrals that textbook differential equations need: `\int |x|^r dx`, `\int \cot x dx`, two
roots under one, `\frac{1}{(x^2 - 2)^2}`, `\frac{1}{x^4 - a^4}`.

SymPy is the oracle: it takes the derivative of the answer, and that has to be the
integrand at places on both sides of 0."""

from __future__ import annotations

from collections.abc import Iterator

import pytest
import sympy

from incal.core.rules import Context
from incal.core.steps import Derivation, Step
from incal.ir.nodes import Expr, Integral, Sym
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.solvers.integral import integrate

x = Sym("x")
PLACES = [sympy.Rational(p, 97) for p in (-703, -218, -61, -13, 11, 54, 89, 230, 611)]

RULES = [
    (r"|x|", "int.table"),
    (r"\sqrt{|x|}", "int.table"),
    (r"x|x|", "int.table"),
    (r"|x|^3", "int.table"),
    (r"\frac{1}{\sqrt{|x|}}", "int.table"),
    (r"\frac{x^3}{|x|}", "int.table"),
    (r"|2x+1|", "int.table_linear"),
    (r"\frac{1}{\tan x}", "int.table"),
    (r"\frac{1}{\sqrt{x+1}\sqrt{x-1}}", "int.one_root"),
    (r"\frac{\sqrt{x+1}}{\sqrt{x-1}}", "int.one_root"),
    (r"\frac{x}{\sqrt{x+2}\sqrt{1-x}}", "int.one_root"),
    (r"\sqrt{\frac{x}{1-x}}", "int.one_root"),
    (r"\sqrt{\frac{1-x}{1+x}}", "int.one_root"),
    (r"x\sqrt{\frac{1+x}{1-x}}", "int.one_root"),
    (r"\left(\frac{1-x}{x+1}\right)^{-\frac{1}{2}}", "int.one_root"),
    (r"\frac{1}{(x^2-2)^2}", "int.reduction_quadratic"),
    (r"\frac{x+1}{(x^2-3)^2}", "int.reduction_quadratic"),
    (r"\frac{1}{x^4-a^4}", "int.fourth_powers"),
    (r"\frac{3k}{a^4-x^4}", "int.fourth_powers"),
]


def _walk(steps: tuple[Step, ...]) -> Iterator[Step]:
    for s in steps:
        yield s
        yield from _walk(s.children)


def _solved(integrand: str) -> tuple[Expr, Derivation]:
    f = parse_latex(integrand).expr
    d = integrate(Integral(f, x), Context(variable=x))
    assert d is not None, integrand
    return f, d


def _is_imaginary(p: sympy.Pow, x: sympy.Symbol, at: sympy.Rational) -> bool:
    return not p.exp.is_integer and bool(p.base.subs(x, at) < 0)


@pytest.mark.parametrize(("integrand", "rule"), RULES)
def test_the_derivative_is_the_integrand(integrand: str, rule: str) -> None:
    f, d = _solved(integrand)
    assert rule in {s.rule_id for s in _walk(d.steps)}
    values = {"a": sympy.Rational(7, 5), "k": sympy.Rational(3, 4)}
    real = sympy.Symbol("x", real=True)  # d|x|/dx is sign(x) for a real x only

    def said(e: Expr) -> sympy.Expr:
        out = to_sympy(e)
        names = {v: values.get(v.name, real) for v in out.free_symbols}
        return out.xreplace(names)

    answer, wanted = sympy.diff(said(d.result), real), said(f)
    checked = 0
    for at in PLACES:
        if any(_is_imaginary(p, real, at) for p in wanted.atoms(sympy.Pow)):
            continue  # SymPy multiplies two imaginary roots to a real number
        a, b = (sympy.N(e.subs(real, at).doit(), 25) for e in (answer, wanted))
        assert abs(a - b) < sympy.Float(10) ** -18 * (1 + abs(b)), at
        checked += 1
    assert checked >= 2


@pytest.mark.parametrize(
    ("integrand", "conditions"),
    [
        # the root of the product has values for x < -1 as well
        (r"\frac{1}{\sqrt{x+1}\sqrt{x-1}}", ["x > 1"]),
        (r"\frac{1}{\sqrt{-x-1}\sqrt{1-x}}", ["x < -1"]),
        (r"\sqrt{\frac{x}{1-x}}", []),
        (r"\frac{1}{x^4-a^4}", [r"a \neq 0"]),
    ],
)
def test_what_has_to_be_said(integrand: str, conditions: list[str]) -> None:
    document = solve(rf"\int {integrand}\,dx")
    assert document["status"] == "full_steps"
    assert [c["latex"] for c in document["conditions"]] == conditions


def test_a_quotient_that_can_have_two_negative_terms_keeps_its_root() -> None:
    r"""`\sqrt{\frac{x-1}{x+1}}` has values for x < -1, where `\sqrt{x-1}` has none."""
    _, d = _solved(r"\sqrt{\frac{x-1}{x+1}}")
    assert "int.one_root" not in {s.rule_id for s in _walk(d.steps)}
