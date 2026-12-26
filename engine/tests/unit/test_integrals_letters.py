r"""``\int \frac{dx}{ax^2 + bx + c}`` and roots of ``x^2 \pm c`` with letters (docs/06 §2).

The expected values are mpmath's: the letters become numbers for which the conditions of the
answer hold, and ``F(b) - F(a)`` is compared with a quadrature of the integrand."""

from __future__ import annotations

import random
from typing import Any

import pytest
import sympy
from by_numbers import NEAR, At, change, numbers, problem, quadrature, statuses, with_numbers

from incal.ir.nodes import Integral
from incal.parse import parse_latex
from incal.pipeline import solve

CASES = [
    (r"\int \frac{1}{x^2+bx+c}dx", "b=1 c=2", ["4c - b^{2} > 0"]),
    (r"\int \frac{1}{ax^2+bx+c}dx", "a=3 b=-1 c=2", [r"a \neq 0", "4ac - b^{2} > 0"]),
    (r"\int \frac{1}{ax^2-bx+c}dx", "a=3 b=-1 c=2", [r"a \neq 0", "4ac - b^{2} > 0"]),
    (r"\int \frac{1}{x^2+2ax+b}dx", "a=-1 b=5", ["b - a^{2} > 0"]),
    (r"\int \frac{1}{x^2+x+a}dx", "a=2", ["4a - 1 > 0"]),
    (r"\int \frac{1}{y^2+2y+c}dy", "c=4", ["c - 1 > 0"]),
    (r"\int \frac{x}{x^2+2ax+b}dx", "a=-1 b=5", ["b - a^{2} > 0"]),
    (r"\int \frac{1}{x^2-(a+b)x+ab}dx", "a=-3 b=-1", [r"a - b \neq 0"]),
    (r"\int \frac{1}{x^2+2ax-3a^2}dx", "a=-2", [r"a \neq 0"]),
    (r"\int \frac{1}{x^2+2ax+a^2}dx", "a=3", []),
    (r"\int \frac{1}{x^2+ax+a^2}dx", "a=-3", [r"a \neq 0"]),
    (r"\int \frac{1}{x^2-2ax+a^2+b^2}dx", "a=-3 b=-2", [r"b \neq 0"]),
    (r"\int \frac{1}{x^2+a^2+b^2}dx", "a=-3 b=-2", ["a^{2} + b^{2} > 0"]),
    (r"\int \frac{1}{x^2+1+a^2}dx", "a=-3", []),
    (r"\int \frac{1}{x^2-1-a^2}dx", "a=-3", []),
    (r"\int \frac{1}{\sqrt{a+b-x^2}}dx", "a=-3 b=5", ["a + b > 0"]),
    (r"\int \frac{1}{\sqrt{x^2+a^2+b^2}}dx", "a=-3 b=5", []),
    (r"\int \frac{1}{\sqrt{3a^2-x^2}}dx", "a=-3", [r"a \neq 0"]),
    (r"\int \frac{1}{4x^2+9a^2}dx", "a=-3", [r"a \neq 0"]),
    (r"\int \frac{1}{2x^2+4a}dx", "a=3", ["a > 0"]),
    (r"\int \frac{1}{x^2-8a}dx", "a=3", ["a > 0"]),
]


def _gap(d: dict[str, Any], latex: str, at: At, ends: tuple[Any, Any]) -> Any:
    goal = problem(latex)
    assert isinstance(goal, Integral)
    expected = quadrature(with_numbers(goal.expr, at), list(ends))
    return abs(change(d["answer"]["latex"], at, ends) - expected)


@pytest.mark.parametrize(("latex", "values", "stated"), CASES)
def test_the_answer(latex: str, values: str, stated: list[str]) -> None:
    d = solve(latex)
    assert d["status"] == "full_steps"
    assert set(statuses(d["steps"])) <= {"passed", "numeric"}
    assert [c["latex"] for c in d["conditions"]] == stated
    assert _gap(d, latex, numbers(values), (0, 1)) < NEAR


def test_the_steps_complete_the_square() -> None:
    d = solve(r"\int \frac{1}{ax^2+bx+c}dx")
    first = d["steps"][0]
    assert first["rule_id"] == "int.complete_square"
    assert "4a(ax^{2} + bx + c) = (2ax + b)^{2}" in first["explanation"]


@pytest.mark.parametrize(
    "latex",
    [
        r"\int \frac{1}{(x-a)(x-b)}dx",
        r"\int \frac{1}{x(1-\frac{x}{K})}dx",
        r"\int \frac{1}{x^2+2ax}dx",
    ],
)
def test_a_product_keeps_its_factors(latex: str) -> None:
    """Partial fractions do better than a square there."""
    d = solve(latex)
    assert "int.complete_square" not in [s["rule_id"] for s in d["steps"]]
    at = {"a": sympy.Integer(-5), "b": sympy.Integer(-2), "K": sympy.Integer(7)}
    assert _gap(d, latex, at, (1, 2)) < NEAR


def _holds(d: dict[str, Any], at: At) -> bool:
    stated = (parse_latex(c["latex"]).expr for c in d["conditions"])
    return all(bool(with_numbers(c, at)) for c in stated)


@pytest.mark.parametrize("seed", range(4))
def test_random_quadratics(seed: int) -> None:
    """Random coefficients with letters: the answer is right for numbers for which its
    conditions hold, and numbers that satisfy a condition of the question are found."""
    rng = random.Random(seed)
    coefficients = ["a", "-a", "2a", "b", "-3b", "a^2", "ab", "1", "2", "-3", "4a^2", "b^2"]
    compared = 0
    for _ in range(9):
        a, b, c = (rng.choice(coefficients) for _ in range(3))
        extra = rng.choice(["", ",\\ a>0", ",\\ a<0,\\ b>0", ",\\ b<0"])
        latex = rf"\int \frac{{{rng.choice(['1', '3', 'a'])}}}{{({a})x^2+({b})x+({c})}}dx{extra}"
        d = solve(latex)
        if d["answer"] is None:
            assert d["status"] == "unsolved"
            continue
        for _ in range(40):
            at = {s: sympy.Rational(rng.randint(-40, 40), 8) for s in "ab"}
            signs = {",\\ a>0": at["a"] > 0, ",\\ b<0": at["b"] < 0}
            if not signs.get(extra, extra == "" or (at["a"] < 0 < at["b"])):
                continue
            goal = problem(latex)
            assert isinstance(goal, Integral)
            f = with_numbers(goal.expr, at)
            x = sympy.Symbol("x", real=True)
            below = sympy.denom(sympy.together(f)).subs({s: x for s in f.free_symbols})
            if not _holds(d, at) or sympy.Poly(below, x).count_roots(0, 1) or f == 0:
                continue
            compared += 1
            assert _gap(d, latex, at, (0, 1)) < NEAR, (latex, at)
            break
    assert compared >= 5
