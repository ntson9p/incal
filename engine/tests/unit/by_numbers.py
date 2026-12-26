"""Answers with letters, compared with SymPy and mpmath after the letters got numbers."""

from __future__ import annotations

from typing import Any

import mpmath
import sympy

from incal.ir.nodes import Expr, Tuple
from incal.oracle import to_sympy
from incal.parse import parse_latex

NEAR = mpmath.mpf(10) ** -9

At = dict[str, sympy.Rational]


def numbers(text: str) -> At:
    """``{a: 2, b: 1/3}`` for ``"a=2 b=1/3"``"""
    pairs = (p.split("=") for p in text.split())
    return {name: sympy.Rational(v) for name, v in pairs}


def with_numbers(e: Expr, at: At) -> sympy.Expr:
    value = to_sympy(e)
    return value.subs({s: at[s.name] for s in value.free_symbols if s.name in at})


def problem(latex: str) -> Expr:
    """The problem without the conditions after it."""
    whole = parse_latex(latex).expr
    return whole.items[0] if isinstance(whole, Tuple) else whole


def quadrature(f: sympy.Expr, ends: list[Any]) -> Any:
    """mpmath's value of the integral of ``f``, a function of one letter or a number."""
    if not f.free_symbols:
        return (ends[-1] - ends[0]) * mpmath.mpf(f.evalf(25))
    (x,) = f.free_symbols
    return mpmath.quad(lambda v: mpmath.mpf(f.subs(x, sympy.Float(v, 30)).evalf(25)), ends)


def change(answer: str, at: At, ends: tuple[Any, Any]) -> Any:
    """``F(b) - F(a)`` for an antiderivative with a constant ``C``."""
    f = with_numbers(parse_latex(answer).expr, {**at, "C": sympy.Integer(0)})
    (x,) = f.free_symbols
    low, high = (mpmath.mpf(f.subs(x, sympy.Rational(v)).evalf(25)) for v in ends)
    return high - low


def statuses(steps: list[dict[str, Any]]) -> list[str]:
    return [t for s in steps for t in (s["verification"]["status"], *statuses(s["children"]))]
