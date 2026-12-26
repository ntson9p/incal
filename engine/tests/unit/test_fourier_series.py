r"""Fourier series of a textbook's kind (work package P5.16).

The references are the coefficients ``a_n`` and ``b_n`` for ``n \le 8`` that were found by
quadrature without the engine (``tools/fourier_series_references.py``, stored in
``tests/data/fourier_series.toml``). The printed answer is read again, and its coefficients
are measured with a discrete Fourier transform of its terms: they are the same. The
conditions of the answer leave out exactly the places with another value."""

from __future__ import annotations

import cmath
import tomllib
from collections.abc import Iterator
from functools import cache
from pathlib import Path
from typing import Any

import pytest
import sympy
from sympy.core.function import AppliedUndef

from incal.ir.nodes import And, Eq, Expr, Le, Lt, Ne, Tuple
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve

FILE = Path(__file__).parent.parent / "data" / "fourier_series.toml"
ROWS = tomllib.loads(FILE.read_text())["series"]
CLOSE = 1e-10
TERMS = 12
"""The terms of every sum that are looked at; no wave with ``n \\le 8`` comes later."""
PLACES = 160


def statuses(steps: list[dict[str, Any]]) -> Iterator[str]:
    for step in steps:
        yield step["verification"]["status"]
        yield from statuses(step["children"])


@cache
def solved(number: int) -> dict[str, Any]:
    row = ROWS[number]
    return dict(solve(row["problem"], row.get("task", "fourier_series")))


def numbered(e: Any, row: dict[str, Any]) -> Any:
    letters = {n: sympy.Rational(x) for n, x in row.get("letters", {}).items()}
    return e.subs({s: letters[s.name] for s in e.free_symbols if s.name in letters})


def value(latex: str, row: dict[str, Any]) -> float:
    return float(numbered(to_sympy(parse_latex(latex).expr), row))


def cut(e: Any, values: dict[int, Any]) -> Any:
    """The first terms of every sum, with the coefficients ``c_n``"""
    for s in e.atoms(sympy.Sum):
        ((k, low, high),) = s.limits
        assert high == sympy.oo
        first = -TERMS if low == -sympy.oo else int(low)
        terms = [s.function.subs(k, j) for j in range(first, first + TERMS * 2 + 1)]
        e = e.subs(s, sympy.Add(*terms))
    put = {}
    for c in e.atoms(AppliedUndef):
        (n,) = c.args
        if n not in values:
            general, letter = values["n"]  # type: ignore[index]
            values[n] = general.subs(letter, n)
        put[c] = values[n]
    return e.subs(put)


def coefficients(document: dict[str, Any], row: dict[str, Any]) -> tuple[list[complex], ...]:
    """``a_0, a_1, …`` and ``b_1, b_2, …`` of the printed series"""
    goal = parse_latex(document["answer"]["latex"]).expr
    parts: tuple[Expr, ...] = goal.items if isinstance(goal, Tuple) else (goal,)
    series, *others = [p for p in parts if isinstance(p, Eq)]
    known: dict[Any, Any] = {}
    for other in others:
        lhs, rhs = to_sympy(other.lhs), numbered(to_sympy(other.rhs), row)
        (n,) = lhs.args
        known.update({n: rhs} if n.is_number else {"n": (rhs, n)})
    x = to_sympy(series.lhs).args[0]
    f = sympy.lambdify(x, cut(numbered(to_sympy(series.rhs), row), known), "mpmath")
    low, high = value(row["parts"][0][0], row), value(row["parts"][-1][1], row)
    if row.get("task") in ("fourier_sine_series", "fourier_cosine_series"):
        low = -high
    at = [complex(f(low + (high - low) * j / PLACES)) for j in range(PLACES)]
    cos, sin = [], []
    for n in range(len(row["cos"])):
        turned = [2 * cmath.pi * n * (low / (high - low) + j / PLACES) for j in range(PLACES)]
        cos.append(2 * sum(v * cmath.cos(u) for v, u in zip(at, turned, strict=True)) / PLACES)
        sin.append(2 * sum(v * cmath.sin(u) for v, u in zip(at, turned, strict=True)) / PLACES)
    return cos, sin[1:]


@pytest.mark.parametrize("number", range(len(ROWS)), ids=[r["problem"][:60] for r in ROWS])
def test_the_coefficients_of_the_answer(number: int) -> None:
    row, document = ROWS[number], solved(number)
    assert document["status"] == "full_steps", document
    assert set(statuses(document["steps"])) <= {"passed", "numeric"}
    cos, sin = coefficients(document, row)
    for found, said in ((cos, row["cos"]), (sin, row["sin"])):
        for a, b in zip(found, said, strict=True):
            assert abs(a - float(b)) < CLOSE * max(1.0, abs(float(b)))


def holds(condition: Expr, x: str, at: float, row: dict[str, Any]) -> bool:
    if isinstance(condition, And):
        return all(holds(c, x, at, row) for c in condition.items)
    if not isinstance(condition, (Le, Lt, Ne)):
        return True  # a letter
    sides = [numbered(to_sympy(e), row) for e in (condition.lhs, condition.rhs)]
    a, b = (float(e.subs({s: at for s in e.free_symbols if s.name == x})) for e in sides)
    if isinstance(condition, Ne):
        return abs(a - b) > 1e-9
    return a < b + 1e-9 if isinstance(condition, Le) else a < b - 1e-9


@pytest.mark.parametrize("number", range(len(ROWS)), ids=[r["problem"][:60] for r in ROWS])
def test_where_the_series_is_the_function(number: int) -> None:
    row, document = ROWS[number], solved(number)
    shown = [c["latex"] for c in document["conditions"]]
    said = [parse_latex(c).expr for c in shown if "whole number" not in c]  # words, for a letter
    goal = parse_latex(document["answer"]["latex"]).expr
    first = goal.items[0] if isinstance(goal, Tuple) else goal
    assert isinstance(first, Eq)
    x = to_sympy(first.lhs).args[0].name
    low, high = value(row["parts"][0][0], row), value(row["parts"][-1][1], row)
    jumps = [float(v) for v in row["jumps"][::2]]
    for at in jumps:
        assert not all(holds(c, x, at, row) for c in said), at
    ends = [value(p[1], row) for p in row["parts"]] + [low]
    others = [low + (high - low) * k / 37 for k in range(1, 37)] + ends
    for at in others:
        if all(abs(at - j) > 1e-6 for j in jumps):
            assert all(holds(c, x, at, row) for c in said), at
