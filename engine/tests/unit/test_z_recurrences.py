r"""Recurrences solved with the Z transform (work package P5.16): the printed formula against
the elements worked out one after the other.

Every recurrence is written a second time as a Python function, so that a wrong reading of the
LaTeX is seen as well, and SymPy evaluates the formula, not our evaluator."""

from __future__ import annotations

import importlib.util
import sys
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any

import mpmath
import pytest
import sympy

from incal.pipeline import solve

HOME = Path(__file__).parent.parent
F = Fraction
A, B = F(3, 7), F(5, 4)
LETTERS = {"a": "3/7", "b": "5/4"}
Rule = Callable[[Any, Any, int], Any]
"""``y[n]`` from the elements before it, the input ``x`` and ``n``"""


def _tool() -> Any:
    name = "z_transform_references"
    spec = importlib.util.spec_from_file_location(name, HOME.parent / "tools" / f"{name}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


tool = _tool()


@dataclass(frozen=True)
class Row:
    latex: str
    given: dict[int, Any]
    rule: Rule
    task: str = "auto"
    start: int = 0
    """The formula holds from here on."""
    inputs: bool = field(default=False)
    """``x[n]`` stays in the answer."""


Z = "z_transform"
REST = {-1: 0, -2: 0, -3: 0}


def u(n: int) -> int:
    return int(n >= 0)


def d(n: int) -> int:
    return int(n == 0)


def x(n: int) -> F:
    """The input that is put in the place of ``x[n]``: ``(\\frac13)^n + n`` from 0 on"""
    return F(1, 3) ** n + n if n >= 0 else F(0)


H = F(1, 2)

GIVEN: list[Row] = [
    Row(
        r"y[n+2]-3y[n+1]+2y[n]=0, y[0]=1, y[1]=2",
        {0: 1, 1: 2},
        lambda y, x, n: 3 * y(n - 1) - 2 * y(n - 2),
        Z,
    ),
    Row(r"y[n]-\frac12y[n-1]=u[n], y[-1]=0", {-1: 0}, lambda y, x, n: H * y(n - 1) + u(n)),
    Row(r"y_{n+2}-y_n=2^n, y_0=0,y_1=1", {0: 0, 1: 1}, lambda y, x, n: y(n - 2) + 2 ** (n - 2), Z),
    Row(r"a_{n+1}=2a_n, a_1=1", {1: 1}, lambda y, x, n: 2 * y(n - 1), Z, 1),
    Row(r"y(n+1)-2y(n)=2^n, y(0)=0", {0: 0}, lambda y, x, n: 2 * y(n - 1) + 2 ** (n - 1), Z),
    Row(r"y(n+1)-2y(n)=\delta(n), y(0)=0", {0: 0}, lambda y, x, n: 2 * y(n - 1) + d(n - 1), Z),
    Row(r"y[n+1]-y[n]=u[n-2], y[0]=0", {0: 0}, lambda y, x, n: y(n - 1) + u(n - 3)),
    Row(
        r"y[n]-\frac56y[n-1]+\frac16y[n-2]=u[n], y[-1]=1, y[-2]=0",
        {-1: 1, -2: 0},
        lambda y, x, n: F(5, 6) * y(n - 1) - F(1, 6) * y(n - 2) + u(n),
    ),
    Row(
        r"y[n]-\frac56y[n-1]+\frac16y[n-2]=u[n]-u[n-3], y[-1]=1, y[-2]=0",
        {-1: 1, -2: 0},
        lambda y, x, n: F(5, 6) * y(n - 1) - F(1, 6) * y(n - 2) + u(n) - u(n - 3),
    ),
    Row(r"y[n]-\frac12y[n-1]=0, y[0]=3", {0: 3}, lambda y, x, n: H * y(n - 1), Z),
    Row(r"F_{n+2}=F_{n+1}+F_n, F_0=0, F_1=1", {0: 0, 1: 1}, lambda y, x, n: y(n - 1) + y(n - 2), Z),
    Row(r"y[n]-ay[n-1]=u[n], y[-1]=0", {-1: 0}, lambda y, x, n: A * y(n - 1) + 1, Z),
    Row(r"y[n]-ay[n-1]=0, y[-1]=b", {-1: B}, lambda y, x, n: A * y(n - 1), Z),
    Row(
        r"y[n]-ay[n-1]=b^nu[n], y[-1]=0, a\ne b",
        {-1: 0},
        lambda y, x, n: A * y(n - 1) + B**n,
        Z,
    ),
    Row(r"y[n]-\frac12y[n-1]=u[n], y[-1]=a", {-1: A}, lambda y, x, n: H * y(n - 1) + 1, Z),
    Row(r"y[n+2]+4y[n]=0, y[0]=1, y[1]=0", {0: 1, 1: 0}, lambda y, x, n: -4 * y(n - 2), Z),
    Row(r"y[n+1]-y[n]=n, y[0]=0", {0: 0}, lambda y, x, n: y(n - 1) + n - 1, Z),
    Row(r"y[n+1]-y[n]=n^2, y[0]=1", {0: 1}, lambda y, x, n: y(n - 1) + (n - 1) ** 2, Z),
    Row(
        r"y[n+2]-4y[n+1]+4y[n]=2^n, y[0]=0, y[1]=1",
        {0: 0, 1: 1},
        lambda y, x, n: 4 * y(n - 1) - 4 * y(n - 2) + 2 ** (n - 2),
        Z,
    ),
    Row(r"y[n+2]-y[n]=0, y[0]=1, y[5]=3", {0: 1, 1: 3}, lambda y, x, n: y(n - 2), Z),
    Row(r"y[n+1]-3y[n]=5, y[0]=2, y[1]=11", {0: 2}, lambda y, x, n: 3 * y(n - 1) + 5, Z),
    Row(
        r"y[n]-3y[n-1]+2y[n-2]=\delta[n-1], y[-1]=0, y[-2]=0",
        REST,
        lambda y, x, n: 3 * y(n - 1) - 2 * y(n - 2) + d(n - 1),
    ),
    Row(
        r"y[n]-y[n-1]-y[n-2]=0, y[-1]=1, y[-2]=0",
        {-1: 1, -2: 0},
        lambda y, x, n: y(n - 1) + y(n - 2),
        Z,
    ),
    Row(r"y[n]-2y[n-1]=3^nu[n], y[0]=1", {0: 1}, lambda y, x, n: 2 * y(n - 1) + 3**n),
    Row(
        r"y[n+3]-6y[n+2]+11y[n+1]-6y[n]=0, y[0]=0,y[1]=1,y[2]=5",
        {0: 0, 1: 1, 2: 5},
        lambda y, x, n: 6 * y(n - 1) - 11 * y(n - 2) + 6 * y(n - 3),
        Z,
    ),
    Row(r"a_n=3a_{n-1}+2, a_0=1", {0: 1}, lambda y, x, n: 3 * y(n - 1) + 2, Z),
    Row(
        r"a_n=5a_{n-1}-6a_{n-2}, a_0=1, a_1=4",
        {0: 1, 1: 4},
        lambda y, x, n: 5 * y(n - 1) - 6 * y(n - 2),
        Z,
    ),
    Row(
        r"y[n+2]-2y[n+1]+2y[n]=0, y[0]=0, y[1]=1",
        {0: 0, 1: 1},
        lambda y, x, n: 2 * y(n - 1) - 2 * y(n - 2),
        Z,
    ),
    Row(
        r"y[n+2]-6y[n+1]+9y[n]=0, y[0]=1, y[1]=9",
        {0: 1, 1: 9},
        lambda y, x, n: 6 * y(n - 1) - 9 * y(n - 2),
        Z,
    ),
    Row(
        r"y[n+1]-y[n]=\cos\frac{n\pi}{2}, y[0]=0",
        {0: 0},
        lambda y, x, n: y(n - 1) + [1, 0, -1, 0][(n - 1) % 4],
        Z,
    ),
    Row(
        r"y[n+1]+2y[n]=n(-2)^n, y[0]=0",
        {0: 0},
        lambda y, x, n: -2 * y(n - 1) + (n - 1) * (-2) ** (n - 1),
        Z,
    ),
]

AT_REST: list[Row] = [
    Row(r"y[n]-\frac12 y[n-1]=\delta[n]", REST, lambda y, x, n: H * y(n - 1) + d(n), "solve"),
    Row(r"y[n]-\frac12y[n-1]=u[n]-u[n-4]", REST, lambda y, x, n: H * y(n - 1) + u(n) - u(n - 4)),
    Row(
        r"y[n]-\frac56y[n-1]+\frac16y[n-2]=\delta[n]-\delta[n-1]",
        REST,
        lambda y, x, n: F(5, 6) * y(n - 1) - F(1, 6) * y(n - 2) + d(n) - d(n - 1),
    ),
    Row(r"y[n]+y[n-2]=\delta[n]", REST, lambda y, x, n: -y(n - 2) + d(n)),
    Row(r"y[n]-ay[n-1]=u[n]", REST, lambda y, x, n: A * y(n - 1) + 1),
    Row(r"y[n]-ay[n-1]=\delta[n]", REST, lambda y, x, n: A * y(n - 1) + d(n)),
    Row(r"y[n]-0.5y[n-1]=(0.25)^n u[n]", REST, lambda y, x, n: H * y(n - 1) + F(1, 4) ** n),
    Row(r"y[n]-\frac12y[n-1]=x[n], x[n]=u[n]", REST, lambda y, x, n: H * y(n - 1) + 1),
    Row(
        r"y[n]-\frac12y[n-1]=x[n], x[n]=u[n]-u[n-4]",
        REST,
        lambda y, x, n: H * y(n - 1) + u(n) - u(n - 4),
    ),
    Row(
        r"y[n]-\frac12y[n-1]=x[n]+x[n-1], x[n]=(\frac13)^nu[n]",
        REST,
        lambda y, x, n: H * y(n - 1) + F(1, 3) ** n + (F(1, 3) ** (n - 1) if n else 0),
    ),
    Row(
        r"y[n]-\frac12y[n-1]=(\frac12)^n(u[n]-u[n-3])",
        REST,
        lambda y, x, n: H * y(n - 1) + H**n * (u(n) - u(n - 3)),
    ),
    Row(
        r"y[n]+\frac14y[n-2]=\cos(\frac{n\pi}{2})u[n]",
        REST,
        lambda y, x, n: -F(1, 4) * y(n - 2) + [1, 0, -1, 0][n % 4],
    ),
]

WITH_AN_INPUT: list[Row] = [
    Row(r"y[n]-y[n-1]=x[n]", REST, lambda y, x, n: y(n - 1) + x(n)),
    Row(r"y[n]-\frac12y[n-1]=x[n]", REST, lambda y, x, n: H * y(n - 1) + x(n)),
    Row(r"y[n]=x[n]+\frac12 y[n-1]", REST, lambda y, x, n: H * y(n - 1) + x(n)),
    Row(r"y[n]=0.8y[n-1]+x[n]", REST, lambda y, x, n: F(4, 5) * y(n - 1) + x(n)),
    Row(r"y[n]=\frac12y[n-1]+x[n]-x[n-1]", REST, lambda y, x, n: H * y(n - 1) + x(n) - x(n - 1)),
    Row(r"y[n]=\frac12y[n-1]+x[n-1]", REST, lambda y, x, n: H * y(n - 1) + x(n - 1)),
    Row(r"y[n]-y[n-1]=x[n], y[-1]=2", {-1: 2}, lambda y, x, n: y(n - 1) + x(n)),
]


def statuses(steps: list[dict[str, Any]]) -> Iterator[str]:
    for step in steps:
        yield step["verification"]["status"]
        yield from statuses(step["children"])


def elements(row: Row, last: int) -> dict[int, Any]:
    found = dict(row.given)
    for n in range(max(found) + 1, last + 1):
        found[n] = row.rule(found.__getitem__, x, n)
    return found


def check(row: Row, note: str | None) -> None:
    document: Any = solve(row.latex, row.task)
    assert document["status"] == "full_steps", document["error"]
    assert set(statuses(document["steps"])) <= {"passed", "numeric"}
    name, answer = document["answer"]["latex"].split(" = ", 1)
    assert name in {"y[n]", "y_{n}", "a_{n}", "F_{n}"}
    said = document["answer"].get("note")
    assert (said or "").startswith(note or "") and bool(said) == bool(note), said
    letters = {"letters": LETTERS, "with": {"x": (r"\left(\frac13\right)^n+n", "z")}}
    with mpmath.workdps(tool.DIGITS):
        f = tool.numbered(tool.read(answer), letters, tool.read)
        element = tool.members(f, sympy.Symbol("n", integer=True))
        for n, value in elements(row, row.start + 12).items():
            if n >= row.start:
                want = mpmath.mpf(F(value).numerator) / F(value).denominator
                assert tool.close(element(n), want), (n, element(n), want)
    claims = [c["latex"] for c in document["conditions"]]
    assert rf"n \ge {row.start}" in claims, claims


@pytest.mark.parametrize("row", GIVEN, ids=lambda r: r.latex)
def test_the_formula_has_the_elements_of_the_recurrence(row: Row) -> None:
    check(row, None)


@pytest.mark.parametrize("row", AT_REST, ids=lambda r: r.latex)
def test_without_first_values_the_system_is_at_rest(row: Row) -> None:
    check(row, r"No first values are given. So we take \(y[n] = 0\)")


@pytest.mark.parametrize("row", WITH_AN_INPUT, ids=lambda r: r.latex)
def test_an_input_without_a_formula_stays_in_the_answer(row: Row) -> None:
    given = max(row.given.values()) != 0
    check(row, None if given else r"No first values are given. So we take \(x[n] = 0\) and")


@pytest.mark.parametrize(
    ("latex", "part"),
    [
        (r"y[n+1]-3y[n]=5, y[0]=2, y[1]=10", "do not fit the recurrence"),
        (r"y[n+1]=ny[n], y[0]=1", "linear equations with constant coefficients"),
        (r"y[n+1]=y[n]^2, y[0]=1", "linear equations only"),
        (r"x[n+1]=x[n]+y[n], y[n+1]=x[n], x[0]=1, y[0]=0", "one equation with one unknown"),
        (r"y[n+2]-y[n]=0, y[0]=1, y[4]=3", "do not fix exactly one solution"),
        (r"y[n+1]-y[n]=2^{n^2}, y[0]=0", "do not find a formula for this transform"),
    ],
)
def test_what_the_method_cannot_do_is_said(latex: str, part: str) -> None:
    document: Any = solve(latex, "z_transform")
    assert document["status"] == "unsolved"
    assert document["answer"] is None
    assert part in document["error"], document["error"]


@pytest.mark.parametrize(
    ("latex", "answer"),
    [
        (r"y[n]-\frac12y[n-1]=0", r"y[n] = C\left(\frac{1}{2}\right)^{n}"),
        (r"y[n+2]-5y[n+1]+6y[n]=0", None),
    ],
)
def test_free_numbers_stay_when_nothing_fixes_them(latex: str, answer: str | None) -> None:
    document: Any = solve(latex, "z_transform")
    assert document["status"] == "full_steps"
    assert "C" in document["answer"]["latex"]
    assert answer is None or document["answer"]["latex"] == answer
    assert "any number" in document["answer"]["note"]
