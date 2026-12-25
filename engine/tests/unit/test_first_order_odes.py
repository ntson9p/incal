r"""Differential equations of the first order, of a textbook's kind (work package P5.10).

The references are solutions that were followed by numbers, without the engine
(``tools/ode_references.py``, stored in ``tests/data/first_order_odes.toml``). Everything
is read from the printed answer: for each of these solutions one constant puts a part of
the answer through all three places, and every solution ``y = c`` is there."""

from __future__ import annotations

import tomllib
from collections.abc import Iterator
from fractions import Fraction
from itertools import chain
from pathlib import Path
from typing import Any

import mpmath
import pytest

from incal.ir.nodes import And, Eq, Expr, Ge, Gt, Le, Lt, Ne, Sym
from incal.ir.subst import free_letters
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.verify.evaluate import mp_value

DATA = Path(__file__).parent.parent / "data" / "first_order_odes.toml"
ROWS = tomllib.loads(DATA.read_text())["ode"]
NEAR = mpmath.mpf(10) ** -8
SIDE = mpmath.mpf(10) ** -3
COARSE = [mpmath.sinh(mpmath.mpf(k) / 8 + mpmath.mpf(1) / 1000) for k in range(-80, 81)]
"""Numbers from -11000 to 11000, close together around 0."""
FINE = sorted(s * mpmath.exp(mpmath.mpf(k) / 16) for s in (-1, 1) for k in range(-320, 161))
"""Numbers up to 22000 with 6 percent between neighbours, on both sides of 0."""


def statuses(steps: list[Any]) -> set[str]:
    out: set[str] = set()
    for s in steps:
        out.add(s["verification"]["status"])
        out |= statuses(s.get("children") or [])
    return out


def _mp(v: str) -> mpmath.mpf:
    q = Fraction(v)
    return mpmath.mpf(q.numerator) / q.denominator


def equations(latex: str) -> Iterator[tuple[Expr, Expr]]:
    """The parts of the answer: ``y = \\pm\\sqrt{x + C}`` is two of them."""
    for part in latex.split(r" \text{ or } "):
        for sign in ("+", "-") if r"\pm" in part else ("",):
            left, right = part.replace(r"\pm", sign).split(" = ")
            yield parse_latex(left).expr, parse_latex(right.removeprefix("+")).expr


class Answer:
    """The printed answer with numbers for the letters of the equation."""

    def __init__(self, row: dict[str, Any], document: dict[str, Any]) -> None:
        self.y, self.x = (Sym(n) for n in row["names"])
        self.numbers = {Sym(n): _mp(v) for n, v in row.get("letters", {}).items()}
        self.parts = list(equations(document["answer"]["latex"]))
        self.where = [parse_latex(c["latex"]).expr for c in document["conditions"]]

    def constant(self, part: tuple[Expr, Expr]) -> Sym | None:
        own = free_letters(part[0]) | free_letters(part[1])
        left = own - {self.x, self.y} - set(self.numbers)
        assert len(left) <= 1, left
        return next(iter(left), None)

    def value(self, e: Expr, env: dict[Sym, mpmath.mpf]) -> mpmath.mpf | None:
        v = mp_value(e, {**self.numbers, **env})
        if v is None or not mpmath.isfinite(v) or abs(mpmath.im(v)) > mpmath.mpf(10) ** -20:
            return None
        return mpmath.re(v)

    def gap(self, part: tuple[Expr, Expr], env: dict[Sym, mpmath.mpf]) -> mpmath.mpf | None:
        a, b = (self.value(e, env) for e in part)
        return None if a is None or b is None else (a - b) / (1 + abs(a) + abs(b))

    def holds(self, env: dict[Sym, mpmath.mpf]) -> bool:
        """The conditions, as far as their letters are known."""
        known = {*env, *self.numbers}
        return all(self._holds(c, env) for c in self.where if free_letters(c) <= known)

    def _holds(self, c: Expr, env: dict[Sym, mpmath.mpf]) -> bool:
        if isinstance(c, And):
            return all(self._holds(i, env) for i in c.items)
        assert isinstance(c, (Lt, Le, Gt, Ge, Ne, Eq))
        a, b = self.value(c.lhs, env), self.value(c.rhs, env)
        assert a is not None
        assert b is not None
        if isinstance(c, (Gt, Ge)):
            a, b = b, a
        if isinstance(c, (Eq, Ne)):
            return bool(a == b) is isinstance(c, Eq)
        return bool(a <= b + NEAR)

    # -- curves --------------------------------------------------------------
    def passes(self, part: tuple[Expr, Expr], places: list[tuple[mpmath.mpf, mpmath.mpf]]) -> bool:
        """One solution of this part goes through all the places."""
        c = self.constant(part)
        first = dict(zip((self.x, self.y), places[0], strict=True))
        # C = 0 has a gap without a change of its sign: y = Cx - \sqrt{C} at y = 0
        zero = mpmath.mpf(0)
        for value in [None] if c is None else chain([zero], self.constants(part, c, first)):
            own = {} if c is None or value is None else {c: value}
            if all(self.is_on(part, {**own, self.x: x, self.y: y}) for x, y in places):
                return True
        return False

    def is_on(self, part: tuple[Expr, Expr], env: dict[Sym, mpmath.mpf]) -> bool:
        """The place is on the curve, and the one next to it is not."""
        gap = self.gap(part, env)
        if gap is None or abs(gap) > NEAR or not self.holds(env):
            return False
        beside = self.gap(part, {**env, self.y: env[self.y] + SIDE})
        return beside is None or abs(beside) > 100 * abs(gap)

    def constants(
        self, part: tuple[Expr, Expr], c: Sym, at: dict[Sym, mpmath.mpf]
    ) -> Iterator[mpmath.mpf]:
        """The values of the constant for which the part goes through a place."""

        def f(v: mpmath.mpf) -> mpmath.mpf | None:
            a, b = (self.value(e, {**at, c: v}) for e in part)
            return None if a is None or b is None else a - b

        line = [f(mpmath.mpf(k)) for k in (0, 1, 3)]
        if None not in line and abs(line[2] - 3 * line[1] + 2 * line[0]) < NEAR**2 * (
            1 + max(map(abs, line))
        ):
            if line[1] != line[0]:
                yield line[0] / (line[0] - line[1])
            return
        for grid in (COARSE, FINE):
            values = [f(v) for v in grid]
            for a, b, fa, fb in zip(grid, grid[1:], values, values[1:], strict=False):
                yield from _between(f, a, b, fa, fb)


def _between(
    f: Any, a: mpmath.mpf, b: mpmath.mpf, fa: mpmath.mpf | None, fb: mpmath.mpf | None
) -> Iterator[mpmath.mpf]:
    """The place between two neighbours where ``f`` is 0, when its sign changes."""
    if fa is None and fb is not None:
        a, fa = _edge(f, a, b)
    elif fb is None and fa is not None:
        b, fb = _edge(f, b, a)
    if fa is not None and fb is not None and fa * fb < 0:
        yield _bisected(f, a, b, fa)


def _edge(f: Any, out: mpmath.mpf, inside: mpmath.mpf) -> tuple[mpmath.mpf, mpmath.mpf]:
    """The last place with a value: ``\\sqrt{x + C}`` has one from ``C = -x`` on."""
    for _ in range(90):
        m = (out + inside) / 2
        if f(m) is None:
            out = m
        else:
            inside = m
    return inside, f(inside)


def _bisected(f: Any, a: mpmath.mpf, b: mpmath.mpf, fa: mpmath.mpf) -> mpmath.mpf:
    for _ in range(90):
        m = (a + b) / 2
        fm = f(m)
        if fm is None:
            break
        if fm * fa > 0:
            a = m
        else:
            b = m
    return (a + b) / 2


# -- the list --------------------------------------------------------------------------------------
@pytest.mark.parametrize("row", ROWS, ids=[r["equation"] for r in ROWS])
def test_the_answer_has_the_solutions_found_by_numbers(row: dict[str, Any]) -> None:
    document = solve(row["equation"])
    assert document["status"] == "full_steps"
    assert document["verification"]["status"] in {"passed", "numeric"}
    assert statuses(document["steps"]) <= {"passed", "numeric"}
    answer = Answer(row, document)
    checked = 0
    with mpmath.workdps(40):  # C = x^{36}(4x^2y^3 + 11)^{15}/y^{12} is about 10^{30}
        for run in row["runs"]:
            x0, y0, x1, y1, x2, y2 = map(mpmath.mpf, run)
            places = [(x0, y0), (x1, y1), (x2, y2)]
            if not all(answer.holds({answer.x: x}) for x, _ in places):
                continue  # the answer says that it is for x > 0
            assert any(answer.passes(p, places) for p in answer.parts), run
            checked += 1
        assert checked >= min(2, len(row["runs"]))
        for c in row.get("constant", []):
            places = [(x, _mp(c)) for x in _spread(row)]
            assert any(answer.passes(p, places) for p in answer.parts), f"y = {c}"


def _spread(row: dict[str, Any]) -> list[mpmath.mpf]:
    """Three places for ``y = c``, in the interval of the row when it has one."""
    if "within" not in row:
        return [mpmath.mpf(x) for x in ("0.37", "0.71", "1.93")]
    low, high = map(_mp, row["within"])
    return [low + (high - low) * mpmath.mpf(k) / 100 for k in (17, 43, 91)]


ENDS = [r for r in ROWS if "ends" in r]


@pytest.mark.parametrize("row", ENDS, ids=[r["equation"] for r in ENDS])
def test_the_answer_holds_up_to_the_ends_found_by_numbers(row: dict[str, Any]) -> None:
    answer = Answer(row, solve(row["equation"]))
    if any(left != answer.y for left, _ in answer.parts):
        assert not answer.where  # a relation says nothing about an interval
        return
    start = mpmath.mpf(row["runs"][0][0])
    for end, side in zip(map(mpmath.mpf, row["ends"]), (-1, 1), strict=True):
        near = mpmath.mpf(10) ** -3
        far = start + 5 * side if mpmath.isinf(end) else end - side * near
        assert answer.holds({answer.x: far}), row["ends"]
        if mpmath.isfinite(end):
            assert not answer.holds({answer.x: end + side * near}), row["ends"]
