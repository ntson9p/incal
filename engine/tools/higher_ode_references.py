r"""Oracle references for differential equations of a higher order (work package P5.11).

A development tool, not engine code. For every row of
``tests/data/higher_order_odes.toml`` (an ``equation``, with given values when it has
some, and numbers for its ``letters``) it writes back

* ``runs``: solutions followed by numbers. ``[x0, y0, x1, y1, …]`` are places on one
  solution, two more than the order, so that the constants cannot make up for a mistake.
  With given values these are solutions that have them.
* ``solutions = 'none'``: the given values contradict each other. For a linear equation
  with values at several places this is a system of linear equations for the values at
  the first place, solved by numbers.
* ``ends``: for ``y, y', …`` given at one place, without letters, the places at which this
  solution ends, ``inf`` where it goes on. There are none when the factor of the highest
  derivative is 0 at such a place, but the solution stays smooth: numbers cannot say
  whether it goes on behind it.

The equation is read by the engine's parser and handed to SymPy; from there on nothing of
the engine is used. The solutions are followed with the classical Runge-Kutta method, once
with steps of ``h`` and once with ``h/2``; both have to agree to :data:`CLOSE`.

The engine's test is ``tests/unit/test_higher_order_odes.py``.

``--check`` recomputes the references and compares them with the stored ones, exiting with
status 1 on any difference.

Usage (from ``engine/``)::

    python tools/higher_ode_references.py [--check] [--jobs N] [--only TEXT]
"""

from __future__ import annotations

import argparse
import math
import random
import sys
import tomllib
from collections.abc import Iterator, Sequence
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path
from typing import Any

import sympy
from ode_references import CLOSE, GRID, LINE, SEED, SHORT, STARTS, _next, _plain, value

from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.router import route

FILE = Path(__file__).parent.parent / "tests" / "data" / "higher_order_odes.toml"
RUNS = 4
STEPS = (60, 240, 960)
"""Steps between two places."""
FAR = 0.2
"""From one place to the next."""
LARGE = 1e6
ROUGH = 1e-8
MANY = 1500
STEEP = 1e5
TINY = 1e-9
NO_VALUE = (ValueError, ZeroDivisionError, OverflowError)
HEADER = """\
# Differential equations of the second and higher order: exercises of the kind of a
# textbook (work package P5.11). `runs` are places [x0, y0, x1, y1, ...] on one solution,
# `solutions = 'none'` says that the given values contradict each other, and `ends` are the
# places where the solution with the starting values ends, all found by numbers without
# the engine (tools/higher_ode_references.py). `names` are the function and its variable,
# `letters` are the numbers for the letters of an equation.
"""

type State = tuple[float, ...]


class Equation:
    """``y^{(n)} = g(x, y, …)`` with numbers for the letters."""

    def __init__(self, row: dict[str, Any], choice: int = 0) -> None:
        ode = route(parse_latex(row["equation"]).expr, "auto").ode
        assert ode is not None
        (eq,) = ode.equations
        self.n = n = ode.order
        self.names = [ode.names[0], ode.x.name]
        self.x = sympy.Symbol("x_")
        self.u = [sympy.Symbol(f"u{k}_") for k in range(n + 1)]
        x, f = to_sympy(ode.x), to_sympy(ode.function(ode.names[0]))
        gap = (to_sympy(eq.lhs) - to_sympy(eq.rhs)).doit()
        for k in range(n, 0, -1):
            gap = gap.subs(sympy.Derivative(f, (x, k)), self.u[k])
        gap = _plain(gap.subs(f, self.u[0]).subs(x, self.x))
        self.choices = 1
        if sympy.diff(gap, self.u[n]).has(self.u[n]):  # (y'')^2 = 1 + (y')^2
            found = sorted(sympy.solve(gap, self.u[n]), key=str)
            self.choices = len(found)
            gap = self.u[n] - found[choice]
        self.a, self.b = sympy.diff(gap, self.u[n]), gap.subs(self.u[n], 0)
        self.linear = all(not sympy.diff(gap, s).simplify().has(*self.u) for s in self.u)
        said = row.get("letters", {})
        self.numbers = {sympy.Symbol(m): float(Fraction(v)) for m, v in said.items()}
        self.given = [
            (g.order, *(value(_plain(to_sympy(e)), self.numbers) for e in (g.at, g.value)))
            for g in ode.given
        ]

    def top(self, x: float, y: Sequence[float]) -> float:
        at = {**self.numbers, self.x: x, **dict(zip(self.u, y, strict=False))}
        return -value(self.b, at) / value(self.a, at)

    def rate(self, x: float, y: State) -> State:
        """The derivatives of ``y, y', …``"""
        return (*y[1:], self.top(x, y))

    def step(self, x: float, y: State, h: float) -> State:
        """One step of the Runge-Kutta method."""

        def moved(k: State, part: float) -> State:
            return tuple(a + part * h * b for a, b in zip(y, k, strict=True))

        k1 = self.rate(x, y)
        k2 = self.rate(x + h / 2, moved(k1, 0.5))
        k3 = self.rate(x + h / 2, moved(k2, 0.5))
        k4 = self.rate(x + h, moved(k3, 1))
        return tuple(
            v + h * (a + 2 * b + 2 * c + d) / 6
            for v, a, b, c, d in zip(y, k1, k2, k3, k4, strict=True)
        )

    def followed(self, x: float, y: State, far: float) -> State | None:
        """The solution ``far`` away; two step sizes agree on it."""
        try:
            for steps in STEPS:
                found = []
                for many in (steps, 2 * steps):
                    v = y
                    for i in range(many):
                        v = self.step(x + i * far / many, v, far / many)
                        if max(map(abs, v)) > LARGE:
                            return None
                    found.append(v)
                gaps = [abs(a - b) / max(1.0, abs(b)) for a, b in zip(*found, strict=True)]
                if max(gaps) <= CLOSE:
                    return found[1]
        except NO_VALUE:
            pass
        return None

    def run(self, x: float, y: State, far: float) -> list[float] | None:
        out = [x, y[0]]
        for k in range(self.n + 1):
            found = self.followed(x + k * far, y, far)
            if found is None:
                return None
            y = found
            out += [x + (k + 1) * far, y[0]]
        return out

    # -- given values --------------------------------------------------------
    def starts(self, free: Iterator[State]) -> Iterator[tuple[float, State]] | None:
        """The values ``y, y', …`` at the first place of solutions with the given values;
        None when there are no such solutions."""
        x0 = self.given[0][1]
        if all(at == x0 for _, at, _ in self.given):
            known = {k: v for k, _, v in self.given}
            return ((x0, tuple(known.get(k, v) for k, v in enumerate(s))) for s in free)
        if not self.linear:
            raise TypeError("values at several places for an equation that is not linear")
        units = [tuple(float(i == j) for j in range(self.n)) for i in range(self.n)]
        zero = (0.0,) * self.n
        rows = []
        for k, at, v in self.given:
            base, *others = (self.far_off(x0, s, at)[k] for s in (zero, *units))
            rows.append([o - base for o in others] + [v - base])
        return _solved(rows, self.n, x0, free)

    def far_off(self, x: float, y: State, at: float) -> State:
        pieces = max(1, math.ceil(abs(at - x) / FAR))
        for i in range(pieces):
            h = (at - x) / pieces
            found = self.followed(x + i * h, y, h) if h else y
            if found is None:
                raise TypeError("the solutions do not reach the second place")
            y = found
        return y

    # -- ends ----------------------------------------------------------------
    def ends(self) -> list[str] | None:
        same_place = len({at for _, at, _ in self.given}) == 1
        if self.numbers or not same_place or len(self.given) < self.n:
            return None
        known = {k: v for k, _, v in self.given}
        start = tuple(known[k] for k in range(self.n))
        found = [self.end(self.given[0][1], start, side) for side in (-1, 1)]
        return None if None in found else [f"{v:.6g}" for v in found]

    def end(self, x0: float, y: State, side: int) -> float | None:
        """The place at which the solution ends on one side."""
        x, size, steps = x0, 1 / GRID, 0
        while abs(x - x0) < LINE:
            goal = _next(x, 1 / GRID, side) / GRID
            quarter = _next(x, math.pi / 2, side)
            pole = quarter * math.pi / 2
            if side * (goal - pole) > -SHORT and self.is_pole(quarter):
                goal = pole - side * SHORT
                if side * (goal - x) <= 0:
                    return self.at_end(pole, x, y)
            while x != goal:
                steps += 1
                if steps > MANY:
                    return None
                h = goal - x if abs(goal - x) <= size else side * size
                after = self.checked(x, y, h)
                if after is None:
                    size = abs(h) / 2
                    if size < SHORT:
                        return self.at_end(x, x, y)
                    continue
                if max(map(abs, after)) > 1e100:
                    return x
                x = goal if h == goal - x else x + h
                y = after
                size = min(1 / GRID, 2 * size)
        return side * math.inf

    def checked(self, x: float, y: State, h: float) -> State | None:
        try:
            self.rate(x + h, y)
            whole = self.step(x, y, h)
            two = self.step(x + h / 2, self.step(x, y, h / 2), h / 2)
        except NO_VALUE:
            return None
        gaps = [abs(a - b) / (1 + abs(b)) for a, b in zip(whole, two, strict=True)]
        return two if max(gaps) <= ROUGH else None

    def at_end(self, end: float, x: float, y: State) -> float | None:
        """The solution is steep there; else it may go on behind this place."""
        try:
            return end if max(map(abs, (*y, *self.rate(x, y)))) > STEEP else None
        except NO_VALUE:
            return None

    def is_pole(self, k: int) -> bool:
        """Whether the equation has no value at ``k`` times pi/2."""
        at = (self.b / self.a).subs(self.x, k * sympy.pi / 2)
        return bool(at.has(sympy.zoo, sympy.nan, sympy.oo, -sympy.oo))


def _solved(
    rows: list[list[float]], n: int, x0: float, free: Iterator[State]
) -> Iterator[tuple[float, State]] | None:
    """Gauss-Jordan elimination, with the largest pivot in its column."""
    pivots: list[int] = []
    for j in range(n):
        r = len(pivots)
        best = max(range(r, len(rows)), key=lambda i: abs(rows[i][j]), default=None)
        if best is None or abs(rows[best][j]) < TINY:
            continue
        rows[r], rows[best] = rows[best], rows[r]
        rows[r] = [v / rows[r][j] for v in rows[r]]
        for i, row in enumerate(rows):
            if i != r:
                rows[i] = [v - row[j] * w for v, w in zip(row, rows[r], strict=True)]
        pivots.append(j)
    if any(abs(row[n]) > TINY for row in rows[len(pivots) :]):
        return None

    def found() -> Iterator[tuple[float, State]]:
        for s in free:
            y = list(s)
            for row, j in zip(rows, pivots, strict=False):
                y[j] = row[n] - math.fsum(row[k] * y[k] for k in range(n) if k not in pivots)
            yield x0, tuple(y)

    return found()


# -- one row ---------------------------------------------------------------------------------------
def reference(row: dict[str, Any]) -> dict[str, Any] | str:
    try:
        eq = Equation(row)
        rng = random.Random(f"{SEED}{row['equation']}")
        jets = [tuple(float(rng.choice(STARTS)) for _ in range(eq.n)) for _ in range(60)]
        if eq.given:
            starts = eq.starts(iter(jets))
        else:
            places = [float(x) for x in _places(row, eq.n)]
            starts = ((places[i % len(places)], s) for i, s in enumerate(jets))
    except (KeyError, AssertionError, TypeError, *NO_VALUE) as e:
        return f"not read: {e}"
    if starts is None:
        return {"names": eq.names, "runs": [], "solutions": "none"}
    runs: list[list[float]] = []
    others = [eq, *(Equation(row, k) for k in range(1, eq.choices))]
    for i, (x, y) in enumerate(dict.fromkeys(starts) if eq.given else starts):
        for far in (FAR, -FAR) if eq.given else (FAR,):
            found = others[i % len(others)].run(x, y, far)
            if found is not None and found not in runs:
                runs.append(found)
        if len(runs) >= RUNS:
            break
    if len(runs) < (1 if eq.given else RUNS):
        return f"{len(runs)} runs only"
    out: dict[str, Any] = {"names": eq.names, "runs": [_shown(r) for r in runs[:RUNS]]}
    ends = eq.ends() if eq.given else None
    return out if ends is None else {**out, "ends": ends}


def _places(row: dict[str, Any], order: int) -> list[Fraction]:
    if "within" not in row:
        return sorted(STARTS, key=lambda x: x < 0)
    low, high = map(Fraction, row["within"])
    end = high - (order + 1) * Fraction(FAR)
    return [low + (end - low) * Fraction(n, 8) for n in (4, 1, 6, 3)]


def _shown(run: list[float]) -> list[str]:
    return [f"{v:.12g}" for v in run]


def _same(a: dict[str, Any], b: dict[str, Any]) -> bool:
    if a.get("solutions") != b.get("solutions") or len(a["runs"]) != len(b["runs"]):
        return False
    pairs = [
        (float(u), float(v))
        for p, q in zip(a["runs"], b["runs"], strict=True)
        for u, v in zip(p, q, strict=True)
    ]
    ends = [[float(v) for v in row.get("ends", [])] for row in (a, b)]
    if len(ends[0]) != len(ends[1]):
        return False
    if any(u != v and abs(u - v) > 1e-4 for u, v in zip(*ends, strict=True)):
        return False
    return all(abs(u - v) <= 1e-9 * max(1.0, abs(u)) for u, v in pairs)


def _written(row: dict[str, Any], found: dict[str, Any]) -> Iterator[str]:
    yield "[[ode]]"
    yield f'equation = """{row["equation"]}"""'.replace("\\", "\\\\")
    if "letters" in row:
        inner = ", ".join(f"{k} = '{v}'" for k, v in row["letters"].items())
        yield f"letters = {{ {inner} }}"
    if "within" in row:
        yield f"within = ['{row['within'][0]}', '{row['within'][1]}']"
    yield f"names = ['{found['names'][0]}', '{found['names'][1]}']"
    if "solutions" in found:
        yield f"solutions = '{found['solutions']}'"
    yield "runs = ["
    for r in found["runs"]:
        yield "    [" + ", ".join(f"'{v}'" for v in r) + "],"
    yield "]"
    if "ends" in found:
        yield f"ends = ['{found['ends'][0]}', '{found['ends'][1]}']"


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--only", default="")
    args = parser.parse_args()
    rows = [r for r in tomllib.loads(FILE.read_text())["ode"] if args.only in r["equation"]]
    with ProcessPoolExecutor(args.jobs) as pool:
        found = list(pool.map(reference, rows))
    bad = 0
    lines = [HEADER]
    for row, one in zip(rows, found, strict=True):
        if isinstance(one, str):
            bad += 1
            print(f"{row['equation']}: {one}", flush=True)
            continue
        if args.check and not _same(row, one):
            bad += 1
            print(f"{row['equation']}: now {one}", flush=True)
        lines.append("\n".join(_written(row, one)) + "\n")
    if not args.check and not args.only and not bad:
        FILE.write_text("\n".join(lines))
    print(f"{len(rows)} equations, {bad} without a reference or with another one")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
