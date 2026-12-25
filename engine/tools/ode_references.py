r"""Oracle references for differential equations of the first order (work package P5.10).

A development tool, not engine code. For every row of
``tests/data/first_order_odes.toml`` (an ``equation``, with starting values when it has
some, and numbers for its ``letters``) it writes back

* ``runs``: solutions followed by numbers. ``[x0, y0, x1, y1, x2, y2]`` are three places
  on one solution. With a starting value they start there; for a value of the slope,
  ``y'(0) = 2``, the values of ``y`` that have this slope are looked for first. A row can
  say ``within``: the interval in which the places are, for an equation whose factor of
  ``y'`` is 0 at its ends.
* ``constant``: the numbers ``c`` for which ``y = c`` is a solution.
* ``ends``: for ``y' = g(x, y)`` with a starting value and without letters, the places at
  which this solution ends, ``inf`` where it goes on. It is followed in steps through all
  multiples of 1/64, which become shorter and shorter where the slope grows or the
  equation has no value. A multiple of pi/2 at which the equation has no value, such as
  a pole of the tangent, is found exactly: numbers can step over it. There are none for a
  solution that joins a line ``y = c``.

The equation is read by the engine's parser and handed to SymPy; from there on nothing of
the engine is used. ``F(x, y, y') = 0`` is solved for ``y'`` by numbers and followed with
the classical Runge-Kutta method, once with steps of ``h`` and once with ``h/2``; both
have to agree to :data:`CLOSE`.

The engine's test is ``tests/unit/test_first_order_odes.py``.

``--check`` recomputes the references and compares them with the stored ones, exiting with
status 1 on any difference.

Usage (from ``engine/``)::

    python tools/ode_references.py [--check] [--jobs N] [--only TEXT]
"""

from __future__ import annotations

import argparse
import math
import random
import sys
import tomllib
from collections.abc import Callable, Iterable, Iterator
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import pairwise
from pathlib import Path
from typing import Any

import sympy

from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.router import route

FILE = Path(__file__).parent.parent / "tests" / "data" / "first_order_odes.toml"
RUNS = 4
STEPS = (150, 600)
FAR = Fraction(3, 10)
"""How far a solution is followed."""
CLOSE = 1e-11
LARGE = 200.0
GRID = 64
LINE = 6.0
ROUGH = 1e-7
"""How far an end is looked for."""
SHORT = 1e-8
"""A step that is shorter than this is at an end."""
MANY = 1500
"""A solution that needs more steps than this gets no ends."""
SEED = 20261224
STARTS = [Fraction(n, 16) for n in (17, 9, 33, 25, -15, -7, -31)]
"""Not 0 or 1, where a formula can have no value, and no solution runs through them."""
HEADER = """\
# Differential equations of the first order: exercises of the kind of a textbook (work
# package P5.10). `runs` are places [x0, y0, x1, y1, x2, y2] on one solution, `constant`
# the solutions y = c, and `ends` the places where the solution with the starting value
# ends, all found by numbers without the engine (tools/ode_references.py). `names` are
# the function and its variable, `letters` are the numbers for the letters of an equation.
"""
FUNCTIONS: dict[Any, Callable[[float], float]] = {
    sympy.exp: math.exp,
    sympy.log: math.log,
    sympy.sin: math.sin,
    sympy.cos: math.cos,
    sympy.tan: math.tan,
    sympy.cot: lambda u: 1 / math.tan(u),
    sympy.sec: lambda u: 1 / math.cos(u),
    sympy.csc: lambda u: 1 / math.sin(u),
    sympy.sinh: math.sinh,
    sympy.cosh: math.cosh,
    sympy.asin: math.asin,
    sympy.atan: math.atan,
    sympy.Abs: abs,
    sympy.sign: lambda u: math.copysign(1.0, u) if u else 0.0,
}


# -- values ----------------------------------------------------------------------------------------
def value(e: Any, at: dict[Any, float]) -> float:
    """The real value of a SymPy expression; ``ValueError`` when it has none."""
    if e in at:
        return at[e]
    if e.is_number and not e.args:
        return float(e)
    if e.is_Add:
        return math.fsum(value(a, at) for a in e.args)
    if e.is_Mul:
        return math.prod(value(a, at) for a in e.args)
    if e.is_Pow:
        base, power = value(e.base, at), value(e.exp, at)
        found = base**power
        if isinstance(found, complex):
            raise ValueError("a power without a real value")
        return float(found)
    if e.is_Piecewise:  # the real root of odd order
        return next(value(own, at) for own, when in e.args if when.subs(at) == sympy.true)
    if e.func in FUNCTIONS:
        return float(FUNCTIONS[e.func](value(e.args[0], at)))
    raise TypeError(f"no value for {e.func}")


class Equation:
    """``F(x, y, p) = 0`` with numbers for the letters."""

    def __init__(self, row: dict[str, Any]) -> None:
        ode = route(parse_latex(row["equation"]).expr, "auto").ode
        assert ode is not None
        (eq,) = ode.equations
        self.names = [ode.names[0], ode.x.name]
        self.x = sympy.Symbol("x_")
        self.y, self.p = sympy.Symbol("y_"), sympy.Symbol("p_")
        x = to_sympy(ode.x)
        f = to_sympy(ode.function(ode.names[0]))
        gap = to_sympy(eq.lhs) - to_sympy(eq.rhs)
        gap = gap.subs(sympy.Derivative(f, x), self.p).subs(f, self.y).subs(x, self.x)
        said = row.get("letters", {})
        self.numbers = {sympy.Symbol(n): float(Fraction(v)) for n, v in said.items()}
        self.f = _plain(gap)
        self.starts = [
            tuple(self.number(to_sympy(e)) for e in (g.at, g.value))
            for g in ode.given
            if not g.order
        ]
        for g in ode.given:
            if g.order:
                x, slope = (self.number(to_sympy(e)) for e in (g.at, g.value))
                self.starts += [(x, y) for y in self.with_slope(x, slope)]

    def number(self, e: Any) -> float:
        return value(_plain(e), self.numbers)

    def at(self, x: float, y: float, p: float) -> float:
        return value(self.f, {**self.numbers, self.x: x, self.y: y, self.p: p})

    # -- slopes --------------------------------------------------------------
    def slopes(self, x: float, y: float) -> list[float]:
        """The values of ``y'`` at a place."""
        try:
            a, b, c = (self.at(x, y, p) for p in (1.0, 2.0, 3.0))
        except (ValueError, ZeroDivisionError, OverflowError):
            a, b, c = 0.0, 1.0, 5.0
        if abs(a - 2 * b + c) <= 1e-12 * max(1.0, abs(a), abs(b), abs(c)):  # linear in p
            return [] if abs(b - a) < 1e-9 else [1 - a / (b - a)]
        places = [k / 16 + 1e-4 for k in range(-320, 321)]
        values = [self._or_none(x, y, p) for p in places]
        found = []
        for u, v, a_, b_ in zip(places, places[1:], values, values[1:], strict=False):
            if a_ is not None and b_ is not None and a_ * b_ < 0:
                root = self.follow(x, y, (u + v) / 2)
                if root is not None and u - 1e-9 <= root <= v + 1e-9:
                    found.append(root)
        return found

    def with_slope(self, x: float, p: float) -> Iterator[float]:
        """The values of ``y`` between -20 and 20 at which the slope at ``x`` is ``p``."""
        places = [k / 16 + 1e-4 for k in range(-320, 321)]
        for low, high in pairwise(places):
            a, b = self._or_none(x, low, p), self._or_none(x, high, p)
            if a is None or b is None or a * b >= 0:
                continue
            u, v = low, high
            for _ in range(60):
                middle = (u + v) / 2
                c = self._or_none(x, middle, p)
                if c is None:
                    break
                u, v, a = (middle, v, c) if a * c > 0 else (u, middle, a)
            else:
                yield (u + v) / 2

    def _or_none(self, x: float, y: float, p: float) -> float | None:
        try:
            return self.at(x, y, p)
        except (ValueError, ZeroDivisionError, OverflowError):
            return None

    def follow(self, x: float, y: float, near: float) -> float | None:
        """The slope next to ``near``, by Newton's method."""
        p = near
        for _ in range(40):
            h = 1e-6 * max(1.0, abs(p))
            try:
                v = self.at(x, y, p)
                rise = (self.at(x, y, p + h) - self.at(x, y, p - h)) / (2 * h)
            except (ValueError, ZeroDivisionError, OverflowError):
                return None
            if not rise:
                return None
            step = v / rise
            p -= step
            if abs(step) <= 1e-14 * max(1.0, abs(p)):
                return p
        return p if abs(step) < 1e-10 else None

    # -- solutions -----------------------------------------------------------
    def run(self, x: float, y: float, slope: float, far: float, steps: int) -> list[float] | None:
        """``y`` in the middle and at the end."""
        h, p, out = far / steps, slope, []
        for i in range(steps):
            here = x + i * h
            ks: list[float] = []
            for part, before in ((0.0, 0.0), (0.5, 0.5), (0.5, 0.5), (1.0, 1.0)):
                at = y + before * h * ks[-1] if ks else y
                k = self.follow(here + part * h, at, p)
                if k is None or abs(k) > LARGE:
                    return None
                p = k
                ks.append(k)
            y += h * (ks[0] + 2 * ks[1] + 2 * ks[2] + ks[3]) / 6
            p = ks[3]
            if abs(y) > LARGE:
                return None
            if 2 * (i + 1) in {steps, 2 * steps}:
                out.append(y)
        return out

    def solution(self, x: float, y: float, slope: float, far: float) -> list[float] | None:
        """A run ``[x0, y0, x1, y1, x2, y2]`` that two step sizes agree on."""
        for steps in STEPS:
            rough, fine = (self.run(x, y, slope, far, n) for n in (steps, 2 * steps))
            if rough is None or fine is None:
                return None
            gaps = [abs(a - b) / max(1.0, abs(b)) for a, b in zip(rough, fine, strict=True)]
            if max(gaps) <= CLOSE:
                return [x, y, x + far / 2, fine[0], x + far, fine[1]]
        return None

    def ends(self, x: float, y: float) -> list[str] | None:
        if self.numbers or sympy.diff(self.f, self.p) != 1:
            return None
        (slope,) = self.slopes(x, y)
        found = [self.end(x, y, slope, side) for side in (-1, 1)]
        return None if None in found else [f"{v:.6g}" for v in found]

    def end(self, x0: float, y0: float, slope: float, side: int) -> float | None:
        """The place at which the solution ends on one side."""
        x, y, p, size = x0, y0, slope, 1 / GRID
        steps = flat = 0
        while abs(x - x0) < LINE:
            flat = flat + 1 if abs(p) < 1e-9 else 0
            if flat > GRID // 4:
                return None
            goal = _next(x, 1 / GRID, side) / GRID
            quarter = _next(x, math.pi / 2, side)
            pole = quarter * math.pi / 2
            if side * (goal - pole) > -SHORT and self.is_pole(quarter):
                goal = pole - side * SHORT
                if side * (goal - x) <= 0:
                    return pole
            while x != goal:
                steps += 1
                if steps > MANY:
                    return None
                h = goal - x if abs(goal - x) <= size else side * size
                whole = self.step(x, y, p, h)
                half = self.step(x, y, p, h / 2)
                two = self.step(x + h / 2, *half, h / 2) if half is not None else None
                if whole is None or two is None or abs(whole[0] - two[0]) > ROUGH * (1 + abs(y)):
                    size = abs(h) / 2
                    if size < SHORT:
                        return x
                    continue
                if abs(two[0]) > 1e100:
                    return x
                x = goal if h == goal - x else x + h
                y, p = two
                size = min(1 / GRID, 2 * size)
        return side * math.inf

    def is_pole(self, k: int) -> bool:
        """Whether the equation has no value at ``k`` times pi/2."""
        at = self.f.subs(self.x, k * sympy.pi / 2)
        return bool(at.has(sympy.zoo, sympy.nan, sympy.oo, -sympy.oo))

    def step(self, x: float, y: float, p: float, h: float) -> tuple[float, float] | None:
        """``y`` and its slope after one step of the Runge-Kutta method."""
        ks: list[float] = []
        for before in (0.0, 0.5, 0.5, 1.0):
            k = self.follow(x + before * h, y + before * h * (ks[-1] if ks else 0.0), p)
            if k is None:
                return None
            p = k
            ks.append(k)
        after = y + h * (ks[0] + 2 * ks[1] + 2 * ks[2] + ks[3]) / 6
        last = self.follow(x + h, after, p)
        return None if last is None else (after, last)

    def constants(self) -> list[Fraction]:
        """The simple numbers ``c`` for which ``y = c`` is a solution."""
        found = []
        for c in sorted({Fraction(n, d) for d in (1, 2, 3, 4) for n in range(-24, 25)}):
            values = [self._or_none(x, float(c), 0.0) for x in (0.37, 0.71, 1.93)]
            known = [v for v in values if v is not None]
            beside = self._or_none(0.37, float(c) + 0.5, 0.0)
            if beside is not None and abs(beside) < 1e-6:
                continue  # e^{-24} is small, but not 0
            if known and all(abs(v) < 1e-12 for v in known):
                found.append(c)
        return found


def _next(x: float, unit: float, side: int) -> int:
    """The number of the next multiple of ``unit``."""
    return math.floor(x / unit) + 1 if side > 0 else math.ceil(x / unit) - 1


def _plain(e: Any) -> Any:
    """``e`` with symbols that are known by their names only."""
    return e.subs({s: sympy.Symbol(s.name) for s in e.free_symbols})


# -- one row ---------------------------------------------------------------------------------------
def reference(row: dict[str, Any]) -> dict[str, Any] | str:
    try:
        eq = Equation(row)
    except (KeyError, AssertionError, TypeError) as e:
        return f"not read: {e}"
    far = float(FAR)
    if eq.starts:
        runs = [
            r
            for x, y in eq.starts
            for p in eq.slopes(x, y)
            for side in (far, -far)
            if (r := eq.solution(x, y, p, side)) is not None
        ]
        out = {"names": eq.names, "runs": [_shown(r) for r in runs]}
        ends = eq.ends(*eq.starts[0]) if len(eq.starts) == 1 else None
        if ends is not None:
            out["ends"] = ends
        return out if runs else "no run from the starting values"
    rng = random.Random(f"{SEED}{row['equation']}")
    places = [(x, y) for x in _starts(row) for y in STARTS]
    rng.shuffle(places)
    places.sort(key=lambda xy: xy[0] < 0)
    runs = []
    for part in (places[: len(places) // 2], places[len(places) // 2 :]):
        runs += list(_first(_followed(eq, part, far), RUNS // 2))
    if len(runs) < 2:
        return f"{len(runs)} runs only"
    constant = [str(c) for c in eq.constants()]
    return {"names": eq.names, "runs": [_shown(r) for r in runs], "constant": constant}


def _starts(row: dict[str, Any]) -> list[Fraction]:
    if "within" not in row:
        return STARTS
    low, high = map(Fraction, row["within"])
    places = [low + (high - low) * Fraction(n, 33) for n in range(1, 33, 4)]
    return [x for x in places if x + FAR < high]


def _followed(
    eq: Equation, places: Iterable[tuple[Fraction, Fraction]], far: float
) -> Iterator[list[float]]:
    for x, y in places:
        for p in eq.slopes(float(x), float(y)):
            found = eq.solution(float(x), float(y), p, far)
            if found is not None and abs(found[5] - found[1]) > 1e-6:
                yield found


def _first(found: Iterator[list[float]], many: int) -> Iterator[list[float]]:
    for _, one in zip(range(many), found, strict=False):
        yield one


def _shown(run: list[float]) -> list[str]:
    return [f"{v:.12g}" for v in run]


def _same(a: dict[str, Any], b: dict[str, Any]) -> bool:
    if a.get("constant", []) != b.get("constant", []) or len(a["runs"]) != len(b["runs"]):
        return False
    pairs = [
        (float(u), float(v))
        for p, q in zip(a["runs"], b["runs"], strict=True)
        for u, v in zip(p, q, strict=True)
    ]
    ends = [(float(u), float(v)) for u, v in zip(a.get("ends", []), b.get("ends", []), strict=True)]
    if any(u != v and abs(u - v) > 1e-4 for u, v in ends):
        return False
    return all(abs(u - v) <= 1e-9 * max(1.0, abs(u)) for u, v in pairs)


def _written(row: dict[str, Any], found: dict[str, Any]) -> Iterator[str]:
    yield "[[ode]]"
    yield f"equation = '''{row['equation']}'''"
    if "letters" in row:
        inner = ", ".join(f"{k} = '{v}'" for k, v in row["letters"].items())
        yield f"letters = {{ {inner} }}"
    if "within" in row:
        yield f"within = ['{row['within'][0]}', '{row['within'][1]}']"
    yield f"names = ['{found['names'][0]}', '{found['names'][1]}']"
    yield "runs = ["
    for r in found["runs"]:
        yield "    [" + ", ".join(f"'{v}'" for v in r) + "],"
    yield "]"
    if "ends" in found:
        yield f"ends = ['{found['ends'][0]}', '{found['ends'][1]}']"
    if found.get("constant"):
        yield "constant = [" + ", ".join(f"'{c}'" for c in found["constant"]) + "]"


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
