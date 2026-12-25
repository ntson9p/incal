r"""Oracle references for systems of two linear differential equations (work package P5.12).

A development tool, not engine code. For every row of ``tests/data/ode_systems.toml`` (an
``equation``, with given values when it has some, and numbers for its ``letters``) it writes
back

* ``free``: how many constants all solutions together have.
* ``runs``: solutions followed by numbers. ``[t0, x0, y0, t1, x1, y1, …]`` are places on one
  solution. With given values these are solutions that have them.
* ``solutions = 'none'``: the equations or the given values contradict each other.
* ``ends``: for one solution whose values are given at one place, without letters, the
  places at which it ends, ``inf`` where it goes on.

The equations are read by the engine's parser and handed to SymPy; from there on nothing of
the engine is used. As long as the equations cannot be solved for the highest derivatives of
the two functions, a combination of them in which these cancel says something about the
values at the start, and its derivative stands for one of the equations. Then the solutions
are followed with the classical Runge-Kutta method (``tools/higher_ode_references.py``), and
the values at the start are those of a system of linear equations, solved by numbers.

The engine's test is ``tests/unit/test_ode_systems.py``.

``--check`` recomputes the references and compares them with the stored ones, exiting with
status 1 on any difference.

Usage (from ``engine/``)::

    python tools/ode_system_references.py [--check] [--jobs N] [--only TEXT]
"""

from __future__ import annotations

import argparse
import math
import random
import sys
import tomllib
from collections.abc import Callable, Iterator, Sequence
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from operator import itemgetter
from pathlib import Path
from typing import Any

import sympy
from higher_ode_references import FAR, NO_VALUE, TINY, Equation, State, _solved
from ode_references import FUNCTIONS, SEED, STARTS, _plain, value

from incal.oracle import to_sympy
from incal.parse import ParseError, parse_latex
from incal.router import RouteError, route

FILE = Path(__file__).parent.parent / "tests" / "data" / "ode_systems.toml"
RUNS = 3
PLACES = 5
MOST = 8
"""How often the equations are combined."""
HEADER = """\
# Systems of two linear differential equations: exercises of the kind of a textbook (work
# package P5.12). `free` is the number of the constants, `runs` are places
# [t0, x0, y0, t1, x1, y1, ...] on one solution, `solutions = 'none'` says that the
# equations or the given values contradict each other, and `ends` are the places where the
# solution with the starting values ends, all found by numbers without the engine
# (tools/ode_system_references.py). `names` are the functions and their variable, `letters`
# are the numbers for the letters of a system.
"""


class NothingError(Exception):
    """The equations contradict each other."""


class System(Equation):
    """``x^{(p)} = …, y^{(q)} = …`` with numbers for the letters."""

    def __init__(self, row: dict[str, Any]) -> None:
        ode = route(parse_latex(row["equation"]).expr, "auto").ode
        assert ode is not None
        assert len(ode.names) == 2
        self.names = [*ode.names, ode.x.name]
        self.x = sympy.Symbol("x_")
        x = to_sympy(ode.x)
        self.calls = [to_sympy(ode.function(name)) for name in ode.names]
        gaps = []
        for eq in ode.equations:
            gap = (to_sympy(eq.lhs) - to_sympy(eq.rhs)).doit()
            for i, f in enumerate(self.calls):
                for k in range(ode.orders[i], 0, -1):
                    gap = gap.subs(sympy.Derivative(f, (x, k)), jet(i, k))
                gap = gap.subs(f, jet(i, 0))
            gaps.append(_plain(gap.subs(x, self.x)))
        said = row.get("letters", {})
        self.numbers = {sympy.Symbol(m): float(Fraction(v)) for m, v in said.items()}
        self.asked = [
            (
                ode.names.index(g.name),
                g.order,
                *(value(_plain(to_sympy(e)), self.numbers) for e in (g.at, g.value)),
            )
            for g in ode.given
        ]
        self.linear = True
        self.solve_for_the_tops(gaps)

    def solve_for_the_tops(self, gaps: list[Any]) -> None:
        self.bounds: list[Any] = []
        """What has to be 0 at the start, and then stays 0."""
        for _ in range(MOST):
            self.orders = [
                max((k for k in range(9) if self.has(gaps, i, k)), default=-1) for i in (0, 1)
            ]
            if min(self.orders) < 0:
                raise TypeError("nothing is said about one of the functions")
            tops = [jet(i, n) for i, n in enumerate(self.orders)]
            lead = sympy.Matrix([[sympy.simplify(sympy.diff(g, s)) for s in tops] for g in gaps])
            if sympy.simplify(lead.det()) != 0:
                break
            one = 0 if lead[0, :].is_zero_matrix else 1
            j = 0 if lead[one, 0] != 0 else 1
            r = (sympy.Integer(1), sympy.Integer(0)) if one == 0 else (lead[1, j], -lead[0, j])
            if one == 1 and lead[1, :].is_zero_matrix:
                r = (sympy.Integer(0), sympy.Integer(1))
            new = sympy.expand(sympy.simplify(r[0] * gaps[0] + r[1] * gaps[1]))
            left = {s for s in new.free_symbols if s.name.startswith("u_")}
            if not left:
                raise NothingError if sympy.simplify(new) != 0 else TypeError("dependent equations")
            self.bounds.append(new)
            gaps = [self.rate_of(new), gaps[1]] if r[0] != 0 else [gaps[0], self.rate_of(new)]
        else:
            raise TypeError("too many combinations")
        self.n = sum(self.orders)
        self.states = [jet(i, k) for i in (0, 1) for k in range(self.orders[i])]
        self.lead = lead
        self.rest = [g.subs(dict.fromkeys(tops, 0)) for g in gaps]
        self.tops = tops
        self.parts = [prepared(e) for e in (*lead, *(-g for g in self.rest))]

    def has(self, gaps: Sequence[Any], i: int, k: int) -> bool:
        return any(sympy.simplify(sympy.diff(g, jet(i, k))) != 0 for g in gaps)

    def rate_of(self, e: Any) -> Any:
        out = sympy.diff(e, self.x)
        for i in (0, 1):
            for k in range(9):
                out += sympy.diff(e, jet(i, k)) * jet(i, k + 1)
        return sympy.expand(out)

    # -- numbers -------------------------------------------------------------
    def top_values(self, x: float, y: Sequence[float]) -> tuple[float, float]:
        """The highest derivatives, by Cramer's rule."""
        at = {**self.numbers, self.x: x, **dict(zip(self.states, y, strict=True))}
        a, b, c, d, g, h = (f(at) for f in self.parts)
        det = a * d - b * c
        return (g * d - b * h) / det, (a * h - g * c) / det

    def rate(self, x: float, y: State) -> State:
        tops = self.top_values(x, y)
        p, _ = self.orders
        parts = ((*y[:p], tops[0])[1:], (*y[p:], tops[1])[1:])
        return (*parts[0], *parts[1])

    def values(self, x: float, y: State) -> dict[Any, float]:
        tops = dict(zip(self.tops, self.top_values(x, y), strict=True))
        return {**self.numbers, self.x: x, **dict(zip(self.states, y, strict=True)), **tops}

    def is_pole(self, k: int) -> bool:
        at = {self.x: k * sympy.pi / 2}
        parts = [e / self.lead.det() for e in (*self.rest, *self.lead)]
        return any(e.subs(at).has(sympy.zoo, sympy.nan, sympy.oo, -sympy.oo) for e in parts)

    def path(self, x: float, y: State, far: float) -> list[float] | None:
        out: list[float] = []
        for k in range(PLACES):
            at = self.values(x + k * far, y)
            out += [x + k * far, at[jet(0, 0)], at[jet(1, 0)]]
            found = self.followed(x + k * far, y, far)
            if found is None:
                return None
            y = found
        return out

    # -- the start -----------------------------------------------------------
    def rows(self, x0: float, asked: Sequence[Any]) -> list[list[float]]:
        """Linear equations for the state at ``x0``."""
        units = [tuple(float(i == j) for j in range(self.n)) for i in range(self.n)]
        starts = ((0.0,) * self.n, *units)
        rows = []
        for e in self.bounds:
            base, *others = (value(e, self.values(x0, s)) for s in starts)
            rows.append([o - base for o in others] + [-base])
        for i, k, at, v in asked:
            base, *others = (self.values(at, self.far_off(x0, s, at))[jet(i, k)] for s in starts)
            rows.append([o - base for o in others] + [v - base])
        return rows

    def beginning(self, x0: float) -> State | None:
        """The state at ``x0``, when it is given as it is; the equations can be nonlinear."""
        said = {jet(i, k): v for i, k, at, v in self.asked if at == x0}
        if self.bounds or len(self.asked) != self.n or set(said) != set(self.states):
            return None
        return tuple(said[s] for s in self.states)

    def beginnings(self, x0: float, free: Iterator[State]) -> Iterator[tuple[float, State]] | None:
        start = self.beginning(x0)
        if start is not None:
            return ((x0, start) for _ in free)
        return _solved(self.rows(x0, self.asked), self.n, x0, free)

    def many(self, x0: float, asked: Sequence[Any]) -> int:
        """How many numbers the start leaves free."""
        if asked and self.beginning(x0) is not None:
            return 0
        rows = sympy.Matrix([[*r[:-1]] for r in self.rows(x0, asked)] or [[0.0] * self.n])
        return self.n - int(rows.rank(iszerofunc=lambda v: abs(v) < TINY)) if self.n else 0

    def ending(self) -> list[str] | None:
        if self.numbers or len({at for *_, at, _ in self.asked}) != 1:
            return None
        x0 = self.asked[0][2]
        if self.many(x0, self.asked):
            return None
        begun = self.beginnings(x0, iter([(0.0,) * self.n]))
        assert begun is not None
        found = [self.end(*next(begun), side) for side in (-1,)]
        begun = self.beginnings(x0, iter([(0.0,) * self.n]))
        assert begun is not None
        found.append(self.end(*next(begun), 1))
        return None if None in found else [f"{v:.6g}" for v in found]


def prepared(e: Any) -> Callable[[dict[Any, float]], float]:
    """:func:`value` for many places, without a look at the expression each time."""
    if e.is_Symbol:
        return itemgetter(e)
    if not e.free_symbols:
        v = value(e, {})
        return lambda _: v
    if e.is_Add or e.is_Mul:
        parts = [prepared(a) for a in e.args]
        many = math.fsum if e.is_Add else math.prod
        return lambda at: many([f(at) for f in parts])
    if e.is_Pow and e.exp.is_Integer:
        base, n = prepared(e.base), int(e.exp)
        return lambda at: base(at) ** n
    if e.func in FUNCTIONS:
        f, inner = FUNCTIONS[e.func], prepared(e.args[0])
        return lambda at: float(f(inner(at)))
    return lambda at: value(e, at)


def jet(i: int, k: int) -> Any:
    return sympy.Symbol(f"u_{i}_{k}")


# -- one row ---------------------------------------------------------------------------------------
def reference(row: dict[str, Any]) -> dict[str, Any] | str:
    try:
        ode = route(parse_latex(row["equation"]).expr, "auto").ode
    except (ParseError, RouteError) as e:  # these cannot go to another process
        return f"not read: {e}"
    if ode is None:
        return "no differential equations"
    names = [*ode.names, ode.x.name]
    nothing = {"names": names, "free": 0, "runs": [], "solutions": "none"}
    rng = random.Random(f"{SEED}{row['equation']}")
    places = [float(x) for x in sorted(STARTS, key=lambda x: x < 0)]
    runs: list[list[float]] = []
    try:
        eq = System(row)
        jets = (tuple(float(rng.choice(STARTS)) for _ in range(eq.n)) for _ in range(20))
        if eq.asked:
            x0 = eq.asked[0][2]
            begun = eq.beginnings(x0, jets)
            if begun is None:
                return nothing
            starts = [*begun]
        else:
            starts = []
            for i, s in enumerate(jets):
                x0 = places[i % len(places)]
                begun = eq.beginnings(x0, iter([s]))
                assert begun is not None
                starts += begun
        for x, y in dict.fromkeys(starts):
            for far in (FAR, -FAR) if eq.asked else (FAR,):
                found = eq.path(x, y, far)
                if found is not None and found not in runs:
                    runs.append(found)
            if len(runs) >= RUNS:
                break
        if len(runs) < (1 if eq.asked else RUNS):
            return f"{len(runs)} runs only"
        out: dict[str, Any] = {"names": names, "free": eq.many(starts[0][0], eq.asked)}
        out["runs"] = [[f"{v:.12g}" for v in r] for r in runs[:RUNS]]
        ends = eq.ending() if eq.asked else None
    except NothingError:
        return nothing
    except (KeyError, AssertionError, TypeError, *NO_VALUE) as e:
        return f"not read: {type(e).__name__} {e}"
    return out if ends is None else {**out, "ends": ends}


def _same(a: dict[str, Any], b: dict[str, Any]) -> bool:
    if any(a.get(k) != b.get(k) for k in ("solutions", "free", "names")):
        return False
    if len(a["runs"]) != len(b["runs"]) or ("ends" in a) != ("ends" in b):
        return False
    ends = zip(a.get("ends", []), b.get("ends", []), strict=True)
    if any(u != v and abs(float(u) - float(v)) > 1e-4 for u, v in ends):
        return False
    pairs = [
        (float(u), float(v))
        for p, q in zip(a["runs"], b["runs"], strict=True)
        for u, v in zip(p, q, strict=True)
    ]
    return all(math.isclose(u, v, rel_tol=1e-9, abs_tol=1e-9) for u, v in pairs)


def _written(row: dict[str, Any], found: dict[str, Any]) -> Iterator[str]:
    yield "[[ode]]"
    yield f'equation = """{row["equation"]}"""'.replace("\\", "\\\\")
    if "letters" in row:
        inner = ", ".join(f"{k} = '{v}'" for k, v in row["letters"].items())
        yield f"letters = {{ {inner} }}"
    yield "names = [" + ", ".join(f"'{n}'" for n in found["names"]) + "]"
    yield f"free = {found['free']}"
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
    print(f"{len(rows)} systems, {bad} without a reference or with another one")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
