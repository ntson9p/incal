r"""Oracle references for differential equations that are solved by a series (work package P5.13).

A development tool, not engine code. For every row of ``tests/data/ode_series.toml`` (an
``equation``, with given values when it has some, the place ``about`` of the series, and
numbers for its ``letters``) it writes back

* ``near``: solutions followed by numbers at places very close to ``about``. Every entry is
  ``[t1, y(a + t1), t2, y(a + t2), …]`` (with two functions ``[t1, x, y, t2, x, y, …]``) with
  :data:`DIGITS` digits, first for places :data:`WIDE` apart, then for places ten times
  closer. The first terms of a series up to ``O((x-a)^n)`` must have an error that gets
  ``10^n`` times smaller from the first to the second, which no wrong term does.
* ``values``: with given values and no letters, the solution at some places farther away.
* ``exponents``: where the factor of the highest derivative is 0 at ``about``, the powers of
  ``x - a`` with which the solutions of the linear equation start (the roots of its indicial
  equation); the solutions followed are then those with ``y = 1`` and other slopes at the
  first place.

The equation is read by the engine's parser and handed to SymPy; from there on nothing of
the engine is used. The solutions are followed with the method of Gragg, Bulirsch and
Stoer in mpmath, with more digits than are written.

The engine's test is ``tests/unit/test_series_odes.py``.

``--check`` recomputes the references and compares them with the stored ones, exiting with
status 1 on any difference.

Usage (from ``engine/``)::

    python tools/ode_series_references.py [--check] [--jobs N] [--only TEXT]
"""

from __future__ import annotations

import argparse
import sys
import tomllib
from collections.abc import Callable, Iterator, Sequence
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path
from typing import Any

import mpmath
import sympy

from incal.oracle import to_sympy
from incal.parse import ParseError, parse_latex
from incal.router import RouteError, route

FILE = Path(__file__).parent.parent / "tests" / "data" / "ode_series.toml"
DIGITS = 45
WORK = 75
WIDE = (Fraction(1, 100), Fraction(1, 1000))
PLACES = 6
"""Places on one solution: more than the constants of an equation of the fourth order."""
MOST = 50
PARTS = 5
"""Between two places, where one of them can be close to a singular one."""
FAR = (Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(2))
FAR_DIGITS = 15
LARGE = 1000
STARTS = (("0.9", "-0.7", "0.4", "0.3"), ("-1.2", "0.6", "0.8", "-0.5"))
"""Values at the place itself, for two solutions, where none are given."""
POSITIVE = (("0.9", "0.7", "0.4", "0.3"), ("1.3", "0.6", "0.8", "0.5"))
"""The same for an equation with a root or a logarithm."""
FAILS = (ValueError, ZeroDivisionError, OverflowError, ArithmeticError)
HEADER = """\
# Differential equations solved by a series: exercises of the kind of a textbook (work
# package P5.13). `about` is the place of the series (a = 0 without it), `near` are places
# [t1, y(a + t1), t2, y(a + t2), ...] on one solution, very close to it, `values` are places
# [x1, y(x1), ...] farther away, and `exponents` are the powers with which the solutions
# start at a singular place, all found by numbers without the engine
# (tools/ode_series_references.py). `names` are the functions and their variable, `letters`
# are the numbers for the letters of an equation.
"""

type State = list[mpmath.mpf]
type Rate = Callable[[mpmath.mpf, State], State]


class Flow:
    """``y_i^{(n_i)} = g_i(x, y_1, y_1', …)`` with numbers for the letters."""

    def __init__(self, row: dict[str, Any]) -> None:
        ode = route(parse_latex(row["equation"]).expr, "auto").ode
        assert ode is not None
        self.names = [*ode.names, ode.x.name]
        self.x = sympy.Symbol("x_")
        self.numbers = {
            sympy.Symbol(m): sympy.Rational(v) for m, v in row.get("letters", {}).items()
        }
        self.about = self.number(sympy.Rational(row.get("about", "0")))
        self.orders = [*ode.orders]
        x = to_sympy(ode.x)
        gaps = [(to_sympy(eq.lhs) - to_sympy(eq.rhs)).doit() for eq in ode.equations]
        for i, name in enumerate(ode.names):
            f = to_sympy(ode.function(name))
            for k in range(self.orders[i], 0, -1):
                gaps = [g.subs(sympy.Derivative(f, (x, k)), jet(i, k)) for g in gaps]
            gaps = [g.subs(f, jet(i, 0)) for g in gaps]
        self.gaps = [self.plain(g.subs(x, self.x)) for g in gaps]
        tops = [jet(i, n) for i, n in enumerate(self.orders)]
        (found,) = sympy.solve(self.gaps, tops, dict=True)
        self.tops = [found[t] for t in tops]
        self.states = [jet(i, k) for i, n in enumerate(self.orders) for k in range(n)]
        self.rates = [
            sympy.lambdify([self.x, self.states], t, "mpmath", cse=True) for t in self.tops
        ]
        self.given = [
            (ode.names.index(g.name), g.order, *map(self.value_of, (g.at, g.value)))
            for g in ode.given
        ]

    def plain(self, e: Any) -> Any:
        e = e.subs({s: sympy.Symbol(s.name) for s in e.free_symbols})
        return e.subs(self.numbers)

    def number(self, e: Any) -> mpmath.mpf:
        return mpmath.mpf(str(sympy.N(e, mpmath.mp.dps + 10)))

    def value_of(self, e: Any) -> mpmath.mpf:
        return self.number(self.plain(to_sympy(e)))

    def rate(self, x: mpmath.mpf, y: State) -> State:
        out, start = [], 0
        for n, f in zip(self.orders, self.rates, strict=True):
            out += [*y[start + 1 : start + n], mpmath.mpf(f(x, y))]
            start += n
        return out

    def path(self, x0: mpmath.mpf, y0: State, at: Sequence[mpmath.mpf]) -> list[State]:
        """The functions at the places ``at``, which go on in one direction."""
        found = []
        for x in at:
            y0 = y0 if x == x0 else self.moved(x0, y0, x)
            x0 = x
            found.append([y0[sum(self.orders[:i])] for i in range(len(self.orders))])
        return found

    def moved(self, x0: mpmath.mpf, y0: State, x: mpmath.mpf) -> State:
        for k in range(PARTS):
            here, there = (x0 + j * (x - x0) / PARTS for j in (k, k + 1))
            y0 = _extrapolated(self.rate, here, y0, there, DIGITS + 8)
        return y0

    # -- singular places -----------------------------------------------------
    def exponents(self) -> list[mpmath.mpf] | None:
        """The roots of the indicial equation, where the place is singular."""
        if len(self.orders) != 1:
            return None
        (n,), (gap,) = self.orders, self.gaps
        a = sympy.nsimplify(self.about)
        lead = sympy.cancel(sympy.diff(gap, jet(0, n)))
        rates = [sympy.cancel(sympy.diff(gap, jet(0, k)) / lead).subs(self.x, a) for k in range(n)]
        if lead.subs(self.x, a) not in {0, sympy.zoo, sympy.nan} and not any(
            r.has(sympy.zoo, sympy.nan) for r in rates
        ):
            return None
        r, t = sympy.Symbol("r"), sympy.Symbol("t", positive=True)
        total = 0
        for k in range(n + 1):
            p = sympy.cancel(sympy.diff(gap, jet(0, k)) / lead).subs(self.x, a + t)
            total += sympy.ff(r, k) * sympy.limit(p * t ** (n - k), t, 0)
        roots = sympy.roots(sympy.Poly(sympy.expand(sympy.expand_func(total)), r))
        found = [self.number(v) for v, many in roots.items() for _ in range(many)]
        return sorted(found, reverse=True)


def jet(i: int, k: int) -> Any:
    return sympy.Symbol(f"u_{i}_{k}")


# -- one row ---------------------------------------------------------------------------------------
def reference(row: dict[str, Any]) -> dict[str, Any] | str:
    with mpmath.workdps(WORK):
        try:
            return _reference(row)
        except (ParseError, RouteError) as e:  # these cannot go to another process
            return f"not read: {e}"
        except (AssertionError, KeyError, TypeError, *FAILS) as e:
            return f"not followed: {type(e).__name__} {e}"


def _reference(row: dict[str, Any]) -> dict[str, Any] | str:
    flow = Flow(row)
    a, count = flow.about, sum(flow.orders)
    out: dict[str, Any] = {"names": flow.names}
    roots = flow.exponents()
    if roots is not None:
        out["exponents"] = [mpmath.nstr(r, FAR_DIGITS) for r in roots]
    near = []
    starts = [] if roots is not None else _starts(flow, count)
    for wide in WIDE:
        h = mpmath.mpf(wide.numerator) / wide.denominator
        places = [k * h for k in range(1, PLACES + 1)]
        begun: list[tuple[mpmath.mpf, State]] = [(a, s) for s in starts]
        if roots is not None:
            begun = [
                (
                    a + h,
                    [mpmath.mpf(1), *(mpmath.mpf(v) / h**k for k, v in enumerate(s[1:count], 1))],
                )
                for s in STARTS
            ]
        for x0, y0 in begun:
            found = flow.path(x0, y0, [a + t for t in places])
            near.append([v for t, ys in zip(places, found, strict=True) for v in (t, *ys)])
    out["near"] = [[mpmath.nstr(v, DIGITS) for v in run] for run in near]
    if len(flow.given) == count and roots is None and not flow.numbers:
        values = _far(flow, a, starts[0], FAR)
        if values:
            out["values"] = values
    return out


def values(row: dict[str, Any], far: Sequence[Fraction]) -> list[str]:
    """Places and values of the solution with given starting values, as far as it goes."""
    with mpmath.workdps(WORK):
        flow = Flow(row)
        if not flow.given or len(flow.given) != sum(flow.orders) or flow.numbers:
            return []
        flow.about = flow.given[0][2]
        return _far(flow, flow.about, _starts(flow, sum(flow.orders))[0], far)


def _starts(flow: Flow, count: int) -> list[State]:
    """The values at the place, given or chosen."""
    said = {(i, k): v for i, k, at, v in flow.given if at == flow.about}
    if len(said) != len(flow.given):
        raise ValueError("values at another place")
    keys = [(i, k) for i, n in enumerate(flow.orders) for k in range(n)]
    for table in (STARTS, POSITIVE):
        found = [
            [said.get(key, mpmath.mpf(v)) for key, v in zip(keys, s, strict=False)] for s in table
        ]
        try:
            for s in found:
                flow.rate(flow.about, s)
        except (TypeError, *FAILS):  # a value that is not real
            continue
        return found[:1] if len(said) == count else found
    raise ValueError("no values at the place")


def _far(flow: Flow, a: mpmath.mpf, start: State, places: Sequence[Fraction]) -> list[str]:
    out: list[mpmath.mpf] = []
    x, y = a, start
    with mpmath.workdps(30):
        for far in places:
            at = a + mpmath.mpf(far.numerator) / far.denominator
            try:
                for part in (1, 2, 3, 4):
                    y = _along(flow.rate, x + (part - 1) * (at - x) / 4, y, x + part * (at - x) / 4)
            except (TypeError, *FAILS):
                break
            if max(map(abs, y)) > LARGE:
                break
            x = at
            out += [at, *(y[sum(flow.orders[:i])] for i in range(len(flow.orders)))]
    return [mpmath.nstr(v, FAR_DIGITS) for v in out]


def _along(rate: Rate, x: mpmath.mpf, y: State, at: mpmath.mpf, halves: int = 6) -> State:
    """The solution at ``at``, with shorter steps where it changes fast, as next to a pole"""
    try:
        return _extrapolated(rate, x, y, at, 20)
    except ArithmeticError:
        if not halves:
            raise
    middle = (x + at) / 2
    return _along(rate, middle, _along(rate, x, y, middle, halves - 1), at, halves - 1)


def _extrapolated(rate: Rate, x: mpmath.mpf, y: State, at: mpmath.mpf, digits: int) -> State:
    """The solution at ``at``: the midpoint method with 2, 4, 6, … steps, and the limit for more
    and more steps. The error of the midpoint method is a series in the square of the step."""
    before: list[State] = []
    for level in range(1, MOST + 1):
        row = [_midpoints(rate, x, y, at, 2 * level)]
        for j, old in enumerate(before, 1):
            p = mpmath.mpf(level) ** 2 / mpmath.mpf(level - j) ** 2 - 1
            row.append([v + (v - w) / p for v, w in zip(row[-1], old, strict=True)])
        if before and _gap(row[-1], before[-1]) < mpmath.mpf(10) ** -digits:
            return row[-1]
        before = row
    raise ArithmeticError("the solution is not smooth")


def _gap(a: State, b: State) -> mpmath.mpf:
    return max(abs(v - w) / (1 + abs(v)) for v, w in zip(a, b, strict=True))


def _midpoints(rate: Rate, x: mpmath.mpf, y: State, at: mpmath.mpf, many: int) -> State:
    h = (at - x) / many

    def moved(z: State, part: mpmath.mpf, k: State) -> State:
        return [v + part * w for v, w in zip(z, k, strict=True)]

    old, new = y, moved(y, h, rate(x, y))
    for i in range(1, many):
        old, new = new, moved(old, 2 * h, rate(x + i * h, new))
        if max(map(abs, new)) > LARGE**2:
            raise ArithmeticError("the solution has no bound")
    last = moved(new, h, rate(at, new))
    return [(v + w) / 2 for v, w in zip(old, last, strict=True)]


# -- the file --------------------------------------------------------------------------------------
KEYS = ("equation", "about", "letters")
"""What is written by hand."""


def _same(a: dict[str, Any], b: dict[str, Any]) -> bool:
    if set(a) != set(b) or a["names"] != b["names"] or len(a["near"]) != len(b["near"]):
        return False
    pairs = [(a.get(k, []), b.get(k, [])) for k in ("exponents", "values")]
    pairs += list(zip(a["near"], b["near"], strict=True))
    with mpmath.workdps(DIGITS):
        return all(
            len(p) == len(q)
            and all(
                mpmath.almosteq(
                    mpmath.mpf(u), mpmath.mpf(v), mpmath.mpf(10) ** (3 - min(len(u), DIGITS))
                )
                for u, v in zip(p, q, strict=True)
            )
            for p, q in pairs
        )


def _written(row: dict[str, Any], found: dict[str, Any]) -> Iterator[str]:
    yield "[[ode]]"
    yield f'equation = """{row["equation"]}"""'.replace("\\", "\\\\")
    if "about" in row:
        yield f"about = '{row['about']}'"
    if "letters" in row:
        inner = ", ".join(f"{k} = '{v}'" for k, v in row["letters"].items())
        yield f"letters = {{ {inner} }}"
    yield "names = [" + ", ".join(f"'{n}'" for n in found["names"]) + "]"
    if "exponents" in found:
        yield "exponents = [" + ", ".join(f"'{v}'" for v in found["exponents"]) + "]"
    if "values" in found:
        yield "values = [" + ", ".join(f"'{v}'" for v in found["values"]) + "]"
    yield "near = ["
    for r in found["near"]:
        yield "    ["
        many = len(found["names"])
        for i in range(0, len(r), many):
            yield "        " + ", ".join(f"'{v}'" for v in r[i : i + many]) + ","
        yield "    ],"
    yield "]"


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--only", default="")
    args = parser.parse_args()
    rows = tomllib.loads(FILE.read_text(encoding="utf-8"))["ode"]
    asked = [r for r in rows if args.only in r["equation"]]
    with ProcessPoolExecutor(args.jobs) as pool:
        found = [*pool.map(reference, [{k: r[k] for k in KEYS if k in r} for r in asked])]
    bad = 0
    new = {}
    for row, ref in zip(asked, found, strict=True):
        if isinstance(ref, str):
            print(f"{row['equation']}: {ref}")
            bad += 1
        elif args.check:
            stored = {k: v for k, v in row.items() if k not in KEYS}
            if not stored or not _same(stored, ref):
                print(f"{row['equation']}: another reference")
                bad += 1
        else:
            new[id(row)] = ref
    if not args.check and not bad:
        blocks = [
            "\n".join(_written(r, new.get(id(r)) or {k: v for k, v in r.items() if k not in KEYS}))
            for r in rows
        ]
        FILE.write_text(HEADER + "\n" + "\n\n".join(blocks) + "\n", encoding="utf-8")
    print(f"{len(asked)} equations, {bad} without a (matching) reference")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
