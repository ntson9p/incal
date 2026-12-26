r"""Oracle references for Fourier series (work package P5.16).

A development tool, not engine code. It fills ``tests/data/fourier_series.toml``: for each
``[[series]]``

* ``cos = [a_0, a_1, ...]`` and ``sin = [b_1, b_2, ...]`` by quadrature of
  ``\frac{1}{L}\int f(x)\cos\frac{n\pi x}{L}\,dx`` over ``parts``, the function as a list of
  ``[from, to, value]`` that is written down next to the problem. Two rules of quadrature
  (tanh-sinh, Gauss-Legendre) have to agree. For a sine or a cosine series the function is
  continued as an odd or an even one.
* ``jumps = [x, value, ...]``: the ends of the parts at which the two one-sided limits differ,
  with the value in the middle.

``letters`` are the numbers for the letters of a problem. Nothing of the engine is used but
its LaTeX parser. ``--check`` recomputes everything and compares it with the stored numbers,
exiting with status 1 on any difference.

Usage (from ``engine/``)::

    python tools/fourier_series_references.py [--check | --new] [--jobs N] [--only TEXT]
"""

from __future__ import annotations

import argparse
import sys
import tomllib
from collections.abc import Callable
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from itertools import pairwise
from pathlib import Path
from typing import Any

import mpmath
import sympy

from incal.oracle import to_sympy
from incal.parse import parse_latex

FILE = Path(__file__).parent.parent / "tests" / "data" / "fourier_series.toml"
CLOSE = mpmath.mpf(10) ** -15
WAVES = 8
SHOWN = 18
DIGITS = 40

type Num = Any


def expression(latex: str, row: dict[str, Any]) -> Any:
    """LaTeX as SymPy has it, with numbers for the letters"""
    e = to_sympy(parse_latex(latex).expr)
    letters = {n: sympy.Rational(x) for n, x in row.get("letters", {}).items()}
    return e.subs({s: letters[s.name] for s in e.free_symbols if s.name in letters})


def number(latex: str, row: dict[str, Any]) -> Num:
    return mpmath.mpf(sympy.N(expression(latex, row), DIGITS))


def parts_of(row: dict[str, Any]) -> list[tuple[Num, Num, Callable[[Num], Num]]]:
    out = []
    for low, high, value in row["parts"]:
        e = expression(value, row)
        names = sorted(e.free_symbols, key=str)
        if len(names) > 1:
            raise ValueError(f"letters without a number in {row['problem']}")
        f = sympy.lambdify(names[0] if names else sympy.Symbol("x"), e, "mpmath")
        out.append((number(low, row), number(high, row), f))
    return out


def area(f: Callable[[Num], Num], a: Num, b: Num, cuts: int) -> Num:
    """The integral by two rules, which have to agree"""
    places = [a + (b - a) * k / cuts for k in range(cuts + 1)]
    first = mpmath.quad(f, places, method="tanh-sinh")
    second = mpmath.quad(f, places, method="gauss-legendre", maxdegree=9)
    if abs(first - second) > CLOSE * max(1, abs(first)):
        raise ValueError(f"two rules of quadrature differ: {first}, {second}")
    return first


def limit(f: Callable[[Num], Num], at: Num, side: int) -> Num:
    try:
        return mpmath.mpf(f(at))
    except (ZeroDivisionError, ValueError):
        return mpmath.mpf(f(at + side * mpmath.mpf(10) ** -30))


def reference(row: dict[str, Any]) -> dict[str, list[str]]:
    with mpmath.workdps(DIGITS):
        return of_parts(parts_of(row), row.get("task", "fourier_series"))


def of_parts(parts: list[tuple[Num, Num, Callable[[Num], Num]]], task: str) -> dict[str, list[str]]:
    """The coefficients and the jumps, at the working precision of the caller"""
    half = task in ("fourier_sine_series", "fourier_cosine_series")
    low, high = parts[0][0], parts[-1][1]
    length = high if half else (high - low) / 2
    front = (2 if half else 1) / length
    cos, sin = [], []
    for n in range(WAVES + 1):
        for fn, out in ((mpmath.cos, cos), (mpmath.sin, sin)):
            total = mpmath.mpf(0)
            for a, b, f in parts:
                speed = n * mpmath.pi / length
                total += area(lambda x, f=f, w=speed, g=fn: f(x) * g(w * x), a, b, 1 + n)  # type: ignore[misc]
            out.append(total * front)
    if task == "fourier_sine_series":
        cos = [mpmath.mpf(0)] * len(cos)
    if task == "fourier_cosine_series":
        sin = [mpmath.mpf(0)] * len(sin)
    jumps: list[Num] = []
    first, last = limit(parts[0][2], low, 1), limit(parts[-1][2], high, -1)
    ends = {"fourier_sine_series": (-first, -last), "fourier_cosine_series": (first, last)}
    before, after = ends.get(task, (last, first))
    sides = [(low, before, first)]
    for (_, at, f), (_, _, g) in pairwise(parts):
        sides.append((at, limit(f, at, -1), limit(g, at, 1)))
    sides.append((high, last, after))
    for at, below, above in sides:
        if abs(below - above) > CLOSE:
            jumps += [at, (below + above) / 2]
    return {
        "cos": [shown(v) for v in cos],
        "sin": [shown(v) for v in sin[1:]],
        "jumps": [shown(v) for v in jumps],
    }


def shown(v: Num) -> str:
    return "0" if abs(v) < CLOSE else mpmath.nstr(v, SHOWN)


def _one(row: dict[str, Any], *, check: bool) -> tuple[str, dict[str, list[str]] | None]:
    """What is wrong, and the reference"""
    try:
        found = reference(row)
    except Exception as why:
        return f"{type(why).__name__}: {why}", None
    if not check:
        return "", found
    for key, values in found.items():
        stored = row.get(key, [])
        if len(stored) != len(values):
            return f"{key}: another number of values", found
        for u, v in zip(stored, values, strict=True):
            a, b = mpmath.mpf(u), mpmath.mpf(v)
            if abs(a - b) > mpmath.mpf(10) ** -13 * max(1, abs(b)):
                return f"{key}: {u} is stored, {v} was found", found
    return "", found


def written(rows: list[dict[str, Any]], head: str) -> str:
    out = [head.rstrip("\n"), ""]
    for row in rows:
        out.append("[[series]]")
        out.append(f"problem = '{row['problem']}'")
        if "task" in row:
            out.append(f"task = '{row['task']}'")
        parts = ", ".join("[" + ", ".join(f"'{e}'" for e in p) + "]" for p in row["parts"])
        out.append(f"parts = [{parts}]")
        if "letters" in row:
            letters = ", ".join(f"{k} = '{v}'" for k, v in row["letters"].items())
            out.append(f"letters = {{ {letters} }}")
        for key in ("cos", "sin", "jumps"):
            if key in row:
                out.append(f"{key} = [{', '.join(repr(v) for v in row[key])}]")
        out.append("")
    return "\n".join(out)


def main() -> int:
    ask = argparse.ArgumentParser(description=__doc__.splitlines()[0] if __doc__ else "")
    ask.add_argument("--check", action="store_true", help="compare with the stored numbers")
    ask.add_argument("--new", action="store_true", help="only problems without numbers")
    ask.add_argument("--jobs", type=int, default=4)
    ask.add_argument("--only", default="", help="only problems with this text")
    args = ask.parse_args()
    text = FILE.read_text()
    head = "\n".join(x for x in text.split("[[series]]")[0].splitlines())
    rows = tomllib.loads(text)["series"]
    chosen = [r for r in rows if args.only in r["problem"] and not (args.new and "cos" in r)]
    wrong = 0
    with ProcessPoolExecutor(args.jobs) as pool:
        found = list(pool.map(partial(_one, check=args.check), chosen))
    for row, (why, values) in zip(chosen, found, strict=True):
        if why:
            wrong += 1
            print(f"{row['problem']}: {why}")
        elif values is not None:
            row.update(values)
    print(f"{len(chosen)} problems, {wrong} with a problem")
    if not args.check:
        FILE.write_text(written(rows, head))
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
