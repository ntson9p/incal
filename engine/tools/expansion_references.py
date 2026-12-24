r"""Oracle references for Laurent, Puiseux and asymptotic expansions (work
package P5.6).

A development tool, not engine code. For every row of
``tests/data/expansions.toml`` it writes back the ``coefficients`` of the
expansion, found with mpmath from values of the function alone.

A row names the ``function``, the ``centre`` with its side (``0^+``,
``\infty``), and the ``scale``: the functions of the expansion without their
coefficients, from the largest on, such as ``\frac{1}{x}, x, x^3``. ``next`` is
the size of the terms that are left out, or is missing when there are none. At
``K`` numbers extremely close to the point, or extremely far out, the values of
the function give ``K`` linear equations for the ``K`` coefficients. The terms
that are left out are smaller than the last digit kept.

Two checks make sure that the scale is complete, since the names in it are only
a proposal:

* a second set of numbers gives the same coefficients, and
* the coefficient of ``next`` does not grow when the numbers come much closer to
  the point. It would, if a larger term were missing in the scale. Without
  ``next`` the terms have to be equal to the function.

With exponential functions of different sizes, ``1 - 2e^{-2x} + \dots``, the
numbers are moderately large ones, and fewer digits are found. ``towards`` is
the point where the numbers are taken when that is not the centre: ``\cosh
\frac{1}{x}`` at 0 is a series in ``\frac{1}{x}``, whose terms get small for a
large ``x``.

The engine's test is ``tests/unit/test_expansion_list.py``.

``--check`` recomputes the references and compares them with the stored
ones, exiting with status 1 on any difference.

Usage (from ``engine/``)::

    python tools/expansion_references.py [--check] [--jobs N] [--only TEXT]
"""

from __future__ import annotations

import argparse
import sys
import tomllib
from collections.abc import Callable, Iterable, Sequence
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import mpmath
import sympy

from incal.oracle import to_sympy
from incal.parse import parse_latex

FILE = Path(__file__).parent.parent / "tests" / "data" / "expansions.toml"
DIGITS = 20
FEWEST = 5
"""The digits that both sets of numbers must agree on."""
MARGIN = 200
START = 1000
HEADER = """\
# Laurent, Puiseux and asymptotic expansions (work package P5.6): exercises of
# the kind of a calculus textbook. The coefficients of the functions in `scale`
# come from values of the function, with mpmath (tools/expansion_references.py).
# `next`: the size of the terms that follow. `digits`: how many of them are right,
# if fewer than 20. `series = true`: the answer has a general term. `apart`: numbers
# at which it also has the value of the function, although the set is without them.
"""

FUNCTIONS: dict[str, Callable[..., Any]] = {
    "exp": mpmath.exp,
    "log": mpmath.log,
    "sin": mpmath.sin,
    "cos": mpmath.cos,
    "tan": mpmath.tan,
    "cot": mpmath.cot,
    "sec": mpmath.sec,
    "csc": mpmath.csc,
    "asin": mpmath.asin,
    "acos": mpmath.acos,
    "atan": mpmath.atan,
    "asec": lambda z: mpmath.acos(1 / z),
    "acsc": lambda z: mpmath.asin(1 / z),
    "acot": lambda z: mpmath.atan(1 / z),
    "sinh": mpmath.sinh,
    "cosh": mpmath.cosh,
    "tanh": mpmath.tanh,
    "coth": mpmath.coth,
    "sech": mpmath.sech,
    "csch": mpmath.csch,
    "asinh": mpmath.asinh,
    "acosh": mpmath.acosh,
    "atanh": mpmath.atanh,
    "acoth": lambda z: mpmath.atanh(1 / z),
    "erf": mpmath.erf,
    "erfc": mpmath.erfc,
    "erfi": mpmath.erfi,
    "Si": mpmath.si,
    "Shi": mpmath.shi,
    "Ei": mpmath.ei,
    "li": mpmath.li,
    "gamma": mpmath.gamma,
    "factorial": mpmath.factorial,
    "loggamma": mpmath.loggamma,
    "polygamma": lambda n, z: mpmath.polygamma(int(n), z),
    "binomial": mpmath.binomial,
    "Abs": abs,
    "sign": mpmath.sign,
}


class ScaleError(ValueError):
    """The scale does not fit the function."""


def value(e: Any, x: Any, at: Any) -> Any:
    """A SymPy expression at a real number, to the working precision. Without
    a real value it is a ``ValueError``: also for ``x^{\\frac{1}{3}}`` with ``x <
    0``, in contrast to ``\\sqrt[3]{x}``."""
    if e == x:
        return at
    if e.is_Rational:
        return mpmath.mpf(int(e.p)) / int(e.q)
    if not e.args:
        return {sympy.pi: mpmath.pi, sympy.E: mpmath.e}[e] + 0
    found = _value(e, x, [value(c, x, at) for c in e.args])
    if isinstance(found, mpmath.mpc) or not mpmath.isfinite(found):
        raise ValueError("no real value")
    return found


def _value(e: Any, x: Any, kids: list[Any]) -> Any:
    if e.is_Add:
        return mpmath.fsum(kids)
    if e.is_Mul:
        return mpmath.fprod(kids)
    if not e.is_Pow:
        return FUNCTIONS[e.func.__name__](*kids)
    base, k = kids
    if base <= 0 and e.exp.has(x):
        raise ValueError("a power of a number that is not positive")
    return base**k


def fit(f: Callable[[Any], Any], scale: Sequence[Callable[[Any], Any]], at: list[Any]) -> list[Any]:
    """The coefficients for which ``\\sum c_k g_k`` has the values of ``f``."""
    rows = [[g(v) for g in scale] for v in at]
    sizes = [max(abs(g) for g in row) for row in rows]
    matrix = mpmath.matrix([[g / s for g in row] for row, s in zip(rows, sizes, strict=True)])
    values = mpmath.matrix([f(v) / s for v, s in zip(at, sizes, strict=True)])
    return list(mpmath.lu_solve(matrix, values))


FAR = (30, 32, 60)
"""The three sets of numbers begin with ``10^{30}``, …"""
LARGE = (24, 25, 40)


def places(where: str, a: Any, count: int, first: int, step: int) -> list[Any]:
    """Numbers close to the point; with ``step`` 0 only moderately large."""
    sign = -1 if where in ("-", "-inf") else 1
    if where in ("inf", "-inf"):
        if not step:
            return [sign * mpmath.mpf(first + 3 * k) for k in range(count)]
        return [sign * mpmath.mpf(10) ** (first + step * k) for k in range(count)]
    return [a + sign * mpmath.mpf(10) ** -(first + step * k) for k in range(count)]


@dataclass(frozen=True)
class Problem:
    """A row, read with SymPy."""

    f: Any
    x: Any
    where: str
    """``+``, ``-``, ``inf`` or ``-inf``."""
    a: str
    scale: list[Any]
    after: Any
    """The size of what follows, or ``None``."""

    @property
    def last(self) -> Any:
        return self.scale[-1] if self.after is None else self.after

    @property
    def every(self) -> list[Any]:
        return [*self.scale, *([] if self.after is None else [self.after])]


def read(row: dict[str, Any]) -> Problem:
    f = to_sympy(parse_latex(row["function"]).expr)
    letters = {str(s): s for s in f.free_symbols}
    x = letters.get(row.get("variable", "x"), sympy.Symbol("x", real=True))
    scale = [named(to_sympy(parse_latex(g).expr), x) for g in row["scale"]]
    after = named(to_sympy(parse_latex(row["next"]).expr), x) if "next" in row else None
    where, a = point(row.get("towards", row.get("centre", "0^+")))
    return Problem(f, x, where, a, scale, after)


def named(g: Any, x: Any) -> Any:
    """The scale with the letter of the function, which may be a whole number."""
    return g.subs({s: x for s in g.free_symbols if s != x})


def point(said: str) -> tuple[str, str]:
    """``("+", "0")`` for ``0^+``, ``("inf", "0")`` for ``\\infty``."""
    if said in (r"\infty", r"-\infty"):
        return ("-inf" if said[0] == "-" else "inf"), "0"
    if said.endswith(("^+", "^-")):
        return said[-1], said[:-2]
    return "+", said


def numbers(q: Problem) -> list[list[Any]]:
    """Three sets of numbers, as many in each as there are coefficients. The
    working precision is set to the digits that they need."""
    mpmath.mp.dps = START
    infinite = q.where in ("inf", "-inf")
    far = mpmath.mpf(10) ** 30 * (-1 if q.where == "-inf" else 1)
    firsts, step = FAR, 4
    if infinite and _exponentials_apart([*q.scale, q.last], q.x, far):
        firsts, step = LARGE, 0
    elif q.after and infinite and _apart(q.scale[0], q.last, q.x, far) < 3 * len(q.scale):
        # powers of \ln x only
        firsts, step = (30_000, 32_000, 60_000), 4000
    at: list[list[Any]] = []
    for _ in range(2):  # the digits depend on the numbers, and they on the digits
        centre = value(to_sympy(parse_latex(q.a).expr), q.x, None)
        at = [places(q.where, centre, len(q.every), first, step) for first in firsts]
        ends = [v for one in at for v in (one[0], one[-1])]  # one of them is the largest
        lost = max(_apart(q.scale[0], q.last, q.x, v) for v in ends)
        mpmath.mp.dps = int(MARGIN + 2 * lost)
    return at


def reference(row: dict[str, Any]) -> tuple[list[str], int] | str:
    """The coefficients of the scale and how many digits are right, or what is
    wrong."""
    try:
        q = read(row)
        at = numbers(q)
        scale = [lambda v, g=g: value(g, q.x, v) for g in q.every]
        found = [fit(lambda v: value(q.f, q.x, v), scale, one) for one in at]
        kept = [found[0][: len(q.scale)], found[1][: len(q.scale)]]
        shown = [_agreed(p, r) for p, r in zip(*kept, strict=True)]
        _complete(q, found, at[2])
        return [c for c, _ in shown], min(d for _, d in shown)
    except Exception as error:
        return f"{type(error).__name__}: {error}"


def _apart(g: Any, h: Any, x: Any, v: Any) -> float:
    """How many digits lie between the sizes of two functions."""
    p, q = abs(value(g, x, v)), abs(value(h, x, v))
    return float(abs(mpmath.log10(p) - mpmath.log10(q))) if p and q else 0.0


def _exponentials_apart(scale: list[Any], x: Any, far: Any) -> bool:
    """``1`` and ``e^{-x}``: the sizes differ by more than powers."""
    return any(_apart(scale[0], g, x, far) > 10**6 for g in scale[1:])


def _agreed(p: Any, q: Any) -> tuple[str, int]:
    """The digits that two results have in common."""
    if max(abs(p), abs(q)) < mpmath.mpf(10) ** -25:
        return "0.0", DIGITS
    digits = DIGITS if p == q else min(int(-mpmath.log10(abs(p - q) / abs(q))), DIGITS)
    if digits < FEWEST:  # the last terms of a scale with logarithms
        raise ScaleError(f"{mpmath.nstr(p, 8)} and {mpmath.nstr(q, 8)}")
    return str(mpmath.nstr(q, digits, strip_zeros=True)), digits


def _complete(q: Problem, found: list[list[Any]], at: list[Any]) -> None:
    """The coefficient of ``next`` does not grow."""
    if q.after is not None:
        one, two = abs(found[0][-1]), abs(found[2][-1])
        if two > 2 * one + mpmath.mpf(10) ** -10:
            raise ScaleError(f"a term is missing: {mpmath.nstr(one, 6)}, {mpmath.nstr(two, 6)}")
        return
    small = mpmath.mpf(10) ** (MARGIN / 2 - mpmath.mp.dps)
    for v in at:
        terms = [c * value(g, q.x, v) for c, g in zip(found[0], q.scale, strict=True)]
        if abs(value(q.f, q.x, v) - mpmath.fsum(terms)) > small * abs(terms[0]):
            raise ScaleError("terms are left")


def _written(row: dict[str, Any], found: list[str], digits: int) -> Iterable[str]:
    yield "[[expansion]]"
    for key in ("function", "variable", "centre", "towards"):
        if key in row:
            yield f"{key} = '{row[key]}'"
    if "degree" in row:
        yield f"degree = {row['degree']}"
    yield f"series = {str(row['series']).lower()}"
    for key, items in (("scale", row["scale"]), ("coefficients", found)):
        yield f"{key} = [" + ", ".join(f"'{v}'" for v in items) + "]"
    if digits < DIGITS:
        yield f"digits = {digits}"
    if "apart" in row:
        yield "apart = [" + ", ".join(f"'{v}'" for v in row["apart"]) + "]"
    if "next" in row:
        yield f"next = '{row['next']}'"


def _same(row: dict[str, Any], new: list[str]) -> bool:
    old = row.get("coefficients", [])
    small = mpmath.mpf(10) ** (3 - row.get("digits", DIGITS))
    pairs = [(mpmath.mpf(p), mpmath.mpf(q)) for p, q in zip(old, new, strict=False)]
    return len(old) == len(new) and all(abs(p - q) <= small * abs(q) for p, q in pairs)


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--only", default="")
    args = parser.parse_args()
    rows = [r for r in tomllib.loads(FILE.read_text())["expansion"] if args.only in r["function"]]
    with ProcessPoolExecutor(args.jobs) as pool:
        found = list(pool.map(reference, rows))
    bad = 0
    lines = []
    for row, one in zip(rows, found, strict=True):
        if isinstance(one, str):
            bad += 1
            print(f"{row['function']} at {row.get('centre', '0^+')}: {one}")
            continue
        if args.check and not _same(row, one[0]):
            bad += 1
            print(f"{row['function']}: stored {row.get('coefficients')}, found {one[0]}")
        lines.append("\n".join([*_written(row, *one), ""]))
    if not (args.check or args.only or bad):
        FILE.write_text(f"{HEADER}\n" + "\n".join(lines))
    print(f"{len(rows)} expansions, {bad} without a reference or with another one")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
