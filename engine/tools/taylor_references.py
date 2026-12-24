r"""Oracle references for Taylor series and polynomials (work package P5.5).

A development tool, not engine code. For every row of ``tests/data/taylor.toml``
(a ``function``, the ``centre``, sometimes the ``degree`` asked for) it writes
back

* ``coefficients``: the first :data:`KEPT` coefficients of the powers of ``x -
  a`` to :data:`DIGITS` digits;
* ``holds``: numbers ``x`` at which the Taylor series converges to the value of
  the function, and ``fails``: numbers at which it does not, or at which the
  function has no value.

Two ways have to give the same coefficients: Cauchy's integral ``\frac{1}{2\pi
i}\oint \frac{f(z)}{(z-a)^{n+1}} dz`` by :data:`POINTS` values of the function on
a circle, with mpmath, and SymPy's ``series`` for the first ones. An absolute
value ``|u|`` is ``u`` or ``-u`` near ``a``.

A row names the ``ends``, the places where the answer may change. The numbers
looked at are these, numbers close to them on both sides, and numbers between
and beyond them. Away from the ends the first :data:`MANY` terms are added up
and compared with the function, or they grow. At an end ``x = e`` the size of the
terms is fitted, ``C n^{-p}``: the series converges for ``p > 1``. Terms with
different signs are first added in groups. Then the sum is the value of the
function there, if it has one (Abel's theorem).

In ``apart`` a row names ends at which the Taylor series converges, but not each
of the sums that it is written with: ``\ln(1+x+x^2) = \sum \frac{x^n}{n} - \sum
\frac{x^{3n}}{n}`` at ``x = 1``.

The engine's test is ``tests/unit/test_taylor_list.py``.

``--check`` recomputes the references and compares them with the stored
ones, exiting with status 1 on any difference.

Usage (from ``engine/``)::

    python tools/taylor_references.py [--check] [--jobs N] [--only TEXT]
"""

from __future__ import annotations

import argparse
import json
import sys
import tomllib
from collections.abc import Iterable
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import pairwise
from pathlib import Path
from typing import Any

import mpmath
import sympy

sys.path.insert(0, str(Path(__file__).parent))

import series_value_references as values

from incal.oracle import to_sympy
from incal.parse import parse_latex

FILE = Path(__file__).parent.parent / "tests" / "data" / "taylor.toml"
DIGITS = 20
KEPT = 13
"""The coefficients of the powers 0 to 12."""
BY_SYMPY = 6
SECONDS = 20
WORKING = 130
"""Decimal digits: with a circle of 0.7 of the radius, the 300th coefficient
loses 46 of them."""
MANY = 300
POINTS = 1024
CLEAR = mpmath.mpf(1) / 100
CLOSE = mpmath.mpf(10) ** -12
SMALL = mpmath.mpf(10) ** -5
NEAR = Fraction(1, 8)
HEADER = """\
# Taylor series and Taylor polynomials: the coefficients, and where the series
# is equal to the function (work package P5.5): exercises of the kind of a
# calculus textbook. The references come from mpmath and SymPy
# (tools/taylor_references.py). `series = false`: a polynomial is expected, not
# a general term.
"""

FUNCTIONS = {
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
    "sinh": mpmath.sinh,
    "cosh": mpmath.cosh,
    "tanh": mpmath.tanh,
    "asinh": mpmath.asinh,
    "acosh": mpmath.acosh,
    "atanh": mpmath.atanh,
    "erf": mpmath.erf,
    "erfc": mpmath.erfc,
    "erfi": mpmath.erfi,
    "Si": mpmath.si,
    "Shi": mpmath.shi,
}


def _at(e: Any, x: Any, z: Any) -> Any:
    """A SymPy expression at a complex number."""
    if e == x:
        return z
    if not e.has(x):
        re, im = e.evalf(WORKING).as_real_imag()
        return mpmath.mpc(mpmath.mpf(str(re)), mpmath.mpf(str(im)))
    kids = [_at(c, x, z) for c in e.args]
    if e.is_Add:
        return mpmath.fsum(kids)
    if e.is_Mul:
        return mpmath.fprod(kids)
    if e.is_Pow:
        return kids[0] ** kids[1]
    return FUNCTIONS[e.func.__name__](kids[0])


def _by_circle(f: Any, x: Any, a: Any, r: Any) -> list[Any]:
    """``c_n r^n`` for ``n < MANY``, from the values at the points of a circle
    with radius ``r``; the values below the axis are the conjugates."""
    half = POINTS // 2
    turn = [mpmath.expjpi(mpmath.mpf(2 * k) / POINTS) for k in range(POINTS)]
    upper = [_at(f, x, a + r * turn[k]) for k in range(half + 1)]
    return [
        (
            mpmath.re(upper[0])
            + (-1) ** n * mpmath.re(upper[half])
            + 2 * mpmath.fsum(mpmath.re(upper[k] * turn[-k * n % POINTS]) for k in range(1, half))
        )
        / POINTS
        for n in range(MANY)
    ]


def _by_sympy(f: Any, x: Any, a: Any, many: int) -> list[Any] | None:
    h = sympy.Symbol("h", real=True)
    moved = f.subs(x, a + h)
    s = values._within(SECONDS, lambda: sympy.series(moved, h, 0, many).removeO())
    if s is None:
        return None
    s = sympy.expand(s)
    return [mpmath.mpf(str(s.coeff(h, k).evalf(40))) for k in range(many)]


def _without_absolute_values(f: Any, x: Any, a: Any) -> Any:
    """The same function near ``a``, without ``|u|`` and ``\\operatorname{sign}
    u`` (SymPy writes ``\\sqrt[3]{u}`` with them)."""
    for u in {*f.find(sympy.Abs), *f.find(sympy.sign)}:
        side = u.args[0].subs(x, a).evalf(30)
        if not side.is_real or side == 0:
            raise ValueError(f"{u} at the centre")
        sign = 1 if side > 0 else -1
        f = f.subs(u, sign * u.args[0] if isinstance(u, sympy.Abs) else sign)
    return f


def _places(ends: list[Any], a: Any) -> list[Any]:
    """Numbers close to the ends, and between and beyond them."""
    middle = Fraction(float(sympy.N(a, 30)))
    if all(e == a for e in ends):
        near = [middle + Fraction(p, 12) for p in (-24, -16, -4, 3, 12, 21)]
        return [sympy.Rational(*_simple(f)) for f in near]
    numbers = sorted(Fraction(float(sympy.N(e, 30))) for e in ends)
    far = max(abs(n - middle) for n in numbers)
    found = []
    for e in numbers:
        found += [e - far * NEAR, e + far * NEAR]
    for p, q in pairwise(sorted({*numbers, middle})):
        found += [p + (q - p) * d for d in (Fraction(1, 3), Fraction(3, 4))]
    found += [numbers[0] - far, numbers[-1] + far, middle - far / 2, middle + far / 2]
    exact = {sympy.Rational(*_simple(f)) for f in found}
    return sorted(v for v in exact if v not in ends)


def _simple(f: Fraction) -> tuple[int, int]:
    g = f.limit_denominator(240)
    return g.numerator, g.denominator


def _value(f: Any, x: Any, v: Any) -> Any:
    """The real value of the function; ``None`` when it has none."""
    try:
        found = f.subs(x, v)
        if found.has(sympy.zoo, sympy.nan, sympy.oo):
            return None
        re, im = found.evalf(40).as_real_imag()
        if abs(im) > sympy.Rational(1, 10**30):
            return None
        return mpmath.mpf(str(re))
    except (TypeError, ValueError, ZeroDivisionError):
        return None


def _terms(scaled: list[Any], step: Any) -> list[Any]:
    """``c_n (x-a)^n`` for ``step = (x-a)/r``."""
    out, power = [], mpmath.mpf(1)
    for c in scaled:
        out.append(c * power)
        power *= step
    return out


def _at_end(terms: list[Any], noise: Any) -> bool:
    """Whether the terms at an end of the interval have a sum. They are added
    in groups that all have the same sign (``1 - \\frac{1}{2}``, ``\\frac{1}{3} -
    \\frac{1}{4}``, …), and the size of these is fitted."""
    kept = [(n, t) for n, t in enumerate(terms) if n and abs(t) > noise]
    if not kept or kept[-1][0] < MANY // 2:
        return True  # a polynomial
    sizes = [abs(t) for _, t in kept]
    if max(sizes[-12:]) >= max(sizes[len(kept) // 4 :][:12]) * (1 - CLEAR):
        return False  # they do not tend to 0
    for group in (1, 2, 3, 4, 6, 8, 12):
        whole = [kept[i : i + group] for i in range(len(kept) % group, len(kept), group)]
        sums = [mpmath.fsum(t for _, t in g) for g in whole][len(whole) // 4 :]
        middle = [mpmath.fsum(n for n, _ in g) / group for g in whole][len(whole) // 4 :]
        falls = all(abs(d) <= abs(c) * (1 + CLEAR) for c, d in pairwise(sums))
        if len(sums) < 4 or not falls or len({mpmath.sign(c) for c in sums}) > 1:
            continue
        spots = [0, len(sums) // 2, len(sums) - 1]
        rows = [[-mpmath.ln(middle[i]), 1, 1 / middle[i]] for i in spots]
        p = mpmath.lu_solve(rows, [mpmath.ln(abs(sums[i])) for i in spots])[0]
        return bool(p > 1 + CLEAR)
    raise ValueError("signs without a pattern")


def _holds(f: Any, x: Any, v: Any, terms: list[Any], noise: Any) -> bool:
    """``noise``, the size of a wrong 0, is only given at an end."""
    value = _value(f, x, v)
    if noise is not None:
        return value is not None and _at_end(terms, noise)
    early = max(abs(t) for t in terms[MANY // 4 : MANY // 2])
    late = max(abs(t) for t in terms[3 * MANY // 4 :])
    if late > 1 and late > early:
        return False
    if late > SMALL:
        raise ValueError(f"neither small nor large terms at {v}")
    if value is None:
        return False
    rest = max(100 * late, CLOSE * (1 + abs(value)))  # 16 terms of the last size at most
    return bool(abs(mpmath.fsum(terms) - value) < rest)


def _reference(row: dict[str, Any]) -> dict[str, Any] | str:
    mpmath.mp.dps = WORKING
    try:
        f = to_sympy(parse_latex(row["function"]).expr)
        letters = {s.name: s for s in f.free_symbols}
        x = letters.get(row.get("variable", "x"), sympy.Symbol("x", real=True))
        a = _number(row.get("centre", "0"))
        many = min(row.get("degree", KEPT - 1), KEPT - 1) + 1
        near = _without_absolute_values(f, x, a)
        exact = _by_sympy(near, x, a, min(many, BY_SYMPY))
        where = mpmath.mpf(str(a.evalf(WORKING)))
        ends = {_number(e): e for e in row.get("ends", [])}
        gaps = [abs(mpmath.mpf(str(e.evalf(WORKING))) - where) for e in ends]
        inside = min((g for g in gaps if g > 0), default=None)
        if inside is not None:
            sizes = [inside * 7 / 10]
        else:  # an entire function, or one with a pole that the row does not name
            sizes = [mpmath.mpf(39) / 10 / 2**k for k in range(6)]
        for r in sizes:
            scaled = _by_circle(near, x, where, r)
            coefficients = [c / r**n for n, c in enumerate(scaled[:many])]
            if exact is None or all(map(_close, exact, coefficients)):
                break
        else:
            raise ValueError(f"different coefficients: {exact[0]}, {coefficients[0]}, …")
        noise = mpmath.mpf(10) ** -60 * max(abs(c) for c in scaled)
        if exact is None:
            if inside is None:
                raise ValueError("no series from SymPy, and no size for the circle")
            print(f"{row['function']}: no series from SymPy", file=sys.stderr, flush=True)
        out: dict[str, Any] = {
            "coefficients": [_shown(c) for c in coefficients],
            "holds": [],
            "fails": [],
        }
        if not row.get("series", True) or "degree" in row:
            return out
        for v in [*ends, *_places(list(ends), a)]:
            step = (mpmath.mpf(str(v.evalf(WORKING))) - where) / r
            try:
                good = _holds(f, x, v, _terms(scaled, step), noise if v in ends else None)
            except Exception as error:
                raise ValueError(f"at {v}: {type(error).__name__}: {error}") from error
            if inside is None and not good and _value(f, x, v) is not None:
                raise ValueError(f"at {v}: too few terms, or an end is missing")
            out["holds" if good else "fails"].append(ends.get(v, str(v)))
        return out
    except Exception as error:
        return f"{type(error).__name__}: {error}"


def _close(p: Any, q: Any) -> bool:
    return bool(abs(p - q) <= mpmath.mpf(10) ** -25 * (1 + abs(p)))


def _shown(c: Any) -> str:
    small = abs(c) < mpmath.mpf(10) ** -40
    return "0.0" if small else str(mpmath.nstr(c, DIGITS, strip_zeros=True))


def _number(latex: str) -> Any:
    return to_sympy(parse_latex(latex).expr)


def _same(a: dict[str, Any], b: dict[str, Any]) -> bool:
    if any(a.get(k, []) != b[k] for k in ("holds", "fails")):
        return False
    one, two = a.get("coefficients", []), b["coefficients"]
    return len(one) == len(two) and all(
        abs(mpmath.mpf(p) - mpmath.mpf(q)) <= mpmath.mpf(10) ** -17 * (1 + abs(mpmath.mpf(q)))
        for p, q in zip(one, two, strict=True)
    )


def _written(row: dict[str, Any], found: dict[str, Any]) -> Iterable[str]:
    yield "[[taylor]]"
    for key in ("function", "variable", "centre"):
        if key in row:
            yield f"{key} = '{row[key]}'"
    for key in ("degree", "series"):
        if key in row:
            yield f"{key} = {json.dumps(row[key])}"
    for key, items in (
        ("coefficients", found["coefficients"]),
        ("ends", row.get("ends", [])),
        ("apart", row.get("apart", [])),
        ("holds", found["holds"]),
        ("fails", found["fails"]),
    ):
        if items:
            yield f"{key} = [" + ", ".join(f"'{v}'" for v in items) + "]"


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--only", default="")
    args = parser.parse_args()
    rows = [r for r in tomllib.loads(FILE.read_text())["taylor"] if args.only in r["function"]]
    with ProcessPoolExecutor(args.jobs) as pool:
        found = []
        for row, one in zip(rows, pool.map(_reference, rows), strict=True):
            found.append(one)
            state = "" if isinstance(one, str) else "ok"
            print(row["function"], state, file=sys.stderr, flush=True)
    bad = 0
    lines = [HEADER]
    for row, reference in zip(rows, found, strict=True):
        if isinstance(reference, str):
            bad += 1
            print(f"{row['function']} at {row.get('centre', '0')}: {reference}", flush=True)
            continue
        if args.check and not _same(row, reference):
            bad += 1
            print(f"{row['function']} at {row.get('centre', '0')}: now {reference}", flush=True)
        lines.append("\n".join(_written(row, reference)) + "\n")
    if not args.check and not args.only and not bad:
        FILE.write_text("\n".join(lines))
    print(f"{len(rows)} functions, {bad} without a reference or with another one")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
