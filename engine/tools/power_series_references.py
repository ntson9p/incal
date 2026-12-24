r"""Oracle references for series with a letter (work package P5.4).

A development tool, not engine code. For every row of
``tests/data/power_series.toml`` it looks at the series at single numbers
``x``: the ``ends`` that the row names (places where the answer may change),
numbers close to them on both sides, and numbers between and beyond them. It
writes back

* ``converges``: the numbers at which the series converges, and ``diverges``:
  the numbers at which it does not, or at which a term has no value;
* ``values``: the sum to :data:`DIGITS` digits at the numbers where one of the
  oracles finds it.

Whether the series converges at a number is found from the terms, which SymPy
evaluates to 60 digits, far out:

* ``\ln|a_n| = Ln + A\ln n + B + \dots`` is fitted; ``L`` is not 0 except at the
  ends of an interval (the root test);
* where ``L = 0``, a series whose terms do not get smaller diverges (not asked
  with logarithms: ``\frac{\ln n}{n^{1/32}}`` grows up to ``n = e^{32}``); for the
  others SymPy's ``Sum.is_convergent`` is asked, and ``|a_n| \approx C n^{-p}``
  is fitted: ``p > 1`` or not, and the signs. When both decide, they have to
  agree. ``p`` cannot be fitted when a term has logarithms (``logarithms =
  true``). Then Cauchy's condensation test is used: ``\sum a_n`` and ``\sum 2^k
  a_{2^k}`` converge for the same series with positive terms that fall, and the
  second one has no logarithms.

The values come from ``tools/series_value_references.py``: between the ends the
terms are added up, and at the ends SymPy's closed form and the extrapolated
partial sums have to agree when both are found. A row can name ``letters``
with their values, and an equal term ``like`` that is simpler for the oracles.
The engine's test is ``tests/unit/test_power_series_list.py``.

``--check`` recomputes the references and compares them with the stored
ones, exiting with status 1 on any difference.

Usage (from ``engine/``)::

    python tools/power_series_references.py [--check] [--jobs N] [--only TEXT]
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

FILE = Path(__file__).parent.parent / "tests" / "data" / "power_series.toml"
SECONDS = 15
BRIEFLY = 4
"""For SymPy as a second opinion."""
DIGITS = 18
FAR = (300, 420, 600, 840, 1200, 1680)
"""Multiples of 60, so that signs such as ``\\cos\\frac{n\\pi}{3}`` repeat."""
LN2 = mpmath.ln(mpmath.mpf(2))
CLEAR = mpmath.mpf(1) / 1000
NEAR = Fraction(1, 32)
HEADER = """\
# Series with a letter x: at which numbers they converge, and their sums there
# (work package P5.4): exercises of the kind of a calculus textbook. The
# references come from SymPy and mpmath (tools/power_series_references.py).
# `function = false`: no formula for the sum is expected. The last rows have
# the letter in an exponent.
"""


def _places(ends: list[Any]) -> list[Any]:
    """The numbers to look at: exact ends, and simple fractions elsewhere."""
    if not ends:
        return [sympy.Rational(p, 7) for p in (-60, -9, -4, 0, 3, 10, 50)]
    ends = sorted(ends, key=lambda e: float(sympy.N(e, 30)))
    numbers = [Fraction(float(sympy.N(e, 30))) for e in ends]
    size = max(1, max(numbers) - min(numbers))
    found = [numbers[0] - size * d for d in (NEAR, Fraction(1, 2), Fraction(5))]
    found += [numbers[-1] + size * d for d in (NEAR, Fraction(1, 2), Fraction(5))]
    for a, b in pairwise(numbers):
        found += [a + (b - a) * d for d in (NEAR, *(Fraction(k, 8) for k in (2, 3, 5, 6)))]
        found.append(b - (b - a) * NEAR)
    simple = dict.fromkeys(f.limit_denominator(64) for f in found)
    others = [sympy.Rational(f.numerator, f.denominator) for f in simple if f not in numbers]
    return [*ends, *sorted(others)]


def _far(term: Any, n: Any, k: int, digits: int = 60) -> Any:
    """``a_k`` without exact fractions on the way: ``(1 + \\frac{1}{n})^{n^2}``
    has millions of digits."""
    plain = not term.has(sympy.Sum, sympy.Product)
    given = {n: k}
    v = term.evalf(digits, subs=given) if plain else term.subs(given).doit().evalf(digits)
    if not v.is_number or v.has(sympy.nan):
        raise ValueError(f"no value for n = {k}")
    return v


def _logs(term: Any, n: Any, scale: int = 1) -> list[Any] | None:
    """``\\ln|a_n|`` far out; ``None`` when the terms are 0 there."""
    out = []
    for k in (scale * k for k in FAR):
        v = _far(term, n, k)
        size = mpmath.mpf(str(abs(v)))
        if size == 0:
            return None
        out.append(mpmath.ln(size))
    return out


def _fit(logs: list[Any], basis: list[Any]) -> Any:
    """The coefficients of the functions that go through the last points."""
    places = [mpmath.mpf(k) for k in FAR][-len(basis) :]
    rows = [[f(x) for f in basis] for x in places]
    return mpmath.lu_solve(rows, logs[-len(basis) :])


def _rate(term: Any, n: Any, logs: list[Any]) -> Any:
    """``L`` of ``\\ln|a_n| = Ln + A\\ln n + B``. For ``\\frac{x^n}{n!}`` it tends to
    ``-\\infty``, but it is positive for the first terms when ``x`` is large. So
    when two fits differ and the second one is closer to 0, terms further out
    are looked at."""
    for scale in (1, 10, 100):
        found = logs if scale == 1 else _logs(term, n, scale)
        assert found is not None
        rates = []
        for part in (slice(0, 3), slice(3, 6)):
            rows = [[k, mpmath.ln(k), 1] for k in (mpmath.mpf(scale * k) for k in FAR[part])]
            rates.append(mpmath.lu_solve(rows, found[part])[0])
        first, last = rates
        if abs(first - last) < CLEAR or (first * last > 0 and abs(last) > abs(first)):
            return last
    raise ValueError(f"the rate changes from {first} to {last}")


def _numeric(term: Any, n: Any, logs: list[Any]) -> bool | None:
    """The size ``C n^{-p}`` and the signs of the terms."""
    p = _power(logs, 1)
    if p is None:
        return None
    if p > 1 + CLEAR:
        return True
    signs = _signs(term, n)
    if len(set(signs)) == 1:
        return False
    if any(a == b for a, b in pairwise(signs)):
        return None
    if p <= CLEAR:
        return False
    # (-1)^n / (\sqrt{n} + (-1)^n) alternates, and still diverges
    both = _pairs(term, n)
    logs = _logs(both, n)
    if logs is None:
        return None
    p = _power(logs, 2)
    if p is None:
        return None
    return True if p > 1 + CLEAR else False if len(set(_signs(both, n, 2))) == 1 else None


def _power(logs: list[Any], steps: int) -> Any | None:
    """``p`` for terms of the size ``n^{-p}(C + n^{-1} + …)``; with ``steps =
    2`` the exponents go up by a half."""
    ones = [lambda _: mpmath.mpf(1), mpmath.ln, lambda x: x ** (-mpmath.mpf(1) / steps)]
    more = [lambda x, k=k: x ** (-mpmath.mpf(k) / steps) for k in (2, 3, 4)]
    first, second = (-_fit(logs, [*ones, *more[:k]])[1] for k in (2, 3))
    room = CLEAR if steps == 1 else 100 * CLEAR
    if abs(first - second) > room:
        return None
    if steps == 1:
        return second
    near = mpmath.nint(12 * second) / 12
    return near if abs(near - second) < room / 4 else second


def _pairs(term: Any, n: Any) -> Any:
    """``a_n + a_{n+1}``."""
    return term + term.subs(n, n + 1)


def _signs(term: Any, n: Any, step: int = 1) -> list[int]:
    return [1 if sympy.re(_far(term, n, 600 + step * k)) > 0 else -1 for k in range(12)]


def _condensed(term: Any, n: Any) -> bool | None:
    """The same for a term with logarithms, by its values at ``n = 2^k``. With
    alternating signs the sizes have to tend to 0, and two terms are taken
    together."""
    if term.has(sympy.Sum, sympy.Product, sympy.harmonic, sympy.factorial):
        return None
    signs = _signs(term, n)
    alternating = all(a != b for a, b in pairwise(signs))
    if not alternating and len(set(signs)) > 1:
        return None
    if alternating:
        rate, power = _sizes(term, n, 0)
        if rate > CLEAR or (abs(rate) <= CLEAR and power > -CLEAR):
            return False
        term = _pairs(term, n)
        if len(set(_signs(term, n, 2))) > 1:
            return None
    rate, power = _sizes(term, n, 1)
    if abs(rate) > CLEAR:
        return bool(rate < 0)
    return bool(power < -1 - CLEAR)


def _sizes(term: Any, n: Any, more: int) -> tuple[Any, Any]:
    """``r`` and ``p`` of ``|a_{2^k}| \\cdot 2^{mk} \\approx C e^{rk} k^p``, ``m`` being
    ``more``."""
    logs = [mpmath.ln(mpmath.mpf(str(abs(_far(term, n, 2**k, 800))))) + more * k * LN2 for k in FAR]
    basis = [lambda x: x, mpmath.ln, lambda _: mpmath.mpf(1), lambda x: 1 / x]
    rate, power = _fit(logs, basis)[:2]
    return rate, power


def _converges(series: Any, logarithms: bool) -> bool:
    """Whether a series of numbers converges."""
    ((n, low, _high),) = series.limits
    term = series.function
    first = [term.subs(n, low + k).doit() for k in range(5)]
    if any(v.has(sympy.zoo, sympy.nan, sympy.oo) or not v.is_real for v in first):
        return False
    logs = _logs(term, n)
    if logs is None:
        return True
    rate = _rate(term, n, logs)
    if abs(rate) > CLEAR:
        return bool(rate < 0)
    if not logarithms and all(b >= a for a, b in pairwise(logs)):
        return False
    own = _condensed(term, n) if logarithms else _numeric(term, n, logs)
    asked = values._within(SECONDS if own is None else BRIEFLY, series.is_convergent)
    told = None if asked is None else bool(asked)
    if own is None and told is None:
        raise ValueError("neither oracle decides")
    if own is not None and told is not None and own is not told:
        raise ValueError(f"mpmath says {own}, SymPy says {told}")
    return bool(told if own is None else own)


def _value(series: Any, at_end: bool) -> str | None:
    """Between the ends the terms are added up. At an end they fall slowly, so
    SymPy is asked too."""
    if not at_end:
        term = values._terms(series)
        added = values._within(SECONDS, lambda: values._added(series, term))
        return None if added is None else str(mpmath.nstr(added, DIGITS, strip_zeros=True))
    found = [values._by_mpmath(series), values._by_sympy(series)]
    known = [v for v in found if v is not None]
    if not known:
        return None
    if len(known) == 2 and not values._agree(*known):
        raise ValueError("different values: " + ", ".join(mpmath.nstr(v, 20) for v in known))
    return str(mpmath.nstr(known[0], DIGITS, strip_zeros=True))


def _reference(row: dict[str, Any]) -> dict[str, Any] | str:
    mpmath.mp.dps = 60
    try:
        series = to_sympy(parse_latex(row.get("like", row["latex"])).expr)
        letters = {s.name: s for s in series.free_symbols}
        given = {letters[k]: _number(v) for k, v in row.get("letters", {}).items()}
        x = letters[row.get("variable", "x")]
        series = series.subs(given)
        ends = {_number(e).subs(given): e for e in row["ends"]}
        out: dict[str, Any] = {"converges": [], "diverges": [], "values": {}}
        for v in _places(list(ends)):
            name = ends.get(v, str(v))
            try:
                here = series.func(series.function.subs(x, v).doit(), *series.limits)
                good = _converges(here, row.get("logarithms", False))
                out["converges" if good else "diverges"].append(name)
                if good and row.get("function", True):
                    value = _value(here, v in ends)
                    if value is not None:
                        out["values"][name] = value
            except Exception as error:
                raise ValueError(f"at {name}: {type(error).__name__}: {error}") from error
        return out
    except Exception as error:
        return f"{type(error).__name__}: {error}"


def _number(latex: str) -> Any:
    return to_sympy(parse_latex(latex).expr)


def _same(a: dict[str, Any], b: dict[str, Any]) -> bool:
    """The same numbers, and values that agree."""
    if any(a.get(k, []) != b[k] for k in ("converges", "diverges")):
        return False
    one, two = a.get("values", {}), b["values"]
    return set(one) == set(two) and all(
        abs(mpmath.mpf(one[k]) - mpmath.mpf(two[k]))
        <= mpmath.mpf(10) ** -15 * (1 + abs(mpmath.mpf(two[k])))
        for k in one
    )


def _written(row: dict[str, Any], found: dict[str, Any]) -> Iterable[str]:
    yield "[[series]]"
    yield f"latex = '{row['latex']}'"
    for key in ("like", "variable"):
        if key in row:
            yield f"{key} = '{row[key]}'"
    if "letters" in row:
        inside = ", ".join(f"{k} = '{v}'" for k, v in row["letters"].items())
        yield f"letters = {{ {inside} }}"
    for key in ("function", "logarithms"):
        if key in row:
            yield f"{key} = {json.dumps(row[key])}"
    for key, items in (("ends", row["ends"]), *((k, found[k]) for k in ("converges", "diverges"))):
        yield f"{key} = [" + ", ".join(f"'{v}'" for v in items) + "]"
    if found["values"]:
        inside = ", ".join(f"'{k}' = '{v}'" for k, v in found["values"].items())
        yield f"values = {{ {inside} }}"


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--only", default="")
    args = parser.parse_args()
    rows = [r for r in tomllib.loads(FILE.read_text())["series"] if args.only in r["latex"]]
    with ProcessPoolExecutor(args.jobs) as pool:
        found = []
        for row, one in zip(rows, pool.map(_reference, rows), strict=True):
            found.append(one)
            print(row["latex"], "" if isinstance(one, str) else "ok", file=sys.stderr, flush=True)
    bad = 0
    lines = [HEADER]
    for row, reference in zip(rows, found, strict=True):
        if isinstance(reference, str):
            bad += 1
            print(f"{row['latex']}: {reference}", flush=True)
            continue
        if args.check and not _same(row, reference):
            bad += 1
            print(f"{row['latex']}: now {reference}", flush=True)
        lines.append("\n".join(_written(row, reference)) + "\n")
    if not args.check and not args.only and not bad:
        FILE.write_text("\n".join(lines))
    print(f"{len(rows)} series, {bad} without a reference or with another one")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
