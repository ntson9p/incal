r"""Oracle references for the values of infinite sums and products (work
package P5.3).

A development tool, not engine code. For every row of
``tests/data/series_values.toml`` it finds the value to :data:`DIGITS`
digits and writes it back as ``value``, with the way it was found as ``by``:

* ``sympy``: SymPy's ``doit`` gives a closed form;
* ``mpmath``: the terms, which SymPy evaluates to 90 digits, are added up when
  they fall fast enough; otherwise the partial sums are extrapolated with
  powers of ``\frac{1}{N}`` (and ``\ln N``), twice, and both have to agree.
  Terms such as ``\frac{1}{n^2 \ln n}`` go through the formula of Euler and
  Maclaurin from two starts, ``\frac{(-1)^n}{\ln n}`` through two methods for
  alternating series, and a row with ``polylog`` (a sine or a cosine of ``n``)
  through the polylogarithm on the unit circle.

When both find a value, the two have to agree (``by = "sympy, mpmath"``).
A row can name another ``like`` with the same value for the oracles, where
neither copes with the first one: an equal expression, written so that the
terms fall faster or are simpler to sum. The engine's test
(``tests/unit/test_series_value_list.py``) compares its answer to ``value``.

``--check`` recomputes the references and compares them with the stored
ones, exiting with status 1 on any difference.

Usage (from ``engine/``)::

    python tools/series_value_references.py [--check] [--jobs N] [--only TEXT]
"""

from __future__ import annotations

import argparse
import json
import signal
import sys
import tomllib
from collections.abc import Callable
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Any

import mpmath
import sympy

from incal.oracle import to_sympy
from incal.parse import parse_latex

FILE = Path(__file__).parent.parent / "tests" / "data" / "series_values.toml"
SECONDS = 12
DIGITS = 20
AGREE = 17
MOST_TERMS = 3000
UNKNOWNS = (20, 26)
CORRECTIONS = 7
SLOWEST = mpmath.mpf(19) / 20
HEADER = """\
# Infinite sums and products of numbers and their values (work package
# P5.3): exercises of the kind of a calculus textbook. The values come from
# SymPy and mpmath (tools/series_value_references.py). `closed = false`: no
# closed form is expected, only whether it converges and a decimal.
"""


def _late(*_: object) -> None:
    raise TimeoutError


def _within(seconds: int, work: Callable[[], Any]) -> Any | None:
    signal.signal(signal.SIGALRM, _late)
    signal.alarm(seconds)
    try:
        return work()
    except Exception:
        return None
    finally:
        signal.alarm(0)


def _by_sympy(e: Any) -> Any | None:
    def work() -> Any | None:
        value = e.doit()
        if value.has(sympy.Sum, sympy.Product, sympy.oo, sympy.nan, sympy.zoo, sympy.Integral):
            return None
        real, imaginary = sympy.N(value, 40).as_real_imag()
        return mpmath.mpf(str(real)) if abs(imaginary) < sympy.Float("1e-30") else None

    return _within(SECONDS, work)


def _agree(a: Any, b: Any) -> bool:
    return bool(abs(a - b) <= mpmath.mpf(10) ** -AGREE * max(1, abs(a)))


def _terms(op: Any) -> Callable[[Any], Any]:
    """The terms from the first one on, worked out once with many digits."""
    (n, low, _high) = op.limits[0]
    known: dict[int, Any] = {}

    def term(k: Any) -> Any:
        i = int(k)
        if i not in known:
            value = op.function.subs(n, i + int(low)).evalf(90)
            known[i] = mpmath.mpf(str(value.as_real_imag()[0]))
        return known[i]

    return term


def _added(op: Any, term: Callable[[Any], Any]) -> Any | None:
    """Term by term, when the terms (or how far the factors are from 1) fall
    like a power of a number below 1 until they do not matter any more."""
    product = isinstance(op, sympy.Product)
    total, before = mpmath.mpf(1 if product else 0), None
    small = 0
    for k in range(MOST_TERMS):
        t = term(k)
        total = total * t if product else total + t
        size = abs(t - 1) if product else abs(t)
        if before is not None and size > before * SLOWEST and size > 0:
            small = 0
        else:
            small += size < mpmath.mpf(10) ** -40
        if small >= 5:
            return total
        before = size
        if k == 60 and size > mpmath.mpf(10) ** -2:
            return None
    return None


def _by_mpmath(e: Any) -> Any | None:
    """Every infinite sum and product in ``e``, from its terms."""
    values: dict[Any, Any] = {}
    for op in e.atoms(sympy.Sum, sympy.Product):
        if op.limits[0][2] != sympy.oo:
            continue
        if op.function.has(sympy.Sum, sympy.Product) or not op.limits[0][1].is_integer:
            return None
        term = _terms(op)
        found = _within(SECONDS, lambda o=op, t=term: _added(o, t))
        if found is None:
            found = _within(SECONDS, lambda o=op, t=term: _fitted(o, t))
        if found is None:
            found = _within(SECONDS, lambda o=op, t=term: _alternating(o, t))
        if found is None:
            found = _within(3 * SECONDS, lambda o=op: _smooth(o))
        if found is None:
            return None
        values[op] = sympy.Float(mpmath.nstr(found, 40), 40)
    value = e.subs(values).evalf(40)
    return mpmath.mpf(str(value)) if value.is_number and value.is_real else None


def _fitted(op: Any, term: Callable[[Any], Any]) -> Any | None:
    """The limit ``L`` of the partial sums (products) ``S_N``, from
    ``S_N = L + \\sum_k c_k N^{-e_k}`` at as many ``N`` as there are unknowns.

    The ``N`` are multiples of 12: then the expansion holds for alternating
    signs and for ``\\sin\\frac{n\\pi}{6}`` too. The exponents are ``1, 2, ...``,
    or ``\\frac{1}{2}, 1, ...``, or ``1, 2, ...`` with ``\\ln N`` as well. Two
    fits with different numbers of unknowns have to agree."""
    product = isinstance(op, sympy.Product)
    ladders: list[Callable[[int, Any], Any]] = [
        lambda k, x: x ** -(k + 1),
        lambda k, x: x ** (-mpmath.mpf(k + 1) / 2),
        lambda k, x: x ** -(k // 2 + 1) * (mpmath.ln(x) if k % 2 else 1),
    ]
    partial: list[Any] = [mpmath.mpf(1 if product else 0)]
    for i in range(12 * (UNKNOWNS[-1] + 8)):
        partial.append(partial[-1] * term(i) if product else partial[-1] + term(i))
    for basis in ladders:
        found = []
        for count in UNKNOWNS:
            places = [12 * (j + 7) for j in range(count + 1)]
            rows = [[1, *(basis(k, mpmath.mpf(x)) for k in range(count))] for x in places]
            found.append(mpmath.lu_solve(rows, [partial[x] for x in places])[0])
        if _agree(*found):
            return found[-1]
    return None


def _at(e: Any, x: Any) -> Any:
    """An expression in one variable at ``x``, made of sums, products,
    powers, logarithms and exponentials."""
    if e.is_Symbol:
        return x
    if e.is_Rational:
        return mpmath.mpf(int(e.p)) / int(e.q)
    parts = [_at(c, x) for c in e.args]
    if e.is_Add:
        return mpmath.fsum(parts)
    if e.is_Mul:
        return mpmath.fprod(parts)
    if e.is_Pow:
        return parts[0] ** parts[1]
    if isinstance(e, sympy.log):
        return mpmath.ln(parts[0])
    if isinstance(e, sympy.exp):
        return mpmath.exp(parts[0])
    raise ValueError(f"{type(e).__name__} is not expected")


def _smooth(op: Any) -> Any | None:
    """By the formula of Euler and Maclaurin from 60 and from 90 on, for a
    term that is a smooth function of a real ``n``. The integral is worked
    out numerically after ``n = e^t``."""
    (n, low, _high) = op.limits[0]
    if not isinstance(op, sympy.Sum) or any(
        p.base.is_negative for p in op.function.atoms(sympy.Pow)
    ):
        return None
    x = sympy.Symbol("x", positive=True)
    f = op.function.subs(n, x)
    slopes = [sympy.diff(f, x, 2 * k - 1) for k in range(1, CORRECTIONS + 1)]

    falls = f.has(sympy.exp)  # e^{-\sqrt{x}} is below 10^{-10^8} from x = e^{40} on

    def inner(t: Any) -> Any:
        if falls and t > 40:
            return mpmath.mpf(0)
        return _at(f, mpmath.exp(t)) * mpmath.exp(t)

    def value(start: int) -> Any:
        total = mpmath.fsum(_at(f, mpmath.mpf(k)) for k in range(int(low), start))
        first = mpmath.ln(start)
        ends = [first, first + 1, first + 3, first + 8, first + 20, first + 60, mpmath.inf]
        total += mpmath.quad(inner, ends) + _at(f, mpmath.mpf(start)) / 2
        for k, slope in enumerate(slopes, 1):
            share = mpmath.bernoulli(2 * k) / mpmath.factorial(2 * k)
            total -= share * _at(slope, mpmath.mpf(start))
        return total

    with mpmath.workdps(40):
        found = [value(start) for start in (60, 90)]
        return found[0] if _agree(*found) else None


def _alternating(op: Any, term: Callable[[Any], Any]) -> Any | None:
    """Levin's and Cohen's methods in mpmath, which have to agree. When one
    of them fails it returns the sum of its first terms, so that does not
    count."""
    signs = {mpmath.sign(term(k)) * (-1) ** k for k in range(40, 60)}
    if len(signs) != 1 or not isinstance(op, sympy.Sum):
        return None
    ways = ("direct", "alternating", "levin")
    with mpmath.workdps(40):
        plain, one, two = (mpmath.nsum(term, [0, mpmath.inf], method=m) for m in ways)
        return one if _agree(one, two) and not _agree(one, plain) else None


def _polylog(parts: list[list[Any]]) -> Any:
    """``\\sum_i c_i \\sum_n \\frac{1}{n^{s_i}} \\cos(\\theta_i n)`` (or ``\\sin``) with
    ``\\theta_i = a_i + b_i\\pi``: a part of ``\\operatorname{Li}_s(e^{i\\theta})``.
    Each part is ``[c, s, a, b, "cos" or "sin"]``, with ``c`` as a string."""
    with mpmath.workdps(40):
        total = mpmath.mpf(0)
        for c, s, a, b, wave in parts:
            value = mpmath.polylog(s, mpmath.expj(a + b * mpmath.pi) if a or b else 1)
            part = mpmath.re(value) if wave == "cos" else mpmath.im(value)
            above, _, below = c.partition("/")
            total += mpmath.mpf(above) / mpmath.mpf(below or "1") * part
        return total


def _reference(row: dict[str, Any]) -> tuple[str, str] | str:
    mpmath.mp.dps = 80
    e = to_sympy(parse_latex(row.get("like", row["latex"])).expr)
    found = {"sympy": _by_sympy(e), "mpmath": _by_mpmath(e)}
    if "polylog" in row:
        found["mpmath"] = _polylog(row["polylog"])
    known = {k: v for k, v in found.items() if v is not None}
    if not known:
        return "no value"
    values = list(known.values())
    if len(values) == 2 and not _agree(*values):
        return "different values: " + ", ".join(
            f"{k} {mpmath.nstr(v, 20)}" for k, v in known.items()
        )
    return mpmath.nstr(values[0], DIGITS, strip_zeros=True), ", ".join(known)


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--only", default="")
    args = parser.parse_args()
    rows = [r for r in tomllib.loads(FILE.read_text())["series"] if args.only in r["latex"]]
    with ProcessPoolExecutor(args.jobs) as pool:
        found = list(pool.map(_reference, rows))
    bad = 0
    lines = [HEADER]
    for row, reference in zip(rows, found, strict=True):
        if isinstance(reference, str):
            bad += 1
            print(f"{row['latex']}: {reference}", flush=True)
            continue
        value, by = reference
        stored = row.get("value")
        if args.check and (stored is None or not _agree(mpmath.mpf(stored), mpmath.mpf(value))):
            bad += 1
            print(f"{row['latex']}: stored {stored}, now {value}", flush=True)
        text = f"[[series]]\nlatex = '{row['latex']}'\n"
        text += f"like = '{row['like']}'\n" if "like" in row else ""
        text += f"polylog = {json.dumps(row['polylog'])}\n" if "polylog" in row else ""
        text += "closed = false\n" if not row.get("closed", True) else ""
        lines.append(text + f"value = '{value}'\nby = '{by}'\n")
    if not args.check and not args.only and not bad:
        FILE.write_text("\n".join(lines))
    print(f"{len(rows)} values, {bad} without a reference or with another one")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
