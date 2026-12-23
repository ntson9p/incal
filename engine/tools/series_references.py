r"""Oracle references for the convergence of series (work package P5.2).

A development tool, not engine code. For every series of
``tests/data/series_convergence.toml`` it finds, with SymPy, whether the
series converges absolutely, converges conditionally or diverges, and
writes it back as ``verdict`` with the way it was found as ``by``.

SymPy's ``Sum.is_convergent`` and ``Sum.is_absolutely_convergent`` decide
most of them (``by = "sympy"``). They fail on some, and are wrong on a few:
for ``\sum (1 - \cos\frac{1}{n})`` SymPy 1.14 says that it diverges, though
the terms are about ``\frac{1}{2n^2}``. So it is with ``\cosh\frac{1}{n} -
1``, ``e^{1/n^2} - 1``, ``n^{1/n^2} - 1``, ``1 - \tanh n``,
``\frac{\sqrt[n]{n}}{n^2}`` and ``\frac{1}{n}\sin\frac{n\pi}{2}``. A series
with one of these fields is decided by the field instead, and only the last
step uses ``is_convergent``, on a p-series or a geometric series:

* ``size`` and ``like``: ``size`` is ``|a_n|`` from some ``n`` on. SymPy's
  ``limit`` of ``\frac{size}{like}`` is finite and positive (or ``\infty``
  while ``\sum like`` diverges), so both behave in the same way. When they
  diverge, the series diverges if ``a_n`` has one sign; with alternating
  signs it converges when ``size`` tends to 0 and decreases: the limit of
  its derivative divided by ``slope`` is negative.
* ``bound``: ``|a_n| \le bound`` (because ``|\sin| \le 1`` or
  ``|\cos u - \cos v| \le |u - v|``), and ``\sum bound`` converges.
* ``root``: ``|a_n|^{1/n}``; its limit is compared with 1.
* ``pairs`` and ``like``: the sum of two terms in a row (``n = 2m`` and
  ``2m + 1``), compared with ``like``. As ``a_n`` tends to 0, the series
  converges exactly when this one does; whether it converges absolutely is
  told by ``\frac{1}{n}``, with which ``|a_n|`` is compared at large ``n``.
* ``between``: ``a_n`` lies between these two, which behave in the same way.
* ``at``: places far out, rounded down, where ``|a_n|`` stays above
  ``\frac{1}{4}``: the terms do not tend to 0.
* ``known``: a fact from W. Rudin, *Principles of Mathematical Analysis*.
  Dirichlet's test (Theorem 3.42, and 3.44 for ``\sum c_n z^n``) for
  ``\sum \frac{\sin n}{n}`` and its relatives, ``\frac{1}{n}\sin\frac{n\pi}{2}``
  and the signs ``- - + +`` of ``(-1)^{n(n+1)/2}``; with ``|\sin n| \ge
  \sin^2 n = \frac{1 - \cos 2n}{2}`` it also shows that
  ``\sum \frac{|\sin n|}{n}`` diverges. Theorem 3.29 and the remark after
  it for ``\frac{1}{n \ln n (\ln\ln n)^2}``.

Finite sums and products inside a term, such as ``\sum_{k=1}^{n}
\frac{k}{n^3}``, are first worked out by SymPy's ``doit``.

``--check`` recomputes the references and compares them with the stored
ones, exiting with status 1 on any difference.

Usage (from ``engine/``)::

    python tools/series_references.py [--check] [--jobs N]
"""

from __future__ import annotations

import argparse
import signal
import sys
import tomllib
from concurrent.futures import ProcessPoolExecutor
from itertools import pairwise
from pathlib import Path
from typing import Any

import sympy

from incal.oracle import to_sympy
from incal.parse import parse_latex

FILE = Path(__file__).parent.parent / "tests" / "data" / "series_convergence.toml"
SECONDS = 40
FIELDS = ("size", "like", "slope", "bound", "root", "pairs", "between", "at", "known")
HEADER = """\
# Series of numbers and whether they converge (work package P5.2): exercises
# of the kind of a calculus textbook. The verdicts come from SymPy
# (tools/series_references.py, which explains the other fields).
"""

x = sympy.Symbol("x", positive=True)


def _worked_out(series: Any) -> Any:
    """The series without finite sums and products in its terms; SymPy writes
    ``\\sum_n \\sum_k`` as one sum over both."""
    *inner, last = series.limits
    term = sympy.Sum(series.function, *inner) if inner else series.function
    if term.has(sympy.Sum, sympy.Product):
        term = sympy.combsimp(term.doit())
    return sympy.Sum(term, last)


def _term(latex: str) -> Any:
    """The expression in ``n`` as a function of the real ``x``."""
    source = rf"\sum_{{n=1}}^{{\infty}} \left({latex}\right)"
    found = _worked_out(to_sympy(parse_latex(source).expr))
    return found.function.subs(found.variables[0], x)


def _converges(latex: str) -> bool:
    return bool(to_sympy(parse_latex(rf"\sum_{{n=2}}^{{\infty}} {latex}").expr).is_convergent())


def _behaves_like(size: Any, like: str) -> bool:
    """Whether ``\\sum size`` converges, as ``\\sum like`` does."""
    ratio = sympy.limit(sympy.combsimp(size / _term(like)), x, sympy.oo)
    known = _converges(like)
    larger = ratio == sympy.oo and not known
    if not larger and not (ratio.is_positive and ratio.is_finite):
        raise ValueError(f"the limit of the quotient is {ratio}")
    return known


def _signs(series: Any) -> list[int]:
    n = series.variables[0]
    values = [series.function.subs(n, k).evalf(30) for k in range(20, 32)]
    return [1 if v > 0 else -1 for v in values]


def verdict(row: dict[str, Any]) -> tuple[str, str]:
    """``(verdict, by)`` for one series."""
    series = _worked_out(to_sympy(parse_latex(row["latex"]).expr))
    if "known" in row:
        return row["known"], "textbook"
    if "bound" in row:
        if not _converges(row["bound"]):
            raise ValueError("the bound does not converge")
        return "converges absolutely", "bound"
    if "root" in row:
        limit = sympy.limit(_term(row["root"]), x, sympy.oo)
        if limit == 1:
            raise ValueError("the limit of the roots is 1")
        return ("converges absolutely" if limit < 1 else "diverges"), "root"
    if "between" in row:
        low, high = (_converges(b) for b in row["between"])
        if low != high:
            raise ValueError("the bounds differ")
        return ("converges absolutely" if low else "diverges"), "between"
    if "at" in row:
        for k in range(2, 9):
            place = sympy.floor(_term(row["at"]).subs(x, k))
            value = series.function.subs(series.variables[0], place).evalf(30)
            if not abs(value) > sympy.Rational(1, 4):
                raise ValueError(f"|a_n| is {value} at {place}")
        return "diverges", "terms"
    if "pairs" in row:
        n = series.variables[0]
        together = _behaves_like(_term(row["pairs"]), row["like"])
        if not together:
            return "diverges", "pairs"
        far = abs(series.function.subs(n, 10**6).evalf(30)) * 10**6
        if far < sympy.Rational(1, 10):
            raise ValueError("|a_n| is not compared with 1/n")
        return "converges conditionally", "pairs"
    if "size" in row:
        size = _term(row["size"])
        if _behaves_like(size, row["like"]):
            return "converges absolutely", "limit"
        signs = _signs(series)
        if len(set(signs)) == 1:
            return "diverges", "limit"
        if any(s == t for s, t in pairwise(signs)):
            raise ValueError("the signs do not alternate")
        falls = sympy.limit(sympy.diff(size, x) / _term(row["slope"]), x, sympy.oo)
        if sympy.limit(size, x, sympy.oo) != 0 or not falls < 0:
            raise ValueError("the sizes do not decrease to 0")
        return "converges conditionally", "limit"
    if not series.is_convergent():
        return "diverges", "sympy"
    absolute = series.is_absolutely_convergent()
    return ("converges absolutely" if absolute else "converges conditionally"), "sympy"


def _late(*_: object) -> None:
    raise TimeoutError(f"more than {SECONDS} s")


def _reference(row: dict[str, Any]) -> tuple[str, str] | str:
    signal.signal(signal.SIGALRM, _late)
    signal.alarm(SECONDS)
    try:
        return verdict(row)
    except Exception as error:
        return f"{type(error).__name__}: {error}"
    finally:
        signal.alarm(0)


def _written(value: object) -> str:
    if isinstance(value, list):
        return "[" + ", ".join(f"'{v}'" for v in value) + "]"
    return f"'{value}'"


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    rows = tomllib.loads(FILE.read_text())["series"]
    with ProcessPoolExecutor(args.jobs) as pool:
        found = list(pool.map(_reference, rows))
    bad = 0
    lines = [HEADER]
    for row, reference in zip(rows, found, strict=True):
        if isinstance(reference, str):
            bad += 1
            print(f"{row['latex']}: {reference}")
            continue
        now = {"verdict": reference[0], "by": reference[1]}
        if args.check and any(row.get(k) != v for k, v in now.items()):
            bad += 1
            print(f"{row['latex']}: stored {row.get('verdict')}, now {now}")
        fields = {"latex": row["latex"], **now, **{k: row[k] for k in FIELDS if k in row}}
        lines.append("[[series]]\n" + "".join(f"{k} = {_written(v)}\n" for k, v in fields.items()))
    if not args.check and not bad:
        FILE.write_text("\n".join(lines))
    print(f"{len(rows)} series, {bad} without a reference or with another one")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
