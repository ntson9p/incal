#!/usr/bin/env python3
r"""References for the corpora on sums and series (ADR-0019, work package
P5.8): ``sums_v1``, ``series_v1``, ``expansions_v1`` and ``recurrences_v1``.

``--check`` works out every reference again and compares it with the stored
one. Without it the references are written into the corpus. incal is used only
to read LaTeX (:mod:`incal.parse`) and to hand it to SymPy
(:mod:`incal.oracle`); every number comes from SymPy or mpmath, never from an
answer of incal.

What is stored for a problem, by its family:

``sum``
    ``oracle_points``: the values of the sum or product, added up term by term
    with SymPy, for the first upper bounds and some numbers for the other
    letters.
``series``, only numbers
    ``oracle_value``: the value to 20 digits, by SymPy's ``doit`` and by
    mpmath (:mod:`series_value_references`), which have to agree when both
    have one. ``oracle_answer``: whether it converges, by SymPy's
    ``is_convergent`` and by the sizes and signs of terms far out
    (:mod:`power_series_references`), which have to agree when both decide; else
    by a comparison that the row names (:mod:`series_references`).
``series`` with a letter
    ``oracle_ends``: the numbers at which the growth of the terms changes from
    falling to rising; ``oracle_converges`` and ``oracle_diverges``: whether
    the series converges there, close to them, between and far beyond them
    (a row with ``leaping`` has terms that change faster and faster; its ends are
    named in ``look_at``, and the verdicts come from the first terms);
    ``oracle_points``: its values at those numbers.
``expansion``
    ``oracle_near``: the value of the function at numbers very close to the
    point (or very far out), to many digits, by SymPy and by mpmath, which
    have to agree. All coefficients follow from it.
``recurrence``
    ``oracle_elements``: the first elements, from the recurrence itself one
    after the other; without first values for two choices of them
    (``letters`` lists the numbers put in for letters). For
    ``generating_function`` also ``oracle_points``, sums of the power series.
"""

from __future__ import annotations

import argparse
import os
import re
import signal
import sys
import time
import tomllib
from collections.abc import Callable, Iterator, Sequence
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import pairwise
from pathlib import Path
from typing import Any, Final

import mpmath
import sympy

sys.path.insert(0, str(Path(__file__).parent))

import expansion_references as expansions
import power_series_references as powers
import series_references as verdicts
import series_value_references as values

from incal.ir.nodes import Apply, Eq, Expr, Frac, Int, Tuple
from incal.ir.sequences import elements, is_element
from incal.oracle import to_sympy
from incal.parse import parse_latex

MANAGED: Final = (
    "letters",
    "oracle_answer",
    "oracle_value",
    "oracle_ends",
    "oracle_converges",
    "oracle_diverges",
    "oracle_near",
    "oracle_points",
    "oracle_elements",
    "oracle_by",
)
DIGITS: Final = 40
"""Digits of a value that is no short fraction."""
SECONDS: Final = 40
# SymPy confirms a verdict that is already there, or says nothing
BRIEFLY: Final = 8
LONGEST: Final = 100
Row = dict[str, Any]
Reference = dict[str, Any]


class NoReferenceError(ValueError):
    """The oracles have no reference for a problem, or two different ones."""


# -- numbers --------------------------------------------------------------------------------------
def shown(v: Any, digits: int = DIGITS) -> str:
    """A real value: a fraction when it is a short one, else decimals."""
    v = sympy.sympify(v) if isinstance(v, int | Fraction) else v
    if isinstance(v, sympy.Basic):
        if v.is_Rational and len(str(v)) <= digits + 20:
            return str(v)
        re_, im = sympy.N(v, digits + 20, maxn=5000).as_real_imag()
        if not re_.is_Float and not re_.is_Rational:
            raise NoReferenceError(f"no number: {v}")
        if abs(im) > sympy.Float(10) ** -digits * (1 + abs(re_)):
            raise NoReferenceError(f"not real: {v}")
        with mpmath.workdps(digits + 20):
            return str(mpmath.nstr(mpmath.mpf(str(re_)), digits, strip_zeros=True))
    return str(mpmath.nstr(v, digits, strip_zeros=True))


def number(text: str) -> Any:
    """A stored value."""
    above, _, below = text.partition("/")
    return mpmath.mpf(above) / mpmath.mpf(below or "1")


def close(a: str, b: str, digits: int) -> bool:
    if a == b:
        return True
    with mpmath.workdps(digits + 20):
        p, q = number(a), number(b)
        return bool(abs(p - q) <= mpmath.mpf(10) ** -digits * (abs(q) + mpmath.mpf(10) ** -digits))


REALS: Final = (
    {"x": "3/5", "a": "7/3", "b": "2/7", "r": "5/4", "c": "3", "q": "2/3", "d": "3/2", "y": "4/9"},
    {"x": "-7/4", "a": "5/2", "b": "11/3", "r": "-1/3", "c": "2/5", "q": "7/5", "d": "5", "y": "2"},
)
"""Two choices for the letters that are not whole numbers."""


def real_letters(names: Sequence[str], choice: int) -> dict[str, Any]:
    others = (sympy.Rational(9, 7), sympy.Rational(4, 11))
    found = REALS[choice]
    return {
        k: sympy.Rational(found[k]) if k in found else others[choice] + i
        for i, k in enumerate(names)
    }


# -- finite sums and products ---------------------------------------------------------------------
def added(e: Any, env: dict[str, Any]) -> Any:
    """``e`` at ``env``, every sum and product term by term."""
    if isinstance(e, sympy.Sum | sympy.Product):
        *inner, (index, lower, upper) = e.limits  # the last one is the outermost
        term = e.func(e.function, *inner) if inner else e.function
        low, high = added(lower, env), added(upper, env)
        terms = [
            added(term, {**env, index.name: sympy.Integer(i)})
            for i in range(int(low), int(high) + 1)
        ]
        return sympy.Add(*terms) if isinstance(e, sympy.Sum) else sympy.Mul(*terms)
    if isinstance(e, sympy.Symbol):
        return env.get(e.name, e)
    if not e.args:
        return e
    return e.func(*(added(a, env) for a in e.args))


def _bounds(e: Any) -> list[tuple[Any, Any]]:
    """The bounds of the sums and products that hold for the whole problem."""
    out: list[tuple[Any, Any]] = []
    for op in e.atoms(sympy.Sum, sympy.Product):
        inside = {v for other in e.atoms(sympy.Sum, sympy.Product) for v in other.variables}
        out += [
            (lo, hi) for _, lo, hi in op.limits if not (lo.free_symbols | hi.free_symbols) & inside
        ]
    return out


def sum_reference(row: Row) -> Reference:
    e = to_sympy(parse_latex(row["latex"]).expr)
    names = {s.name: s for s in e.free_symbols}
    whole = sorted(k for k, s in names.items() if s.is_integer)
    others = sorted(set(names) - set(whole))
    if not names:
        return {"oracle_value": shown(added(e, {})), "oracle_by": "sympy"}
    main = "n" if "n" in whole else next(iter(whole), None)
    points: list[dict[str, str]] = []
    for choice, many in ((0, 7), (1, 4)):
        if choice and set(names) <= {main}:
            break
        given = real_letters(others, choice)
        given.update({k: sympy.Integer(2 + choice + i) for i, k in enumerate(whole) if k != main})
        for n in _first(e, given, main, many):
            env = {**given, **({main: sympy.Integer(n)} if main else {})}
            v = added(e, env)
            if v.has(sympy.zoo, sympy.nan, sympy.oo):
                raise NoReferenceError(f"a term has no value at {env}")
            points.append({**{k: str(env[k]) for k in sorted(env)}, "value": shown(v)})
    return {"oracle_points": points, "oracle_by": "sympy"}


def _first(e: Any, given: dict[str, Any], main: str | None, many: int) -> Iterator[int]:
    """The first numbers for which no sum or product is empty."""
    if main is None:
        yield 0
        return
    found = 0
    for n in range(40):
        env = {**given, main: sympy.Integer(n)}
        if all(added(lo, env) <= added(hi, env) for lo, hi in _bounds(e)):
            yield n
            found += 1
            if found == many:
                return
    raise NoReferenceError("the bounds are not in order")


# -- series of numbers ----------------------------------------------------------------------------
def _by_sizes(term: Any, n: Any) -> bool | None:
    """Whether a series converges, by the sizes and signs of its terms."""
    logs = powers._logs(term, n)
    if logs is None:  # terms that are 0 far out: all of them, or only some
        zero = all(term.subs(n, k).evalf(30) == 0 for k in range(600, 624))
        return True if zero else None
    rate = powers._rate(term, n, logs)
    if abs(rate) > powers.CLEAR:
        return bool(rate < 0)
    if term.has(sympy.log):
        return powers._condensed(term, n)
    if all(b >= a for a, b in pairwise(logs)):
        return False
    return powers._numeric(term, n, logs)


def _told(work: Callable[[], Any]) -> bool | None:
    found = values._within(BRIEFLY, work)
    return None if found is None else bool(found)


HINTS: Final = ("size", "like", "slope", "bound", "root", "pairs", "between", "at", "known")


def _hinted(row: Row) -> tuple[str, str]:
    """The verdict from a comparison that the row names. What the row says about
    the size of the terms is checked for the first 200 of them."""
    ((n, low, _high),) = _single(row["latex"]).limits
    term = _single(row["latex"]).function
    with mpmath.workdps(60):
        for k in range(int(low), int(low) + 200):
            a = abs(_decimal(term.subs(n, k)))
            if "size" in row and abs(a - _hint(row["size"], k)) > mpmath.mpf(10) ** -30 * (1 + a):
                raise NoReferenceError(f"|a_{k}| is not {row['size']}")
            low_, high = row.get("between", ("0", row.get("bound")))
            if high is not None and not _hint(low_, k) <= a <= _hint(high, k):
                raise NoReferenceError(f"|a_{k}| is not between the bounds")
    said, by = verdicts.verdict({"latex": row["latex"], **{k: row[k] for k in HINTS if k in row}})
    return said, f"sympy ({by})"


def _hint(latex: str, k: int) -> Any:
    return _decimal(verdicts._term(latex).subs(verdicts.x, k)) if latex != "0" else mpmath.mpf(0)


def _decimal(e: Any) -> Any:
    real, _ = e.evalf(60).as_real_imag()
    return mpmath.mpf(str(real))


def _single(latex: str) -> Any:
    return verdicts._worked_out(to_sympy(parse_latex(latex).expr))


def _waves(row: Row) -> tuple[str, str]:
    """``\\sum_i c_i \\sum_n \\frac{\\cos\\theta_i n}{n^s}`` with ``s > 0`` converges when no
    ``\\theta_i`` is a multiple of ``2\\pi`` (Dirichlet), and not absolutely for ``s
    \\le 1``, when the mean of ``n^s |a_n|`` over many terms does not tend to 0."""
    series = _single(row["latex"])
    ((n, low, _high),) = series.limits
    parts = row["polylog"]
    sizes = []
    with mpmath.workdps(60):
        for k in range(int(low), int(low) + 600):
            total = mpmath.mpf(0)
            for c, s, a, b, wave in parts:
                turn = (a + b * mpmath.pi) * k
                share = mpmath.cos(turn) if wave == "cos" else mpmath.sin(turn)
                total += mpmath.mpf(Fraction(c).numerator) / Fraction(c).denominator * share / k**s
            value = _decimal(series.function.subs(n, k))
            if abs(total - value) > mpmath.mpf(10) ** -30:
                raise NoReferenceError(f"a_{k} is not the sum of the waves")
            sizes.append(abs(value) * k)
        least = min(s for _, s, *_ in parts)
        if any(abs(mpmath.expj(a + b * mpmath.pi) - 1) < 1e-9 for *_, a, b, _ in parts):
            raise NoReferenceError("a wave that does not change its sign")
    if least > 1:
        return "converges absolutely", "waves"
    if least != 1 or min(mpmath.fsum(sizes[i : i + 100]) for i in range(0, 600, 100)) < 10:
        raise NoReferenceError("the mean of the sizes")
    return "converges conditionally", "waves"


def _wave(row: Row) -> tuple[str, str]:
    """``b_n \\sin n`` or ``b_n \\cos n`` for sizes ``b_n`` that fall to 0 converges
    (Dirichlet). When ``\\sum b_n`` diverges it does not converge absolutely,
    because ``|\\cos n| \\ge \\frac{1 + \\cos 2n}{2}``."""
    series = _single(row["latex"])
    ((n, low, _high),) = series.limits
    size = verdicts._term(row["amplitude"])
    x = verdicts.x
    with mpmath.workdps(60):
        for k in range(int(low), int(low) + 100):
            turn = mpmath.cos(k) if row["wave"] == "cos" else mpmath.sin(k)
            if (
                abs(_decimal(series.function.subs(n, k)) - _hint(row["amplitude"], k) * turn)
                > 1e-30
            ):
                raise NoReferenceError(f"a_{k} is no wave of this size")
        falls = [_hint(row["amplitude"], k) for k in range(int(low), int(low) + 100)]
    if sympy.limit(size, x, sympy.oo) != 0 or any(b >= a for a, b in pairwise(falls)):
        raise NoReferenceError("the sizes do not fall to 0")
    if not _by_sizes(size, x):
        return "converges conditionally", "waves"
    return "converges absolutely", "waves"


def _without_zeros(row: Row) -> Row:
    """The same series without its terms that are 0, as the row names it."""
    one, other = _single(row["latex"]), _single(row["nonzero"])
    kept: list[Any] = []
    for series in (one, other):
        ((n, low, _high),) = series.limits
        values_ = (_decimal(series.function.subs(n, low + k)) for k in range(120))
        kept.append([v for v in values_ if abs(v) > mpmath.mpf(10) ** -30][:40])
    if len(kept[0]) < 40 or any(
        abs(p - q) > mpmath.mpf(10) ** -30 for p, q in zip(*kept, strict=True)
    ):
        raise NoReferenceError("not the same terms")
    return {**row, "latex": row["nonzero"]}


def verdict_reference(row: Row) -> Reference:
    """Whether the series converges, also with absolute values."""
    mpmath.mp.dps = 60
    if "nonzero" in row:
        row = _without_zeros(row)
    if "polylog" in row or "amplitude" in row or any(k in row for k in HINTS):
        ways = {"polylog": _waves, "amplitude": _wave}
        said, by = next((f for k, f in ways.items() if k in row), _hinted)(row)
        return {"oracle_answer": rf"\text{{{said}}}", "oracle_by": by}
    series = _single(row["latex"])
    if isinstance(series, sympy.Product):
        raise NoReferenceError("a product")
    ((n, _low, _high),) = series.limits
    term = series.function
    sizes = values._within(SECONDS, lambda: _by_sizes(term, n))
    absolute_sizes = values._within(SECONDS, lambda: _by_sizes(sympy.Abs(term), n))
    if absolute_sizes:
        sizes = True
    told = _told(series.is_convergent)
    absolute_told = _told(series.is_absolutely_convergent) if told else told
    # SymPy says that \\sum \\frac{\\sin n}{n} diverges, so it only confirms
    if sizes is None or (sizes and absolute_sizes is None):
        raise NoReferenceError(f"no decision; SymPy: {told}, {absolute_told}")
    for one, two in ((told, sizes), (absolute_told, absolute_sizes)):
        if one is not None and one is not two:
            raise NoReferenceError(f"SymPy: {told}, {absolute_told}; {sizes}, {absolute_sizes}")
    kind = "converges absolutely" if absolute_sizes else "converges conditionally"
    return {
        "oracle_answer": rf"\text{{{kind if sizes else 'diverges'}}}",
        "oracle_by": "mpmath" if told is None else "sympy, mpmath",
    }


def value_reference(row: Row) -> Reference:
    """The value, and for a series on its own also whether it converges."""
    e = to_sympy(parse_latex(row["latex"]).expr)
    out: Reference = {}
    if isinstance(e, sympy.Sum):
        out = verdict_reference(row)
        if out["oracle_answer"] == r"\text{diverges}":
            return out
        e = _single(row["latex"])
    mpmath.mp.dps = 80
    if row.get("distrust") == "sympy":  # its value is wrong; two other ways instead
        found = {"mpmath (fit)": values._fitted(e, values._terms(e)), "mpmath": values._smooth(e)}
        if None in found.values():
            raise NoReferenceError("not two ways")
    else:
        found = {"sympy": values._by_sympy(e), "mpmath": values._by_mpmath(e)}
    if "polylog" in row:
        found["mpmath"] = values._polylog(row["polylog"])
    known = {k: v for k, v in found.items() if v is not None}
    if not known:
        raise NoReferenceError("no value")
    if len(known) == 2 and not values._agree(*known.values()):
        raise NoReferenceError(f"different values: {[mpmath.nstr(v, 20) for v in known.values()]}")
    value = next(iter(known.values()))
    out["oracle_value"] = mpmath.nstr(value, values.DIGITS, strip_zeros=True)
    return {**out, "oracle_by": ", ".join(known)}


# -- series with a letter -------------------------------------------------------------------------
FAR: Final = (997, 101, 49, 31, 21, *range(14, -1, -1))


def _marks(series: Any, x: Any) -> list[Fraction]:
    """Numbers at which the growth is looked at, closer together around the one
    at which the terms are 0."""
    found = {Fraction(s * k, 1) + Fraction(3, 17) for k in FAR for s in (1, -1)}
    ((n, low, _high),) = series.limits
    zeros = values._within(
        5, lambda: sympy.solveset(series.function.subs(n, low + 6), x, sympy.S.Reals)
    )
    if isinstance(zeros, sympy.FiniteSet) and len(zeros) == 1:
        (zero,) = zeros
        centre = Fraction(float(zero)).limit_denominator(1000)
        found |= {
            centre + s * Fraction(18, 17) * Fraction(2) ** k for k in range(-8, 8) for s in (1, -1)
        }
    return sorted(found)


def _growth(series: Any, x: Any) -> Callable[[Any], Any]:
    """``\\ln \\lim \\sqrt[n]{|a_n|}`` at a number; ``-inf`` for terms that are 0."""
    ((n, _low, _high),) = series.limits

    def rate(v: Any) -> Any:
        term = series.function.subs(x, v)
        logs = powers._logs(term, n)
        return -mpmath.inf if logs is None else powers._rate(term, n, logs)

    return rate


def _ends(series: Any, x: Any) -> list[Any]:
    """The numbers where the growth changes its sign, or the only number at
    which the series converges."""
    rate = _growth(series, x)
    marks = _marks(series, x)
    signs = []
    for m in marks:
        try:
            v = rate(sympy.Rational(m.numerator, m.denominator))
        except (ValueError, ZeroDivisionError, TypeError):
            v = None
        signs.append(None if v is None else 1 if v > powers.CLEAR else -1)
    known = [(m, s) for m, s in zip(marks, signs, strict=True) if s is not None]
    found = []
    for (a, s), (b, t) in pairwise(known):
        if s != t:
            found.append(
                _exact(_crossing(rate, a, b, s), series.function.has(sympy.log, sympy.harmonic))
            )
    for e in found:
        close = [rate(e + s * sympy.Rational(1, 500)) for s in (1, -1)]
        if (close[0] > 0) == (close[1] > 0):
            raise NoReferenceError(f"no change at {e}")
    if found or all(s < 0 for _, s in known):
        return found
    # it converges at single numbers, at most
    ((n, low, _high),) = series.limits
    return sorted(sympy.solveset(series.function.subs(n, low + 6), x, sympy.S.Reals))


def _crossing(rate: Callable[[Any], Any], a: Fraction, b: Fraction, s: int) -> Any:
    lo, hi = mpmath.mpf(a.numerator) / a.denominator, mpmath.mpf(b.numerator) / b.denominator
    for _ in range(28):
        middle = (lo + hi) / 2
        v = rate(sympy.Float(mpmath.nstr(middle, 50), 50))
        if (v > 0) == (s > 0):
            lo = middle
        else:
            hi = middle
    return (lo + hi) / 2


def _exact(v: Any, logarithms: bool) -> Any:
    """The simple number that a crossing comes close to; whether the series
    converges on one side of it only is looked at afterwards. With logarithms
    in the terms the growth is known to fewer digits."""
    near = Fraction(float(v))
    for largest, room in ((64, 1e-5), *(((12, 1e-3),) if logarithms else ())):
        for factor in (1, sympy.E, 1 / sympy.E, sympy.sqrt(2), sympy.sqrt(3), sympy.sqrt(5)):
            f = (near / Fraction(float(factor))).limit_denominator(largest)
            if abs(float(f) * float(factor) - float(near)) < room:
                return sympy.Rational(f.numerator, f.denominator) * factor
    raise NoReferenceError(f"no simple number close to {mpmath.nstr(v, 12)}")


def _good(series: Any, logarithms: bool, alone: bool) -> bool:
    """Whether a series of numbers converges; ``alone`` without SymPy, which is
    wrong about ``\\sum (1 - \\cos\\frac{1}{n})``."""
    if not alone:
        return bool(powers._converges(series, logarithms))
    found = _by_sizes(series.function, series.variables[0])
    if found is None:
        raise ValueError("no decision")
    return found


def _leaping(series: Any) -> bool:
    """Whether a series converges whose terms change faster and faster, such as
    ``\\sum x^{n!}``: far out they are too large or too small for the fits. When the
    logarithms of the sizes keep their sign and at least double from one term to the
    next, the terms fall below those of a geometric series, or grow without bound.
    Terms that all have the size 1 do not tend to 0."""
    ((n, low, _high),) = series.limits
    logs = []
    for k in range(int(low) + 2, int(low) + 12):
        size = mpmath.mpf(str(abs(powers._far(series.function, n, k))))
        if size == 0:
            raise NoReferenceError(f"a_{k} is 0")
        logs.append(mpmath.ln(size))
    if all(abs(v) < mpmath.mpf(10) ** -30 for v in logs):
        return False
    if any(b / a < 2 for a, b in pairwise(logs)):
        raise NoReferenceError("the logarithms of the sizes do not double")
    return bool(logs[0] < 0)


def letter_reference(row: Row) -> Reference:
    mpmath.mp.dps = 60
    series = verdicts._worked_out(to_sympy(parse_latex(row["latex"]).expr))
    if not isinstance(series, sympy.Sum):
        raise NoReferenceError("not a single series")
    names = {s.name: s for s in series.free_symbols}
    x = names[
        row.get("variable") or next(k for k in ("x", "y", "z", "w", "t", *names) if k in names)
    ]
    others = sorted(k for k in names if names[k] != x)
    given = real_letters(others, 0)
    series = series.subs({names[k]: v for k, v in given.items()})
    if "look_at" in row:
        ends = [to_sympy(parse_latex(e).expr) for e in row["look_at"]]
    else:
        ends = _ends(series, x)
    logarithms = series.function.has(sympy.log, sympy.harmonic)
    out: Reference = {"oracle_ends": [], "oracle_converges": [], "oracle_diverges": []}
    points = []
    for v in powers._places(list(ends)):
        name = sympy.latex(v) if v in ends else str(v)
        here = series.func(series.function.subs(x, v).doit(), *series.limits)
        try:
            alone = row.get("distrust") == "sympy"
            good = _leaping(here) if "leaping" in row else _good(here, logarithms, alone)
        except ValueError as error:
            raise NoReferenceError(f"at {name}: {error}") from error
        if v in ends:
            out["oracle_ends"].append(name)
        out["oracle_converges" if good else "oracle_diverges"].append(name)
        if good and row.get("task", "auto") == "auto":
            value = powers._value(here, v in ends)
            if value is not None:
                points.append({x.name: name, "value": value})
    if points:
        out["oracle_points"] = points
    if given:
        out["letters"] = {k: str(v) for k, v in given.items()}
    return {**out, "oracle_by": "mpmath" if "leaping" in row else "sympy, mpmath"}


# -- expansions -----------------------------------------------------------------------------------
PARTS: Final = re.compile(r",\s*\\?\s*(?=[a-zA-Z]\s*(?:=|\\to))")


def asked(latex: str) -> tuple[str, str, int | None]:
    """The function, the point (``0``, ``0^+``, ``\\infty``) and the degree."""
    function, *rest = PARTS.split(latex)
    point, degree = "0", None
    for part in rest:
        name, _, said = part.partition("=")
        if name.strip() == "n" and said.strip().isdigit():
            degree = int(said)
        else:
            point = said.strip()
    return function.strip(), point, degree


def _grows_exponentially(f: Any, x: Any) -> bool:
    kinds = (sympy.exp, sympy.sinh, sympy.cosh, sympy.tanh, sympy.coth, sympy.sech, sympy.csch)
    return any(sympy.limit(abs(u.args[0]), x, sympy.oo) == sympy.oo for u in f.atoms(*kinds))


def near_reference(row: Row) -> Reference:
    function, point, degree = asked(row["latex"])
    f = to_sympy(parse_latex(function).expr)
    if len(f.free_symbols) > 1:
        raise NoReferenceError("more than one letter")
    x = next(iter(f.free_symbols), sympy.Symbol("x", real=True))
    where, a = expansions.point(point)
    digits = 10 * ((12 if degree is None else degree) + 8)
    if where in ("inf", "-inf"):
        sign = 1 if where == "inf" else -1
        far = (40, 80) if _grows_exponentially(f, x) else (10**8, 10**10)
        places = [(str(sign * v), sympy.Integer(sign * v)) for v in far]
        digits += 160 if far[0] == 40 else 0
    else:
        centre = to_sympy(parse_latex(a).expr)
        sides = {"+": "+-", "-": "-"}[where] if not point.endswith("^+") else "+"
        places = [
            (f"{side}1e-{k}", centre + int(f"{side}1") * sympy.Rational(1, 10**k))
            for side in sides
            for k in (8, 10)
        ]
    near = {}
    for name, v in places:
        found = _both(f, x, v, digits)
        if found is not None:
            near[name] = found
    if len(near) < 2:
        raise NoReferenceError("no values close to the point")
    whole = f.has(sympy.factorial, sympy.gamma, sympy.loggamma, sympy.binomial)
    return {"oracle_near": near, "oracle_by": "mpmath" if whole else "sympy, mpmath"}


def _both(f: Any, x: Any, v: Any, digits: int) -> str | None:
    """The value at ``v`` by mpmath, confirmed by SymPy; ``None`` without a
    real one."""
    with mpmath.workdps(2 * digits + 100):
        at = expansions.value(v, x, None)
        try:
            own = expansions.value(f, x, at)
        except (ValueError, ZeroDivisionError):
            return None
        text = str(mpmath.nstr(own, digits, strip_zeros=True))
    if f.has(sympy.factorial, sympy.gamma, sympy.loggamma, sympy.binomial):
        return text  # SymPy would work out 10^8! as a whole number
    exact = 2 * digits + 100  # (1 + x)^{1/x} at a fraction would be worked out exactly
    told = f.subs(x, v.evalf(exact)).evalf(digits + 20, maxn=20000)
    with mpmath.workdps(digits + 20):
        other = mpmath.mpf(str(told))
    if not close(text, mpmath.nstr(other, digits), digits - 10):
        raise NoReferenceError(f"different values at {v}")
    return text


# -- recurrences ----------------------------------------------------------------------------------
STARTS: Final = (
    [sympy.Integer(3), sympy.Integer(2), sympy.Integer(7), sympy.Integer(5)],
    [sympy.Rational(1, 2), sympy.Rational(5, 3), sympy.Integer(4), sympy.Rational(1, 7)],
)
"""The first elements where the problem gives none."""
WORKING: Final = 70
Known = dict[tuple[str, int], Any]


def _items(latex: str) -> list[Expr]:
    e = parse_latex(latex).expr
    return list(e.items) if isinstance(e, Tuple) else [e]


def _whole(e: Expr) -> int | None:
    found = to_sympy(e)
    return int(found) if found.is_Integer else None


class Sequences:
    """The recurrences of a problem, read with SymPy."""

    def __init__(self, latex: str, given: dict[str, Any] | None = None) -> None:
        relations: list[Eq] = []
        self.known: Known = {}
        self.least: int | None = None
        self.positive = False
        first: list[tuple[str, int, Expr]] = []
        for item in _items(latex):
            if isinstance(item, Eq) and is_element(item.lhs):
                lhs = item.lhs
                assert isinstance(lhs, Apply)
                at = _whole(lhs.args[0])
                if at is not None and not elements(item.rhs):
                    first.append((lhs.fn, at, item.rhs))
                    continue
            if isinstance(item, Eq) and elements(item):
                relations.append(item)
                continue
            bound = re.fullmatch(r"\w+ ?(>=|>) ?(-?\d+)", str(to_sympy(item)))
            if bound:
                self.least = int(bound[2]) + (bound[1] == ">")
            elif elements(item):
                self.positive = True  # a_n > 0
            else:
                raise NoReferenceError("an item that is no recurrence")
        if not relations:
            raise NoReferenceError("no recurrence")
        self.names = list(dict.fromkeys(e.fn for r in relations for e in elements(r)))
        inside = [s.name for r in relations for e in elements(r) for s in e.args[0].free_symbols()]
        self.index = inside[0]
        self.relations = [(to_sympy(r.lhs), to_sympy(r.rhs)) for r in relations]
        self.divided = self._divided(relations)
        letters = {
            s.name
            for r in [*relations, *(v for _, _, v in first)]
            for s in r.free_symbols()
            if s.name != self.index
        }
        self.letters = given if given is not None else real_letters(sorted(letters), 0)
        for name, at, value in first:
            self.known[name, at] = self._number(to_sympy(value))

    def _divided(self, relations: list[Eq]) -> int:
        """``b`` for ``T(n/b)``, else 1."""
        for r in relations:
            for e in elements(r):
                for _, part in e.args[0].walk():
                    if isinstance(part, Frac) and isinstance(part.den, Int):
                        return part.den.value
        return 1

    def _number(self, e: Any) -> Any:
        e = e.subs({s: self.letters[s.name] for s in e.free_symbols if s.name in self.letters})
        e = added(e, {})
        return e if e.is_Rational else e.evalf(WORKING)

    def at(self, k: int) -> list[tuple[Any, Any]]:
        out = []
        for sides in self.relations:
            new = [s.subs({v: k for v in s.free_symbols if v.name == self.index}) for s in sides]
            out.append((new[0], new[1]))
        return out

    def _places(self, e: Any) -> list[tuple[str, int]]:
        found = []
        for f in e.atoms(sympy.core.function.AppliedUndef):
            i = f.args[0]
            if not i.is_Integer:
                raise IndexError
            found.append((f.func.__name__, int(i)))
        return sorted(found)

    def _put(self, e: Any, known: Known) -> Any:
        return e.subs(
            {
                f: known[f.func.__name__, int(f.args[0])]
                for f in e.atoms(sympy.core.function.AppliedUndef)
                if (f.func.__name__, int(f.args[0])) in known
            }
        )

    def step(self, k: int, known: Known) -> bool:
        """The elements that the relations at ``k`` give. ``False`` when they
        give none."""
        sides = self.at(k)
        try:
            inside = [self._places(p - q) if p != q else [] for p, q in sides]
        except IndexError:
            return False
        new = sorted({i for one in inside for i in one if i not in known})
        if not new:
            return False
        tops = {name: max(i for one in inside for m, i in one if m == name) for name, _ in new}
        if any(i != tops[name] for name, i in new) or len(new) > len(sides):
            return False
        if any(name == m and i < j for name, i in new for m, j in known):
            return False  # it would run backwards
        letters = {i: sympy.Dummy() for i in new}
        put = {**known, **letters}
        equations = [self._put(p, put) - self._put(q, put) for p, q in sides]
        equations = [
            e.subs({s: self.letters[s.name] for s in e.free_symbols if s.name in self.letters})
            for e in equations
        ]
        equations = [added(e, {}) for e in equations]
        if any(e.has(sympy.zoo, sympy.nan, sympy.oo) for e in equations):
            return False
        found = self._solved(equations, list(letters.values()), k)
        for i, letter in letters.items():
            v = found[letter]
            exact = v.is_Rational or (not v.has(sympy.Float) and v.count_ops() < 60)
            known[i] = v if exact and len(str(v)) < 4000 else v.evalf(WORKING)
        return True

    def _solved(self, equations: list[Any], letters: list[Any], k: int) -> dict[Any, Any]:
        """The new elements. ``solve`` would round decimals to 15 digits, so
        linear equations are not left to it."""
        try:
            matrix, right = sympy.linear_eq_to_matrix(equations, letters)
        except sympy.solvers.solveset.NonlinearError:
            found = sympy.solve(equations, letters, dict=True)
            if self.positive:
                found = [s for s in found if all(v > 0 for v in s.values())]
            if len(found) != 1 or any(v.has(sympy.Float) for v in found[0].values()):
                raise NoReferenceError(f"{len(found)} solutions at {k}") from None
            return dict(found[0])
        if matrix.rows != matrix.cols or matrix.det() == 0:
            raise NoReferenceError(f"no single solution at {k}")
        return dict(zip(letters, matrix.LUsolve(right), strict=True))

    def run(self, many: int, choice: int = 0) -> tuple[Known, bool]:
        """``many`` elements of each sequence, and whether first ones had to be
        chosen."""
        known = dict(self.known)
        if self.divided > 1:
            return self._halving(many, known, choice)
        chosen = self._choose(known, choice)
        k = min((i for _, i in known), default=self._start(self._orders())) - 13
        if not known:  # a_n = n^2
            k += 13
        misses = 0
        while misses < 40:
            if min(sum(1 for m, _ in known if m == name) for name in self.names) >= many:
                break
            misses = 0 if self.step(k, known) else misses + 1
            k += 1
        else:
            raise NoReferenceError(f"it stops after {len(known)} elements")
        return known, chosen

    def _orders(self) -> dict[str, tuple[int, int]]:
        """The least and the largest shift of the index for each sequence."""
        out: dict[str, tuple[int, int]] = {}
        for name, i in (p for a, b in self.at(1000) for p in self._places(sympy.Tuple(a, b))):
            low, high = out.get(name, (i - 1000, i - 1000))
            out[name] = min(low, i - 1000), max(high, i - 1000)
        return out

    def _choose(self, known: Known, choice: int) -> bool:
        """First elements, as many as each sequence needs."""
        orders = self._orders()
        start = min((i for _, i in known), default=self._start(orders))
        chosen = False
        for place, name in enumerate(self.names):
            low, high = orders[name]
            for j in range(high - low):
                if (name, start + j) not in known:
                    known[name, start + j] = STARTS[choice][(place + j) % 4]
                    chosen = True
        return chosen

    def _start(self, orders: dict[str, tuple[int, int]]) -> int:
        """0, or the first index at which the relations have values."""
        low = min(a for a, _ in orders.values())
        if self.least is not None:
            return self.least + min(low, 0) if low < 0 else self.least
        for k in range(-low, 20):
            trial = {(name, k + s): sympy.Integer(1) for name in self.names for s in range(low, 13)}
            sides = [self._put(p, trial) - self._put(q, trial) for p, q in self.at(k)]
            if not any(added(e, {}).has(sympy.zoo, sympy.nan, sympy.oo) for e in sides):
                return k + low
        raise NoReferenceError("the recurrence has no values")

    def _halving(self, many: int, known: Known, choice: int) -> tuple[Known, bool]:
        chosen = not known
        if chosen:
            known[self.names[0], 1] = STARTS[choice][0]
        start = max(i for _, i in known)
        for j in range(1, many):
            if not self.step(start * self.divided**j, known):
                raise NoReferenceError(f"no value at {start * self.divided**j}")
        return known, chosen


POINTS: Final = (sympy.Rational(1, 50), sympy.Rational(-1, 60))
"""The numbers at which a generating function is added up."""


def recurrence_reference(row: Row) -> Reference:
    generating = row.get("task") == "generating_function"
    problem = Sequences(row["latex"])
    runs, points = [], []
    for choice in (0, 1):
        known, chosen = problem.run(9, choice)
        runs.append(
            {
                name: {str(i): shown(known[name, i]) for m, i in sorted(known) if m == name}
                for name in problem.names
            }
        )
        if generating:
            more, _ = problem.run(90, choice)
            points += [{**_firsts(more, problem, chosen), **p} for p in _summed(more)]
        if not chosen:
            break
    out: Reference = {"oracle_elements": runs, "oracle_by": "sympy"}
    if points:
        out["oracle_points"] = points
    if problem.letters:
        out["letters"] = {k: str(v) for k, v in problem.letters.items()}
    return out


def _firsts(known: Known, problem: Sequences, chosen: bool) -> dict[str, str]:
    """``a_0 = 3``: the first elements that the problem does not give."""
    if not chosen:
        return {}
    orders = problem._orders()
    out = {}
    for name in problem.names:
        first = min(i for m, i in known if m == name)
        for j in range(orders[name][1] - orders[name][0]):
            if (name, first + j) not in problem.known:
                out[f"{name}_{first + j}"] = str(known[name, first + j])
    return out


def _summed(known: Known) -> list[dict[str, str]]:
    """``\\sum a_n x^n``, when its terms are small in the end."""
    out = []
    with mpmath.workdps(WORKING):
        for x in POINTS:
            at = mpmath.mpf(x.p) / x.q
            terms = []
            for (_, i), v in sorted(known.items(), key=lambda p: p[0][1]):
                a = sympy.N(v, WORKING)
                terms.append(mpmath.mpf(str(a)) * at**i)
            if max(abs(t) for t in terms[-3:]) > mpmath.mpf(10) ** -45:
                raise NoReferenceError("the generating function does not converge here")
            out.append({"x": str(x), "value": shown(mpmath.fsum(terms))})
    return out


# -- the file -------------------------------------------------------------------------------------
def reference(row: Row) -> Reference:
    """The reference of one problem."""
    family, task = row["family"], row.get("task", "auto")
    if family == "sum":
        return sum_reference(row)
    if family == "recurrence":
        return recurrence_reference(row)
    if family == "expansion":
        return near_reference(row)
    if to_sympy(parse_latex(row["latex"]).expr).free_symbols:
        return letter_reference(row)
    return verdict_reference(row) if task == "convergence" else value_reference(row)


def _late(*_: object) -> None:
    raise TimeoutError(f"more than {LONGEST} s")


def work(row: Row) -> tuple[str, Reference | None, str, float]:
    start = time.monotonic()
    new, why = _worked(row)
    return row["id"], new, why, time.monotonic() - start


def _worked(row: Row) -> tuple[Reference | None, str]:
    # the parts have limits of their own, which end this one
    signal.signal(signal.SIGALRM, _late)
    signal.alarm(LONGEST)
    try:
        return reference(row), ""
    except Exception as error:
        return None, f"{type(error).__name__}: {error}"
    finally:
        signal.alarm(0)


def load(path: Path) -> list[Row]:
    data = tomllib.loads(path.read_text("utf-8"))
    return [{"family": data["family"], **row} for row in data["problem"]]


def _toml(v: Any) -> str:
    if isinstance(v, list):
        inside = [_toml(i) for i in v]
        if any(isinstance(i, dict | list) for i in v):
            return "[\n" + "".join(f"  {i},\n" for i in inside) + "]"
        return "[" + ", ".join(inside) + "]"
    if isinstance(v, dict):
        return "{ " + ", ".join(f"{_key(k)} = {_toml(i)}" for k, i in v.items()) + " }"
    return str(v) if isinstance(v, int) else f"'{v}'"


def _key(k: str) -> str:
    return k if re.fullmatch(r"[A-Za-z0-9_-]+", k) else f"'{k}'"


def write_back(path: Path, found: dict[str, Reference], managed: Sequence[str] = MANAGED) -> None:
    """Put the references into the file; everything else stays as it is."""
    out = []
    for block in re.split(r"(?m)^(?=\[\[problem\]\])", path.read_text("utf-8")):
        name = re.search(r"(?m)^id = \"([^\"]+)\"", block)
        if not block.startswith("[[problem]]") or name is None or name[1] not in found:
            out.append(block)
            continue
        kept, inside = [], False
        for line in block.rstrip("\n").split("\n"):
            if inside:  # a list of points over several lines
                inside = line != "]"
                continue
            if any(line.startswith(f"{k} =") for k in managed):
                inside = line.endswith("[")
                continue
            kept.append(line)
        new = found[name[1]]
        kept += [f"{k} = {_toml(new[k])}" for k in managed if k in new]
        out.append("\n".join(kept) + "\n\n")
    path.write_text("".join(out).rstrip("\n") + "\n", "utf-8")


def differences(row: Row, new: Reference) -> list[str]:
    """What is stored and what is found now, compared as numbers."""
    out = []
    for key in MANAGED:
        old, now = row.get(key), new.get(key)
        if key != "oracle_by" and not _same(old, now, 15 if key != "oracle_near" else 60):
            out.append(f"{key}: stored {old}, now {now}"[:400])
    return out


def _same(a: Any, b: Any, digits: int) -> bool:
    if isinstance(a, list) and isinstance(b, list):
        return len(a) == len(b) and all(_same(p, q, digits) for p, q in zip(a, b, strict=True))
    if isinstance(a, dict) and isinstance(b, dict):
        return a.keys() == b.keys() and all(_same(a[k], b[k], digits) for k in a)
    if a is None or b is None or a == b:
        return bool(a == b)
    try:
        return close(a, b, digits)
    except ValueError:
        return False


def ensure_hash_seed() -> None:
    """Re-execute with ``PYTHONHASHSEED=0``: SymPy's output depends on
    string hashing."""
    if os.environ.get("PYTHONHASHSEED") != "0":
        env = {**os.environ, "PYTHONHASHSEED": "0"}
        os.execve(sys.executable, [sys.executable, *sys.argv], env)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n\n")[0])
    parser.add_argument("corpus", type=Path)
    parser.add_argument("--check", action="store_true", help="only compare with the stored ones")
    parser.add_argument("--only", default="", help="comma-separated problem ids")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--quiet", action="store_true")
    args = parser.parse_args(argv)
    ensure_hash_seed()
    only = {s for s in args.only.split(",") if s}
    rows = {r["id"]: r for r in load(args.corpus) if not only or r["id"] in only}
    found: dict[str, Reference] = {}
    bad = 0
    with ProcessPoolExecutor(args.jobs) as pool:
        for name, new, why, took in pool.map(work, rows.values(), chunksize=1):
            if new is None:
                bad += 1
                print(
                    f"{name}: no reference ({why}, {took:.0f} s)  {rows[name]['latex']}", flush=True
                )
                continue
            found[name] = new
            issues = differences(rows[name], new) if args.check else []
            bad += bool(issues)
            for issue in issues:
                print(f"{name}: {issue}", flush=True)
            if not args.quiet:
                print(f"{name}: {new} ({took:.1f} s)", flush=True)
    if args.check:
        print(f"checked {len(rows)} problems: {bad} with differences or no reference")
    else:
        write_back(args.corpus, found)
        print(f"wrote references for {len(found)} problems; {bad} without")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
