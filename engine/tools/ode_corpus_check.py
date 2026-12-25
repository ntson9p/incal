#!/usr/bin/env python3
"""References for the corpora of differential equations (P5.14).

``tests/corpora/ode_*_v1.toml`` store, next to every problem, solutions that were followed by
numbers. The equation is read with the engine's parser and router; everything after that is the
work of the tools of the textbook lists (``ode_references.py``, ``higher_ode_references.py``,
``ode_system_references.py``, ``ode_series_references.py``): the Runge-Kutta method with two step
sizes that agree, or an extrapolated midpoint method with 45 digits. None of them uses a solver
or the verifier of the engine. The keys are explained in :mod:`incal.corpus_odes`.

A problem gets ``oracle_near``, places very close to one place, only when it has the key ``about``
(the place of the series, written by hand). ``letters`` are chosen here, so that they agree
with the conditions of the problem, unless they are written by hand as well: an answer can be
for one case only (``\\omega > \\gamma``), and then the letters have to be of this case.
``within`` are two places between which the equation has a value.

    python tools/ode_corpus_check.py tests/corpora/ode_first_v1.toml [--check] [--jobs N]
"""

from __future__ import annotations

import argparse
import random
import signal
import sys
import time
from collections.abc import Iterator, Sequence
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path
from typing import Any, Final

import mpmath
import sympy

sys.path.insert(0, str(Path(__file__).parent))

import higher_ode_references as higher
import ode_references as first
import ode_series_references as near
import ode_system_references as systems
from series_corpus_check import NoReferenceError, ensure_hash_seed, load, number, write_back

from incal.ir.nodes import Apply, Eq, Mul, Sym, Tuple
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.router import route

MANAGED: Final = (
    "oracle_names",
    "oracle_letters",
    "oracle_free",
    "oracle_solutions",
    "oracle_runs",
    "oracle_constant",
    "oracle_ends",
    "oracle_exponents",
    "oracle_values",
    "oracle_near",
    "oracle_table",
    "oracle_by",
)
TABLES: Final = frozenset({"euler", "improved_euler", "runge_kutta"})
NUMBERS: Final = ("2", "3", "5/4", "3/4", "7/3", "1/2", "5", "4/5", "7/2", "1/3", "9", "1/5")
"""For the letters of a problem: positive, and no two of them are the same."""
CHOICES: Final = 500
DIGITS: Final = 30
TABLE_DIGITS: Final = 20
LONGEST: Final = 100
BEHIND: Final = tuple(Fraction(v) for v in ("1/10", "1/5", "1/4", "2/5", "1/2", "1", "2"))
"""Where an answer shows decimal values (ADR-0020 §4), seen from the starting place."""
Row = dict[str, Any]
Reference = dict[str, Any]


# -- letters ---------------------------------------------------------------------------------------
def letters(row: Row) -> dict[str, str]:
    """Numbers for the letters of the problem that agree with its conditions."""
    if "letters" in row:
        return dict(row["letters"])
    ode = route(parse_latex(row["latex"]).expr, row["task"]).ode
    if ode is None:
        raise NoReferenceError("no differential equation")
    said = [e for eq in ode.equations for e in (eq.lhs, eq.rhs)]
    said += [e for g in ode.given for e in (g.at, g.value)]
    own = {ode.x.name, *ode.names}
    found = {s.name for e in said for s in to_sympy(e).free_symbols} - own
    where = [first._plain(to_sympy(c)) for c in ode.conditions]
    where = [c for c in where if {s.name for s in c.free_symbols} <= found]
    for values in _choices(len(found)):
        chosen = dict(zip(sorted(found), values, strict=True))
        at = {sympy.Symbol(k): sympy.Rational(v) for k, v in chosen.items()}
        if all(c.subs(at) == sympy.true for c in where):
            return chosen
    raise NoReferenceError("no numbers for the letters")


def _choices(many: int) -> Iterator[Sequence[str]]:
    """Different numbers: the first ones, then by chance, then with some below 0."""
    rng = random.Random(first.SEED)
    signed = (*NUMBERS, *(f"-{v}" for v in NUMBERS))
    yield NUMBERS[:many]
    for pool in (NUMBERS, signed):
        for _ in range(CHOICES):
            yield rng.sample(pool, many)


# -- numerical methods -----------------------------------------------------------------------------
def table(row: Row) -> Reference:
    """The value of the method at the end, from its definition, without rounding on the way."""
    problem = parse_latex(row["latex"]).expr
    assert isinstance(problem, Tuple)
    equation, *others = problem.items
    ode = route(equation, "auto").ode
    assert ode is not None
    name, x = ode.names[0], to_sympy(ode.x)
    f, slope = to_sympy(ode.function(name)), sympy.Symbol("p_")
    (eq,) = ode.equations
    gap = (to_sympy(eq.lhs) - to_sympy(eq.rhs)).subs(sympy.Derivative(f, x), slope)
    (rule,) = sympy.solve(gap, slope)
    here, there = sympy.Symbol("x_"), sympy.Symbol("y_")
    rate = sympy.lambdify([here, there], rule.subs(f, there).subs(x, here), "mpmath")
    size = count = start = end = None
    for item in others:
        if isinstance(item, Eq) and isinstance(item.lhs, Apply):
            start = (_number(item.lhs.args[0]), _number(item.rhs))
        elif isinstance(item, Eq) and item.lhs == Sym("h"):
            size = _number(item.rhs)
        elif isinstance(item, Eq) and item.lhs == Sym("n"):
            count = int(_number(item.rhs))
        elif isinstance(item, Mul) and item.factors[0] == ode.function(name):  # y(0.5) for y = y(x)
            end = _number(item.factors[1])
        elif isinstance(item, Apply):
            end = _number(item.args[0])
        else:
            raise NoReferenceError(f"cannot read {item}")
    if start is None or end is None or (size is None) == (count is None):
        raise NoReferenceError("a value is missing")
    if count is None:
        count = int(mpmath.nint((end - start[0]) / size))
        if abs(start[0] + count * size - end) > mpmath.mpf(10) ** -20:
            raise NoReferenceError("no whole number of steps")
    y, h = start[1], (end - start[0]) / count
    for i in range(count):
        y += h * _mean_slope(row["task"], rate, start[0] + i * h, y, h)
    shown = [str(count), *(mpmath.nstr(v, TABLE_DIGITS) for v in (end, y))]
    return {"oracle_names": [name, ode.x.name], "oracle_table": shown, "oracle_by": "mpmath"}


def _mean_slope(task: str, rate: Any, x: Any, y: Any, h: Any) -> Any:
    k1 = rate(x, y)
    if task == "euler":
        return k1
    if task == "improved_euler":
        return (k1 + rate(x + h, y + h * k1)) / 2
    k2 = rate(x + h / 2, y + h * k1 / 2)
    k3 = rate(x + h / 2, y + h * k2 / 2)
    return (k1 + 2 * k2 + 2 * k3 + rate(x + h, y + h * k3)) / 6


def _number(e: Any) -> Any:
    return mpmath.mpf(str(sympy.N(to_sympy(e), DIGITS + 5)))


# -- one problem -----------------------------------------------------------------------------------
def reference(row: Row) -> Reference:
    if row["task"] in TABLES:
        with mpmath.workdps(DIGITS):
            return table(row)
    own = letters(row)
    question: Row = {"equation": row["latex"], **({"letters": own} if own else {})}
    if "within" in row:
        question["within"] = row["within"]
    ode = route(parse_latex(row["latex"]).expr, row["task"]).ode
    assert ode is not None
    tool = systems if len(ode.names) > 1 else first if ode.order == 1 else higher
    out: Reference = {"oracle_letters": own} if own and "letters" not in row else {}
    who = []
    followed = tool.reference(question)
    if isinstance(followed, str) and tool is first:
        followed = by_quadrature(question) or followed
    if isinstance(followed, dict):
        out |= {f"oracle_{k}": v for k, v in followed.items() if v not in ([], None)}
        if followed.get("solutions") == "none":
            out |= {"oracle_solutions": []}
            out.pop("oracle_free", None)
        who.append("runge-kutta")
    if "about" in row and "oracle_solutions" not in out:
        close = near.reference({**question, "about": row["about"]})
        if isinstance(close, dict):
            out |= {f"oracle_{k}": v for k, v in close.items() if k != "values"}
            who.append("mpmath")
        elif not who:
            followed = f"{followed}; {close}"
        else:
            raise NoReferenceError(f"no places near {row['about']}: {close}")
    if not who:
        raise NoReferenceError(followed)
    try:
        values = near.values(question, BEHIND) if "oracle_solutions" not in out else []
    except (AssertionError, TypeError, ValueError, ArithmeticError):
        values = []  # the solution starts where the equation has no value
    if values:
        out["oracle_values"] = values
    return {**out, "oracle_by": "+".join(who)}


def by_quadrature(question: Row) -> Reference | None:
    """``y' = f(x)`` where the steps of the Runge-Kutta method do not agree, as next to the end of
    ``\\sqrt{a^2 - x^2}``."""
    eq = first.Equation(question)
    if eq.f.has(eq.y) or len(eq.starts) != 1:
        return None
    ((x0, y0),) = eq.starts
    runs = []
    for far in (0.3, -0.3):
        try:
            places = [
                (x, y0 + mpmath.quad(lambda t: eq.slopes(t, 0.0)[0], [x0, x]))
                for x in (x0 + far / 2, x0 + far)
            ]
        except (IndexError, ValueError, ArithmeticError):
            continue
        runs.append([f"{v:.12g}" for v in (x0, y0, *(float(v) for p in places for v in p))])
    return {"names": eq.names, "runs": runs} if runs else None


def _late(*_: object) -> None:
    raise TimeoutError(f"more than {LONGEST} s")


def work(row: Row) -> tuple[str, Reference | None, str, float]:
    start = time.monotonic()
    signal.signal(signal.SIGALRM, _late)
    signal.alarm(LONGEST)
    try:
        return row["id"], reference(row), "", time.monotonic() - start
    except Exception as error:  # some of them cannot go to another process
        return row["id"], None, f"{type(error).__name__}: {error}"[:200], time.monotonic() - start
    finally:
        signal.alarm(0)


# -- the file --------------------------------------------------------------------------------------
def differences(row: Row, new: Reference) -> list[str]:
    """What is stored and what is found now, compared as numbers."""
    out = []
    for key in MANAGED:
        old, now = row.get(key), new.get(key)
        if not _same(old, now, key):
            out.append(f"{key}: stored {old}, now {now}"[:400])
    return out


def _same(a: Any, b: Any, key: str) -> bool:
    if isinstance(a, list) and isinstance(b, list):
        return len(a) == len(b) and all(_same(p, q, key) for p, q in zip(a, b, strict=True))
    if a is None or b is None or a == b or key in {"oracle_by", "oracle_names"}:
        return bool(a == b)
    if not isinstance(a, str) or not isinstance(b, str):
        return False
    with mpmath.workdps(60):
        p, q = number(a), number(b)
        digits = {"oracle_near": min(len(a), near.DIGITS) - 3, "oracle_ends": 4}.get(key, 9)
        return bool(abs(p - q) <= mpmath.mpf(10) ** -digits * max(1, abs(q)))


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n\n")[0])
    parser.add_argument("corpus", type=Path)
    parser.add_argument("--check", action="store_true", help="only compare with the stored ones")
    parser.add_argument("--only", default="", help="comma-separated problem ids")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args(argv)
    ensure_hash_seed()
    only = {s for s in args.only.split(",") if s}
    rows = {r["id"]: r for r in load(args.corpus) if not only or r["id"] in only}
    found: dict[str, Reference] = {}
    bad = 0
    with ProcessPoolExecutor(args.jobs) as pool:
        for name, new, why, took in pool.map(work, rows.values(), chunksize=1):
            if new is None:
                if args.check and not any(k.startswith("oracle_") for k in rows[name]):
                    continue  # known to have none: it is in the notes of the corpus
                bad += 1
                print(f"{name}: no reference ({why}, {took:.0f} s)  {rows[name]['latex']}")
                continue
            found[name] = new
            issues = differences(rows[name], new) if args.check else []
            bad += bool(issues)
            for issue in issues:
                print(f"{name}: {issue}", flush=True)
    if args.check:
        print(f"checked {len(rows)} problems: {bad} with differences or no reference")
    else:
        write_back(args.corpus, found, MANAGED)
        print(f"wrote references for {len(found)} problems; {bad} without")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
