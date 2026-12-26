#!/usr/bin/env python3
r"""References for the corpora of transforms and Fourier series (P5.16).

``tests/corpora/{laplace,fourier_series,fourier_transforms,z_transforms,mellin}_v1.toml`` store,
next to every problem, numbers that were found without the engine. A problem is read by the
engine's parser and router and handed to SymPy; everything after that is the work of the tools of
the textbook lists (``laplace_references.py`` and the others): quadrature, sums, means over a
circle, two inversions that agree, equations followed in ``t``. None of them uses a solver or the
verifier of the engine. The keys are explained in :mod:`incal.corpus_transforms`.

Two references are found here:

* the elements of a recurrence, one after the other, from the given ones;
* ``f(x) = \frac{1}{2\pi i}\int x^{-s}F(s)ds`` for an inverse Mellin transform, along two paths in
  the strip that agree. Far from the real axis a path turns to the side on which ``x^{-s}F(s)``
  is small. ``F`` has a pole at a finite end of the strip, unless ``no_pole`` says that it has none
  on the real axis.

Some keys are written by hand: ``letters`` (numbers for the letters; the ones that are missing are
chosen here), ``strip`` of an inverse Mellin transform and ``circle`` of an inverse Z transform
(what the problem says, or the usual one), ``sides = "two"`` for a sequence that begins before 0,
``same_as``, a formula for a convolution, ``omega`` and ``wave`` of a function with waves in a
Mellin transform (``\sin(\omega x^p)``).

    python tools/transform_corpus_check.py tests/corpora/laplace_v1.toml [--check] [--jobs N]
"""

from __future__ import annotations

import argparse
import signal
import sys
import time
from collections.abc import Callable, Sequence
from concurrent.futures import ProcessPoolExecutor
from itertools import pairwise
from pathlib import Path
from typing import Any, Final

import mpmath
import sympy
from sympy.core.function import AppliedUndef

sys.path.insert(0, str(Path(__file__).parent))

import fourier_series_references as series
import fourier_transform_references as fourier
import laplace_references as laplace
import mellin_references as mellin
import z_transform_references as z_tool
from series_corpus_check import NoReferenceError, ensure_hash_seed, load, write_back

from incal.ir.nodes import Expr, Transform
from incal.ir.subst import free_letters
from incal.ir.transforms import family, is_inverse
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.router import route
from incal.router.problem import Problem

MANAGED: Final = (
    "oracle_letters",
    "oracle_from",
    "oracle_radius",
    "oracle_strip",
    "oracle_values",
    "oracle_impulses",
    "oracle_weighed",
    "oracle_runs",
    "oracle_ends",
    "oracle_half",
    "oracle_cos",
    "oracle_sin",
    "oracle_jumps",
    "oracle_corners",
    "oracle_by",
)
NUMBERS: Final = ("3/2", "5/4", "2/3", "7/3", "4/5", "9/4", "1/3", "11/5", "1/2", "7/8", "3", "1/5")
"""For the letters of a problem: positive, and no two of them are the same."""
CHOICES: Final = 4000
LONGEST: Final = 300
DIGITS: Final = 30
LAST: Final = 14
"""The elements of a recurrence that are worked out."""
AT: Final = ("0.35", "0.8", "1.7", "3.6")
"""The places of an inverse Mellin transform."""
TURN: Final = 5
"""How far from the real axis a path turns."""
Row = dict[str, Any]
Reference = dict[str, Any]
Num = Any


# -- letters ---------------------------------------------------------------------------------------
def letters(row: Row) -> dict[str, str]:
    """Numbers for the letters of the problem that agree with its conditions"""
    if "letters" in row:
        return dict(row["letters"])
    task = row.get("task", "auto")
    problem = route(parse_latex(row["latex"], task=task).expr, task)
    names = _names(problem)
    if not names:
        return {}
    conditions = [
        to_sympy(c)
        for given in (problem.given, _more_conditions(problem))
        for c in given
        if {x.name for x in free_letters(c)} <= set(names)
    ]
    for k in range(CHOICES):
        chosen = [NUMBERS[(k // len(NUMBERS) ** i) % len(NUMBERS)] for i in range(len(names))]
        if len(set(chosen)) < len(chosen):
            continue
        env = {n: sympy.Rational(v) for n, v in zip(names, chosen, strict=True)}
        if all(c.subs({x: env[x.name] for x in c.free_symbols}) == True for c in conditions):  # noqa: E712
            return dict(zip(names, chosen, strict=True))
    raise NoReferenceError("no numbers for the letters")


def _more_conditions(problem: Problem) -> Sequence[Expr]:
    if problem.fourier is not None:
        return problem.fourier.conditions
    return () if problem.ode is None else problem.ode.conditions


def _names(problem: Problem) -> list[str]:
    if problem.fourier is not None:
        q = problem.fourier
        own = {q.x.name}
        parts = [q.f, q.low, q.high, *(e for p in q.parts for e in (p.f, p.low, p.high))]
        found = {x.name for e in parts for x in free_letters(e)}
    elif isinstance(problem.goal, Transform):
        own = {problem.goal.var.name}
        found = {x.name for x in free_letters(problem.goal.expr)}
        if problem.period is not None:
            found |= {x.name for x in free_letters(problem.period)}
    elif problem.ode is not None:
        own = {problem.ode.x.name, *problem.ode.names}
        found = {x.name for e in problem.ode.equations for x in free_letters(e)}
        found |= {x.name for g in problem.ode.given for x in free_letters(g.value)}
        found |= {x.name for g in problem.ode.given for x in free_letters(g.at)}
    else:
        rule = problem.recurrence
        assert rule is not None
        own = {rule.n.name}
        found = {x.name for e in rule.equations for x in free_letters(e)}
        found |= {x.name for g in rule.initial for x in free_letters(g.value)}
    return sorted(found - own)


def _put(e: Any, row: Row) -> Any:
    values = {n: sympy.Rational(v) for n, v in row["letters"].items()}
    return e.subs({x: values[x.name] for x in e.free_symbols if x.name in values})


# -- the parts -------------------------------------------------------------------------------------
def reference(row: Row) -> Reference:
    own = letters(row)
    task = row.get("task", "auto")
    row = {**row, "problem": row["latex"], "task": task, "letters": own}
    problem = route(parse_latex(row["latex"], task=task).expr, task)
    if problem.fourier is not None:
        out = _coefficients(row, problem.fourier)
    elif problem.ode is not None:
        out = {**_with("equation", row), "by": "followed in t"}
    elif problem.recurrence is not None:
        out = _elements(row, problem.recurrence)
    elif isinstance(problem.goal, Transform):
        out = _transform(row, problem.goal)
    else:
        raise NoReferenceError(f"a problem of the kind {problem.kind}")
    found = {f"oracle_{k}": v for k, v in out.items() if v not in ([], None)}
    return {**({"oracle_letters": own} if own else {}), **found}


def _instead(row: Row, goal: Transform) -> str:
    """The problem with ``same_as``, a formula for the convolution in it. The two are compared by
    quadrature: ``\\int f(\\tau)g(t-\\tau)d\\tau`` is 0 for ``t < 0`` when ``f`` and ``g`` are."""
    area = to_sympy(goal.expr)
    if goal.kind != "fourier" or not isinstance(area, sympy.Integral):
        raise NoReferenceError("same_as is for a convolution")
    ((tau, *_),) = area.limits
    t = to_sympy(goal.var)
    inner = sympy.lambdify((tau, t), area.function, ["mpmath", {"Heaviside": _step}])
    known = to_sympy(parse_latex(row["same_as"], task=goal.kind).expr)
    formula = sympy.lambdify(t, known, ["mpmath", {"Heaviside": _step}])
    with mpmath.workdps(DIGITS):
        for at in ("-1.3", "0.4", "1.7", "3.1"):
            x = mpmath.mpf(at)
            cuts = sorted({mpmath.mpf(-40), mpmath.mpf(0), x, mpmath.mpf(40)})
            ways = [min(max(c, -40), 40) for a, b in pairwise(cuts) for c in (a, (a + b) / 2)]
            found = mpmath.quad(lambda v, x=x: inner(v, x), [*ways, mpmath.mpf(40)])
            if abs(found - formula(x)) > mpmath.mpf(10) ** -15:
                raise NoReferenceError(f"same_as is another function at {at}")
    return rf"\mathcal{{F}}\{{{row['same_as']}\}}"


def _step(x: Num, *_: object) -> Num:
    return mpmath.mpf(1 if x >= 0 else 0)


def _with(kind: str, row: Row) -> Reference:
    """At the precision that the tool for the Laplace lists needs"""
    found = laplace.reference(kind, False, row)
    if isinstance(found, str):
        raise NoReferenceError(found)
    return found


def _transform(row: Row, goal: Transform) -> Reference:
    name = family(goal.kind)
    back = is_inverse(goal.kind)
    if name == "laplace":
        out = _with("inverse" if back else "transform", row)
        return {**out, "by": "two inversions" if back else "quadrature"}
    if name == "mellin" and back:
        return _back(row, goal)
    if "same_as" in row:
        row = {**row, "problem": _instead(row, goal)}
    tool: Any = {"fourier": fourier, "z_transform": z_tool, "mellin": mellin}[name]
    found = tool.reference("inverse" if back and name != "fourier" else "transform", False, row)
    if isinstance(found, str):
        raise NoReferenceError(found)
    if name == "fourier":
        return {"weighed": found["values"], "by": "quadrature with weights"}
    return {**found, "by": "quadrature" if name == "mellin" else "circle" if back else "sums"}


def _coefficients(row: Row, q: Any) -> Reference:
    parts = [(p.low, p.high, p.f) for p in q.parts] or [(q.low, q.high, q.f)]
    x = to_sympy(q.x)

    def number(e: Any) -> Num:
        return mpmath.mpf(sympy.N(_put(to_sympy(e), row), series.DIGITS))

    with mpmath.workdps(series.DIGITS):
        known = [
            (a, b, sympy.lambdify(x, f, "mpmath"))
            for low_, high_, e in parts
            for a, b, f in _smooth(_put(to_sympy(e), row), x, number(low_), number(high_))
        ]
        found = series.of_parts(known, row["task"])
        low, high = known[0][0], known[-1][1]
        shown = {
            "ends": [series.shown(v) for v in ((-high if q.is_half else low), high)],
            "half": 1 if q.is_half else None,
            "corners": [series.shown(b) for _, b, _ in known[:-1]],
        }
    jumps = found.pop("jumps")
    return {**shown, **found, "jumps": jumps[::2], "by": "quadrature"}


def _smooth(f: Any, x: Any, low: Num, high: Num) -> list[tuple[Num, Num, Any]]:
    """The function between the zeros of ``u`` in ``|u|``, without the bars"""
    bars = sorted(f.atoms(sympy.Abs), key=str)
    if f.has(sympy.sign, sympy.Heaviside, sympy.floor):
        raise NoReferenceError("a function with jumps")
    cuts = {low, high}
    many = 500
    for bar in bars:
        u = sympy.lambdify(x, bar.args[0], "mpmath")
        grid = [low + (high - low) * k / many for k in range(many + 1)]
        for a, b in pairwise(grid):
            if u(a) == 0 and a not in (low, high):
                cuts.add(a)
            elif u(a) * u(b) < 0:
                cuts.add(mpmath.findroot(u, (a, b), solver="anderson"))
    out = []
    for a, b in pairwise(sorted(cuts)):
        inside = {x: sympy.Float((a + b) / 2, 30)}
        signs = {e: sympy.sign(sympy.N(e.args[0].subs(inside))) * e.args[0] for e in bars}
        out.append((a, b, f.xreplace(signs)))
    return out


# -- recurrences -----------------------------------------------------------------------------------
def _elements(row: Row, rule: Any) -> Reference:
    """The elements from the given ones on, one after the other"""
    if len(rule.names) != 1:
        raise NoReferenceError("a system of recurrences")
    (name,) = rule.names
    n = to_sympy(rule.n)
    known = {g.place: _exact(_put(to_sympy(g.value), row)) for g in rule.initial}
    gap = to_sympy(rule.equations[0].lhs) - to_sympy(rule.equations[0].rhs)
    gap = _put(gap, row)
    calls = [c for c in gap.atoms(AppliedUndef) if c.func.__name__ == name]
    shifts = {c: int(sympy.expand(c.args[0] - n)) for c in calls}
    top, bottom = max(shifts.values()), min(shifts.values())
    first = max(known) + 1 if known else 0
    for k in range(first, LAST):
        at = k - top
        if at + bottom not in known and any(
            at + s not in known for s in shifts.values() if s < top
        ):
            raise NoReferenceError(f"the element {at + bottom} is not given")
        y = sympy.Symbol("y_k")
        here = gap.xreplace({c: y if s == top else known[at + s] for c, s in shifts.items()})
        here = here.subs(n, at).replace(
            lambda e: isinstance(e, (sympy.Heaviside, sympy.DiracDelta)),
            lambda e: sympy.Integer(
                int(e.args[0] >= 0 if isinstance(e, sympy.Heaviside) else e.args[0] == 0)
            ),
        )
        known[k] = _exact(sympy.solve(sympy.expand(here), y)[0])
    values = [v for k in sorted(known) if k >= 0 for v in (str(k), str(known[k]))]
    return {"values": values, "by": "element by element"}


def _exact(e: Any) -> Any:
    found = sympy.nsimplify(sympy.simplify(e), rational=True)
    if not found.is_rational:
        raise NoReferenceError("an element that is no fraction")
    return found


# -- inverse Mellin transforms ---------------------------------------------------------------------
def _back(row: Row, goal: Transform) -> Reference:
    if "strip" not in row:
        raise NoReferenceError("which strip?")
    ends = [mpmath.mpf(v) for v in str(row["strip"]).split()]
    s = to_sympy(goal.var)
    f = sympy.lambdify(s, _put(to_sympy(goal.expr), row), "mpmath")
    with mpmath.workdps(DIGITS):
        for end in ends:
            if mpmath.isfinite(end) and "no_pole" not in row and not _is_pole(f, end):
                raise NoReferenceError(f"no pole at the end {end} of the strip")
        low, high = ends
        if mpmath.isinf(low) and mpmath.isinf(high):
            low, high = mpmath.mpf(-1), mpmath.mpf(1)
        elif mpmath.isinf(high):
            high = low + 3
        elif mpmath.isinf(low):
            low = high - 3
        middle = [low + (high - low) * mpmath.mpf(q) for q in ("0.36", "0.58")]
        values = []
        for place in row.get("at", AT):
            x = mpmath.mpf(place)
            one, two = (_along(f, x, c) for c in middle)
            if abs(one - two) > mpmath.mpf(10) ** -12 * max(1, abs(one)):
                raise NoReferenceError(f"two paths give {one} and {two}")
            if abs(mpmath.im(one)) > mpmath.mpf(10) ** -12 * max(1, abs(one)):
                raise NoReferenceError("the function is not real")
            values += [place, laplace.shown(mpmath.re(one))]
    return {"values": values, "by": "two paths"}


def _is_pole(f: Callable[[Num], Num], end: Num) -> bool:
    return bool(abs(f(end + mpmath.mpf(10) ** -12)) > 10**6)


def _along(f: Callable[[Num], Num], x: Num, c: Num) -> Num:
    """``\\frac{1}{2\\pi}\\int x^{-s}F(s)d\\tau`` with ``s = c + i\\tau``; it turns far away"""

    def value(tau: Num, way: int) -> Num:
        far = max(mpmath.mpf(0), abs(tau) - TURN)
        slope = way * mpmath.sign(tau) if abs(tau) > TURN else 0
        at = mpmath.mpc(c + way * far, tau)
        return f(at) * mpmath.power(x, -at) * mpmath.mpc(1, -slope) / (2 * mpmath.pi)

    tiny = mpmath.mpf(10) ** -24
    for way in (0, -1, 1):
        for end in (60, 200, 600):
            sizes = [abs(value(mpmath.mpf(t), way)) for t in (end, -end, 0.9 * end, -0.9 * end)]
            if max(sizes) < tiny:
                grid = [-mpmath.mpf(end), *_grid(end), mpmath.mpf(end)]
                found, error = mpmath.quad(lambda t, way=way: value(t, way), grid, error=True)
                if error > mpmath.mpf(10) ** -13:
                    raise NoReferenceError("the quadrature is not sure")
                return found
    raise NoReferenceError(f"no path for x = {x}")


def _grid(end: int) -> list[Num]:
    near = [mpmath.mpf(k) / 2 for k in range(-2 * TURN, 2 * TURN + 1)]
    far = [v for v in (6, 7, 9, 12, 16, 22, 30, 40, 60, 90, 130, 200, 300, 450) if v < end]
    return [*(-mpmath.mpf(v) for v in reversed(far)), *near, *map(mpmath.mpf, far)]


# -- the file --------------------------------------------------------------------------------------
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


def differences(row: Row, new: Reference) -> list[str]:
    """What is stored and what is found now, compared as numbers"""
    return [
        f"{key}: stored {row.get(key)}, now {new.get(key)}"[:400]
        for key in MANAGED
        if not _same(row.get(key), new.get(key))
    ]


def _same(a: Any, b: Any) -> bool:
    if isinstance(a, list) and isinstance(b, list):
        return len(a) == len(b) and all(_same(p, q) for p, q in zip(a, b, strict=True))
    if a == b or a is None or b is None:
        return bool(a == b)
    if not isinstance(a, str) or not isinstance(b, str):
        return False
    try:
        p, q = _numbers(a), _numbers(b)
    except (ValueError, TypeError):
        return False
    return len(p) == len(q) and all(
        u == v or abs(u - v) <= mpmath.mpf(10) ** -11 * max(1, abs(v))
        for u, v in zip(p, q, strict=True)
    )


def _numbers(text: str) -> list[Num]:
    """``0 1.5`` or ``3/2``"""
    parts = [v.partition("/") for v in text.split()]
    return [mpmath.mpf(a) / (mpmath.mpf(b) if b else 1) for a, _, b in parts]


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
