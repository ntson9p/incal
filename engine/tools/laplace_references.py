r"""Oracle references for Laplace transforms (work package P5.15).

A development tool, not engine code. It fills ``tests/data/laplace.toml``:

* ``[[transform]]``: ``values = [s, F(s), ...]`` by quadrature of
  ``\int_{0^-}^\infty e^{-st} f(t) dt``, and ``from``: the transform exists for every ``s``
  above this number (the growth of ``f`` at large ``t``, to two decimals; ``-inf`` for a
  function that is 0 from some place on or falls faster than every exponential function).
* ``[[inverse]]``: ``values = [t, f(t), ...]`` by the numerical inversion of ``F`` along two
  different paths (Talbot, de Hoog), which have to agree; ``e^{-as}`` is taken as a delay
  first. ``impulses = [a, q, c, ...]`` stand for ``c \delta^{(q)}(t-a)``, read from the
  polynomial part of ``F``.
* ``[[equation]]``: ``runs = [[t, y(t), ...], ...]``, solutions followed in ``t`` by
  ``followed_equations.py``; for a system the functions stand one after the other at each
  place. Without values at the start there are two runs with values from this tool.
* ``[[none]]``: the reason ``why`` there is no transform: at the place ``at`` the function
  grows at least like ``1/(t-a)``, or ``at = 'inf'`` and it grows faster than every
  exponential function. Both are looked at with numbers.

``letters`` are the numbers for the letters of a problem, and ``with`` gives a function and
its transform for an unknown one, ``f = ['e^{-t}', '\frac{1}{s+1}']``; that they belong
together is checked by quadrature too.

The problem is read by the engine's parser and router and handed to SymPy; from there on
nothing of the engine is used. ``--check`` recomputes everything and compares it with the
stored numbers, exiting with status 1 on any difference.

Usage (from ``engine/``)::

    python tools/laplace_references.py [--check | --new] [--jobs N] [--only TEXT]
"""

from __future__ import annotations

import argparse
import json
import sys
import tomllib
from collections.abc import Iterator
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from itertools import pairwise
from pathlib import Path
from typing import Any

import mpmath
import sympy
from followed_equations import (
    DIGITS,
    CannotFollowError,
    Followed,
    Linear,
    as_function,
    by_abel,
    impulses,
    number,
    places_in,
    read,
    solved_for_y,
    t,
)

from incal.ir.nodes import Transform
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.router import route

FILE = Path(__file__).parent.parent / "tests" / "data" / "laplace.toml"
KINDS = ("transform", "inverse", "equation", "none")
CLOSE = mpmath.mpf(10) ** -14
SHOWN = 18
FAR = (2000, 4000)
"""Where the growth of a function is measured."""
AFTER = ("0.31", "0.87", "1.63", "2.71", "4.13")
"""The places at which a function is written down."""
STARTS = (("0.7", "-1.1", "0.4", "1.3"), ("-0.6", "0.9", "1.7", "-0.8"))
s = sympy.Symbol("s_")

type Num = Any


# -- reading ---------------------------------------------------------------------------
def problem_of(row: dict[str, Any]) -> Any:
    task = row.get("task", "auto")
    return route(parse_latex(row["problem"], task=task).expr, task)


def numbered(e: Any, row: dict[str, Any], names: dict[Any, Any]) -> Any:
    """``e`` with numbers for the letters and functions for the unknown ones."""
    letters = {n: sympy.Rational(x) for n, x in row.get("letters", {}).items()}
    here = {x: letters[x.name] for x in e.free_symbols if x.name in letters}
    e = e.subs(here)
    for call in sorted(e.atoms(sympy.core.function.AppliedUndef), key=str):
        name = call.func.__name__
        for one, pair in row.get("with", {}).items():
            for which, latex, plain in ((one, pair[0], "t"), (one.upper(), pair[1], "s")):
                if name == which and name not in map(str, names):
                    body = to_sympy(parse_latex(latex).expr)
                    (var,) = [x for x in body.free_symbols if x.name == plain] or [t]
                    e = e.xreplace({call: body.subs(var, call.args[0])})
    return e.subs(names).doit(integrals=True)


# -- forward ---------------------------------------------------------------------------
def growth(f: Any, period: Num | None) -> str:
    """The number above which ``\\int_0^\\infty e^{-st}f(t)dt`` exists, to two decimals."""
    if period is not None:
        return "0"
    rest, _ = impulses(f, t)
    found = []
    value = as_function(rest)
    for far in FAR:
        top = max(abs(value(mpmath.mpf(far) + mpmath.mpf(i) / 7)) for i in range(60))
        if top == 0:
            return "-inf"
        found.append(mpmath.log(top))
    rate = (found[1] - found[0]) / (FAR[1] - FAR[0])
    if rate < -50:
        return "-inf"
    if rate > 50:
        raise CannotFollowError("grows faster than every exponential function")
    out = mpmath.nstr(mpmath.nint(rate * 50) / 50, 4)
    return "0" if float(out) == 0 else out.removesuffix(".0")


def _weighted(value: Any, at: Num, period: Num | None, shift: Num, x: Num) -> Num:
    place = x - shift
    if period is not None:  # inside of the first period, also after rounding
        place = max(min(place, period - CLOSE), mpmath.mpf(0))
    return mpmath.exp(-at * x) * value(place)


def image(f: Any, at: Num, low: Num, period: Num | None = None) -> Num:
    """The integral ``\\int_{0^-}^\\infty e^{-st}f(t)dt`` by quadrature on short pieces."""
    rest, found = impulses(f, t)
    value = as_function(rest)
    far = 75 / (at - low if low != -mpmath.inf else mpmath.mpf(3))
    cuts = {mpmath.mpf(0), far, *(number(c) for c in places_in(rest, t) if 0 < float(c) < far)}
    if period is not None:
        inside = sorted(c for c in cuts if c < period - CLOSE)
        far = period * mpmath.ceil(far / period)
        many = int(far / period)
        cuts = {k * period + c for k in range(many) for c in inside} | {far}
    points = sorted(cuts)
    total = mpmath.mpf(0)
    for a, b in pairwise(points):
        pieces = max(1, int(mpmath.ceil(b - a)))
        shift = period * mpmath.floor((a + b) / 2 / period) if period is not None else 0
        inner = partial(_weighted, value, at, period, shift)
        for i in range(pieces):
            ends = [a + (b - a) * i / pieces, a + (b - a) * (i + 1) / pieces]
            if i == 0:  # t^{-1/2} at the start of a piece
                total += mpmath.quad(inner, ends, maxdegree=8)
            else:
                total += mpmath.quad(inner, ends, method="gauss-legendre")
    for a, q, c in found:
        if float(a) >= 0:
            total += number(c) * at**q * mpmath.exp(-at * number(a))
    return total


def forward(row: dict[str, Any]) -> dict[str, Any]:
    problem = problem_of(row)
    goal = problem.goal
    assert isinstance(goal, Transform)
    f = numbered(to_sympy(goal.expr), row, {})
    f = f.subs({x: t for x in f.free_symbols if x.name == goal.var.name})
    period = None
    if problem.period is not None:
        period = number(numbered(to_sympy(problem.period), row, {}))
    start = growth(f, period)
    low = mpmath.mpf(start)
    base = max(low, mpmath.mpf(0)) if low == -mpmath.inf else low
    out = []
    for more in ("0.7", "1.9", "4.3"):
        at = base + mpmath.mpf(more)
        out += [mpmath.nstr(at, 6), shown(image(f, mpmath.mpf(mpmath.nstr(at, 6)), low, period))]
    return {"from": start, "values": out}


def shown(value: Num) -> str:
    return "0" if abs(value) < mpmath.mpf(10) ** -25 else mpmath.nstr(value, SHOWN)


# -- inverse ---------------------------------------------------------------------------
def delays(f: Any) -> dict[Any, Any]:
    """``{a: G(s)}`` for ``\\sum e^{-as}G(s)``"""
    if f.has(sympy.sinh, sympy.cosh):
        f = f.rewrite(sympy.exp)
    lines = {
        n: sympy.Dummy()
        for n in sorted(f.atoms(sympy.exp), key=str)
        if sympy.expand(n.args[0]).is_polynomial(s) and sympy.degree(n.args[0], s) == 1
    }
    if not lines:
        return {sympy.Integer(0): f}
    top, below = sympy.fraction(sympy.together(f.xreplace(lines)))
    if below.has(*lines.values()):
        raise CannotFollowError("e^{-as} in the denominator")
    out: dict[Any, Any] = {}
    for powers, front in sympy.Poly(sympy.expand(top), *lines.values()).terms():
        whole = sympy.expand(sum(k * n.args[0] for k, n in zip(powers, lines, strict=True)))
        a = -whole.coeff(s, 1)
        out[a] = out.get(a, 0) + front * sympy.exp(whole.coeff(s, 0)) / below
    return out


def _is_root_of_quadratic(n: Any) -> bool:
    if not (isinstance(n, sympy.Pow) and n.exp.is_Rational and not n.exp.is_Integer):
        return False
    return bool(n.base.is_polynomial(s) and sympy.degree(n.base, s) == 2)


def _with_cuts_to_the_left(n: Any) -> Any:
    """``\\sqrt{s-3i}\\sqrt{s+3i}`` for ``\\sqrt{s^2+9}``, whose own cut goes from ``3i`` up"""
    base = sympy.Poly(n.base, s)
    roots = sympy.roots(base)
    ways = [(s - r) ** (n.exp * m) for r, m in roots.items()]
    return sympy.Mul(base.LC() ** n.exp, *ways)


def inverted(g: Any, x: Num) -> Num:
    """The value at ``x`` of the function with the transform ``g``, by two ways that agree"""
    low = sympy.Integer(0)
    g = g.replace(  # its branch cut would cross Talbot's path
        lambda n: isinstance(n, sympy.atan) and n.args[0].is_polynomial(s),
        lambda n: sympy.pi / 2 - sympy.atan(1 / n.args[0]),
    )
    g = g.replace(_is_root_of_quadratic, _with_cuts_to_the_left)
    if g.is_rational_function(s):
        below = sympy.Poly(sympy.fraction(sympy.together(g))[1], s)
        poles = below.sqf_part().nroots(n=20, maxsteps=200)
        low = sympy.Rational(str(sympy.ceiling(max(sympy.re(r) for r in poles))))
    value = as_function(g.subs(s, s + low), s)
    with mpmath.workdps(60):
        ways = [mpmath.invertlaplace(value, x, method="dehoog", degree=60)]
        for method in ("talbot", "stehfest"):
            ways.append(mpmath.invertlaplace(value, x, method=method, degree=60))
            if abs(ways[-1] - ways[0]) < mpmath.mpf(10) ** -10 * max(1, abs(ways[0])):
                return ways[-1] * mpmath.exp(number(low) * x)
    raise CannotFollowError(f"the inversions give {[mpmath.nstr(w, 15) for w in ways]}")


def inverse(row: dict[str, Any]) -> dict[str, Any]:
    goal = problem_of(row).goal
    assert isinstance(goal, Transform)
    f = numbered(to_sympy(goal.expr), row, {})
    f = f.subs({x: s for x in f.free_symbols if x.name == goal.var.name})
    parts, found = [], []
    for a, part in sorted(delays(f).items(), key=lambda p: float(p[0])):
        g = sympy.together(part)
        if g.is_rational_function(s):
            top, below = sympy.fraction(g)
            whole, rest = sympy.div(sympy.Poly(top, s), sympy.Poly(below, s))
            for (q,), c in sorted(whole.terms()):
                if c != 0:
                    found += [shown(number(a)), str(q), shown(number(c))]
            g = rest.as_expr() / below
        if g != 0:
            parts.append((number(a), g))
    out = []
    for place in AFTER:
        x = mpmath.mpf(place)
        out += [place, shown(sum(inverted(g, x - a) for a, g in parts if x > a))]
    return {"values": out, **({"impulses": found} if found else {})}


# -- equations ---------------------------------------------------------------------------
def equation(row: dict[str, Any]) -> dict[str, Any]:
    ode = problem_of(row).ode
    x = to_sympy(ode.x)
    calls = [to_sympy(ode.function(n)) for n in ode.names]
    functions = [c.func for c in calls]
    keep = {c: c for c in calls}
    rows = {**row, "with": {k: p for k, p in row.get("with", {}).items() if k not in ode.names}}
    gaps = [numbered(to_sympy(e.lhs) - to_sympy(e.rhs), rows, keep) for e in ode.equations]
    orders = [
        ode.orders[n] if isinstance(ode.orders, dict) else o
        for n, o in zip(ode.names, ode.orders, strict=True)
    ]
    linear = solved_for_y(read(gaps, functions, x, orders))
    abel = by_abel(linear)
    if abel is not None:
        return {"runs": [[y for p in AFTER for y in (p, shown(abel(mpmath.mpf(p))))]]}
    given = [
        (
            ode.names.index(g.name),
            g.order,
            *(number(numbered(to_sympy(e), row, {})) for e in (g.at, g.value)),
        )
        for g in ode.given
    ]
    low = min([g[2] for g in given], default=mpmath.mpf(0))
    if low < 0:  # y(-1) = 4: the time begins there
        linear.g = [g.subs(t, t + low) for g in linear.g]
        given = [(i, k, a - low, value) for i, k, a, value in given]
    runs = []
    size = sum(orders)
    for start in STARTS if len(given) < size else STARTS[:1]:
        runs.append(_run(linear, given, [mpmath.mpf(c) for c in start], min(low, 0)))
    return {"runs": runs}


def _run(p: Linear, given: list[Any], start: list[Num], low: Num) -> list[str]:
    """One solution with the given values, at the places of :data:`AFTER`. The equations are
    linear: ``y = y_0 + \\sum c_i y_i``, and the values give the ``c_i``."""
    here = {(i, k): value for i, k, a, value in given if a == 0}
    names = [(i, k) for i, n in enumerate(p.orders) for k in range(n)]
    free = [u for u in names if u not in here]
    away = [g for g in given if g[2] != 0]
    first = [here.get(u, mpmath.mpf(0)) for u in names]
    chosen = dict(zip(free, start, strict=False))
    if away:
        far = max(g[2] for g in away) + mpmath.mpf(1) / 8
        zero = [mpmath.mpf(0)] * len(names)
        base = _follow(p, first, far)
        plain = Linear(p.orders, p.a, p.kernels, [sympy.Integer(0)] * len(p.g))
        units = []
        for u in free:
            one = list(zero)
            one[names.index(u)] = mpmath.mpf(1)
            units.append(_follow(plain, one, far))
        left, right = mpmath.matrix(len(away), len(free)), mpmath.matrix(len(away), 1)
        for r, (i, k, a, value) in enumerate(away):
            right[r] = value - base.value(i, a, k)
            for c, unit in enumerate(units):
                left[r, c] = unit.value(i, a, k)
        if len(away) < len(free):
            raise CannotFollowError("values at another place that leave a constant")
        chosen = dict(zip(free, mpmath.lu_solve(left, right), strict=True))
    whole = [here.get(u, chosen.get(u)) for u in names]
    far = mpmath.mpf(AFTER[-1]) - low + mpmath.mpf(1) / 8
    places = [mpmath.mpf(x) - low for x in AFTER]
    longest = mpmath.mpf(1) / 2
    for _ in range(4):
        one, two = _follow(p, whole, far, 18, longest), _follow(p, whole, far, 16, longest * 0.8)
        both = [[(w.value(i, x)) for x in places for i in range(len(p.orders))] for w in (one, two)]
        if all(abs(a - b) <= CLOSE * max(1, abs(a)) for a, b in zip(*both, strict=True)):
            break
        longest /= 2
    else:
        raise CannotFollowError(f"two ways: {both}")
    values = iter(both[0])
    return [x for place in AFTER for x in (place, *(shown(next(values)) for _ in p.orders))]


def _follow(p: Linear, start: list[Num], far: Num, nodes: int = 18, longest: Num = 0.5) -> Followed:
    rows, at = [], 0
    for n in p.orders:
        rows.append(start[at : at + n])
        at += n
    return Followed(p, rows, far, nodes, longest)


# -- no transform --------------------------------------------------------------------------
def none(row: dict[str, Any]) -> dict[str, Any]:
    """Looks at the reason: the row stays as it is."""
    goal = problem_of(row).goal
    f = numbered(to_sympy(goal.expr), row, {})
    f = as_function(f.subs({x: t for x in f.free_symbols if x.name == goal.var.name}))
    if row["at"] == "inf":
        rates = [
            max(mpmath.log(abs(f(mpmath.mpf(x) + i / mpmath.mpf(7)))) for i in range(30)) / x
            for x in (50, 100, 200)
        ]
        if not rates[0] + 10 < rates[1] < rates[2] - 10:
            raise CannotFollowError(f"grows like {rates}")
        return {}
    a = number(to_sympy(parse_latex(row["at"]).expr))
    near = [abs(f(a + mpmath.mpf(10) ** -n)) * mpmath.mpf(10) ** -n for n in (6, 9, 12)]
    if not all(x > mpmath.mpf(10) ** -4 for x in near) or near[2] < near[0] / 2:
        raise CannotFollowError(f"near {row['at']}: {near}")
    return {}


# -- the file -------------------------------------------------------------------------------
def reference(kind: str, only_new: bool, row: dict[str, Any]) -> dict[str, Any] | str:
    if only_new and ("values" in row or "runs" in row):
        return {}
    ways = {"transform": forward, "inverse": inverse, "equation": equation, "none": none}
    mpmath.mp.dps = DIGITS if kind == "equation" else 30
    try:
        for name, (f, value) in row.get("with", {}).items():
            _check_pair(name, f, value)
        return ways[kind](row)
    except Exception as why:
        return f"{type(why).__name__}: {why}"


def _check_pair(name: str, f: str, value: str) -> None:
    one, two = to_sympy(parse_latex(f).expr), to_sympy(parse_latex(value).expr)
    one = one.subs({x: t for x in one.free_symbols})
    with mpmath.workdps(25):
        at = mpmath.mpf(5) / 2
        gap = image(one, at, mpmath.mpf(growth(one, None))) - as_function(two, *two.free_symbols)(
            at
        )
    if abs(gap) > mpmath.mpf(10) ** -15:
        raise CannotFollowError(f"{value} is not the transform of {name}")


def same(row: dict[str, Any], found: dict[str, Any]) -> bool:
    for key, new in found.items():
        old = row.get(key)
        flat = (
            [x for r in new for x in (r if isinstance(r, list) else [r])] if key == "runs" else new
        )
        stored = [x for r in old or [] for x in r] if key == "runs" else old
        if key == "from":
            if new != old:
                return False
            continue
        if stored is None or len(stored) != len(flat):
            return False
        for a, b in zip(map(mpmath.mpf, stored), map(mpmath.mpf, flat), strict=True):
            if abs(a - b) > mpmath.mpf(10) ** -12 * max(1, abs(a)):
                return False
    return True


def _text(problem: str) -> str:
    if "'" not in problem:
        return f"'{problem}'"
    plain = "'''" not in problem and not problem.endswith("'")
    return f"'''{problem}'''" if plain else json.dumps(problem)


def written(kind: str, row: dict[str, Any], found: dict[str, Any]) -> Iterator[str]:
    yield f"[[{kind}]]"
    row = {**row, **found}
    yield f"problem = {_text(row['problem'])}"
    for key in ("task", "at", "from"):
        if key in row:
            yield f"{key} = '{row[key]}'"
    if "letters" in row:
        yield "letters = { " + ", ".join(f"{k} = '{x}'" for k, x in row["letters"].items()) + " }"
    if "with" in row:
        yield (
            "with = { "
            + ", ".join(f"{k} = ['{a}', '{b}']" for k, (a, b) in row["with"].items())
            + " }"
        )
    for key in ("values", "impulses"):
        if key in row:
            yield f"{key} = [" + ", ".join(f"'{x}'" for x in row[key]) + "]"
    if "runs" in row:
        yield "runs = ["
        for run in row["runs"]:
            yield "    [" + ", ".join(f"'{x}'" for x in run) + "],"
        yield "]"


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--new", action="store_true", help="only rows without a reference")
    parser.add_argument("--only", default="")
    parser.add_argument("--file", type=Path, default=FILE)
    args = parser.parse_args()
    text = args.file.read_text()
    data = tomllib.loads(text)
    bad, many = 0, 0
    lines = [text.partition("[[")[0].rstrip() + "\n"]
    with ProcessPoolExecutor(args.jobs) as pool:
        for kind in KINDS:
            rows = [r for r in data.get(kind, []) if args.only in r["problem"]]
            many += len(rows)
            work = partial(reference, kind, args.new)
            for row, one in zip(rows, pool.map(work, rows), strict=True):
                if isinstance(one, str):
                    bad += 1
                    print(f"{kind} {row['problem']}: {one}", flush=True)
                elif args.check and not same(row, one):
                    bad += 1
                    print(f"{kind} {row['problem']}: now {one}", flush=True)
                new = {} if isinstance(one, str) else one
                lines.append("\n".join(written(kind, row, new)) + "\n")
    if not args.check and not args.only:
        args.file.write_text("\n".join(lines))
    print(f"{args.file.name}: {many} problems, {bad} without a reference or with another one")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
