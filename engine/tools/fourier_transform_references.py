r"""Oracle references for Fourier transforms (work package P5.16).

A development tool, not engine code. It fills ``tests/data/fourier_transforms.toml``.

A transform with impulses or poles has no values that a quadrature of its definition could
find, so a transform is weighed with a bell curve. For
``\varphi(\omega) = e^{-(\omega-c)^2/2}`` and ``F(\omega) = A\int f(t)e^{-iB\omega t}dt``

``\int F(\omega)\varphi(\omega)d\omega = A\sqrt{2\pi}\int f(t)e^{-iBct}e^{-B^2t^2/2}dt``

holds for every generalized function, and the right side needs ``f`` only.
``values = [c, real part, imaginary part, ...]`` are these numbers for some places ``c``.
An impulse picks out a value, and at a pole the integral is the mean of the two paths
around it (principal value, finite part).

``letters`` are the numbers for the letters of a problem, and ``with`` gives a function and
its transform for an unknown one, ``f = ['e^{-(t-1)^2}', '\sqrt\pi e^{-\omega^2/4}e^{-i\omega}']``;
that they belong together is checked in the same way. ``[[none]]`` rows have no transform
because the function grows exponentially, which is looked at with numbers.

The problem is read by the engine's parser and router and handed to SymPy; from there on
nothing of the engine is used. ``--check`` recomputes everything and compares it with the
stored numbers, exiting with status 1 on any difference.

Usage (from ``engine/``)::

    python tools/fourier_transform_references.py [--check | --new] [--jobs N] [--only TEXT]
"""

from __future__ import annotations

import argparse
import json
import sys
import tomllib
from collections.abc import Callable, Iterator, Sequence
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from itertools import pairwise
from pathlib import Path
from typing import Any

import mpmath
import sympy
from sympy.core.function import AppliedUndef
from sympy.polys.polyerrors import PolynomialError

from incal.ir.nodes import Transform
from incal.ir.transforms import forward_kind
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.router import route

FILE = Path(__file__).parent.parent / "tests" / "data" / "fourier_transforms.toml"
KINDS = ("transform", "none")
PLACES = ("0.3", "-1.7", "2.9")
DIGITS = 30
SHOWN = 18
CLOSE = mpmath.mpf(10) ** -14
SCALES = {"": (1, 1), "unitary": (1 / sympy.sqrt(2 * sympy.pi), 1), "frequency": (1, 2 * sympy.pi)}
"""``A`` and ``B`` of a definition; the inverse has the factor ``1/(2\\pi)`` in the first."""

type Num = Any


class NoReferenceError(ValueError):
    """The numbers do not say enough."""


# -- the weighed integral --------------------------------------------------------------
def weighed(f: Any, x: Any, front: Num, bend: Num, slope: Num) -> Num:
    """``\\int f(x) C e^{-px^2/2 + qx} dx`` for a generalized function ``f``"""
    total = mpmath.mpc(0)
    rest = []
    terms: list[Any] = []
    for term in sympy.Add.make_args(f):  # only what has an impulse: a pole stays as it is
        spiky = term.has(sympy.DiracDelta)
        terms += sympy.Add.make_args(sympy.expand(term)) if spiky else [term]
    for term in terms:
        spikes = term.atoms(sympy.DiracDelta)
        if not spikes:
            rest.append(term)
            continue
        (spike,) = spikes
        total += _spike(term / spike, spike, x, bend, slope)
    return front * (total + _area(sympy.Add(*rest), x, bend, slope))


def _spike(c: Any, spike: Any, x: Any, bend: Num, slope: Num) -> Num:
    """``c(x)\\delta^{(n)}(kx+b)`` with the bell curve"""
    order = int(spike.args[1]) if len(spike.args) > 1 else 0
    if spike.args[0].has(sympy.Abs):  # \delta(1 - |x|)
        assert order == 0
        parts = [(r, _slope(spike.args[0], x, r)) for r in _changes(spike.args[0], x)]
        return mpmath.fsum(
            _spike(c, sympy.DiracDelta(slope_ * (x - r)), x, bend, slope) for r, slope_ in parts
        )
    k, b = sympy.Poly(spike.args[0], x).all_coeffs()
    p, q = (sympy.sympify(complex_of(v)) for v in (bend, slope))
    bell = sympy.exp(-p * x**2 / 2 + q * x)
    value = sympy.diff(c * bell, x, order).subs(x, -b / k) * (-1) ** order / (abs(k) * k**order)
    return mpmath.mpmathify(sympy.N(value, DIGITS))


def _slope(u: Any, x: Any, at: Any) -> Any:
    """The slope of ``u`` at a zero, where no bar has its corner"""
    return sympy.nsimplify(sympy.diff(u, x).subs(x, at))


def complex_of(v: Num) -> Any:
    v = mpmath.mpc(v)
    return sympy.Float(v.real, DIGITS) + sympy.I * sympy.Float(v.imag, DIGITS)


def _area(f: Any, x: Any, bend: Num, slope: Num) -> Num:
    if f == 0:
        return mpmath.mpc(0)
    middle = mpmath.re(slope) / bend
    reach = mpmath.sqrt(150 / bend)
    kinks = _kinks(f, x)
    poles = [a for a in _poles(f, x) if all(abs(a - k) > CLOSE for k in kinks)]
    ends = [middle - reach, middle + reach]
    size = min(mpmath.mpf(2), reach / 5)
    cuts = sorted({*ends, *(c for c in (*kinks, *poles) if ends[0] < c < ends[1])})
    # one radius for both sides of a pole, or the two halves of the way do not meet
    radius = {
        b: min((b - a) / 3, (c - b) / 3, mpmath.mpf(1) / 4)
        for a, b, c in zip(cuts, cuts[1:], cuts[2:], strict=False)
        if b in poles
    }
    total = mpmath.mpc(0)
    for low, high in pairwise(cuts):
        g = sympy.lambdify(x, _piece(f, x, (low + high) / 2), "mpmath")

        def curve(z: Num, g: Any = g) -> Num:
            return g(z) * mpmath.exp(-bend * z**2 / 2 + slope * z)

        start, stop = low + radius.get(low, 0), high - radius.get(high, 0)
        many = int(mpmath.ceil((stop - start) / size))
        grid = [start + (stop - start) * k / many for k in range(many + 1)]
        total += _quad(curve, grid)
        for a, left in ((low, True), (high, False)):
            if a in radius:
                total += _around(curve, a, radius[a], left=left)
    return total


def _around(curve: Any, a: Num, r: Num, *, left: bool) -> Num:
    """Half of the way around a pole, above and below; ``left``: the piece begins there"""

    def turn(s: int) -> Num:
        first, last = (mpmath.pi / 2, 0) if left else (mpmath.pi, mpmath.pi / 2)
        return _quad(
            lambda v: curve(a + r * mpmath.expj(s * v)) * mpmath.mpc(0, s) * r * mpmath.expj(s * v),
            [first, last],
        )

    return (turn(1) + turn(-1)) / 2


def _quad(f: Any, grid: list[Num]) -> Num:
    value, error = mpmath.quad(f, grid, error=True)
    if error > CLOSE * 100:
        raise NoReferenceError("the quadrature is not sure")
    return value


def _kinks(f: Any, x: Any) -> list[Num]:
    """Where ``|u|``, a sign, a step or a case changes"""
    found: list[Any] = []
    for e in f.atoms(sympy.Abs, sympy.sign, sympy.Heaviside):
        found += _changes(e.args[0], x)
    gaps = [e.lhs - e.rhs for e in f.atoms(sympy.core.relational.Relational)]
    gaps += [e.args[0] - e.args[1] for e in f.atoms(sympy.Max)]
    for gap in gaps:
        found += _changes(gap, x)
    return sorted({mpmath.mpf(sympy.N(a, DIGITS + 5)) for a in found})


def _changes(u: Any, x: Any) -> list[Any]:
    """The zeros of ``u``, which may have bars in it"""
    bars = sorted(u.atoms(sympy.Abs), key=str)
    found = []
    for sign in (1, -1) if bars else (1,):
        for r in _zeros(u.subs({b: sign * b.args[0] for b in bars}), x):
            if abs(sympy.N(u.subs(x, r))) < 1e-20:
                found.append(sympy.nsimplify(r, rational=True) if bars else r)
    return found


def _zeros(u: Any, x: Any) -> list[Any]:
    if not u.has(x):
        return []
    if not u.is_polynomial(x):
        raise NoReferenceError(f"where {u} changes its sign")
    found = sympy.Poly(u, x).sqf_part().nroots(n=DIGITS + 5)
    return [r for r in found if abs(sympy.im(r)) < 1e-20]


def _poles(f: Any, x: Any) -> list[Num]:
    found: list[Any] = []
    for e in f.atoms(sympy.Pow):
        if e.exp.is_negative and e.base.has(x):
            base = sympy.expand(e.base)
            if base.is_polynomial(x):
                found += _zeros(base, x)
            elif base.subs(x, 0) == 0:
                found.append(sympy.Integer(0))
    out: list[Num] = []
    for a in sorted(mpmath.mpf(sympy.re(sympy.N(a, DIGITS + 5))) for a in found):
        if not out or a - out[-1] > CLOSE:
            out.append(a)
    return out


def _piece(f: Any, x: Any, inside: Num) -> Any:
    """``f`` between two places, without bars, signs, steps and cases"""
    here = {x: sympy.Float(inside, DIGITS)}
    put: dict[Any, Any] = {}
    for e in f.atoms(sympy.Piecewise):
        value = next((v for v, c in e.args if c == True or c.subs(here) == True), 0)  # noqa: E712
        put[e] = value
    for e in f.atoms(sympy.Max):
        put[e] = max(e.args, key=lambda v: sympy.N(v.subs(here)))
    f = f.xreplace(put)
    signs = {e: sympy.sign(sympy.N(e.args[0].subs(here))) for e in f.atoms(*SWITCHING)}
    for e, sign in signs.items():
        if isinstance(e, sympy.Abs):
            put[e] = sign * e.args[0]
        else:
            put[e] = sign if isinstance(e, sympy.sign) else (1 + sign) / 2
    return f.xreplace({e: v for e, v in put.items() if e in signs})


SWITCHING = (sympy.Abs, sympy.sign, sympy.Heaviside)


# -- the two sides ---------------------------------------------------------------------
def scale_of(kind: str) -> tuple[Any, Any]:
    name = kind.removeprefix("inverse_").removeprefix("fourier").removeprefix("_")
    a, b = SCALES[name]
    if kind.startswith("inverse"):
        return (a / (2 * sympy.pi) if not name else a), b
    return a, -b


def of_function(f: Any, x: Any, kind: str, c: Num) -> Num:
    """The transform with the weight, from the function"""
    a, b = (mpmath.mpf(sympy.N(v, DIGITS + 5)) for v in scale_of(kind))
    front = a * mpmath.sqrt(2 * mpmath.pi)
    return weighed(f, x, front, b * b, mpmath.mpc(0, b * c))


def of_transform(value: Any, y: Any, c: Num) -> Num:
    """The same number from a formula for the transform"""
    return weighed(value, y, mpmath.exp(-c * c / 2), mpmath.mpf(1), c)


def close(a: Num, b: Num) -> bool:
    return bool(abs(a - b) <= mpmath.mpf(10) ** -10 * max(1, abs(b)))


# -- reading ---------------------------------------------------------------------------
def goal_of(row: dict[str, Any]) -> Transform:
    task = row.get("task", "auto")
    goal = route(parse_latex(row["problem"], task=task).expr, task).goal
    assert isinstance(goal, Transform)
    return goal


def read(latex: str) -> Any:
    return to_sympy(parse_latex(latex).expr)


def numbered(e: Any, row: dict[str, Any], read: Callable[[str], Any] = read) -> Any:
    """``e`` with numbers for the letters and functions for the unknown ones"""
    letters = {n: sympy.Rational(x) for n, x in row.get("letters", {}).items()}
    known: dict[str, Any] = {}
    for name, (f, image) in row.get("with", {}).items():
        known[name] = read(f)
        known[name.capitalize()] = read(image)
    for call in sorted(e.atoms(AppliedUndef), key=str):
        body = known[call.func.__name__]
        (var,) = body.free_symbols
        e = e.xreplace({call: body.subs(var, call.args[0])})
    e = e.subs({x: letters[x.name] for x in e.free_symbols if x.name in letters})
    return e.doit() if e.has(sympy.Derivative, sympy.Integral, sympy.Subs) else e


def reference(kind: str, new: bool, row: dict[str, Any]) -> dict[str, Any] | str:
    if new and ("values" in row or (kind == "none" and "rate" in row)):
        return {}
    try:
        with mpmath.workdps(DIGITS):
            goal = goal_of(row)
            f, x = numbered(to_sympy(goal.expr), row), sympy.Symbol(goal.var.name, real=True)
            if kind == "none":
                return {"rate": _growth(f, x)}
            for name, pair in row.get("with", {}).items():
                _belong(name, pair, forward_kind(goal.kind))
            values: list[str] = []
            for place in row.get("at", PLACES):
                c = mpmath.mpf(place)
                found = of_function(f, x, goal.kind, c)
                values += [place, *(shown(v) for v in (found.real, found.imag))]
            return {"values": values}
    except (
        NoReferenceError,
        ValueError,
        AssertionError,
        KeyError,
        TypeError,
        PolynomialError,
    ) as error:
        return f"{type(error).__name__}: {error}"


def shown(v: Num) -> str:
    return "0" if abs(v) < CLOSE else str(mpmath.nstr(v, SHOWN))


def _belong(name: str, pair: list[str], kind: str) -> None:
    f, image = (to_sympy(parse_latex(x).expr) for x in pair)
    for place in PLACES:
        c = mpmath.mpf(place)
        both = of_function(f, *f.free_symbols, kind, c), of_transform(image, *image.free_symbols, c)
        if not close(*both):
            raise NoReferenceError(f"the transform of {name} is another one")


def _growth(f: Any, x: Any) -> str:
    """``r`` where ``|f(x)|`` grows like ``e^{r|x|}`` on one side"""
    found = []
    for sign in (1, -1):
        sizes = [abs(mpmath.mpmathify(sympy.N(f.subs(x, sign * at)))) for at in (300, 600)]
        if all(sizes):
            found.append((mpmath.log(sizes[1]) - mpmath.log(sizes[0])) / 300)
    rate = max(found)
    if rate < mpmath.mpf("0.05"):
        raise NoReferenceError("the function does not grow exponentially")
    return str(mpmath.nstr(rate, 2))


# -- the file --------------------------------------------------------------------------
def same(row: dict[str, Any], found: dict[str, Any]) -> bool:
    for key, new in found.items():
        old = row.get(key)
        if isinstance(new, str) or old is None or len(old) != len(new):
            if new != old:
                return False
            continue
        for a, b in zip(map(mpmath.mpf, old), map(mpmath.mpf, new), strict=True):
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
    for key in (
        "task",
        "sides",
        "rate",
        "circle",
        "radius",
        "omega",
        "wave",
        "pole",
        "ends",
        "strip",
    ):
        if key in row:
            yield f"{key} = '{row[key]}'"
    if "letters" in row:
        yield "letters = { " + ", ".join(f"{k} = '{x}'" for k, x in row["letters"].items()) + " }"
    if "with" in row:
        pairs = (f"{k} = ['{a}', '{b}']" for k, (a, b) in row["with"].items())
        yield "with = { " + ", ".join(pairs) + " }"
    for key in ("at", "values"):
        if key in row:
            yield f"{key} = [" + ", ".join(f"'{x}'" for x in row[key]) + "]"


type Finder = Callable[[str, bool, dict[str, Any]], dict[str, Any] | str]


def run(about: str | None, file: Path, kinds: Sequence[str], reference: Finder) -> int:
    """The command line of a tool that fills or checks a file of references."""
    parser = argparse.ArgumentParser(description=(about or "").split("\n")[0])
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--new", action="store_true", help="only rows without a reference")
    parser.add_argument("--only", default="")
    parser.add_argument("--file", type=Path, default=file)
    args = parser.parse_args()
    text = args.file.read_text()
    data = tomllib.loads(text)
    bad, many = 0, 0
    lines = [text.partition("[[")[0].rstrip() + "\n"]
    with ProcessPoolExecutor(args.jobs) as pool:
        for kind in kinds:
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
    sys.exit(run(__doc__, FILE, KINDS, reference))
