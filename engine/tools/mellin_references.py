r"""Oracle references for Mellin transforms (work package P5.16).

A development tool, not engine code. It fills ``tests/data/mellin_transforms.toml``.

* ``[[transform]]``: ``values = [s, F(s), ...]`` are the integrals
  ``\int_0^\infty x^{s-1}f(x)\,dx`` at two places of the strip, and ``strip`` is the strip:
  measured on the sizes of ``f`` next to 0 and for large ``x``. The part with waves
  (``omega``: ``\sin(\omega x^p)`` or ``J_n(\omega x^p)`` with the power ``wave``) has an
  integral up to infinity when ``x^{s-1}`` times its size falls after the change of variable
  ``u = x^p``.
* ``[[inverse]]``: the problem gives ``F(s)`` itself. The tests take the answer, integrate it
  with the functions of this tool and compare with ``F(s)``. The tool checks here only that
  ``F`` can be worked out in numbers.
* ``[[none]]``: functions whose integral exists for no ``s``.

``letters`` are the numbers for the letters of a problem, ``with`` gives a function and its
transform for an unknown one, ``pole`` is a place at which the principal value is meant.

The problem is read by the engine's parser and router and handed to SymPy; from there on
nothing of the engine is used. ``--check`` recomputes everything and compares it with the
stored numbers, exiting with status 1 on any difference.

Usage (from ``engine/``)::

    python tools/mellin_references.py [--check | --new] [--jobs N] [--only TEXT]
"""

from __future__ import annotations

import sys
from collections.abc import Callable
from itertools import pairwise
from pathlib import Path
from typing import Any

import mpmath
import sympy
from sympy.simplify.fu import TR8

sys.path.insert(0, str(Path(__file__).parent))

from fourier_transform_references import (
    NoReferenceError,
    close,
    goal_of,
    numbered,
    read,
    run,
    shown,
)

from incal.ir.transforms import is_inverse
from incal.oracle import to_sympy

FILE = Path(__file__).parent.parent / "tests" / "data" / "mellin_transforms.toml"
KINDS = ("transform", "inverse", "none")
DIGITS = 30
FAR = (30, 60, 120)

type Num = Any
type Ends = tuple[Num, Num]


# -- the function ----------------------------------------------------------------------
class Function:
    """``f`` in numbers, with the places at which it is not smooth"""

    def __init__(self, f: Any, x: Any, row: dict[str, Any]) -> None:
        x_ = sympy.Symbol("x_", positive=True)
        f = f.xreplace({x: x_})
        self.x, self.spikes = x_, _spikes(f, x_)
        self.f = sympy.expand(f).subs({d: 0 for d in f.atoms(sympy.DiracDelta)})
        self.corners = _corners(self.f, x_)
        self.pole = mpmath.mpf(sympy.Rational(row["pole"])) if "pole" in row else None
        self.omega = mpmath.mpf(sympy.Rational(row["omega"])) if "omega" in row else None
        self.wave = mpmath.mpf(sympy.Rational(row.get("wave", "1")))
        own = {
            "Heaviside": lambda u, _=1: mpmath.mpf(1 if u > 0 else 0),
            "Ei": mpmath.ei,
            "exp": lambda u: mpmath.mpf(0) if mpmath.re(u) < -(10**100) else mpmath.exp(u),
            "erfc": lambda u: mpmath.mpf(0) if mpmath.re(u) > 10**50 else mpmath.erfc(u),
        }
        self.at = sympy.lambdify(x_, self.f, [own, "mpmath"])
        apart = [self.f]
        if self.omega is not None:  # \sin^2 x = \frac12 - \frac12\cos 2x
            apart = list(sympy.Add.make_args(sympy.expand(TR8(self.f))))
        waves = sympy.Add(*(t for t in apart if t.has(sympy.sin, sympy.cos, sympy.besselj)))
        self.wavy = sympy.lambdify(x_, waves, "mpmath")
        self.calm = sympy.lambdify(x_, sympy.Add(*apart) - waves, "mpmath")

    def size(self, f: Callable[[Num], Num], k: int) -> Num:
        """The largest of some sizes next to ``10^k``"""
        with mpmath.workdps(6 * abs(k) + 40):
            places = [mpmath.mpf(10) ** k * (1 + mpmath.mpf(j) / 79) for j in range(80)]
            return max(abs(f(p)) for p in places)


def _spikes(f: Any, x: Any) -> list[tuple[Num, Num]]:
    """``a`` and ``c`` for ``c\\delta(x-a)``"""
    out = []
    for t in sympy.Add.make_args(sympy.expand(f)):
        found = [d for d in t.atoms(sympy.DiracDelta)]
        for d in found:
            (a,) = sympy.solve(d.args[0], x)
            slope = abs(sympy.diff(d.args[0], x).subs(x, a))
            out.append((mpmath.mpf(sympy.N(a, 40)), sympy.N(t.subs(d, 1).subs(x, a) / slope, 40)))
    return [(a, mpmath.mpmathify(c)) for a, c in out]


def _corners(f: Any, x: Any) -> list[Num]:
    places = set()
    for e in f.atoms(sympy.Heaviside, sympy.Abs):
        u = e.args[0]
        top, below = sympy.fraction(sympy.together(u))
        for part in (top, below):
            places |= {a for a in sympy.solve(part, x) if a.is_positive}
    for e in f.atoms(sympy.Piecewise):
        for _, condition in e.args:
            for r in condition.atoms(sympy.core.relational.Relational):
                places |= {a for a in sympy.solve(r.lhs - r.rhs, x) if a.is_positive}
    return sorted(mpmath.mpf(sympy.N(a, 40)) for a in places)


def strip_of(f: Function) -> Ends:
    """Where the integral exists, from the sizes next to 0 and for large ``x``"""
    low = -_slope(f, f.at, -1)
    if f.omega is None:
        return low, -_slope(f, f.at, 1)
    return low, min(-_slope(f, f.calm, 1), f.wave - _slope(f, f.wavy, 1))


def _slope(f: Function, g: Callable[[Num], Num], end: int) -> Num:
    """``p`` where ``|g| \\approx x^p(\\ln x)^q``"""
    a, b, c = (f.size(g, end * k) for k in FAR)
    if c == 0:
        return -end * mpmath.inf
    a, b, c = (mpmath.log10(v) for v in (a, b, c))
    p = end * (c - 2 * b + a) / FAR[0]
    return p if abs(p) < 20 else mpmath.sign(p) * mpmath.inf


# -- the integral ----------------------------------------------------------------------
def integral(f: Function, s: Num, strip: Ends) -> Num:
    """``\\int_0^\\infty x^{s-1}f(x)\\,dx`` with ``x = e^v``"""
    value = _integral(f, s, strip)
    if abs(mpmath.im(value)) > mpmath.mpf(10) ** (5 - DIGITS):
        raise NoReferenceError("the integral is not real")
    return mpmath.re(value)


def _integral(f: Function, s: Num, strip: Ends) -> Num:
    total = mpmath.fsum(c * a ** (s - 1) for a, c in f.spikes)
    if f.f == 0:
        return total

    def g(v: Num) -> Num:
        with mpmath.workdps(DIGITS + 15 + int(3 * abs(v))):
            at = mpmath.exp(v)
            return f.at(at) * at**s

    low, high = strip
    first = -mpmath.mpf(80) / (s - low) if mpmath.isfinite(low) else mpmath.mpf(-80)
    last = mpmath.mpf(80) / (high - s) if mpmath.isfinite(high) else mpmath.mpf(80)
    if f.pole is not None:
        return total + _principal(g, mpmath.log(f.pole), first, last)
    if f.omega is None:
        return total + _pieces(g, [mpmath.log(c) for c in f.corners], first, last)
    turn = mpmath.log(mpmath.pi / f.omega) / f.wave
    calm = mpmath.quad(lambda x: f.calm(x) * x ** (s - 1), [mpmath.exp(turn), 10, 1000, mpmath.inf])
    waves = mpmath.quadosc(
        lambda x: f.wavy(x) * x ** (s - 1),
        [mpmath.exp(turn), mpmath.inf],
        zeros=lambda n: (n * mpmath.pi / f.omega) ** (1 / f.wave),
    )
    return total + _pieces(g, [], first, turn) + calm + waves


def _pieces(
    g: Callable[[Num], Num], corners: list[Num], first: Num, last: Num, method: str = "tanh-sinh"
) -> Num:
    ends = [first, *(c for c in corners if first < c < last), last]
    total = mpmath.mpf(0)
    for a, b in pairwise(ends):
        quiet = 0
        for c, d in pairwise(mpmath.linspace(a, b, int((b - a) / 3) + 2)):
            part, error = mpmath.quad(g, [c, d], error=True, method=method)
            if error > mpmath.mpf(10) ** -12 * max(1, abs(part)):
                raise NoReferenceError(f"the integral does not settle: {mpmath.nstr(error, 3)}")
            total += part
            quiet = quiet + 1 if abs(part) < mpmath.mpf(10) ** -DIGITS * abs(total) else 0
            if b == last and c > 0 and quiet > 2:
                break
    return total


def _principal(g: Callable[[Num], Num], pole: Num, first: Num, last: Num) -> Num:
    """Both sides of the pole together"""
    far = max(pole - first, last - pole)

    def both(u: Num) -> Num:
        return g(pole + u) + g(pole - u)

    return _pieces(both, [], mpmath.mpf(0), far, "gauss-legendre")


def end_of(v: Num) -> str:
    """An end of a strip; it is measured, so three decimals are enough."""
    return mpmath.nstr(v if mpmath.isinf(v) else mpmath.nint(1000 * v) / 1000, 5)


def places(strip: Ends) -> list[Num]:
    """Two numbers in the strip, with few digits"""
    low, high = strip
    if low >= high:
        raise NoReferenceError("there is no strip")
    if mpmath.isinf(low) and mpmath.isinf(high):
        found = [mpmath.mpf("0.6"), mpmath.mpf("1.7")]
    elif mpmath.isinf(high):
        found = [low + mpmath.mpf("0.7"), low + mpmath.mpf("2.2")]
    elif mpmath.isinf(low):
        found = [high - mpmath.mpf("0.7"), high - mpmath.mpf("2.2")]
    else:
        found = [low + (high - low) * mpmath.mpf(q) for q in ("0.3", "0.62")]
    return [mpmath.mpf(mpmath.nstr(v, 4)) for v in found]


# -- a row -----------------------------------------------------------------------------
def check_pairs(row: dict[str, Any]) -> None:
    """The functions and transforms that a row gives belong together."""
    for name, (f, image) in row.get("with", {}).items():
        body, value = read(f), read(image)
        one = Function(body, *body.free_symbols, {})
        strip = strip_of(one)
        for s in places(strip):
            told = sympy.lambdify([*value.free_symbols], value, "mpmath")(s)
            if not close(integral(one, s, strip), told):
                raise NoReferenceError(f"the transform of {name} is another one")


def read_function(latex: str) -> Any:
    """An answer, in which ``u(1-x)`` is the step function"""
    return to_sympy(goal_of({"problem": latex, "task": "mellin"}).expr)


def reference(kind: str, new: bool, row: dict[str, Any]) -> dict[str, Any] | str:
    if new and ("values" in row or (kind == "none" and "ends" in row)):
        return {}
    try:
        with mpmath.workdps(DIGITS):
            goal = goal_of(row)
            assert is_inverse(goal.kind) == (kind == "inverse")
            f, x = numbered(to_sympy(goal.expr), row), to_sympy(goal.var)
            check_pairs(row)
            if kind == "inverse":
                mpmath.mpmathify(sympy.lambdify(x, f, "mpmath")(mpmath.mpf("0.37")))
                return {}
            one = Function(f, x, row)
            strip = strip_of(one)
            ends = [end_of(v) for v in strip]
            if kind == "none":
                if strip[0] < strip[1] - mpmath.mpf("0.01"):
                    raise NoReferenceError(f"there is a strip: {ends}")
                return {"ends": " ".join(ends)}
            values = []
            for s in places(strip):
                values += [mpmath.nstr(s, 6), shown(integral(one, s, strip))]
            return {"strip": " ".join(ends), "values": values}
    except (NoReferenceError, ValueError, AssertionError, KeyError, TypeError) as error:
        return f"{type(error).__name__}: {error}"


if __name__ == "__main__":
    sys.exit(run(__doc__, FILE, KINDS, reference))
