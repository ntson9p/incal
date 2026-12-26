r"""Oracle references for Z transforms (work package P5.16).

A development tool, not engine code. It fills ``tests/data/z_transforms.toml``.

* ``[[transform]]``: ``values = [Re z, Im z, real part, imaginary part, ...]`` are the sums
  ``\sum x[n]z^{-n}``, added up term by term; from 0, or over all whole numbers for a sequence
  that begins before 0 (``sides = 'two'``). ``radius`` is the circle outside of which the sum
  exists (two numbers for a ring), measured on elements with large ``n``.
* ``[[inverse]]``: ``values = [n, element, ...]`` with
  ``x[n] = \frac{1}{2\pi i}\oint X(z)z^{n-1}dz``, the mean of ``X(z)z^n`` over places on a
  circle. The circle is outside of every pole, or the given one (``circle``) for a region.
* ``[[none]]``: sequences that grow faster than every ``r^n``.

``letters`` are the numbers for the letters of a problem, and ``with`` gives a sequence and
its transform for an unknown one, ``x = ['(\frac12)^n u[n]', '\frac{z}{z-\frac12}']``; that
they belong together is checked with the sum.

The problem is read by the engine's parser and router and handed to SymPy; from there on
nothing of the engine is used. ``--check`` recomputes everything and compares it with the
stored numbers, exiting with status 1 on any difference.

Usage (from ``engine/``)::

    python tools/z_transform_references.py [--check | --new] [--jobs N] [--only TEXT]
"""

from __future__ import annotations

import sys
from collections.abc import Callable
from pathlib import Path
from typing import Any

import mpmath
import sympy

sys.path.insert(0, str(Path(__file__).parent))

from fourier_transform_references import (
    NoReferenceError,
    close,
    goal_of,
    numbered,
    run,
    shown,
)

from incal.ir.nodes import Transform
from incal.ir.transforms import is_inverse
from incal.oracle import to_sympy
from incal.parse import parse_latex

FILE = Path(__file__).parent.parent / "tests" / "data" / "z_transforms.toml"
KINDS = ("transform", "inverse", "none")
DIGITS = 40
MANY = 4000
LAST = 12
FAR = (3000, 6000)
WINDOW = 24
ANGLES = ("0.7", "2.6")

type Num = Any


# -- sequences -------------------------------------------------------------------------
def members(f: Any, n: Any) -> Callable[[int], Num]:
    """The elements of a sequence; a step or an impulse counts from its first place."""
    own = {
        "Heaviside": lambda u, _=1: int(bool(u >= 0)),
        "DiracDelta": lambda u: int(bool(u == 0)),
    }
    sums = {
        s: sympy.Function(f"sum_{i}")(n) for i, s in enumerate(sorted(f.atoms(sympy.Sum), key=str))
    }
    adders = {str(name.func): _adder(s, n, own) for s, name in sums.items()}
    quick = sympy.lambdify(n, f.xreplace(sums), [own, adders, "mpmath"])
    switches = sorted(f.atoms(sympy.Heaviside, sympy.DiracDelta), key=str)

    def slow(k: int) -> Num:
        """``\\frac1n u[n-1]`` has the element 0 at 0."""
        put = {e: sympy.Integer(own[type(e).__name__](e.args[0].subs(n, k))) for e in switches}
        value = sympy.expand(f.xreplace(put)) if 0 in put.values() else f.xreplace(put)
        return mpmath.mpmathify(sympy.N(value.subs(n, k), DIGITS + 10))

    def one(k: int) -> Num:
        try:
            return mpmath.mpmathify(quick(mpmath.mpf(k)))
        except (ZeroDivisionError, ValueError, TypeError):
            return slow(k)

    return one


def _adder(s: Any, n: Any, own: dict[str, Any]) -> Callable[[Num], Num]:
    r"""``\sum_{k=0}^{n} ...``, added up term by term"""
    k, low, high = s.limits[0]
    part = sympy.lambdify((k, n), s.function, [own, "mpmath"])
    first, last = sympy.lambdify(n, low), sympy.lambdify(n, high)
    return lambda at: mpmath.fsum(
        part(mpmath.mpf(j), at) for j in range(int(first(at)), int(last(at)) + 1)
    )


def rate(one: Callable[[int], Num], sign: int) -> Num:
    """``r`` where the largest elements grow like ``r^{|n|}`` on one side; 0 for none"""
    sizes = [max(abs(one(sign * (at + k))) for k in range(WINDOW)) for at in FAR]
    if not all(sizes):
        return mpmath.mpf(0)
    grows = (mpmath.log(sizes[1]) - mpmath.log(sizes[0])) / (FAR[1] - FAR[0])
    if grows > 5:
        raise NoReferenceError("the sequence grows faster than every power")
    return mpmath.mpf(0) if grows < -5 else mpmath.exp(grows)


def summed(one: Callable[[int], Num], z: Num, both: bool) -> Num:
    """``\\sum x[n]z^{-n}``"""
    total = mpmath.mpc(0)
    for sign in (1, -1) if both else (1,):
        power = mpmath.mpc(1) if sign == 1 else z
        turn = 1 / z if sign == 1 else z
        small = 0
        for k in range(0 if sign == 1 else 1, MANY):
            part = one(sign * k) * power
            total += part
            power *= turn
            small = small + 1 if abs(part) < mpmath.mpf(10) ** (-DIGITS + 5) else 0
            if small > 40 and k > 60:
                break
        else:
            raise NoReferenceError("the sum has too many terms")
    return total


def circles(one: Callable[[int], Num], both: bool) -> tuple[Num, Num]:
    """The inner and the outer circle of the region; 0 for no circle"""
    inner = rate(one, 1)
    outer = rate(one, -1) if both else mpmath.mpf(0)
    return inner, (1 / outer if outer else mpmath.mpf(0))


def places(inner: Num, outer: Num) -> list[Num]:
    """Two complex numbers in the region, with few digits"""
    if outer:
        size = mpmath.sqrt(inner * outer) if inner else outer / 2
    else:
        size = 2 * inner if inner else mpmath.mpf(1)
    if outer and inner >= outer * mpmath.mpf("0.98"):
        raise NoReferenceError("there is no region")
    found = [size * mpmath.expj(mpmath.mpf(a)) for a in ANGLES]
    return [mpmath.mpc(mpmath.nstr(v.real, 4), mpmath.nstr(v.imag, 4)) for v in found]


# -- the contour -----------------------------------------------------------------------
def elements(image: Any, z: Any, circle: Num | None, places_: range) -> list[Num]:
    """``x[n]`` as means over a circle; without one, two large circles have to agree."""
    if circle is not None:
        return _means(image, z, circle, 600, places_)
    with mpmath.workdps(120):
        first, second = (_means(image, z, mpmath.mpf(r), 90, places_) for r in (60, 90))
    if not all(close(a, b) for a, b in zip(first, second, strict=True)):
        raise NoReferenceError("two circles give two values")
    return second


def _means(image: Any, z: Any, r: Num, many: int, places_: range) -> list[Num]:
    f = sympy.lambdify(z, image, "mpmath")
    around = [r * mpmath.expjpi(mpmath.mpf(2 * k + 1) / many) for k in range(many)]
    values = [mpmath.mpmathify(f(w)) for w in around]
    return [
        mpmath.fsum(v * w**n for v, w in zip(values, around, strict=True)) / many for n in places_
    ]


# -- a row -----------------------------------------------------------------------------
def check_pairs(row: dict[str, Any]) -> None:
    """The sequences and transforms that a row gives belong together."""
    for name, (f, image) in row.get("with", {}).items():
        body, value = read(f), read(image)
        (n,), (z,) = body.free_symbols, value.free_symbols
        one = members(body, n)
        for w in places(*circles(one, both=False)):
            if not close(summed(one, w, both=False), sympy.lambdify(z, value, "mpmath")(w)):
                raise NoReferenceError(f"the transform of {name} is another one")


def read(latex: str) -> Any:
    """A sequence with steps in square brackets, or a function of ``z``"""
    if "[" not in latex or "X" in latex or "Y" in latex:  # zX(z)-zx[0]
        return to_sympy(parse_latex(latex, task="inverse_z_transform").expr)
    found = parse_latex(rf"\mathcal{{Z}}\{{{latex}\}}").expr
    assert isinstance(found, Transform)
    return to_sympy(found.expr)


def reference(kind: str, new: bool, row: dict[str, Any]) -> dict[str, Any] | str:
    if new and ("values" in row or (kind == "none" and "rate" in row)):
        return {}
    try:
        with mpmath.workdps(DIGITS):
            goal = goal_of(row)
            assert is_inverse(goal.kind) == (kind == "inverse")
            f, x = numbered(to_sympy(goal.expr), row, read), to_sympy(goal.var)
            if kind == "none":
                return _too_large(members(f, x))
            check_pairs(row)
            if kind == "inverse":
                return _elements_of(f, x, row)
            return _sums_of(members(f, x), both=row.get("sides") == "two")
    except (NoReferenceError, ValueError, AssertionError, KeyError, TypeError) as error:
        return f"{type(error).__name__}: {error}"


def _sums_of(one: Callable[[int], Num], both: bool) -> dict[str, Any]:
    inner, outer = circles(one, both)
    values: list[str] = []
    for z in places(inner, outer):
        found = summed(one, z, both)
        values += [mpmath.nstr(v, 6) for v in (z.real, z.imag)]
        values += [shown(v) for v in (found.real, found.imag)]
    radius = [mpmath.nstr(inner, 4)] + ([mpmath.nstr(outer, 4)] if both else [])
    return {"radius": " ".join(radius), "values": values}


def _elements_of(image: Any, z: Any, row: dict[str, Any]) -> dict[str, Any]:
    circle = mpmath.mpf(row["circle"]) if "circle" in row else None
    where = range(-6 if circle else 0, LAST)
    found = elements(image, z, circle, where)
    if any(abs(v.imag) > mpmath.mpf(10) ** -14 for v in found):
        raise NoReferenceError("an element is not real")
    pairs = ((str(n), shown(v.real)) for n, v in zip(where, found, strict=True))
    return {"values": [x for pair in pairs for x in pair]}


def _too_large(one: Callable[[int], Num]) -> dict[str, Any]:
    try:
        found = rate(one, 1)
    except NoReferenceError:
        return {"rate": "inf"}
    raise NoReferenceError(f"the sequence grows like {found}^n")


if __name__ == "__main__":
    sys.exit(run(__doc__, FILE, KINDS, reference))
