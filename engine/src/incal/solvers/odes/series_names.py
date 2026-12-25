r"""Names for the solutions of some linear equations: Airy, Bessel, Legendre, Hermite, Kummer
(ADR-0020 §4, P5.13).

The answer is a series; a note says that the same functions have names,

* ``y'' = (px + q)y``: ``\operatorname{Ai}`` and ``\operatorname{Bi}`` at ``\sqrt[3]{p}\,(x +
  \frac{q}{p})``;
* ``x^2y'' + (1 - 2a)xy' + (Ax^{2g} + B)y = 0``: ``x^aJ_\nu(bx^g)`` and ``x^aY_\nu(bx^g)`` with
  ``b = \frac{\sqrt A}{g}`` and ``\nu = \frac{\sqrt{a^2 - B}}{g}`` (DLMF 10.13), and ``I_\nu,
  K_\nu`` for ``A < 0``;
* ``(1 - x^2)y'' - 2xy' + \nu(\nu+1)y = 0``: ``P_\nu, Q_\nu``;
* ``y'' - sxy' + cy = 0``: ``H_\nu(\pm\sqrt{s/2}\,x)`` with ``\nu = \frac{c}{s}``;
* ``xy'' + (b - sx)y' + cy = 0``: ``M(a, b, sx)`` and ``U(a, b, sx)`` with ``a = -\frac{c}{s}``.

Each pair is put into the equation at some places before it is shown."""

from __future__ import annotations

from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Final

import mpmath

from incal.algebra import poly
from incal.algebra.poly import Poly
from incal.algebra.values import times_sqrt
from incal.ir.build import num
from incal.ir.nodes import Add, Expr, Int, Neg, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.present.latex import to_latex
from incal.present.text import to_text
from incal.solvers.odes.common import ONE, Named, Question, minus, neat, product, quotient
from incal.solvers.odes.series_linear import form_of

PLACES: Final = (Fraction(7, 19), Fraction(4, 5), Fraction(5, 9))
DIGITS: Final = 40
type Function = Callable[[mpmath.mpf], mpmath.mpf]


def name_of(q: Question) -> Named | None:
    """The names of the solutions of ``p_2y'' + p_1y' + p_0y = 0``"""
    form = form_of(q, Fraction(0)) if q.order == 2 else None
    if form is None or form.g:
        return None
    p = form.p
    right = (found for found in _candidates(p, q.x) if _is_right(found, p))
    found = next(right, None)
    return None if found is None else found.with_constants(_constants(q, found))


def _constants(q: Question, found: Found) -> tuple[Sym, Sym]:
    """``K_1`` and ``K_2``, but not next to the function ``K_1(x)``"""
    used = {*q.names.used, *(text.partition("_")[0] for _, text in found.names)}
    first = next(w for w in ("K", "D", "A", "B", "N") if w not in used)
    return Sym(f"{first}_1"), Sym(f"{first}_2")


ONE_OVER: Final = r"\frac{1}{"


@dataclass(frozen=True)
class Found:
    """Two functions as they are written, ``J_{1/3}`` and ``(x)``, and a factor in front"""

    kind: str
    names: tuple[tuple[str, str], tuple[str, str]]
    """Each in LaTeX and as text"""
    at: tuple[tuple[str, str], tuple[str, str]]
    functions: tuple[Function, Function]
    front: tuple[str, str] = ("", "")

    def with_constants(self, constants: Sequence[Sym]) -> Named:
        rows: list[list[str]] = [[], []]
        for c, name, at in zip(constants, self.names, self.at, strict=True):
            for row, said, i in zip(rows, (to_latex(c), f"{to_text(c)}*"), (0, 1), strict=True):
                front = f"{said}{self.front[i]}"
                if self.front[i].startswith(ONE_OVER):  # \\frac{K_1}{x}
                    front = self.front[i].replace(ONE_OVER, f"\\frac{{{said}}}{{", 1)
                row.append(f"{front}{name[i]}{at[i]}")
        return Named(self.kind, " + ".join(rows[0]), " + ".join(rows[1]), tuple(constants))


def _candidates(p: Sequence[Poly], x: Sym) -> Iterator[Found]:
    for method in (_airy, _bessel, _legendre, _hermite, _kummer):
        found = method(p, x)
        if found is not None:
            yield found


def _at(e: Expr) -> tuple[str, str]:
    shown = to_latex(e)
    return (f"({shown})" if len(shown) < 4 else f"\\left({shown}\\right)"), f"({to_text(e)})"


def _indexed(letters: tuple[str, str], index: Fraction) -> tuple[tuple[str, str], tuple[str, str]]:
    a, b = ((f"{w}_{{{index}}}", f"{w}_{index}") for w in letters)
    return a, b


# -- the kinds -------------------------------------------------------------------------------------
def _airy(p: Sequence[Poly], x: Sym) -> Found | None:
    p0, p1, p2 = p
    if p1 or len(p2) != 1 or len(p0) != 2:
        return None
    s, moved = -p0[1] / p2[0], p0[0] / p0[1]
    size = _root(abs(s), 3)
    inner = x if not moved else Add((x, num(moved) if moved > 0 else Neg(num(-moved))))
    u = product(size, inner)
    at = _at(minus(u) if s < 0 else u)

    def argument(v: mpmath.mpf) -> mpmath.mpf:
        return mpmath.cbrt(_mpf(abs(s))) * (1 if s > 0 else -1) * (v + _mpf(moved))

    return Found(
        "airy",
        (("\\operatorname{Ai}", "Ai"), ("\\operatorname{Bi}", "Bi")),
        (at, at),
        (lambda v: mpmath.airyai(argument(v)), lambda v: mpmath.airybi(argument(v))),
    )


def _bessel(p: Sequence[Poly], x: Sym) -> Found | None:
    p0, p1, p2 = p
    if sum(map(bool, p2)) != 1:
        return None
    lead, n = p2[-1], len(p2) - 1  # p_2 = c x^n
    own = {i + 2 - n: c / lead for i, c in enumerate(p0) if c}
    slope = {i + 1 - n: c / lead for i, c in enumerate(p1) if c}
    if set(slope) - {0} or len(set(own) - {0}) != 1:
        return None
    (power,) = set(own) - {0}
    a, g = (1 - slope.get(0, Fraction(0))) / 2, Fraction(power, 2)
    order = _square(a * a - own.get(0, Fraction(0)))
    if order is None or g < 0:
        return None
    nu, size = order / g, own[power]
    at = _at(_scaled(*_surd(abs(size), 1 / g), _power(x, g)))
    f, h = (mpmath.besselj, mpmath.bessely) if size > 0 else (mpmath.besseli, mpmath.besselk)

    def value(fn: Callable[..., mpmath.mpf], v: mpmath.mpf) -> mpmath.mpf:
        z = mpmath.sqrt(_mpf(abs(size))) / _mpf(g) * v ** _mpf(g)
        return v ** _mpf(a) * fn(_mpf(nu), z)

    before = _power(x, a) if a else None
    shown = ("", "") if before is None else (to_latex(before), f"{to_text(before)}*")
    return Found(
        "bessel" if size > 0 else "bessel-modified",
        _indexed(("J", "Y") if size > 0 else ("I", "K"), nu),
        (at, at),
        (lambda v: value(f, v), lambda v: value(h, v)),
        shown,
    )


def _legendre(p: Sequence[Poly], x: Sym) -> Found | None:
    p0, p1, p2 = p
    if len(p0) != 1 or len(p2) != 3 or p2[1] or p2[0] != -p2[2] or p1 != (Fraction(0), 2 * p2[2]):
        return None
    root = _square(1 + 4 * p0[0] / p2[0])
    if root is None:
        return None
    nu = (root - 1) / 2
    return Found(
        "legendre",
        _indexed(("P", "Q"), nu),
        (_at(x), _at(x)),
        (
            lambda v: mpmath.legenp(_mpf(nu), 0, v),
            lambda v: mpmath.re(mpmath.legenq(_mpf(nu), 0, v, type=2)),
        ),
    )


def _hermite(p: Sequence[Poly], x: Sym) -> Found | None:
    p0, p1, p2 = p
    if len(p2) != 1 or len(p1) != 2 or p1[0] or len(p0) != 1 or p1[1] / p2[0] > 0:
        return None
    s = -p1[1] / p2[0]
    nu = p0[0] / p2[0] / s
    u = _scaled(*_surd(s / 2), x)
    if nu.denominator == 1 and nu >= 0:
        return None

    def value(v: mpmath.mpf) -> mpmath.mpf:
        return mpmath.hermite(_mpf(nu), mpmath.sqrt(_mpf(s / 2)) * v)

    return Found(
        "hermite",
        _indexed(("H", "H"), nu),
        (_at(u), _at(minus(u))),
        (value, lambda v: value(-v)),
    )


def _kummer(p: Sequence[Poly], x: Sym) -> Found | None:
    p0, p1, p2 = p
    if len(p2) != 2 or p2[0] or len(p1) != 2 or len(p0) != 1 or p1[1] / p2[1] > 0:
        return None
    s, b = -p1[1] / p2[1], p1[0] / p2[1]
    a = -p0[0] / p2[1] / s
    if b.denominator == 1 and b <= 0:
        return None
    u = _scaled(s, 1, x)
    at = (f"\\left({a}, {b}, {to_latex(u)}\\right)", f"({a}, {b}, {to_text(u)})")
    return Found(
        "kummer",
        (("M", "M"), ("U", "U")),
        (at, at),
        (
            lambda v: mpmath.hyp1f1(_mpf(a), _mpf(b), _mpf(s) * v),
            lambda v: mpmath.hyperu(_mpf(a), _mpf(b), _mpf(s) * v),
        ),
    )


# -- numbers ---------------------------------------------------------------------------------------
def _mpf(v: Fraction) -> mpmath.mpf:
    return mpmath.mpf(v.numerator) / v.denominator


def _square(v: Fraction) -> Fraction | None:
    """The root of a square"""
    return rational_value(neat(Root(num(v), Int(2)))) if v > 0 else v if not v else None


def _root(v: Fraction, n: int) -> Expr:
    """``\\sqrt[3]{v}``, the number for a cube"""
    whole = [round(float(k) ** (1 / n)) for k in (v.numerator, v.denominator)]
    if whole[0] ** n == v.numerator and whole[1] ** n == v.denominator:
        return num(Fraction(whole[0], whole[1]))
    return Root(num(v), Int(n))


def _surd(v: Fraction, c: Fraction = Fraction(1)) -> tuple[Fraction, int]:
    """``c\\sqrt v`` as a number times the root of a whole number"""
    return times_sqrt(c / v.denominator, v.numerator, v.denominator)


def _scaled(front: Fraction, under: int, e: Expr) -> Expr:
    """``\\frac{\\sqrt 2x}{2}``"""
    root = ONE if under == 1 else Root(num(under), Int(2))
    return quotient(product(num(front.numerator), root, e), num(front.denominator))


def _power(x: Sym, e: Fraction) -> Expr:
    """``\\sqrt x``, ``x^{3/2}``, ``\\frac{1}{x}``"""
    if e == 1:
        return x
    if abs(e) == Fraction(1, 2):
        root = Root(x, Int(2))
        return root if e > 0 else quotient(ONE, root)
    return Pow(x, num(e)) if e.denominator > 1 or e > 0 else quotient(ONE, _power(x, -e))


# -- the check -------------------------------------------------------------------------------------
def _is_right(found: Found, p: Sequence[Poly]) -> bool:
    """Both functions solve the equation at some places, and they are independent."""
    with mpmath.workdps(DIGITS):
        for place in PLACES:
            v, rows = _mpf(place), []
            for f in found.functions:
                try:
                    row = [mpmath.diff(f, v, k) if k else f(v) for k in range(3)]
                except (ValueError, ZeroDivisionError, mpmath.NoConvergence, ArithmeticError):
                    return False
                if any(mpmath.im(e) != 0 for e in row):
                    return False
                parts = [_mpf(poly.value(c, place)) * e for c, e in zip(p, row, strict=True)]
                if abs(sum(parts)) > mpmath.mpf(10) ** (-DIGITS // 3) * sum(map(abs, parts)):
                    return False
                rows.append(row)
            (a, b, _), (c, d, _) = rows
            if abs(a * d - b * c) < mpmath.mpf(10) ** (-DIGITS // 3) * (abs(a * d) + abs(b * c)):
                return False
    return True


__all__ = ["name_of"]
