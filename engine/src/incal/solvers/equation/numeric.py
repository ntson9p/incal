r"""Numerical roots (ADR-0017 §7): the last method of the equation solver,
used only once the exact methods and the answer engines have no answer.

A polynomial equation with rational coefficients is first brought to
``q(x) = 0`` (integer coefficients); Sturm's theorem counts the real roots
of ``q``'s squarefree part, which are isolated between integers, then
tenths and so on (``eq.bracket_roots``), and each interval is halved,
exactly in rationals, until both ends round to the same value
(``eq.refine_roots``). A polynomial with no real root gives
``x \in \varnothing`` (``eq.no_real_roots``).

Any other equation is moved to ``f(x) = 0`` and searched with interval
arithmetic (:mod:`incal.verify.intervals`) in the window ``[-20, 20]``, cut
to the domain's bounds. An interval where ``f`` changes sign and is
monotonic holds exactly one root; the rest must be shown free of roots
(or be poles). Beyond the window, a tail is free of roots when the
scanner shows it; otherwise the steps state ``-20 \le x \le 20`` as a
condition, and the answer holds only there. A root that is a rational
number with denominator at most :data:`MAX_DENOMINATOR` and makes ``f``
vanish at 50 digits is written exactly (the verifier checks it by
substitution).

A value has 4 decimal places, or more for 4 significant digits; more
again when two roots would otherwise be within half a unit of one value.
"""

from __future__ import annotations

import math
from dataclasses import replace
from fractions import Fraction
from typing import Final

import mpmath

from incal.algebra import poly
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Param
from incal.ir.build import num
from incal.ir.nodes import (
    EMPTY_SET,
    Add,
    And,
    Apply,
    Approx,
    Dec,
    Eq,
    Expr,
    Gt,
    In,
    Int,
    Interval,
    Le,
    Lt,
    Meta,
    Neg,
    Or,
    Sym,
    Tuple,
    Union,
)
from incal.ir.subst import substitute
from incal.solvers.equation.common import Steps, polynomial
from incal.solvers.equation.polynomial import zero_form
from incal.verify.evaluate import mp_value
from incal.verify.intervals import (
    Piece,
    Scanner,
    TooMuchWorkError,
    UnsupportedError,
    decimal_text,
    decimals_for,
    precision,
    rounded,
)
from incal.verify.numeric import WINDOW, domain_bounds, half_unit, numeric_conditions

MAX_DEGREE: Final = 40
"""Polynomial equations of a higher degree are not solved numerically."""
MAX_DENOMINATOR: Final = 12
"""A root equal to a fraction with a denominator up to this is written
exactly."""
MAX_PLACES: Final = 30
"""Decimal places beyond which two roots are not told apart."""
FINEST: Final = Fraction(1, 10**12)
"""The finest grid for isolating polynomial roots."""
EXACT_WIDTH: Final = Fraction(1, 100)
"""Once a root is isolated this closely, small fractions in its interval
are tried as exact roots."""
ZERO_AT: Final = mpmath.mpf(10) ** -40
"""``|f(c)|`` below this at 50 digits: ``c`` is proposed as an exact root."""
F: Final = "f"
"""The name of the function whose roots are sought, in the explanations."""


def solve_numeric(goal: Eq, x: Sym, ctx: Context, digits: int = 4) -> Derivation | None:
    """Steps to the real roots of ``goal``, numerically, each value with
    ``digits`` significant digits (and 4 decimal places at least); ``None``
    when the roots cannot all be isolated (a multiple root, a function
    interval arithmetic does not handle, too much work)."""
    del ctx
    s = Steps(goal)
    q = zero_form(s, goal, x, (3, MAX_DEGREE))
    if q is not None:
        return _polynomial(s, q, x, digits)
    if goal.lhs.free_of(x) and goal.rhs.free_of(x):
        return None
    return _other(goal, x, digits)


# -- polynomials -------------------------------------------------------------------------------
def _polynomial(s: Steps, q: poly.Poly, x: Sym, digits: int) -> Derivation | None:
    if poly.rational_roots(q):
        return None  # the exact methods take a rational root out first
    p = poly.squarefree(q)
    f = polynomial(q, x)
    brackets = isolate(p)
    if brackets is None:
        return None
    if not brackets:
        s.go(In(x, EMPTY_SET), "eq.no_real_roots", "eq-numeric-no-root", {"f": f})
        return s.derivation()
    sign_change = poly.degree(p) == poly.degree(q)
    params: dict[str, Param] = {"f": f, "count": len(brackets)}
    if sign_change:
        params["signs"] = _signs(brackets, q)
    key = "eq-bracket-roots-polynomial" + ("" if sign_change else "-multiple")
    s.go(_bracketed(s.current, brackets, x), "eq.bracket_roots", _one(key, brackets), params)
    values: list[Expr] = []
    for a, b in brackets:
        found = refine_polynomial(p, a, b, digits)
        if found is None:
            return None
        values.append(_approx(x, *found))
    key = "eq-refine-roots" + ("" if sign_change else "-multiple")
    s.go(_answer(values), "eq.refine_roots", _one(key, brackets), {"f": f})
    return s.derivation()


def _refine_key(roots: int, exact: int) -> str:
    if roots == 1:
        return "eq-refine-roots-one-exact"
    return "eq-refine-roots-exact" + ("-one" if exact == 1 else "")


def _one(key: str, brackets: list[tuple[Fraction, Fraction]]) -> str:
    return f"{key}-one" if len(brackets) == 1 else key


def isolate(p: poly.Poly) -> list[tuple[Fraction, Fraction]] | None:
    """Open intervals with exactly one root of the squarefree ``p`` each,
    neither end a root, in increasing order: between integers where they
    separate the roots, else tenths, hundredths, …; ``None`` past
    :data:`FINEST`."""
    if poly.degree(p) < 1:
        return []
    bound = 1 + max(abs(c / p[-1]) for c in p[:-1]) if len(p) > 1 else Fraction(1)
    m = Fraction(math.ceil(bound))
    out: list[tuple[Fraction, Fraction]] = []
    if not _split(p, -m, m, Fraction(1), out):
        return None
    return out


def _split(
    p: poly.Poly, lo: Fraction, hi: Fraction, step: Fraction, out: list[tuple[Fraction, Fraction]]
) -> bool:
    """Isolate the roots of ``p`` in ``(lo, hi]``, ``lo`` and ``hi``
    multiples of ``step``."""
    n = poly.count_real_roots(p, lo, hi)
    if n == 0:
        return True
    if hi - lo == step:
        if n == 1 and poly.value(p, lo) != 0 and poly.value(p, hi) != 0:
            out.append((lo, hi))
            return True
        if step <= FINEST:
            return False
        return _split(p, lo, hi, step / 10, out)
    mid = lo + step * ((hi - lo) / step // 2)
    return _split(p, lo, mid, step, out) and _split(p, mid, hi, step, out)


def refine_polynomial(
    p: poly.Poly, lo: Fraction, hi: Fraction, significant: int = 4
) -> tuple[Fraction, int] | None:
    """The rounded value of the one root of ``p`` in ``(lo, hi)`` and its
    number of decimal places: halve until both ends round alike, and the
    interval within half a unit of the value holds only this root."""
    sign_lo = poly.value(p, lo) > 0
    extra = 0
    while True:
        places = decimals_for(lo, hi, significant) + extra
        if places > MAX_PLACES:
            return None
        d = rounded(lo, places)
        if rounded(hi, places) == d:
            h = half_unit(places)
            ends = (poly.value(p, d - h), poly.value(p, d + h))
            if 0 not in ends and poly.count_real_roots(p, d - h, d + h) == 1:
                return d, places
            extra += 1
        mid = (lo + hi) / 2
        v = poly.value(p, mid)
        if v == 0:
            return None  # a rational root: not expected here
        if (v > 0) == sign_lo:
            lo = mid
        else:
            hi = mid


# -- other equations -----------------------------------------------------------------------------
def _other(goal: Eq, x: Sym, digits: int) -> Derivation | None:
    s = Steps(goal)
    f = _moved(s, goal, x)
    conditions = numeric_conditions(f, x)
    if conditions is None:
        return None
    try:
        with precision():
            scanner = Scanner(f, x, conditions)
            return _search(s, scanner, f, x, bounds=domain_bounds(conditions, x), digits=digits)
    except (UnsupportedError, TooMuchWorkError):
        return None


def _moved(s: Steps, goal: Eq, x: Sym) -> Expr:
    """Every term on the left (``eq.move_all``): ``f(x) = 0``."""
    left, right = goal.lhs, goal.rhs
    if left.free_of(x):
        left, right = right, left
    if right == Int(0):
        if left is not goal.lhs:
            s.go(Eq(left, Int(0)), "eq.swap_sides", "eq-swap-sides", level=Level.MINOR)
        return left
    terms = list(left.terms) if isinstance(left, Add) else [left]
    for t in right.terms if isinstance(right, Add) else (right,):
        terms.append(t.arg if isinstance(t, Neg) else Neg(t))
    f = Add(tuple(terms))
    message, term = ("eq-add", right.arg) if isinstance(right, Neg) else ("eq-subtract", right)
    s.go(Eq(f, Int(0)), "eq.move_all", message, {"term": term})
    return f


def _search(
    s: Steps,
    scanner: Scanner,
    f: Expr,
    x: Sym,
    *,
    bounds: tuple[Fraction | None, Fraction | None],
    digits: int,
) -> Derivation | None:
    lo = -WINDOW if bounds[0] is None else max(-WINDOW, bounds[0])
    hi = WINDOW if bounds[1] is None else min(WINDOW, bounds[1])
    if lo >= hi:
        return None
    cuts = tuple(Fraction(k) for k in range(math.floor(lo) + 1, math.ceil(hi)) if lo < k < hi)
    pieces = scanner.scan(lo, hi, cuts)
    if any(p.kind == "hole" for p in pieces):
        return None
    left = (bounds[0] is not None and bounds[0] >= -WINDOW) or scanner.tail_free(lo, -1)
    right = (bounds[1] is not None and bounds[1] <= WINDOW) or scanner.tail_free(hi, 1)
    complete = left and right
    window = _window(x, None if left else lo, None if right else hi)
    roots = [p for p in pieces if p.kind == "one"]
    if not roots:
        if not complete:
            return None  # no root in the window says nothing about the rest
        s.go(In(x, EMPTY_SET), "eq.no_real_roots", "eq-numeric-no-root-other", {"f": f})
        return s.derivation()
    brackets = [(p.lo, p.hi) for p in roots]
    params: dict[str, Param] = {
        "f": f,
        "count": len(roots),
        "signs": _signs(brackets, None, scanner),
    }
    if window is not None:
        params["window"] = window
    key = "eq-bracket-roots" + ("" if window is None else "-window")
    s.go(_bracketed(s.current, brackets, x), "eq.bracket_roots", _one(key, brackets), params)
    if window is not None:
        s.steps[-1] = replace(s.steps[-1], conditions_added=(window,))
    values: list[Expr] = []
    exact: list[Expr] = []
    for piece in roots:
        found = _refine(scanner, piece, f, x, digits)
        if found is None:
            return None
        values.append(found)
        if isinstance(found, Eq):
            exact.append(found)
    key = _one("eq-refine-roots", brackets)
    if exact:
        key = _refine_key(len(brackets), len(exact))
    refine_params: dict[str, Param] = {"f": f}
    if exact:
        refine_params["exact"] = _list(exact)
    s.go(_answer(values), "eq.refine_roots", key, refine_params)
    if window is not None:
        s.steps[-1] = replace(s.steps[-1], conditions_added=(window,))
    return s.derivation()


def _refine(scanner: Scanner, piece: Piece, f: Expr, x: Sym, digits: int) -> Expr | None:
    """``x = c`` for an exact root, else ``x \\approx d``."""
    lo, hi = piece.lo, piece.hi
    sign_lo = scanner.sign_at(lo)
    if sign_lo is None:
        return None
    extra = 0
    tried = False
    while True:
        if not tried and hi - lo <= EXACT_WIDTH:
            tried = True
            exact = _exact(f, x, lo, hi)
            if exact is not None:
                return Eq(x, num(exact))
        places = decimals_for(lo, hi, digits) + extra
        if places > MAX_PLACES:
            return None
        d = rounded(lo, places)
        if rounded(hi, places) == d:
            h = half_unit(places)
            if scanner.classify(d - h, d + h) == "one":
                return _approx(x, d, places)
            extra += 1
        mid = _decided(scanner, lo, hi)
        if mid is None:
            return None
        m, sign = mid
        if sign == sign_lo:
            lo = m
        else:
            hi = m


def _decided(scanner: Scanner, lo: Fraction, hi: Fraction) -> tuple[Fraction, int] | None:
    """A point near the middle of ``(lo, hi)`` where ``f``'s sign is known."""
    for t in (Fraction(1, 2), Fraction(1, 3), Fraction(2, 3), Fraction(1, 4), Fraction(3, 4)):
        m = lo + (hi - lo) * t
        sign = scanner.sign_at(m)
        if sign is not None:
            return m, sign
    return None


def _exact(f: Expr, x: Sym, lo: Fraction, hi: Fraction) -> Fraction | None:
    """A fraction with a small denominator in ``(lo, hi)`` where ``f`` is 0
    at 50 digits."""
    for q in range(1, MAX_DENOMINATOR + 1):
        for n in range(math.floor(lo * q) + 1, math.ceil(hi * q)):
            c = Fraction(n, q)
            if c.denominator != q or not lo < c < hi:
                continue
            with mpmath.workdps(50):
                v = mp_value(substitute(f, {x: num(c)}), {})
            if v is not None and abs(v) < ZERO_AT:
                return c
    return None


# -- statements and parameters ---------------------------------------------------------------------
def _approx(x: Sym, d: Fraction, places: int) -> Expr:
    text = Dec(decimal_text(d, places))
    return Approx(x, Neg(text) if d < 0 else text)


def _end(q: Fraction) -> Expr:
    """An end of a bracket: an integer, else a decimal (``1.75``)."""
    if q.denominator == 1 or not _short(q):
        return num(q)
    places = 0
    while (q * 10**places).denominator != 1:
        places += 1
    text = Dec(decimal_text(q, places))
    return Neg(text) if q < 0 else text


def _answer(values: list[Expr]) -> Expr:
    return values[0] if len(values) == 1 else Or(tuple(values))


def _bracketed(current: Expr, brackets: list[tuple[Fraction, Fraction]], x: Sym) -> Expr:
    """``f(x) = 0 \\text{ and } x \\in (a, b) \\cup …``."""
    pieces = tuple(Interval(_end(a), _end(b), True, True) for a, b in brackets)
    where = pieces[0] if len(pieces) == 1 else Union(pieces)
    return And((current, In(x, where)))


def _window(x: Sym, lo: Fraction | None, hi: Fraction | None) -> Expr | None:
    """``lo \\le x \\le hi`` (one side when the other is free of roots)."""
    if lo is not None and hi is not None:
        return And((Le(num(lo), x), Le(x, num(hi))))
    if lo is not None:
        return Le(num(lo), x)
    if hi is not None:
        return Le(x, num(hi))
    return None


def _signs(
    brackets: list[tuple[Fraction, Fraction]],
    q: poly.Poly | None,
    scanner: Scanner | None = None,
) -> Expr:
    """``f(a) = v`` (or ``f(a) < 0``, ``f(a) > 0``) at the ends of the
    brackets."""
    items: list[Expr] = []
    for end in dict.fromkeys(e for a, b in brackets for e in (a, b)):
        at = Apply(F, (_end(end),))
        value = poly.value(q, end) if q is not None else None
        if value is not None and _short(value):
            items.append(Eq(at, num(value)))
            continue
        sign = (value > 0) - (value < 0) if value is not None else None
        if sign is None and scanner is not None:
            sign = scanner.sign_at(end)
        items.append(_signed(at, sign or 0))
    return Tuple(tuple(items), Meta(hints=("bare",)))


def _short(v: Fraction) -> bool:
    """Written as a decimal with at most 4 places and 8 digits."""
    d = v.denominator
    while d % 2 == 0:
        d //= 2
    while d % 5 == 0:
        d //= 5
    if d != 1:
        return False
    places = 0
    while (v * 10**places).denominator != 1:
        places += 1
    return places <= 4 and abs(v) < 10**8


def _signed(at: Expr, sign: int) -> Expr:
    return Gt(at, Int(0)) if sign > 0 else Lt(at, Int(0))


def _list(items: list[Expr]) -> Expr:
    return items[0] if len(items) == 1 else Tuple(tuple(items), Meta(hints=("bare",)))
