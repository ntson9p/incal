r"""Sums of sines and cosines, of tangents, and of arctangents (P5.1).

All of them telescope after one formula from trigonometry:

* ``\sin(ak+b)``, ``\cos(ak+b)`` and the hyperbolic functions: times ``2
  \sin\frac{a}{2}`` they are a difference of two neighbours; with a sign
  ``(-1)^k``, times ``2 \cos\frac{a}{2}``;
* ``r^k \cos(ak+b)``: times ``1 - 2r \cos a + r^2``;
* ``p(k) \cos(ak+b)`` with a polynomial ``p``: the difference of
  neighbours, and a sum with a polynomial of lower degree;
* ``\tan A \tan(A+a)``, ``\frac{1}{\cos A \cos(A+a)}`` (also with sines);
* angles that double: ``\frac{1}{\sin(2^k x)}``, ``\frac{1}{2^k}
  \tan\frac{x}{2^k}``;
* ``\arctan u(k) = \arctan f(k+s) - \arctan f(k)``.

Powers and products (``\sin^2(kx)``) are first written as a sum of sines and
cosines of multiples (:func:`as_waves`).
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from fractions import Fraction
from math import isqrt
from typing import Final

from incal.algebra import poly
from incal.algebra.closed_form import closed_form
from incal.algebra.simplify import tidy
from incal.algebra.terms import Options, Term, expand, read_sum, write_sum
from incal.core.steps import Param
from incal.ir.build import add, mul, num
from incal.ir.nodes import (
    Apply,
    Const,
    ConstKind,
    Domain,
    Eq,
    Expr,
    Frac,
    Int,
    Ne,
    Neg,
    Pow,
    Sum,
    Sym,
)
from incal.ir.normal import canonical_key, rational_value
from incal.ir.subst import substitute
from incal.solvers.integral.common import as_poly, constant_coefficients, linear_parts, poly_expr
from incal.solvers.sums.common import at_least
from incal.solvers.sums.forms import combined, whole_number
from incal.solvers.sums.geometric import ratio_of
from incal.solvers.sums.telescope import Rewriting, moved, normal

WAVES: Final = {"sin": "cos", "cos": "sin", "sinh": "cosh", "cosh": "sinh"}
MAX_FACTORS: Final = 6
"""``\\sin^4(kx) \\cos^2(kx)`` is written as a sum, higher powers not."""
MAX_DEGREE: Final = 3
"""The highest power of ``k`` in front of a sine."""
_ONE: Final = Int(1)
_TWO: Final = Int(2)


@dataclass(frozen=True)
class _Wave:
    """``front \\cdot f(ak + b)``."""

    front: Expr
    f: Apply
    slope: Expr
    start: Expr

    def at(self, turn: Expr, fn: str | None = None) -> Apply:
        """``f(ak + b + turn)``, or another function there."""
        k_part = self.f.args[0]
        return Apply(fn or self.f.fn, (_angle(add(k_part, turn)),))


def _angle(e: Expr) -> Expr:
    return tidy(combined(expand(e)))


def _wave(t: Expr, k: Sym) -> _Wave | None:
    terms = read_sum(t, Options())
    if len(terms) != 1:
        return None
    found: list[Apply] = []
    rest: list[tuple[Expr, Fraction | Expr]] = []
    for base, exp in terms[0].factors:
        if isinstance(base, Apply) and base.fn in WAVES and not base.free_of(k):
            if exp != 1:
                return None
            found.append(base)
        else:
            rest.append((base, exp))
    if len(found) != 1:
        return None
    linear = linear_parts(expand(found[0].args[0]), k)
    if linear is None:
        return None
    front = write_sum([Term(terms[0].coef, tuple(rest))])
    return _Wave(front, found[0], *linear)


def waves(t: Expr, k: Sym) -> Iterator[Rewriting]:
    """The term as differences of neighbours, for one sine or cosine with a
    constant, a sign, a power or a polynomial in front."""
    w = _wave(t, k)
    if w is None:
        return
    if w.front == _ONE:
        yield _plain(t, w)
        return
    q = ratio_of(w.front, k)
    if q is not None:
        yield _alternating(t, w, k) if rational_value(q) == -1 else _damped(t, w, k, q)
        return
    coefficients = constant_coefficients(w.front, k)
    if coefficients is not None and 2 <= len(coefficients) <= MAX_DEGREE + 1:
        yield _weighted(t, w, k)


def _half(w: _Wave) -> Expr:
    return tidy(Frac(w.slope, _TWO))


def _unless_zero(e: Expr, w: _Wave) -> tuple[Expr, ...]:
    """The condition for dividing by ``e``."""
    if not w.slope.free_symbols():
        return ()
    if isinstance(e, Apply) and e.fn == "sinh":
        only = w.slope.free_symbols()
        return (Ne(only[0] if len(only) == 1 else w.slope, Int(0)),)
    return _not_whole_turns(e) or (Ne(e, Int(0)),)


def _not_whole_turns(e: Expr) -> tuple[Expr, ...] | None:
    r"""``n \ge 2`` for ``\sin\frac{\pi}{n} \ne 0``: there the angle is less
    than ``\pi``."""
    if not (isinstance(e, Apply) and e.fn == "sin"):
        return None
    terms = read_sum(e.args[0], Options())
    if len(terms) != 1 or terms[0].coef < 0:
        return None
    below = [b for b, x in terms[0].factors if b != Const(ConstKind.PI) and x == -1]
    if len(below) != 1 or dict(terms[0].factors) != {Const(ConstKind.PI): 1, below[0]: -1}:
        return None
    if not all(s.domain is Domain.INTEGER for s in below[0].free_symbols()):
        return None
    needed = at_least(below[0], num(Fraction(int(terms[0].coef) + 1)))
    return () if needed is None else (needed,)


def _ends(w: _Wave) -> tuple[Expr, Expr, str, Expr]:
    """The values whose difference is ``2 \\sin\\frac{a}{2} f``: at the
    half steps below and above, the first the one to subtract; the
    multiplier, and the message."""
    half = _half(w)
    circular = w.f.fn in ("sin", "cos")
    by = Apply("sin" if circular else "sinh", (half,))
    other = WAVES[w.f.fn]
    below, above = w.at(Neg(half), other), w.at(half, other)
    message = "sum-product-to-sum" if circular else "sum-product-to-sum-hyperbolic"
    return below, above, message, by


def _plain(t: Expr, w: _Wave) -> Rewriting:
    r"""``2 \sin\frac{a}{2} \sin(ak+b) = \cos(ak+b-\frac{a}{2}) -
    \cos(ak+b+\frac{a}{2})``."""
    below, above, message, by = _ends(w)
    after = add(below, Neg(above)) if w.f.fn == "sin" else add(above, Neg(below))
    return Rewriting(
        after,
        "sum.product_to_sum",
        message,
        {"half": by, "identity": Eq(mul(_TWO, by, t), after)},
        factor=Frac(_ONE, mul(_TWO, by)),
        conditions=_unless_zero(by, w),
    )


def _alternating(t: Expr, w: _Wave, k: Sym) -> Rewriting:
    r"""``2 \cos\frac{a}{2} (-1)^k \cos(ak+b) = (-1)^k
    \cos(ak+b-\frac{a}{2}) - (-1)^{k+1} \cos(ak+b+\frac{a}{2})``."""
    half = _half(w)
    circular = w.f.fn in ("sin", "cos")
    by = Apply("cos" if circular else "cosh", (half,))
    ahead = tidy(normal(substitute(w.front, {k: add(k, _ONE)})))
    after = add(tidy(mul(w.front, w.at(Neg(half)))), _minus(tidy(mul(ahead, w.at(half)))))
    return Rewriting(
        after,
        "sum.product_to_sum",
        "sum-product-to-sum-signs",
        {"half": by, "identity": Eq(mul(_TWO, by, t), after)},
        factor=Frac(_ONE, mul(_TWO, by)),
        conditions=_unless_zero(by, w) if circular else (),
    )


def _damped(t: Expr, w: _Wave, k: Sym, q: Expr) -> Rewriting:
    r"""``(1 - 2q \cos a + q^2) q^k \cos(ak+b) = G(k) - G(k+1)`` for ``G(k)
    = q^k \cos(ak+b) - q^{k+1} \cos(ak+b-a)``."""
    circular = w.f.fn in ("sin", "cos")
    turn = tidy(Apply("cos" if circular else "cosh", (w.slope,)))
    by = combined(add(_ONE, Neg(tidy(mul(_TWO, q, turn))), tidy(Pow(q, _TWO))))

    def front(i: int) -> Expr:
        return tidy(normal(substitute(w.front, {k: add(k, num(Fraction(i)))}))) if i else w.front

    after = add(
        tidy(mul(front(0), w.f)),
        _minus(tidy(mul(front(1), w.at(Neg(w.slope))))),
        _minus(tidy(mul(front(1), w.at(w.slope)))),
        tidy(mul(front(2), w.f)),
    )
    size = rational_value(q)
    sure = circular and size is not None and abs(size) != 1
    return Rewriting(
        after,
        "sum.damped_wave",
        "sum-damped-wave",
        {"by": by, "identity": Eq(mul(by, t), after)},
        factor=Frac(_ONE, by),
        conditions=() if sure or not by.free_symbols() else (Ne(tidy(by), Int(0)),),
    )


def _weighted(t: Expr, w: _Wave, k: Sym) -> Rewriting:
    r"""``2\sin\frac{a}{2} \cdot k \cos\theta_k = k \sin\theta_k^+ - (k-1)
    \sin\theta_k^- - \sin\theta_k^-``: the first two are neighbours, and the
    last has a polynomial of lower degree."""
    below, above, message, by = _ends(w)
    before = tidy(expand(substitute(w.front, {k: add(k, Neg(_ONE))})))
    drop = tidy(expand(add(w.front, Neg(before))))
    first = tidy(mul(w.front, above))
    parts = [
        first,
        _minus(moved(first, k, -1)),
        _minus(tidy(mul(drop, below))),
    ]
    if w.f.fn == "sin":
        parts = [_minus(p) for p in (parts[1], parts[0], parts[2])]
    after = add(*parts)
    return Rewriting(
        after,
        "sum.by_parts",
        message + "-parts",
        {"half": by, "identity": Eq(mul(_TWO, by, t), after)},
        factor=Frac(_ONE, mul(_TWO, by)),
        conditions=_unless_zero(by, w),
    )


def _minus(e: Expr) -> Expr:
    return e.arg if isinstance(e, Neg) else Neg(e)


# -- powers and products as sums ----------------------------------------------------------------
_Sums = dict[str, tuple[str, Expr, Expr]]
"""Terms ``c \\cdot f(\\theta)`` by function and angle; ``one`` for ``f = 1``."""


def as_waves(t: Expr, k: Sym) -> tuple[Expr, dict[str, Param]] | None:
    r"""``\sin^2(kx) = \frac{1}{2} - \frac{\cos(2kx)}{2}``: a product of
    sines and cosines (or hyperbolic ones) as a sum of single ones."""
    terms = read_sum(t, Options())
    if len(terms) != 1:
        return None
    found: list[Apply] = []
    rest: list[tuple[Expr, Fraction | Expr]] = []
    for base, exp in terms[0].factors:
        if isinstance(base, Apply) and base.fn in WAVES and not base.free_of(k):
            if not isinstance(exp, Fraction) or exp.denominator != 1 or not 0 < exp <= MAX_FACTORS:
                return None
            if linear_parts(expand(base.args[0]), k) is None:
                return None
            found += [base] * int(exp)
        else:
            rest.append((base, exp))
    if not 2 <= len(found) <= MAX_FACTORS:
        return None
    circular = found[0].fn in ("sin", "cos")
    if any((f.fn in ("sin", "cos")) != circular for f in found):
        return None
    sums: list[tuple[Fraction, str, Expr]] = [(Fraction(1), "one", Int(0))]
    for f in found:
        sums = _collected([p for part in sums for p in _times(part, f, circular=circular)], k)
    front = write_sum([Term(terms[0].coef, tuple(rest))])
    out = [
        tidy(mul(num(c), front) if fn == "one" else mul(num(c), front, Apply(fn, (angle,))))
        for c, fn, angle in sums
    ]
    if not out:
        return None
    after = add(*_leading(out))
    return after, {"identity": Eq(t, after)}


def _leading(parts: list[Expr]) -> list[Expr]:
    """A term without a minus sign first."""
    first = next((i for i, p in enumerate(parts) if not isinstance(p, Neg)), 0)
    return [parts[first], *parts[:first], *parts[first + 1 :]]


def _times(
    part: tuple[Fraction, str, Expr], f: Apply, *, circular: bool
) -> list[tuple[Fraction, str, Expr]]:
    c, fn, a = part
    b = f.args[0]
    sin, cos = ("sin", "cos") if circular else ("sinh", "cosh")
    if fn == "one":
        return [(c, f.fn, b)]
    total, apart = _angle(add(a, b)), _angle(add(a, Neg(b)))
    half = c / 2
    if fn == sin and f.fn == cos:
        return [(half, sin, total), (half, sin, apart)]
    if fn == cos and f.fn == sin:
        return [(half, sin, total), (-half, sin, apart)]
    if fn == cos:
        return [(half, cos, total), (half, cos, apart)]
    # sin A sin B = (cos(A-B) - cos(A+B))/2, but sinh A sinh B = (cosh(A+B) - cosh(A-B))/2
    sign = -1 if circular else 1
    return [(sign * half, cos, total), (-sign * half, cos, apart)]


def _collected(parts: list[tuple[Fraction, str, Expr]], k: Sym) -> list[tuple[Fraction, str, Expr]]:
    out: dict[tuple[str, str], tuple[Fraction, str, Expr]] = {}
    for coef, name, turn in parts:
        c, fn, angle = coef, name, turn
        if rational_value(angle) == 0:
            if fn in ("sin", "sinh"):
                continue
            fn = "one"
        elif _backwards(angle, k):
            angle = _angle(Neg(angle))
            c = -c if fn in ("sin", "sinh") else c
        key = (fn, canonical_key(angle))
        old = out[key][0] if key in out else Fraction(0)
        out[key] = (old + c, fn, angle)
    return [p for p in out.values() if p[0]]


def _backwards(angle: Expr, k: Sym) -> bool:
    """``-2kx``: its first term with ``k`` (or its first term) has a minus."""
    terms = read_sum(angle, Options())
    chosen = next((t for t in terms if any(not b.free_of(k) for b, _ in t.factors)), terms[0])
    return chosen.coef < 0


# -- tangents ---------------------------------------------------------------------------------
_OVER: Final = {"sec": "cos", "csc": "sin"}


def neighbouring_angles(t: Expr, k: Sym) -> Iterator[Rewriting]:
    r"""``\tan A \tan B = \frac{\tan B - \tan A}{\tan(B-A)} - 1`` and
    ``\frac{1}{\cos A \cos B} = \frac{\tan B - \tan A}{\sin(B-A)}`` for ``B =
    A + a``."""
    terms = read_sum(t, Options())
    if len(terms) != 1 or terms[0].coef != 1 or len(terms[0].factors) != 2:
        return
    found: list[tuple[str, Expr]] = []
    for base, exp in terms[0].factors:
        if not isinstance(base, Apply) or base.free_of(k):
            return
        if base.fn in ("sin", "cos") and exp == -1:
            found.append((base.fn, base.args[0]))
        elif base.fn in _OVER and exp == 1:
            found.append((_OVER[base.fn], base.args[0]))
        elif base.fn in ("tan", "cot") and exp == 1:
            found.append((base.fn, base.args[0]))
        else:
            return
    (fn, a), (other, b) = found
    if fn != other:
        return
    turn = _angle(add(b, Neg(a)))
    if not turn.free_of(k) or rational_value(turn) == 0:
        return
    slope = linear_parts(expand(a), k)
    if slope is None:
        return
    steps = rational_value(tidy(Frac(turn, slope[0])))
    if steps is None or steps.denominator != 1:
        return
    if steps < 0:
        a, b, turn = b, a, _angle(Neg(turn))
    whole = "tan" if fn in ("cos", "tan") else "cot"
    at_a, at_b = Apply(whole, (a,)), Apply(whole, (b,))
    difference = add(at_b, Neg(at_a)) if whole == "tan" else add(at_a, Neg(at_b))
    by = Apply("sin" if fn in ("sin", "cos") else "tan", (turn,))
    after = difference if fn in ("sin", "cos") else add(*difference.children(), Neg(by))
    yield Rewriting(
        after,
        "sum.neighbouring_angles",
        "sum-neighbouring-angles",
        {"by": by, "turn": turn, "identity": Eq(mul(by, t), after)},
        factor=Frac(_ONE, by),
        conditions=(Ne(by, Int(0)),) if turn.free_symbols() else (),
    )


def doubled_angles(t: Expr, k: Sym) -> Iterator[Rewriting]:
    r"""``\frac{1}{\sin 2u} = \cot u - \cot 2u`` and ``\tan u = \cot u -
    2\cot 2u``, for angles that double or halve from term to term."""
    terms = read_sum(t, Options())
    if len(terms) != 1:
        return
    moving = [f for f in terms[0].factors if isinstance(f[0], Apply) and not f[0].free_of(k)]
    if len(moving) != 1:
        return
    base, exp = moving[0]
    assert isinstance(base, Apply)
    rest = tuple(f for f in terms[0].factors if f != moving[0])
    front = write_sum([Term(terms[0].coef, rest)])
    u = base.args[0]
    q = ratio_of(u, k)
    size = None if q is None else rational_value(q)
    if size not in (2, Fraction(1, 2)):
        return
    if ((base.fn == "sin" and exp == -1) or (base.fn == "csc" and exp == 1)) and front == _ONE:
        after = add(Apply("cot", (_scaled(u, Fraction(1, 2)),)), Neg(Apply("cot", (u,))))
        key = "sum-doubled-sine"
    elif base.fn == "tan" and exp == 1 and _ratio(front, k) == size:
        double = Apply("cot", (_scaled(u, Fraction(2)),))
        after = add(
            tidy(mul(front, Apply("cot", (u,)))),
            _minus(tidy(mul(_scaled(front, Fraction(2)), double))),
        )
        key = "sum-doubled-tangent"
    else:
        return
    yield Rewriting(after, "sum.doubled_angle", key, {"identity": Eq(t, after)})


def _ratio(e: Expr, k: Sym) -> Fraction | None:
    q = ratio_of(e, k)
    return None if q is None else rational_value(q)


def _scaled(e: Expr, c: Fraction) -> Expr:
    """``c \\cdot e``, with a power of 2 joined to one in ``e``: ``2 \\cdot
    2^k x`` is ``2^{k+1} x``."""
    terms = read_sum(e, Options())
    if len(terms) == 1:
        shift = 1 if c == 2 else -1
        for i, (base, exp) in enumerate(terms[0].factors):
            if isinstance(exp, Expr) and base == _TWO:
                changed = list(terms[0].factors)
                changed[i] = (base, combined(add(exp, num(Fraction(shift)))))
                return tidy(normal(write_sum([Term(terms[0].coef, tuple(changed))])))
    return tidy(mul(num(c), e))


# -- arctangents ------------------------------------------------------------------------------
MAX_STEP: Final = 2


def arctangents(op: Sum) -> Iterator[Rewriting]:
    r"""``\arctan\frac{1}{k^2+k+1} = \arctan(k+1) - \arctan k``: for ``u =
    \frac{f(k+s) - f(k)}{1 + f(k) f(k+s)}`` with a polynomial ``f``."""
    t, k, lower = op.expr, op.var, whole_number(op.lower)
    if not (isinstance(t, Apply) and t.fn == "arctan") or lower is None:
        return
    u = tidy(t.args[0])
    whole = u if isinstance(u, Frac) else closed_form(u)
    if not isinstance(whole, Frac):
        return
    n, d = as_poly(whole.num, k), as_poly(whole.den, k)
    if not n or not d or poly.degree(d) != 2 * (poly.degree(n) + 1):
        return
    if poly.value(d, Fraction(lower)) <= 0 or poly.count_real_roots(d, Fraction(lower), None):
        return  # 1 + f(k) f(k+s) has to be positive
    for s in range(1, MAX_STEP + 1):
        f = _antidifference_of_angle(n, d, s)
        if f is None:
            continue
        low = poly_expr(f, k)
        high = tidy(expand(substitute(low, {k: add(k, num(Fraction(s)))})))
        after = add(Apply("arctan", (high,)), Neg(Apply("arctan", (tidy(low),))))
        yield Rewriting(after, "sum.arctangents", "sum-arctangents", {"identity": Eq(t, after)})
        return


def _antidifference_of_angle(n: poly.Poly, d: poly.Poly, s: int) -> poly.Poly | None:
    """``f`` with ``f(k+s) - f(k) = \\lambda n`` and ``1 + f(k) f(k+s) =
    \\lambda d``."""
    m = poly.degree(n) + 1
    scale = d[-1] * (s * m) ** 2 / n[-1] ** 2
    if scale <= 0:
        return None
    base = _antidifference(poly.scale(n, scale), s)
    # b(b + g) = \lambda d(0) - 1 for the constant b of f, g = f(s) - f(0)
    g = poly.value(base, Fraction(s))
    c = scale * poly.value(d, Fraction(0)) - 1
    root = _square_root(g * g + 4 * c)
    if root is None:
        return None
    for b in dict.fromkeys(((-g + root) / 2, (-g - root) / 2)):
        f = poly.add(base, (b,))
        if poly.add((Fraction(1),), poly.mul(f, _shifted(f, s))) == poly.scale(d, scale):
            return f
    return None


def _shifted(p: poly.Poly, s: int) -> poly.Poly:
    out: poly.Poly = ()
    for c in reversed(p):
        out = poly.add(poly.mul(out, (Fraction(s), Fraction(1))), (c,))
    return poly.trim(list(out))


def _antidifference(p: poly.Poly, s: int) -> poly.Poly:
    """``f`` with ``f(k+s) - f(k) = p(k)`` and ``f(0) = 0``."""
    out = [Fraction(0)] * (len(p) + 1)
    rest = p
    while rest:
        m = poly.degree(rest) + 1
        c = rest[-1] / (s * m)
        term = (*([Fraction(0)] * m), c)
        out[m] = c
        rest = poly.trim(list(poly.sub(rest, poly.sub(_shifted(term, s), term))))
    return poly.trim(out)


def _square_root(v: Fraction) -> Fraction | None:
    if v < 0:
        return None
    top, low = isqrt(v.numerator), isqrt(v.denominator)
    return Fraction(top, low) if Fraction(top * top, low * low) == v else None


def trigonometric(op: Sum) -> Iterator[Rewriting]:
    """The ways of this module to write the term as a difference."""
    yield from waves(op.expr, op.var)
    yield from neighbouring_angles(op.expr, op.var)
    yield from doubled_angles(op.expr, op.var)
    yield from arctangents(op)


__all__ = ["as_waves", "trigonometric", "waves"]
