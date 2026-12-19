r"""Improper integrals (docs/06 §2.2): an infinite bound, or an integrand that
is not defined at a bound or at a point inside the interval.

Such an integral is *defined* as a limit of ordinary definite integrals,
and the steps follow the definition:

.. math::

   \int_1^{\infty} \frac{dx}{x^2} = \lim_{t\to\infty} \int_1^t \frac{dx}{x^2}
   = \lim_{t\to\infty} \left[-\frac{1}{x}\right]_1^t
   = \lim_{t\to\infty} \left(1 - \frac{1}{t}\right) = 1 - 0 = 1.

1. **Where the integral is improper.** Every place where the integrand can
   stop being defined gives a danger function with a required sign (as for
   the continuity certificate of :mod:`.definite`). Their zeros on the
   interval are located **exactly** (:mod:`.zeros`: polynomials, ``\sin``
   and ``\cos`` of linear arguments on a bounded interval, products,
   roots, …), all of them or the method does not apply. Between two
   consecutive zeros every danger function keeps its sign (it is
   continuous there and has no zero), so its sign at one point decides
   whether the integrand is defined, real and continuous on that whole
   open piece. The integral is improper at an infinite bound and at each
   zero of a denominator or of the argument of a logarithm (the integrand
   is not defined there); a zero of a radicand alone is harmless
   (``\sqrt{1 - x^2}`` at ``x = 1``).
2. **Parts.** The integral is split at the points inside the interval
   where it is improper, and a part that is improper at both ends is split
   once more at a simple point (``0``, an integer, or the midpoint), so
   that every part is improper at one end only (``int.improper_split``;
   additivity of the integral). The whole integral converges exactly when
   every part does.
3. **One part.** ``\int_a^{\infty} f\,dx = \lim_{t\to\infty} \int_a^t f\,dx``
   (``int.improper_infinite``), or ``\int_a^b f\,dx = \lim_{t\to b^-}
   \int_a^t f\,dx`` when ``f`` is not defined at ``b``
   (``int.improper_endpoint``; likewise at the lower bound, from above).
   On ``[a, t]`` the integral is proper: an antiderivative ``F`` that is
   continuous on the part except at its improper end gives ``F(t) - F(a)``
   (``int.ftc``, the same certificate for ``F``), which is worked out and
   handed to the limit solver (:mod:`incal.solvers.limit`). If the limit
   solver cannot find the limit, no steps are given (the pipeline falls
   back to the oracle's answer).
4. **Divergence.** An infinite limit means that the integral diverges
   (``int.improper_diverges``); its value is written ``∞`` or ``-∞``, as
   the oracles write it. When parts diverge with opposite signs the
   integral has no value at all (``int.improper_no_value``), written
   :data:`DIVERGES`.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, replace
from itertools import pairwise
from math import ceil, floor

import mpmath

from incal.algebra.terms import normalize
from incal.algebra.values import evaluate
from incal.core.rules import Context
from incal.core.search import best
from incal.core.steps import Derivation, Level, Msg, Param, Step, StepKind
from incal.ir.build import add, num, sub
from incal.ir.nodes import (
    Apply,
    Bounds,
    Const,
    ConstKind,
    Eq,
    Expr,
    Frac,
    Int,
    Integral,
    Limit,
    Meta,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
    Tuple,
)
from incal.ir.subst import substitute
from incal.solvers.integral.common import (
    FULL,
    as_poly,
    bracketed,
    depends,
    fresh_symbol,
    goal_step,
    has_integral,
    rational,
    rewrite_step,
    subproblem,
)
from incal.solvers.integral.definite import Sign, dangers
from incal.solvers.integral.zeros import DIGITS, compare, number, poly_zeros, sign_at, zeros
from incal.solvers.limit import solve_limit
from incal.verify.evaluate import mp_value
from incal.verify.limits import infinity_sign

Antiderivative = Callable[[Integral], Derivation]

INF = Const(ConstKind.INF)
NEG_INF = Const(ConstKind.NEG_INF)
BARE = Meta(hints=("bare",))
DIVERGES = Const(ConstKind.UNDEFINED, Meta(hints=("divergent",)))
"""The value of an integral whose parts diverge to ``∞`` and to ``-∞``
(printed "diverges")."""


@dataclass(frozen=True)
class _Part:
    """A part of the interval between two points where the integral is
    improper (or the bounds)."""

    lower: Expr
    upper: Expr
    open_lower: bool
    """The integral is improper at the lower end."""
    open_upper: bool


@dataclass(frozen=True)
class _Cut:
    """A zero of a danger function on the interval."""

    point: Expr
    value: mpmath.mpf
    singular: bool
    """The integrand is not defined there."""


def solve_improper(
    goal: Integral, ctx: Context, antiderivative: Antiderivative
) -> Derivation | None:
    """Steps for an improper integral (see the module docstring), or ``None``
    when the integral is not improper or the method does not apply."""
    assert goal.lower is not None and goal.upper is not None
    f, x, a, b = goal.expr, goal.var, goal.lower, goal.upper
    if {*f.free_symbols(), *a.free_symbols(), *b.free_symbols()} - {x}:
        return None
    parts = _parts(f, x, a, b)
    if parts is None or not any(p.open_lower or p.open_upper for p in parts):
        return None
    indefinite = antiderivative(Integral(f, x))
    big_f = indefinite.result
    if has_integral(big_f) or not _antiderivative_fits(big_f, x, parts):
        return None
    pieces = [half for part in parts for half in _one_end_each(part)]
    solved: list[Derivation] = []
    for piece in pieces:
        d = _solve_piece(f, x, piece, big_f=big_f, indefinite=indefinite, ctx=ctx)
        if d is None:
            return None
        solved.append(d)
    if len(solved) == 1:
        return solved[0]
    return _combine(goal, parts, pieces, solved, ctx)


# -- where the integral is improper ----------------------------------------------------------
def _parts(f: Expr, x: Sym, a: Expr, b: Expr) -> list[_Part] | None:
    """The parts of ``[a, b]`` between the points where the integral is
    improper, each with its improper ends; ``None`` when the integrand is
    not shown to be defined and continuous inside every part."""
    if _order(a, b) != -1:
        return None
    found = dangers(f, x)
    if found is None:
        return None
    cuts = _cuts(found, x, a, b)
    if cuts is None:
        return None
    ends = [a, *(c.point for c in cuts if _inside(c.point, a, b)), b]
    for p, q in pairwise(ends):
        m = _sample(p, q)
        if m is None or not _holds(found, x, m) or not _real_at(f, x, m):
            return None
    singular = [c for c in cuts if c.singular]
    points = [a, *(c.point for c in singular if _inside(c.point, a, b)), b]
    out: list[_Part] = []
    for p, q in pairwise(points):
        out.append(_Part(p, q, _improper_at(p, singular), _improper_at(q, singular)))
    return out


def _improper_at(p: Expr, singular: list[_Cut]) -> bool:
    return bool(infinity_sign(p)) or any(compare(c.point, p) == 0 for c in singular)


def _cuts(found: list[tuple[Expr, Sign]], x: Sym, a: Expr, b: Expr) -> list[_Cut] | None:
    """The zeros of the danger functions on the closed interval, in order,
    each once (singular if it is a zero of one that must not vanish)."""
    bounded = not (infinity_sign(a) or infinity_sign(b))
    lo, hi = _number(a), _number(b)
    if lo is None or hi is None:
        return None
    cuts: list[_Cut] = []
    for g, sign in found:
        candidates = _zeros(g, x, lo, hi, bounded=bounded)
        if candidates is None:
            return None
        for z in candidates:
            where = _position(z, a, b)
            if where is None:
                return None
            if where < 0:
                continue
            v = number(z)
            if v is None:
                return None
            cuts.append(_Cut(z, v, sign != "nonnegative"))
    cuts.sort(key=lambda c: c.value)
    merged: list[_Cut] = []
    for c in cuts:
        if merged:
            same = compare(c.point, merged[-1].point)
            if same is None:
                return None
            if same == 0:
                last = merged[-1]
                merged[-1] = replace(last, singular=last.singular or c.singular)
                continue
        merged.append(c)
    return merged


_ODD_ZERO_AT_ZERO = frozenset(
    {"abs", "sinh", "tanh", "arctan", "arsinh", "erf", "erfi", "Si", "Shi"}
)
"""Functions that vanish exactly where their argument does."""


def _zeros(g: Expr, x: Sym, lo: mpmath.mpf, hi: mpmath.mpf, *, bounded: bool) -> list[Expr] | None:
    """All real zeros of ``g`` (with repeats), or ``None`` when they cannot
    all be located exactly. A root or a fractional power vanishes where its
    radicand does (where the radicand is negative, another danger function
    rejects the interval)."""
    if not depends(g, x):
        v = number(g)
        return [] if v is not None and v != 0 else None
    p = as_poly(g, x)
    if p is not None:
        return poly_zeros(p)
    if isinstance(g, Neg):
        return _zeros(g.arg, x, lo, hi, bounded=bounded)
    if isinstance(g, Mul):
        out: list[Expr] = []
        for part in g.factors:
            found = _zeros(part, x, lo, hi, bounded=bounded)
            if found is None:
                return None
            out.extend(found)
        return out
    if isinstance(g, Frac):
        return _zeros(g.num, x, lo, hi, bounded=bounded)
    if isinstance(g, Root):
        return _zeros(g.radicand, x, lo, hi, bounded=bounded)
    if isinstance(g, Pow):
        if depends(g.exp, x):
            base = number(g.base) if not depends(g.base, x) else None
            return [] if base is not None and base > 0 else None
        k = rational(g.exp)
        if k is None:
            return None
        return _zeros(g.base, x, lo, hi, bounded=bounded) if k > 0 else []
    if isinstance(g, Apply) and len(g.args) == 1:
        u = g.args[0]
        if g.fn == "exp":
            return []
        if g.fn in _ODD_ZERO_AT_ZERO:
            return _zeros(u, x, lo, hi, bounded=bounded)
        if g.fn in ("sin", "cos", "ln") and (bounded or g.fn == "ln"):
            return zeros(g, x, lo, hi)
    return None


def _holds(found: list[tuple[Expr, Sign]], x: Sym, m: mpmath.mpf) -> bool:
    """Every danger function has its required sign at ``x = m`` (inside a
    piece where none of them is zero, so on the whole piece)."""
    for g, sign in found:
        s = sign_at(g, x, m)
        if s is None or (sign != "nonzero" and s < 0):
            return False
    return True


def _real_at(e: Expr, x: Sym, m: mpmath.mpf) -> bool:
    with mpmath.workdps(DIGITS):
        v = mp_value(e, {x: m})
        if v is None or not mpmath.isfinite(v):
            return False
        return bool(abs(mpmath.im(v)) <= mpmath.mpf(10) ** (5 - DIGITS) * max(1, abs(v)))


def _antiderivative_fits(big_f: Expr, x: Sym, parts: list[_Part]) -> bool:
    """``F`` is defined, real and continuous on every part except at its
    improper ends: the fundamental theorem applies on ``[a, t]``."""
    found = dangers(big_f, x)
    if found is None:
        return False
    a, b = parts[0].lower, parts[-1].upper
    cuts = _cuts(found, x, a, b)
    if cuts is None:
        return False
    for c in cuts:
        for part in parts:
            above, below = _order(c.point, part.lower), _order(c.point, part.upper)
            if above is None or below is None or (above > 0 and below < 0):
                return False  # strictly inside a part: F may jump there
            if c.singular and (
                (above == 0 and not part.open_lower) or (below == 0 and not part.open_upper)
            ):
                return False  # F is not defined at an end where f is
    for part in parts:
        m = _sample(part.lower, part.upper)
        if m is None or not _holds(found, x, m) or not _real_at(big_f, x, m):
            return False
    return True


# -- points ----------------------------------------------------------------------------------------
def _number(e: Expr) -> mpmath.mpf | None:
    sign = infinity_sign(e)
    if sign:
        return sign * mpmath.inf
    return number(e)


def _order(p: Expr, q: Expr) -> int | None:
    """``-1``, ``0``, ``1`` as ``p < q``, ``p = q``, ``p > q`` (``±∞`` allowed)."""
    sp, sq = infinity_sign(p), infinity_sign(q)
    if sp or sq:
        return 0 if sp == sq else (1 if sp > sq else -1)
    return compare(p, q)


def _position(z: Expr, a: Expr, b: Expr) -> int | None:
    """``-1`` outside ``[a, b]``, ``0`` at an end, ``1`` strictly inside;
    ``None`` when this cannot be told."""
    above, below = _order(z, a), _order(z, b)
    if above is None or below is None:
        return None
    if above == 0 or below == 0:
        return 0
    return 1 if above > 0 and below < 0 else -1


def _inside(z: Expr, a: Expr, b: Expr) -> bool:
    return _position(z, a, b) == 1


def _sample(p: Expr, q: Expr) -> mpmath.mpf | None:
    """A point strictly between ``p`` and ``q`` (``±∞`` allowed)."""
    lo, hi = _number(p), _number(q)
    if lo is None or hi is None:
        return None
    with mpmath.workdps(DIGITS):
        if mpmath.isinf(lo) and mpmath.isinf(hi):
            return mpmath.mpf(0)
        if mpmath.isinf(lo):
            return hi - 1
        if mpmath.isinf(hi):
            return lo + 1
        return (lo + hi) / 2


def _one_end_each(part: _Part) -> list[_Part]:
    """A part improper at both ends, split at a simple point inside."""
    if not (part.open_lower and part.open_upper):
        return [part]
    c = _simple_point(part.lower, part.upper)
    return [replace(part, upper=c, open_upper=False), replace(part, lower=c, open_lower=False)]


def _simple_point(p: Expr, q: Expr) -> Expr:
    """``0`` if it lies strictly between ``p`` and ``q``, else the integer
    next to the finite end (towards the other one), else the midpoint."""
    if _inside(Int(0), p, q):
        return Int(0)
    lo, hi = _number(p), _number(q)
    assert lo is not None and hi is not None
    if mpmath.isinf(hi):
        return Int(floor(lo) + 1)
    if mpmath.isinf(lo):
        return Int(ceil(hi) - 1)
    rp, rq = rational(p), rational(q)
    if rp is not None and rq is not None:
        return num((rp + rq) / 2)
    return normalize(Frac(add(p, q), Int(2)), FULL)


# -- one part ----------------------------------------------------------------------------------
def _solve_piece(
    f: Expr, x: Sym, piece: _Part, *, big_f: Expr, indefinite: Derivation, ctx: Context
) -> Derivation | None:
    """``\\int`` over a part improper at one end: the definition, the
    fundamental theorem on ``[a, t]``, the values, the limit."""
    start = Integral(f, x, piece.lower, piece.upper)
    if not (piece.open_lower or piece.open_upper):
        return None  # cannot happen: every piece is improper at one end
    t = fresh_symbol(Tuple((start, big_f)), ("t", "s", "b", "c"))
    if piece.open_upper:
        end, side, inner = piece.upper, "-", Integral(f, x, piece.lower, t)
    else:
        end, side, inner = piece.lower, "+", Integral(f, x, t, piece.upper)
    infinite = bool(infinity_sign(end))
    limit = Limit(inner, t, end, None if infinite else side)
    params: dict[str, Param] = {"x": x, "t": t, "point": end}
    definition = rewrite_step(
        "int.improper_infinite" if infinite else "int.improper_endpoint",
        "int-improper-infinite" if infinite else "int-improper-endpoint",
        start,
        limit,
        params,
        cost=0.5,
    )
    assert inner.lower is not None and inner.upper is not None
    bounds = Bounds(big_f, x, inner.lower, inner.upper)
    ftc = goal_step(
        "int.ftc",
        "int-ftc",
        inner,
        bounds,
        (subproblem(Integral(f, x), indefinite),),
        {"F": big_f, "a": inner.lower, "b": inner.upper, "x": x},
        cost=1.0 + indefinite.cost,
    )
    values = sub(
        bracketed(substitute(big_f, {x: inner.upper})),
        bracketed(substitute(big_f, {x: inner.lower})),
    )
    put_in = rewrite_step(
        "int.evaluate_bounds",
        "int-evaluate-bounds",
        bounds,
        values,
        {"a": inner.lower, "b": inner.upper, "x": x},
        cost=0.3,
        level=Level.MINOR,
    )
    steps: list[Step] = [definition, ftc.lifted(limit, (0,))]
    current = replace(limit, expr=bounds)
    steps.append(put_in.lifted(current, (0,)))
    current = replace(limit, expr=values)
    worked = best(evaluate, values, ctx)
    if worked is not None and worked.steps:
        steps.extend(s.lifted(current, (0,)) for s in worked.steps)
        current = replace(limit, expr=worked.result)
    found = solve_limit(current, ctx)
    if found is None:
        return None
    steps.extend(found.steps)
    result = found.result
    sign = infinity_sign(result)
    if sign:
        steps.append(_diverges(result))
    cost = sum(s.cost for s in steps)
    return Derivation(start, result, tuple(steps), cost)


def _diverges(value: Expr) -> Step:
    return Step(
        rule_id="int.improper_diverges",
        kind=StepKind.INFO,
        level=Level.MAJOR,
        title=Msg.of("int-improper-diverges.title"),
        explanation=Msg.of("int-improper-diverges", {"value": value}),
        before=value,
        after=value,
    )


# -- several parts -----------------------------------------------------------------------------
def _combine(
    goal: Integral,
    parts: list[_Part],
    pieces: list[_Part],
    solved: list[Derivation],
    ctx: Context,
) -> Derivation:
    """``\\int_a^b = \\int_a^{c_1} + … + \\int_{c_k}^b``, each part solved as a
    sub-problem, then the values combined."""
    x = goal.var
    whole = add(*(d.start for d in solved))
    improper: list[Expr] = []
    for part in parts:
        for end, open_end in ((part.lower, part.open_lower), (part.upper, part.open_upper)):
            if open_end:
                shown = end if infinity_sign(end) else Eq(x, end)
                if shown not in improper:
                    improper.append(shown)
    split = rewrite_step(
        "int.improper_split",
        "int-improper-split",
        goal,
        whole,
        {
            "improper": _listed(improper),
            "points": _listed([Eq(x, p.lower) for p in pieces[1:]]),
            "x": x,
        },
        cost=0.5,
    )
    steps: list[Step] = [split]
    current = whole
    for i, d in enumerate(solved):
        assert isinstance(d.start, Integral)
        part_step = replace(subproblem(d.start, d), level=Level.MAJOR)
        steps.append(part_step.lifted(current, (i,)))
        current = current.replace_at((i,), d.result)
    cost = sum(s.cost for s in steps)
    done = Derivation(goal, current, tuple(steps), cost)
    diverging = divergent_sum(current, [d.result for d in solved])
    if diverging is not None:
        return done.then(diverging)
    total = best(evaluate, current, ctx)
    if total is None or not total.steps:
        return done
    inner = total.steps
    if len(inner) == 1 and inner[0].kind is StepKind.GROUP:
        inner = inner[0].children
    adding = Step(
        rule_id="int.add_parts",
        kind=StepKind.GROUP,
        level=Level.MAJOR,
        title=Msg.of("int-add-parts.title"),
        explanation=Msg.of("int-add-parts"),
        before=total.start,
        after=total.result,
        children=inner,
        cost=total.cost,
    )
    return done.then(Derivation(total.start, total.result, (adding,), total.cost))


def divergent_sum(total: Expr, values: list[Expr]) -> Derivation | None:
    """``total``, the sum of the values of the parts of an integral, when
    at least one part diverges: then the integral diverges, to ``±∞`` when
    no part diverges the other way, else it has no value. ``None`` when
    every part converges."""
    if any(isinstance(v, Const) and v.kind is ConstKind.UNDEFINED for v in values):
        step = rewrite_step(
            "int.improper_no_value",
            "int-improper-part-no-value",
            total,
            DIVERGES,
            {},
            cost=0.2,
        )
        return Derivation(total, DIVERGES, (step,), step.cost)
    signs = {infinity_sign(v) for v in values} - {0}
    if not signs:
        return None
    if len(signs) == 1:
        (sign,) = signs
        value: Expr = INF if sign > 0 else NEG_INF
        step = rewrite_step(
            "int.improper_parts_diverge",
            "int-improper-parts-diverge",
            total,
            value,
            {"value": value},
            cost=0.2,
        )
    else:
        value = DIVERGES
        step = rewrite_step(
            "int.improper_no_value",
            "int-improper-no-value",
            total,
            value,
            {"plus": INF, "minus": NEG_INF},
            cost=0.2,
        )
    return Derivation(total, value, (step,), step.cost)


def _listed(items: list[Expr]) -> Expr:
    return items[0] if len(items) == 1 else Tuple(tuple(items), BARE)


def is_divergent(e: Expr) -> bool:
    """``∞``, ``-∞`` or :data:`DIVERGES`: the value of a divergent integral."""
    return bool(infinity_sign(e)) or (isinstance(e, Const) and e.kind is ConstKind.UNDEFINED)


__all__ = ["DIVERGES", "divergent_sum", "is_divergent", "solve_improper"]
