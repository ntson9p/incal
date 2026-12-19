"""Definite integrals (docs/06 §2.2).

``\\int_a^b f\\,dx = \\left[ F \\right]_a^b = F(b) - F(a)`` holds when ``F`` is an
antiderivative of ``f`` that is continuous on ``[a, b]``. The naive formula is
wrong otherwise: ``\\int_{-1}^{1}\\frac{dx}{x^2}`` diverges (it would give
``-2``), and an antiderivative with a jump gives a wrong value. So before the
formula is used, :func:`continuous_on` certifies that ``f`` and ``F`` are
defined, real and continuous on the whole closed interval; when it cannot,
no steps are given here (the pipeline falls back to the oracle's answer;
improper integrals get their limit steps with the limit solver, Phase 3).

The certificate is conservative. Every place where an expression can stop
being defined (a denominator, the argument of a logarithm, the radicand of
an even root, the argument of ``\\tan``, …) gives a *danger function* with a
required sign. Polynomial danger functions have their real roots located;
the others are sampled on a fine grid, and a sign change or a value near
zero rejects the interval. Rejecting loses steps, never correctness; the
answer is also compared with numerical quadrature (``mpmath.quad``).

Shortcut: an odd integrand on a symmetric interval integrates to 0.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from itertools import pairwise
from typing import Literal

import mpmath

from incal.algebra.terms import normalize
from incal.algebra.values import evaluate
from incal.core.rules import Context
from incal.core.search import best
from incal.core.steps import Derivation, Level
from incal.ir.build import add, sub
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
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.ir.subst import substitute
from incal.solvers.integral.common import (
    FULL,
    as_poly,
    bracketed,
    depends,
    goal_step,
    has_integral,
    rational,
    rewrite_step,
    subproblem,
    tidy,
)
from incal.verify.evaluate import mp_value

Sign = Literal["nonzero", "positive", "nonnegative"]
"""What a danger function must be on the interval."""

GRID = 400
"""Sample points (plus the bounds) for danger functions that are not
polynomials."""
NEAR_ZERO = mpmath.mpf(10) ** -6
"""A danger function this close to zero (relative to its size on the
interval) rejects the interval: it may touch zero between samples."""
DIGITS = 30


@dataclass(frozen=True)
class _Danger:
    g: Expr
    sign: Sign


def solve_definite(
    goal: Integral, ctx: Context, antiderivative: Callable[[Integral], Derivation]
) -> Derivation:
    """Steps for ``goal``, or the identity derivation when the fundamental
    theorem of calculus cannot be applied safely."""
    assert goal.lower is not None and goal.upper is not None
    f, x, a, b = goal.expr, goal.var, goal.lower, goal.upper
    if _infinite(a) or _infinite(b):
        return Derivation.identity(goal)
    odd = _odd_symmetry(goal)
    if odd is not None:
        return odd
    indefinite = antiderivative(Integral(f, x))
    big_f = indefinite.result
    if has_integral(big_f) or not continuous_on((f, big_f), x, a, b):
        return Derivation.identity(goal)
    bounds = Bounds(big_f, x, a, b)
    ftc = goal_step(
        "int.ftc",
        "int-ftc",
        goal,
        bounds,
        (subproblem(Integral(f, x), indefinite),),
        {"F": big_f, "a": a, "b": b, "x": x},
        cost=1.0 + indefinite.cost,
    )
    values = sub(bracketed(substitute(big_f, {x: b})), bracketed(substitute(big_f, {x: a})))
    put_in = rewrite_step(
        "int.evaluate_bounds",
        "int-evaluate-bounds",
        bounds,
        values,
        {"a": a, "b": b, "x": x},
        cost=0.3,
        level=Level.MINOR,
    )
    d = Derivation(goal, values, (ftc, put_in), ftc.cost + put_in.cost)
    worked = best(evaluate, values, ctx)
    return d.then(worked) if worked is not None and worked.steps else d


def _infinite(e: Expr) -> bool:
    return any(
        isinstance(n, Const) and n.kind in (ConstKind.INF, ConstKind.NEG_INF) for _, n in e.walk()
    )


# -- symmetry ----------------------------------------------------------------------------------
def _odd_symmetry(goal: Integral) -> Derivation | None:
    """``\\int_{-c}^{c} f\\,dx = 0`` for an odd ``f`` that is continuous on
    ``[-c, c]``."""
    assert goal.lower is not None and goal.upper is not None
    f, x, a, b = goal.expr, goal.var, goal.lower, goal.upper
    if not depends(f, x) or rational(normalize(add(a, b), FULL)) != 0:
        return None
    mirrored = substitute(f, {x: Neg(x)})
    if rational(normalize(add(mirrored, f), FULL)) != 0:
        return None
    if not continuous_on((f,), x, a, b):
        return None
    step = rewrite_step(
        "int.odd_symmetry",
        "int-odd-symmetry",
        goal,
        Int(0),
        {"formula": Eq(mirrored, tidy(Neg(f))), "x": x},
        cost=0.5,
    )
    return Derivation(goal, Int(0), (step,), step.cost)


# -- continuity ----------------------------------------------------------------------------------
def continuous_on(exprs: tuple[Expr, ...], x: Sym, a: Expr, b: Expr) -> bool:
    """True when every expression is defined, real and continuous on the
    closed interval between ``a`` and ``b`` (conservative: ``False`` when
    this cannot be shown)."""
    dangers: list[_Danger] = []
    for e in exprs:
        found = _dangers(e, x)
        if found is None:
            return False
        dangers.extend(found)
    others = {s for e in (*exprs, a, b) for s in e.free_symbols()} - {x}
    if others:
        # Parameters: only expressions defined for every real x are accepted.
        return not dangers
    with mpmath.workdps(DIGITS):
        lo, hi = _real(a), _real(b)
        if lo is None or hi is None:
            return False
        if lo > hi:
            lo, hi = hi, lo
        grid = [lo + (hi - lo) * mpmath.mpf(i) / GRID for i in range(GRID + 1)]
        for e in exprs:
            if any(_real(e, {x: t}) is None for t in grid):
                return False
        return all(_safe(d, x, lo, hi, grid) for d in dangers)


def _real(e: Expr, env: dict[Sym, object] | None = None) -> mpmath.mpf | None:
    v = mp_value(e, env or {})
    if v is None or not mpmath.isfinite(v):
        return None
    if mpmath.im(v) != 0 and abs(mpmath.im(v)) > mpmath.mpf(10) ** (5 - DIGITS) * max(1, abs(v)):
        return None
    return mpmath.re(v)


_POLES = {"tan": "cos", "sec": "cos", "cot": "sin", "csc": "sin", "coth": "sinh", "csch": "sinh"}
_SMOOTH = frozenset(
    {"sin", "cos", "exp", "arctan", "arccot", "sinh", "cosh", "tanh", "sech", "arsinh", "abs"}
)


def _dangers(e: Expr, x: Sym) -> list[_Danger] | None:
    """The danger functions of ``e``, or ``None`` for an expression this
    check does not understand."""
    out: list[_Danger] = []
    for _, n in e.walk():
        if not depends(n, x):
            continue
        if isinstance(n, Frac):
            if depends(n.den, x):
                out.append(_Danger(n.den, "nonzero"))
        elif isinstance(n, Pow):
            if depends(n.exp, x):
                if not (isinstance(n.base, Const) and n.base.kind is ConstKind.E):
                    return None
                continue
            k = rational(n.exp)
            if k is None:
                return None
            if k < 0:
                out.append(_Danger(n.base, "nonzero"))
            if k.denominator % 2 == 0:
                out.append(_Danger(n.base, "nonnegative"))
        elif isinstance(n, Root):
            k = rational(n.index)
            if k is None or k.denominator != 1:
                return None
            if k % 2 == 0:
                out.append(_Danger(n.radicand, "nonnegative"))
        elif isinstance(n, Apply):
            found = _function_danger(n)
            if found is None:
                return None
            out.extend(found)
    return out


def _function_danger(n: Apply) -> list[_Danger] | None:
    if n.fn in _SMOOTH:
        return []
    if n.fn == "log":
        return [_Danger(n.args[1], "positive")]
    if len(n.args) != 1:
        return None
    u = n.args[0]
    one = Int(1)
    if n.fn == "ln":
        if isinstance(u, Apply) and u.fn == "abs":
            return [_Danger(u.args[0], "nonzero")]
        return [_Danger(u, "positive")]
    if n.fn in _POLES:
        return [_Danger(Apply(_POLES[n.fn], (u,)), "nonzero")]
    if n.fn in ("arcsin", "arccos"):
        return [_Danger(sub(one, Pow(u, Int(2))), "nonnegative")]
    if n.fn in ("arcsec", "arccsc"):
        return [_Danger(sub(Pow(u, Int(2)), one), "nonnegative")]
    if n.fn == "arcosh":
        return [_Danger(sub(u, one), "nonnegative")]
    if n.fn in ("artanh", "arcoth"):
        gap = sub(one, Pow(u, Int(2)))
        return [_Danger(gap if n.fn == "artanh" else Neg(gap), "positive")]
    return None


def _safe(d: _Danger, x: Sym, lo: mpmath.mpf, hi: mpmath.mpf, grid: list[mpmath.mpf]) -> bool:
    values = [_real(d.g, {x: t}) for t in grid]
    if any(v is None for v in values):
        return False
    vs: list[mpmath.mpf] = [v for v in values if v is not None]
    if d.sign != "nonnegative" and _root_inside(d.g, x, lo, hi):
        return False
    scale = max(abs(v) for v in vs)
    if scale == 0:
        return d.sign == "nonnegative"
    if d.sign == "nonnegative":
        # Zero is allowed (\sqrt{1 - x^2} at x = ±1); a dip below is not.
        if any(v < 0 for v in vs):
            return False
        return _no_dip(vs, scale, allow_zero=True)
    if d.sign == "positive" and any(v <= 0 for v in vs):
        return False
    if any(v == 0 for v in vs) or any(p * q < 0 for p, q in pairwise(vs)):
        return False
    return _no_dip(vs, scale, allow_zero=False)


def _no_dip(vs: list[mpmath.mpf], scale: mpmath.mpf, *, allow_zero: bool) -> bool:
    """No interior local minimum of ``|g|`` close to zero (where ``g`` might
    touch or cross zero between two samples)."""
    for i in range(1, len(vs) - 1):
        m = abs(vs[i])
        dip = m <= abs(vs[i - 1]) and m <= abs(vs[i + 1]) and m < NEAR_ZERO * scale
        if dip and not (allow_zero and m == 0):
            return False
    return True


def _root_inside(g: Expr, x: Sym, lo: mpmath.mpf, hi: mpmath.mpf) -> bool:
    """A real root of a polynomial ``g`` in ``[lo, hi]`` (exactly located)."""
    p = as_poly(g, x)
    if p is None or len(p) < 2:
        return False
    coefficients = [mpmath.mpf(c.numerator) / c.denominator for c in reversed(p)]
    try:
        roots = mpmath.polyroots(coefficients, maxsteps=200, extraprec=60)
    except mpmath.libmp.libhyper.NoConvergence:
        return True  # cannot tell: reject
    tolerance = mpmath.mpf(10) ** (10 - DIGITS)
    for r in roots:
        if abs(mpmath.im(r)) <= tolerance * max(1, abs(r)):
            t = mpmath.re(r)
            if lo - tolerance <= t <= hi + tolerance:
                return True
    return False
