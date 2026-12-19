r"""Checks for steps about limits and improper integrals that evaluation at
sample points cannot decide on its own (docs/07 §1.1).

A limit has a value only where its numerical evaluation settles
(:mod:`incal.verify.evaluate`), and a divergent improper integral has none
at all. So a step such as ``\int_1^{\infty} \frac{dx}{x} = \lim_{t\to\infty}
\int_1^t \frac{dx}{x}`` cannot be checked by comparing values. When the
value comparison is inconclusive, :func:`structural_check` compares the
two sides node by node instead; they may differ only in places of these
kinds, and each place is checked on its own:

* **the same limit of two bodies** (same variable, point and side):
  ``\lim_{t\to p} A = \lim_{t\to p} B`` holds when ``A = B`` near ``p`` on
  the side of the approach. The bodies are compared like any other two
  expressions, with ``t`` replaced by a point of the approach: ``t =
  \frac{64}{s^2}`` for ``t \to \infty`` (so ``t \ge 4``), ``t = p \pm
  \frac{s^2}{64}`` for a one-sided limit at ``p`` and ``t = p +
  \frac{s}{16}`` for a two-sided one, ``s`` a fresh sample variable. This
  checks ``\lim \int_1^t f\,dx = \lim [F]_1^t`` by quadrature at those
  points;
* **the definition of an improper integral**: ``\int_a^b f\,dx`` and
  ``\lim_{t\to b^-} \int_a^t f\,dx`` (``t \to \infty`` for ``b = \infty``;
  likewise at the lower bound, from above). The integrand, the variable
  and the other bound must be the same, ``t`` must be new, and the inner
  integral must have a value (quadrature) at points of the approach: the
  integral is improper at that end only;
* **additivity over intervals**: ``\int_a^b f\,dx = \int_a^{c} f\,dx +
  \int_{c}^b f\,dx`` with ``a < c < b`` (several points allowed), which is
  how an integral with an interior singularity is defined;
* **no value**: a sum of numbers with both ``\infty`` and ``-\infty`` in it
  has no value, the same as ``\text{undefined}`` (two parts of a divergent
  integral that diverge with opposite signs).
"""

from __future__ import annotations

import random
from collections.abc import Callable
from fractions import Fraction
from itertools import pairwise

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.build import add, sub
from incal.ir.nodes import (
    Add,
    Const,
    ConstKind,
    Expr,
    Frac,
    Int,
    Integral,
    Limit,
    Neg,
    Pow,
    Sym,
)
from incal.ir.subst import substitute
from incal.verify.evaluate import Mpc, mp_value

Compare = Callable[[Expr, Expr], Verification]
"""Compares two expressions (the value check with the caller's options)."""

DEFINITION_SAMPLES = 4
"""Points of the approach where the inner integral of a definition must
have a value."""
MAX_DRAWS = 24
DIGITS = 30

_ORDER = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)


def structural_check(a: Expr, b: Expr, compare: Compare) -> Verification | None:
    """The check of ``a = b`` place by place (see the module docstring), or
    ``None`` when the two sides differ in some other way."""
    places: list[tuple[Expr, Expr]] = []
    if not _differences(a, b, places) or not places:
        return None
    results: list[Verification] = []
    for x, y in places:
        v = _check_place(x, y, compare)
        if v is None:
            return None
        if v.status is VStatus.FAILED:
            return v
        results.append(v)
    worst = min((r.status for r in results), key=_ORDER.index)
    method = "; ".join(dict.fromkeys(r.method for r in results))
    return Verification(worst, method)


def _differences(a: Expr, b: Expr, out: list[tuple[Expr, Expr]]) -> bool:
    """Collect the outermost places where ``a`` and ``b`` differ and that
    are of a known kind; ``False`` when some place is not."""
    if a == b:
        return True
    if _known_place(a, b):
        out.append((a, b))
        return True
    ka, kb = a.children(), b.children()
    if a.head() != b.head() or len(ka) != len(kb) or not ka:
        return False
    return all(_differences(x, y, out) for x, y in zip(ka, kb, strict=True))


def _known_place(a: Expr, b: Expr) -> bool:
    if isinstance(a, Limit) and isinstance(b, Limit):
        return _same_approach(a, b)
    if isinstance(a, Const) and a.kind is ConstKind.UNDEFINED:
        return True
    if isinstance(b, Const) and b.kind is ConstKind.UNDEFINED:
        return True
    return any(_is_definite(x) and isinstance(y, (Limit, Add)) for x, y in ((a, b), (b, a)))


def _check_place(a: Expr, b: Expr, compare: Compare) -> Verification | None:
    if isinstance(a, Limit) and isinstance(b, Limit):
        return _same_limit(a, b, compare)
    for x, y in ((a, b), (b, a)):
        if isinstance(y, Const) and y.kind is ConstKind.UNDEFINED:
            return _no_value(x)
        if isinstance(x, Integral) and isinstance(y, Limit):
            return _definition(x, y)
        if isinstance(x, Integral) and isinstance(y, Add):
            return _additivity(x, y)
    return None


# -- the same limit of two bodies -----------------------------------------------------------------
def _same_approach(a: Limit, b: Limit) -> bool:
    return a.var == b.var and a.side == b.side and _same_point(a.point, b.point)


def _same_limit(a: Limit, b: Limit, compare: Compare) -> Verification:
    s = _fresh(a, b)
    t = approach(a.point, a.side, s)
    body_a = substitute(a.expr, {a.var: t})
    body_b = substitute(b.expr, {b.var: t})
    v = compare(body_a, body_b)
    return Verification(v.status, f"the bodies agree near the limit point: {v.method}")


def approach(point: Expr, side: str | None, s: Sym) -> Expr:
    """A point of the approach to ``point`` for each value of ``s ≠ 0``
    (``|s| ≤ 4``): ``\\frac{64}{s^2} ≥ 4`` towards ``∞``, ``p ± \\frac{s^2}{64}``
    from one side, ``p + \\frac{s}{16}`` from both."""
    direction = infinity_sign(point)
    if direction:
        far = Frac(Int(64), Pow(s, Int(2)))
        return far if direction > 0 else Neg(far)
    if side is None:
        return add(point, Frac(s, Int(16)))
    near = Frac(Pow(s, Int(2)), Int(64))
    return add(point, near) if side == "+" else sub(point, near)


def _fresh(*exprs: Expr) -> Sym:
    used = {x.name for e in exprs for x in e.free_symbols()}
    name = "s(lim)"
    while name in used:
        name += "'"
    return Sym(name)


# -- definitions of improper integrals ---------------------------------------------------------
def _is_definite(e: Expr) -> bool:
    return isinstance(e, Integral) and e.lower is not None and e.upper is not None


def _definition(i: Integral, lim: Limit) -> Verification | None:
    """``i`` is improper at one end and ``lim`` is its definition there."""
    j, t = lim.expr, lim.var
    if not (_is_definite(i) and isinstance(j, Integral) and _is_definite(j)):
        return None
    assert i.lower is not None and i.upper is not None
    assert j.lower is not None and j.upper is not None
    if j.expr != i.expr or j.var != i.var or t == i.var or i.contains(t):
        return None
    if j.upper == t and j.lower == i.lower:
        end, other, upper = i.upper, i.lower, True
    elif j.lower == t and j.upper == i.upper:
        end, other, upper = i.lower, i.upper, False
    else:
        return None
    if not _same_point(lim.point, end):
        return None
    if infinity_sign(end):
        if lim.side is not None:
            return None
    else:
        order = _order(other, end)
        if order is None:
            return None
        # from inside the interval: from below at its right end
        if lim.side != ("-" if order < 0 else "+"):
            return None
    found = _values_on_approach(j, lim)
    if found < DEFINITION_SAMPLES:
        return Verification(
            VStatus.UNKNOWN, f"the inner integral has a value at {found} points of the approach"
        )
    which = "upper" if upper else "lower"
    return Verification(
        VStatus.PASSED,
        f"definition of the improper integral at its {which} bound; "
        f"the inner integral has a value at {found} points of the approach",
    )


def _values_on_approach(j: Integral, lim: Limit) -> int:
    """At how many seeded points of the approach the inner integral ``j``
    has a value."""
    s = _fresh(j, lim)
    t = approach(lim.point, lim.side, s)
    inner = substitute(j, {lim.var: t})
    rng = random.Random(1 + sum(ord(c) for c in repr(lim.point)))
    found = 0
    with mpmath.workdps(DIGITS):
        for _ in range(MAX_DRAWS):
            q = rng.randint(2, 9)
            value = Fraction(rng.randint(1, 4 * q), q)
            env = {s: mpmath.mpf(value.numerator) / value.denominator}
            v = mp_value(inner, env)
            if v is not None and mpmath.isfinite(v):
                found += 1
                if found == DEFINITION_SAMPLES:
                    break
    return found


# -- additivity --------------------------------------------------------------------------------
def _additivity(i: Integral, total: Add) -> Verification | None:
    """``i = \\int_a^{c_1} + … + \\int_{c_k}^b`` of the same integrand, with
    the points in order strictly between ``a`` and ``b``."""
    if not _is_definite(i):
        return None
    assert i.lower is not None and i.upper is not None
    parts = total.terms
    if not all(
        isinstance(p, Integral) and _is_definite(p) and p.expr == i.expr and p.var == i.var
        for p in parts
    ):
        return None
    points: list[Expr] = [i.lower]
    for p in parts:
        assert isinstance(p, Integral) and p.lower is not None and p.upper is not None
        if not _same_point(p.lower, points[-1]):
            return None
        points.append(p.upper)
    if not _same_point(points[-1], i.upper):
        return None
    orders = [_order(p, q) for p, q in pairwise(points)]
    if any(o is None or o == 0 for o in orders) or len(set(orders)) != 1:
        return None
    return Verification(VStatus.PASSED, "additivity of the integral over adjacent intervals")


# -- no value ----------------------------------------------------------------------------------
def _no_value(e: Expr) -> Verification | None:
    """``e`` is a sum of numbers among which are both ``∞`` and ``-∞``, or
    one without a value."""
    if not isinstance(e, Add):
        return None
    if any(isinstance(t, Const) and t.kind is ConstKind.UNDEFINED for t in e.terms):
        return Verification(VStatus.PASSED, "a sum with a term that has no value has none")
    signs: set[int] = set()
    with mpmath.workdps(DIGITS):
        for term in e.terms:
            v = mp_value(term, {})
            if v is None or mpmath.im(v) != 0:
                return None
            if mpmath.isinf(v):
                signs.add(1 if v > 0 else -1)
    if signs != {1, -1}:
        return None
    return Verification(VStatus.PASSED, "∞ - ∞ has no value")


# -- points ------------------------------------------------------------------------------------
def infinity_sign(e: Expr) -> int:
    """``1`` for ``∞``, ``-1`` for ``-∞`` (also ``-(∞)``), else 0."""
    if isinstance(e, Neg):
        return -infinity_sign(e.arg)
    if isinstance(e, Const) and e.kind is ConstKind.INF:
        return 1
    if isinstance(e, Const) and e.kind is ConstKind.NEG_INF:
        return -1
    return 0


def _same_point(p: Expr, q: Expr) -> bool:
    if p == q:
        return True
    sp, sq = infinity_sign(p), infinity_sign(q)
    return sp != 0 and sp == sq


def _order(p: Expr, q: Expr) -> int | None:
    """``-1``, ``0``, ``1`` as ``p < q``, ``p = q``, ``p > q`` (numbers or
    ``±∞``); ``None`` when unclear."""
    sp, sq = infinity_sign(p), infinity_sign(q)
    if sp or sq:
        return (sp > sq) - (sp < sq) if sp != sq else 0
    with mpmath.workdps(DIGITS):
        vp, vq = _real(p), _real(q)
        if vp is None or vq is None:
            return None
        if abs(vp - vq) <= mpmath.mpf(10) ** (5 - DIGITS) * max(1, abs(vp), abs(vq)):
            return None if p != q else 0
        return 1 if vp > vq else -1


def _real(e: Expr) -> Mpc | None:
    v = mp_value(e, {})
    if v is None or mpmath.im(v) != 0 or not mpmath.isfinite(v):
        return None
    return mpmath.re(v)


__all__ = ["approach", "infinity_sign", "structural_check"]
