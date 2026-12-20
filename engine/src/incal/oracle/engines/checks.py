"""Numeric checks the portfolio uses besides :mod:`incal.verify`
(docs/13 §3.5–3.6). All of them are deterministic (fixed grids, no
randomness) and run in the calling thread (mpmath's precision is global).

* :func:`abs_logs` — the ``ln u → ln|u|`` repair (and ``Ci u → Ci|u|``,
  ``Chi u → Chi|u|``) of an antiderivative that is not real where the
  integrand is (FriCAS, SymPy and Giac write ``ln(x)`` for ``∫dx/x``). It
  only proposes a new candidate, which is then verified in full like any
  other.
* :func:`jump` — sampling an antiderivative along the real line for jumps
  where the integrand is continuous (Weierstrass-substitution answers jump
  at ``x = π``; docs/13 §3.6 penalty).
* :func:`parameter_conditions` — where an answer with parameters is real:
  ``\frac{1}{\\sqrt{ab}}\arctan\frac{\\sqrt{ab}\\,x}{a}`` only for ``ab > 0``.
  An answer that is not real for every value of the parameters may be
  verified under these conditions, and is then shown with them.
* :func:`nonintegrable_singularity` — the guard of the "two engines agree"
  path for definite integrals: Giac and Maxima both return the Cauchy
  principal value ``0`` for ``∫_0^π tan x dx``, which diverges. Where the
  integrand blows up like ``|x − c|^{-p}`` with ``p ≥ 0.95``, agreement
  does not count, and the singularity is a divergence vote.
* :func:`real_value` — whether a limit value is a real number (or ``±∞``):
  ``\\sqrt{x}`` at ``x = -1`` has the limit ``i`` in Giac, which is no
  answer to a real limit.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Callable, Mapping
from fractions import Fraction

import mpmath

from incal.ir.nodes import Apply, Const, ConstKind, Expr, Gt, Int, Neg, Pow, Root, Sym
from incal.ir.normal import canonical_key, rational_value
from incal.verify import conditions_hold
from incal.verify.evaluate import Mpc, mp_value

# -- the ln|u| repair -----------------------------------------------------------------------


def abs_logs(e: Expr, x: Sym, conditions: tuple[Expr, ...] = ()) -> Expr:
    """``e`` with ``ln u → ln|u|`` for every logarithm whose argument
    depends on ``x`` and takes negative values on the real line (sampled
    on a fixed grid, the other symbols at fixed values of every sign
    pattern the ``conditions`` on them allow: ``ln(a + b x²)`` is negative
    somewhere only when ``a, b < 0``). Where ``u < 0``, ``ln u = ln|u| + iπ``:
    an engine's complex constant on part of the line. The result is only a
    proposal: the portfolio verifies it in full like any other candidate
    (the repair is right when the coefficient of ``ln u`` is constant,
    which the verifier confirms).

    ``\\operatorname{Ci} u`` and ``\\operatorname{Chi} u`` get the same
    repair: they are not real for ``u < 0``, while ``\\operatorname{Ci}|u|``
    has the same derivative (``\\cos`` is even), incal's convention
    (docs/06 §2.1)."""
    envs = _sign_patterns(tuple(s for s in e.free_symbols() if s != x), conditions)
    memo: dict[Expr, bool] = {}

    def negative_somewhere(u: Expr) -> bool:
        if u not in memo:
            with mpmath.workdps(20):
                values = (_real(mp_value(u, {**env, x: t})) for env in envs for t in _LOG_GRID)
                memo[u] = any(v is not None and v < 0 for v in values)
        return memo[u]

    def walk(n: Expr) -> Expr:
        kids = n.children()
        if kids:
            new_kids = tuple(walk(k) for k in kids)
            if new_kids != kids:
                n = n.rebuild(new_kids)
        if isinstance(n, Apply) and n.fn in _EVEN_DERIVATIVE_ARGUMENT:
            u = n.args[-1]
            if (
                not (isinstance(u, Apply) and u.fn == "abs")
                and not u.free_of(x)
                and negative_somewhere(u)
            ):
                return Apply(n.fn, (*n.args[:-1], Apply("abs", (u,))))
        return n

    return walk(e)


def abs_repair_text(before: Expr, after: Expr) -> str:
    """What :func:`abs_logs` did to ``before``, for a verification report:
    ``ln u → ln|u|``, ``Ci u → Ci|u|``, … (in a fixed order)."""

    def counts(e: Expr) -> Counter[str]:
        return Counter(
            n.fn
            for _, n in e.walk()
            if isinstance(n, Apply)
            and n.fn in _EVEN_DERIVATIVE_ARGUMENT
            and isinstance(n.args[-1], Apply)
            and n.args[-1].fn == "abs"
        )

    was, now = counts(before), counts(after)
    changed = sorted(g for g in now if now[g] > was[g])
    return ", ".join(f"{g} u → {g}|u|" for g in changed)


_EVEN_DERIVATIVE_ARGUMENT = frozenset({"ln", "log", "Ci", "Chi"})
"""Functions ``g`` with ``g(|u|)' = g(u)'`` wherever ``g(u)`` is real."""

_LOG_GRID = tuple(mpmath.mpf(k) / 4 + mpmath.mpf(1) / 97 for k in range(-32, 33))
"""``[-8, 8]`` in steps of 1/4, shifted off the simple points."""


# -- evaluation helpers ----------------------------------------------------------------------
def _fixed(params: tuple[Sym, ...]) -> dict[Sym, Mpc]:
    """Parameters other than the variable get one generic value (3/2)."""
    return {s: mpmath.mpf(3) / 2 for s in params}


def _sign_patterns(params: tuple[Sym, ...], conditions: tuple[Expr, ...]) -> list[dict[Sym, Mpc]]:
    """Fixed points for the parameters: ``±(2k+3)/(k+2)`` for the ``k``-th
    by name, in every sign pattern where the ``conditions`` hold (all
    positive first); just the generic point (3/2) when there are too many
    parameters or no pattern satisfies the conditions."""
    if not params or len(params) > MAX_SIGN_PATTERN_PARAMS:
        return [_fixed(params)]
    names = sorted(params, key=lambda s: s.name)
    sizes = [Fraction(2 * k + 3, k + 2) for k in range(len(names))]
    pairs = tuple(enumerate(zip(names, sizes, strict=True)))
    out: list[dict[Sym, Mpc]] = []
    for mask in range(2 ** len(names)):
        point = {s: -v if mask >> k & 1 else v for k, (s, v) in pairs}
        if conditions_hold(conditions, point):
            out.append({s: mpmath.mpf(v.numerator) / v.denominator for s, v in point.items()})
    return out or [_fixed(params)]


MAX_SIGN_PATTERN_PARAMS = 6
"""At most ``2^6 = 64`` points (each on a grid of 65 values of ``x``)."""


def _real(v: Mpc | None) -> Mpc | None:
    """``v`` as a real mpf, or None if undefined, non-finite or not real."""
    if v is None:
        return None
    if abs(mpmath.im(v)) > mpmath.mpf(10) ** (-mpmath.mp.dps // 2) * max(1, abs(v)):
        return None
    r = mpmath.re(v)
    return r if mpmath.isfinite(r) else None


Fn = Callable[[Mpc], Mpc | None]


def _evaluator(e: Expr, x: Sym, env: Mapping[Sym, Mpc]) -> Fn:
    def at(t: Mpc) -> Mpc | None:
        return _real(mp_value(e, {**env, x: t}))

    return at


# -- jumps of an antiderivative -----------------------------------------------------------------
JUMP_RANGE = (Fraction(-8), Fraction(8))
JUMP_CELLS = 48
_JUMP_DEPTH = 22


def jump(integrand: Expr, antiderivative: Expr, x: Sym) -> str | None:
    """Where ``antiderivative`` jumps on the real line although the
    integrand stays finite (``"x ≈ 3.14159"``), or None.

    On each cell of a fixed grid, the change of ``F`` is compared with
    Simpson's rule for ``∫f``; a cell that disagrees is bisected towards
    the disagreement. A smooth mismatch shrinks like ``h^5``; a jump keeps
    its size. A point where ``f`` itself blows up is a pole of ``f``, not a
    jump (``F`` must be discontinuous there)."""
    params = tuple(s for s in (*integrand.free_symbols(), *antiderivative.free_symbols()) if s != x)
    env = _fixed(params)
    with mpmath.workdps(20):
        cell = _Cells(_evaluator(antiderivative, x, env), _evaluator(integrand, x, env))
        lo, hi = (mpmath.mpf(v.numerator) / v.denominator for v in JUMP_RANGE)
        shift = mpmath.mpf(1) / 97  # keeps grid points off 0, π, integers
        h = (hi - lo) / JUMP_CELLS
        for k in range(JUMP_CELLS):
            found = cell.jump(lo + shift + k * h, lo + shift + (k + 1) * h)
            if found is not None:
                return f"x ≈ {mpmath.nstr(found, 8)}"
    return None


class _Cells:
    """Simpson mismatches of an antiderivative ``prim`` against ``f``
    (values are memoized: bisection revisits its points)."""

    POLE = mpmath.mpf(10) ** 6
    """``|f|`` above this near a point: a pole of ``f``, not a jump of ``F``."""

    def __init__(self, prim: Fn, f: Fn) -> None:
        self._prim = prim
        self._f = f
        self._memo: dict[tuple[bool, Mpc], Mpc | None] = {}

    def prim(self, t: Mpc) -> Mpc | None:
        key = (True, t)
        if key not in self._memo:
            self._memo[key] = self._prim(t)
        return self._memo[key]

    def f(self, t: Mpc) -> Mpc | None:
        key = (False, t)
        if key not in self._memo:
            self._memo[key] = self._f(t)
        return self._memo[key]

    def mismatch(self, a: Mpc, b: Mpc) -> Mpc | None:
        pa, pb = self.prim(a), self.prim(b)
        fa, fm, fb = self.f(a), self.f((a + b) / 2), self.f(b)
        if pa is None or pb is None or fa is None or fm is None or fb is None:
            return None
        simpson = (b - a) / 6 * (fa + 4 * fm + fb)
        return abs((pb - pa) - simpson)

    def near_pole(self, a: Mpc, b: Mpc) -> bool:
        return any(v is not None and abs(v) > self.POLE for v in (self.f(a), self.f(b)))

    def jump(self, a: Mpc, b: Mpc) -> Mpc | None:
        pa, pb = self.prim(a), self.prim(b)
        first = self.mismatch(a, b)
        if pa is None or pb is None or first is None:
            return None
        if first <= mpmath.mpf(10) ** -3 * max(1, abs(pb - pa)):
            return None
        for _ in range(_JUMP_DEPTH):
            m = (a + b) / 2
            left, right = self.mismatch(a, m), self.mismatch(m, b)
            if left is None or right is None:
                return None  # f undefined near the point: a pole or a domain edge
            a, b = (a, m) if left >= right else (m, b)
            if self.near_pole(a, b):
                return None  # f blows up here: a pole of f, not a jump of F
        last = self.mismatch(a, b)
        if last is not None and last > first / 4 and last > mpmath.mpf(10) ** -6:
            return (a + b) / 2
        return None


# -- non-integrable singularities -----------------------------------------------------------------
SCAN_CELLS = 256
SCAN_WINDOW = 64
_P_MIN = mpmath.mpf("0.95")


# -- conditions on the parameters -------------------------------------------------------


def parameter_conditions(e: Expr, x: Sym) -> tuple[Expr, ...]:
    r"""``u > 0`` for every radicand ``u`` of an even root (``\sqrt{u}``,
    ``u^{p/q}`` with even ``q``) and every logarithm's argument ``u`` in
    ``e`` that has parameters but not ``x``: where the answer can be real
    for every ``x``. The conditions are necessary, not sufficient; the
    verifier decides under them. Sorted by canonical key (deterministic)."""
    found: dict[str, Expr] = {}
    for _, n in e.walk():
        u = _guarded(n)
        if u is None:
            continue
        symbols = u.free_symbols()
        if symbols and x not in symbols:
            found.setdefault(canonical_key(u), Gt(u, Int(0)))
    return tuple(found[k] for k in sorted(found))


def _guarded(n: Expr) -> Expr | None:
    """The sub-expression of ``n`` that must be positive for ``n`` to be real."""
    if isinstance(n, Root):
        return n.radicand if isinstance(n.index, Int) and n.index.value % 2 == 0 else None
    if isinstance(n, Pow):
        q = rational_value(n.exp)
        return n.base if q is not None and q.denominator % 2 == 0 else None
    if isinstance(n, Apply) and n.fn == "ln":
        return n.args[0]
    if isinstance(n, Apply) and n.fn == "log":
        return n.args[1]
    return None


def nonintegrable_singularity(f: Expr, x: Sym, lower: Expr, upper: Expr) -> str | None:
    """A point of ``[lower, upper]`` where ``f`` grows like ``|x − c|^{-p}``
    with ``p ≥ 0.95`` (so ``∫f`` diverges there), as ``"x ≈ c"``, or None.

    The interval (cut to a window of width 64 when infinite) is sampled on
    a fixed grid; cells where ``f`` is undefined, peaks or changes sign
    while large are refined to the peak, and the growth exponent ``p`` is
    measured from ``|f|`` at distances ``10^{-6}`` and ``10^{-12}`` (times
    the cell width) on both sides. Finite endpoints are measured too."""
    params = tuple(s for s in f.free_symbols() if s != x)
    env = _fixed(params)
    with mpmath.workdps(40):
        fn = _evaluator(f, x, env)
        a, b = _bound(lower, env), _bound(upper, env)
        if a is None or b is None or a >= b:
            return None
        lo = a if mpmath.isfinite(a) else (min(b, 0) if mpmath.isfinite(b) else 0) - SCAN_WINDOW
        hi = b if mpmath.isfinite(b) else (max(a, 0) if mpmath.isfinite(a) else 0) + SCAN_WINDOW
        if lo >= hi:
            return None  # pragma: no cover - a < b keeps the window non-empty
        w = (hi - lo) / SCAN_CELLS
        for end, side in ((a, 1), (b, -1)):
            if mpmath.isfinite(end) and _grows(fn, end, side, w):
                return f"x = {mpmath.nstr(end, 8)}"
        nodes = [lo + (k + mpmath.mpf(1) / 2) * w for k in range(SCAN_CELLS)]
        values = [fn(t) for t in nodes]
        mags = sorted(abs(v) for v in values if v is not None)
        typical = mags[len(mags) // 2] if mags else mpmath.mpf(1)
        for left, right in _suspects(nodes, values, typical, (w, lo, hi)):
            c = _locate(fn, left, right)
            if _grows(fn, c, 1, w) or _grows(fn, c, -1, w):
                return f"x ≈ {_point(c, w)}"
    return None


def _point(c: Mpc, w: Mpc) -> str:
    """``c`` for a message: located to far better than ``w·10⁻⁹``, so
    anything closer to 0 is 0."""
    return str(mpmath.nstr(c if abs(c) > w * mpmath.mpf(10) ** -9 else mpmath.mpf(0), 8))


_INFINITIES = (ConstKind.INF, ConstKind.NEG_INF)


def _bound(e: Expr, env: Mapping[Sym, Mpc]) -> Mpc | None:
    if isinstance(e, Neg) and isinstance(e.arg, Const) and e.arg.kind in _INFINITIES:
        return -mpmath.inf if e.arg.kind is ConstKind.INF else mpmath.inf
    if isinstance(e, Const) and e.kind in _INFINITIES:
        return mpmath.inf if e.kind is ConstKind.INF else -mpmath.inf
    return _real(mp_value(e, env))


def _suspects(
    nodes: list[Mpc], values: list[Mpc | None], typical: Mpc, grid: tuple[Mpc, Mpc, Mpc]
) -> list[tuple[Mpc, Mpc]]:
    """Cells to refine: around undefined samples, peaks of ``|f|`` and
    sign changes of a large ``f``, in grid order. ``grid`` is the cell
    width and the window."""
    w, lo, hi = grid
    out: list[tuple[Mpc, Mpc]] = []
    n = len(nodes)
    for k in range(n):
        v = values[k]
        left, right = max(lo, nodes[k] - w), min(hi, nodes[k] + w)
        if v is None:
            # an isolated undefined point (a pole hit exactly); long runs are
            # outside the domain and have no value to measure
            neighbours = [values[j] for j in (k - 1, k + 1) if 0 <= j < n]
            if any(u is not None for u in neighbours):
                out.append((left, right))
            continue
        mag = abs(v)
        prev = _magnitude(values[k - 1]) if k > 0 else mpmath.mpf(0)
        nxt = _magnitude(values[k + 1]) if k + 1 < n else mpmath.mpf(0)
        if mag >= prev and mag >= nxt and mag > 10 * max(typical, mpmath.mpf(10) ** -10):
            out.append((left, right))
        following = values[k + 1] if k + 1 < n else None
        large = following is not None and min(mag, abs(following)) > 3 * typical
        if following is not None and large and v * following < 0:
            out.append((nodes[k], nodes[k + 1]))
    return out[:16]


def _magnitude(v: Mpc | None) -> Mpc:
    return mpmath.mpf(0) if v is None else abs(v)


def _locate(fn: Fn, a: Mpc, b: Mpc) -> Mpc:
    """The point of ``[a, b]`` where ``|fn|`` peaks (golden-section search;
    an undefined value counts as infinite)."""

    def height(t: Mpc) -> Mpc:
        v = fn(t)
        return mpmath.inf if v is None else abs(v)

    ratio = (mpmath.sqrt(5) - 1) / 2
    c, d = b - ratio * (b - a), a + ratio * (b - a)
    hc, hd = height(c), height(d)
    for _ in range(130):
        if hc >= hd:
            b, d, hd = d, c, hc
            c = b - ratio * (b - a)
            hc = height(c)
        else:
            a, c, hc = c, d, hd
            d = a + ratio * (b - a)
            hd = height(d)
    return (a + b) / 2


def _grows(fn: Fn, c: Mpc, side: int, w: Mpc) -> bool:
    """True if ``|fn(c + side·d)|`` grows like ``d^{-p}``, ``p ≥ 0.95``."""
    d1, d2 = w * mpmath.mpf(10) ** -6, w * mpmath.mpf(10) ** -12
    v1, v2 = fn(c + side * d1), fn(c + side * d2)
    if v1 is None or v2 is None or v1 == 0 or v2 == 0:
        return False
    p = mpmath.log(abs(v2) / abs(v1)) / mpmath.log(d1 / d2)
    return bool(p >= _P_MIN)


# -- limit values --------------------------------------------------------------------------
REAL_DIGITS = 30
"""Digits of the evaluation in :func:`real_value`."""


def real_value(e: Expr) -> bool:
    """True if ``e`` is ``±∞``, depends on parameters (the verifier samples
    them), or has a finite real value (its imaginary part below
    ``10^{-25}``); False for a complex number or an expression without a
    numeric value."""
    if _infinity(e) or e.free_symbols():
        return True
    with mpmath.workdps(REAL_DIGITS):
        v = mp_value(e, {})
        return v is not None and mpmath.isfinite(v) and abs(mpmath.im(v)) < mpmath.mpf(10) ** -25


def _infinity(e: Expr) -> bool:
    if isinstance(e, Neg):
        return _infinity(e.arg)
    return isinstance(e, Const) and e.kind in (ConstKind.INF, ConstKind.NEG_INF)


__all__ = [
    "abs_logs",
    "abs_repair_text",
    "jump",
    "nonintegrable_singularity",
    "parameter_conditions",
    "real_value",
]
