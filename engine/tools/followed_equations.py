r"""Linear equations with derivatives and convolution integrals, followed in ``t`` by numbers
(work package P5.15): a part of ``laplace_references.py``, a development tool.

    a_n y^{(n)} + ... + a_0 y + \int_0^t K(t, v) y(v) dv = g(t)

for one or more functions. Nothing here is a transform. The time is cut into short panels,
also at every place where ``g`` changes its rule; on a panel the highest derivative of each
function is a polynomial that satisfies the equations at as many places as it has
coefficients (collocation), and everything lower is its integral. An impulse
``c \delta^{(q)}(t-a)`` changes the values at ``a`` by the numbers for which both sides of the
equation have the same impulses.

``g`` and ``K`` are SymPy expressions. An equation of the first kind, ``\int_0^t K y = g``, is
differentiated until ``y`` stands alone; for a kernel ``c (t-v)^{-p}`` with ``0 < p < 1`` Abel's
formula is used.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from itertools import pairwise
from typing import Any

import mpmath
import sympy

type Num = Any  # mpmath.mpf
type Fn = Callable[..., Num]
DIGITS = 45
NODES = 18
LONGEST = 0.5
t, v = sympy.Symbol("t_", real=True), sympy.Symbol("v_", real=True)


class CannotFollowError(Exception):
    """The equation is not of a kind that this tool follows."""


def as_function(e: Any, *names: Any) -> Fn:
    return sympy.lambdify(names or (t,), e, modules=["mpmath"])  # type: ignore[no-any-return]


MANY = 130


def places_in(e: Any, x: Any) -> list[Any]:
    """The places at which steps, impulses, cases and ``|u|`` in ``e`` change, for a periodic
    ``u`` such as ``\\sin x`` those up to :data:`MANY`."""
    found: set[Any] = set()
    for n in sympy.preorder_traversal(e):
        inner: list[Any] = []
        if isinstance(n, (sympy.Heaviside, sympy.DiracDelta, sympy.Abs, sympy.sign)):
            inner = [n.args[0]]
        elif isinstance(n, sympy.core.relational.Relational):
            inner = [n.lhs - n.rhs]
        for u in inner:
            if u.has(x):
                zeros = {r for r in sympy.solve(u, x) if r.is_real}
                period = sympy.periodicity(u, x)
                if period:
                    many = int(MANY / period) + 1
                    zeros = {r + k * period for r in zeros for k in range(-many, many)}
                    zeros = {r for r in zeros if abs(float(r)) <= MANY}
                found |= zeros
    return sorted(found, key=float)


def impulses(e: Any, x: Any) -> tuple[Any, list[tuple[Any, int, Any]]]:
    """``e`` without its impulses, and the impulses as ``(a, q, c)`` for
    ``c \\delta^{(q)}(x-a)``."""
    e = sympy.expand(e)
    rest, found = [], []
    for term in sympy.Add.make_args(e):
        deltas = [f for f in sympy.Mul.make_args(term) if isinstance(f, sympy.DiracDelta)]
        if not deltas:
            rest.append(term)
            continue
        (delta,) = deltas
        c, q = term / delta, int(delta.args[1]) if len(delta.args) > 1 else 0
        k = sympy.diff(delta.args[0], x)
        (a,) = sympy.solve(delta.args[0], x)
        # f(x) δ^{(q)}(kx-b) = Σ (-1)^{q-j} binom(q,j) f^{(q-j)}(a) δ^{(j)}(x-a) / (|k| k^q)
        for j in range(q + 1):
            value = sympy.diff(c, x, q - j).subs(x, a) * sympy.binomial(q, j) * (-1) ** (q - j)
            value = sympy.simplify(value / (sympy.Abs(k) * k**q))
            if value != 0:
                found.append((a, j, value))
    return sympy.Add(*rest), found


@dataclass
class Linear:
    """``\\sum_{i,k} a[j][i][k] y_i^{(k)} + \\sum \\int_0^t K y_i^{(k)} = g[j]``"""

    orders: list[int]
    a: list[list[list[Num]]]
    kernels: list[list[tuple[int, int, Any]]]  # for every equation (i, k, K(t, v))
    g: list[Any]
    size: int = 0
    start: list[list[Num]] = field(default_factory=list)


class Followed:
    """One solution, from its values just before 0."""

    def __init__(
        self, p: Linear, start: Sequence[Sequence[Num]], far: Num, nodes: int, longest: float
    ) -> None:
        self.p, self.n, self.m = p, nodes, len(p.orders)
        self.panels: list[tuple[Num, Num, list[list[Num]], list[list[Num]]]] = []
        self.gauss = _gauss(nodes + 6)
        plain, jumps = [], []
        for g in p.g:
            rest, found = impulses(g, t)
            plain.append(as_function(rest))
            jumps.append(found)
        self.g = plain
        self.k = [[(i, k, as_function(K, t, v)) for i, k, K in row] for row in p.kernels]
        self.leading = mpmath.matrix(
            [[p.a[j][i][p.orders[i]] for i in range(self.m)] for j in range(self.m)]
        )
        cuts = {mpmath.mpf(0), mpmath.mpf(far)}
        for g in p.g:
            cuts |= {number(c) for c in places_in(g, t) if 0 < float(c) < far}
        for row in p.kernels:
            for _, _, K in row:
                if places_in(K, t) or places_in(K, v):
                    raise CannotFollowError("a kernel with a step")
        points = sorted(cuts)
        state = [[mpmath.mpf(x) for x in row] for row in start]
        for b, end in pairwise(points):
            state = self.jumped(state, jumps, b)
            many = max(1, int(mpmath.ceil((end - b) / longest)))
            for i in range(many):
                h = (end - b) / many
                state = self.panel(b + i * h, h, state)

    def jumped(self, state: list[list[Num]], jumps: list[Any], b: Num) -> list[list[Num]]:
        """The values after the impulses at ``b``: ``c\\delta^{(q)}`` gives the change
        ``J_0/s + J_1/s^2 + \\dots = c s^q / P(s)`` for one equation with
        ``P(s) = \\sum a_k s^k``, and with ``q = 0`` for a system."""
        out = [list(row) for row in state]
        for j, found in enumerate(jumps):
            for a, q, c in found:
                if abs(number(a) - b) > mpmath.mpf(10) ** -30:
                    continue
                value = number(c)
                if self.m > 1 or min(self.p.orders) == 0:
                    if q or min(self.p.orders) == 0:
                        raise CannotFollowError("an impulse in a function")
                    side = mpmath.matrix(self.m, 1)
                    side[j] = value
                    change = mpmath.lu_solve(self.leading, side)
                    for i in range(self.m):
                        out[i][self.p.orders[i] - 1] += change[i]
                    continue
                (n,) = self.p.orders
                if q >= n or (q and self.p.kernels[0]):
                    raise CannotFollowError("an impulse in the function")
                top = [self.p.a[0][0][n - k] for k in range(n + 1)]  # a_n, a_{n-1}, …
                series: list[Num] = []
                for r in range(n):  # c s^q / P(s) = \sum series[r] s^{q-n-r}
                    here = value if r == 0 else mpmath.mpf(0)
                    here -= sum(top[u] * series[r - u] for u in range(1, r + 1))
                    series.append(here / top[0])
                for r in range(n):
                    k = n - q - 1 + r  # s^{q-n-r} = s^{-(k+1)}
                    if k < n:
                        out[0][k] += series[r]
        return out

    def lower(self, i: int, k: int, x: Num, h: Num, state: list[list[Num]]) -> list[Num]:
        """``y_i^{(k)}(b + x h)`` as numbers in front of the coefficients of the highest
        derivative, and the part without them last."""
        p = self.p.orders[i] - k
        if p == 0:
            return [x**q for q in range(self.n)] + [mpmath.mpf(0)]
        front = [
            h**p * x ** (p + q) * mpmath.factorial(q) / mpmath.factorial(p + q)
            for q in range(self.n)
        ]
        known = sum(state[i][k + r] * (x * h) ** r / mpmath.factorial(r) for r in range(p))
        return [*front, known]

    def panel(self, b: Num, h: Num, state: list[list[Num]]) -> list[list[Num]]:
        n, m = self.n, self.m
        size = n * m
        left, right = mpmath.matrix(size, size), mpmath.matrix(size, 1)
        nodes = [(1 - mpmath.cos(mpmath.pi * (2 * c + 1) / (2 * n))) / 2 for c in range(n)]
        for j in range(m):
            for c, x in enumerate(nodes):
                row, now = j * n + c, b + x * h
                total = self.g[j](now)
                for i in range(m):
                    for k in range(self.p.orders[i] + 1):
                        front = self.p.a[j][i][k]
                        if front == 0:
                            continue
                        parts = self.lower(i, k, x, h, state)
                        for q in range(n):
                            left[row, i * n + q] += front * parts[q]
                        total -= front * parts[n]
                for i, k, kernel in self.k[j]:
                    total -= self.before(i, k, kernel, now)
                    for u, weight in self.gauss:
                        w = weight * x * h * kernel(now, b + u * x * h)
                        parts = self.lower(i, k, u * x, h, state)
                        for q in range(n):
                            left[row, i * n + q] += w * parts[q]
                        total -= w * parts[n]
                right[row] = total
        found = mpmath.lu_solve(left, right)
        top = [[found[i * n + q] for q in range(n)] for i in range(m)]
        self.panels.append((b, h, top, state))
        return [
            [self.on(len(self.panels) - 1, i, k, mpmath.mpf(1)) for k in range(self.p.orders[i])]
            for i in range(m)
        ]

    def before(self, i: int, k: int, kernel: Fn, now: Num) -> Num:
        """The integral over the panels before this one."""
        total = mpmath.mpf(0)
        for at, (b, h, _, _) in enumerate(self.panels):
            for u, weight in self.gauss:
                total += weight * h * kernel(now, b + u * h) * self.on(at, i, k, u)
        return total

    def on(self, at: int, i: int, k: int, x: Num) -> Num:
        _, h, top, state = self.panels[at]
        parts = self.lower(i, k, x, h, state)
        return sum(c * f for c, f in zip(top[i], parts, strict=False)) + parts[-1]

    def value(self, i: int, x: Num, k: int = 0) -> Num:
        """``y_i^{(k)}(x)``, from the right at a jump"""
        for at in range(len(self.panels) - 1, -1, -1):
            b, h, _, _ = self.panels[at]
            if b <= x:
                return self.on(at, i, k, (x - b) / h)
        raise CannotFollowError(f"{x} is before the start")


def number(e: Any) -> Num:
    return mpmath.mpf(str(sympy.N(e, DIGITS + 5)))


def _gauss(n: int) -> list[tuple[Num, Num]]:
    """The places and weights of Gauss and Legendre on ``[0, 1]``"""
    out = []
    for i in range(n):
        x = mpmath.cos(mpmath.pi * (i + mpmath.mpf(3) / 4) / (n + mpmath.mpf(1) / 2))
        for _ in range(100):
            p0, p1 = mpmath.mpf(1), x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            slope = n * (x * p1 - p0) / (x * x - 1)
            move = p1 / slope
            x -= move
            if abs(move) < mpmath.mpf(10) ** (3 - mpmath.mp.dps):
                break
        out.append(((1 - x) / 2, 1 / ((1 - x * x) * slope**2)))
    return out


# -- the equations as SymPy has them -------------------------------------------------------
def read(gaps: Sequence[Any], functions: Sequence[Any], x: Any, orders: Sequence[int]) -> Linear:
    """``gaps`` are left sides minus right sides, with ``y(x)`` for the functions."""
    a, kernels, g = [], [], []
    for whole in gaps:
        mine: list[tuple[int, int, Any]] = []
        rest = []
        for term in sympy.Add.make_args(sympy.expand(whole)):
            areas = [n for n in term.atoms(sympy.Integral) if n.atoms(*functions)]
            if not areas:
                rest.append(term)
                continue
            (area,) = areas
            mine += _kernel(term / area, area, functions, x)
        units = [[sympy.Dummy() for _ in range(n + 1)] for n in orders]
        put = {}
        for y, n, row in zip(functions, orders, units, strict=True):
            put |= {sympy.Derivative(y(t), (t, k)): row[k] for k in range(n, 0, -1)}
            put |= {y(t): row[0]}
        gap = sympy.Add(*rest).subs(x, t)
        for one, unit in put.items():
            gap = gap.subs(one, unit)
        gap = sympy.expand(gap)
        fronts = [[gap.coeff(u) for u in row] for row in units]
        if any(c.has(t) for row in fronts for c in row):
            raise CannotFollowError("the coefficients are not constant")
        a.append([[number(c) for c in row] for row in fronts])
        kernels.append(mine)
        g.append(-gap.subs(dict.fromkeys(put.values(), 0)))
    return Linear(list(orders), a, kernels, g)


def _kernel(front: Any, area: Any, functions: Sequence[Any], x: Any) -> list[tuple[int, int, Any]]:
    inner, (w, low, high) = area.args
    if low != 0 or high != x:
        raise CannotFollowError("the integral does not go from 0 to t")
    out = []
    for term in sympy.Add.make_args(sympy.expand(inner)):
        (call,) = [n for n in term.atoms(sympy.Function) if isinstance(n, tuple(functions))]
        slopes = [n for n in term.atoms(sympy.Derivative) if n.has(call)]
        unit = slopes[0] if slopes else call
        k = slopes[0].derivative_count if slopes else 0
        kernel = front * term / unit
        if call.args[0] == w:
            kernel = kernel.subs({w: v, x: t}, simultaneous=True)
        elif sympy.expand(call.args[0] - (x - w)) == 0:
            kernel = kernel.subs({w: t - v, x: t}, simultaneous=True)
        else:
            raise CannotFollowError(str(call))
        out.append((functions.index(type(call)), k, kernel))
    return out


def solved_for_y(p: Linear) -> Linear:
    """An equation of the first kind, differentiated until ``y`` stands alone."""
    while len(p.orders) == 1 and p.orders == [0] and p.a[0][0][0] == 0:
        ((i, k, kernel),) = p.kernels[0]
        if kernel.subs(v, t).has(sympy.zoo, sympy.oo, sympy.nan):
            return p
        front = sympy.simplify(kernel.subs(v, t))
        p = Linear(
            [0], [[[number(front)]]], [[(i, k, sympy.diff(kernel, t))]], [sympy.diff(p.g[0], t)]
        )
        if p.kernels[0][0][2] == 0:
            p.kernels[0] = []
    return p


def by_abel(p: Linear) -> Fn | None:
    """``y`` for ``\\int_0^t c (t-v)^{-p} y(v) dv = g(t)``"""
    if p.orders != [0] or p.a[0][0][0] != 0 or len(p.kernels[0]) != 1:
        return None
    kernel = p.kernels[0][0][2].subs(v, 0)
    power = sympy.simplify(-t * sympy.diff(kernel, t) / kernel)
    c = sympy.simplify(kernel * t**power)
    if c.has(t) or power.has(t) or not 0 < power < 1:
        return None
    front = number(sympy.sin(sympy.pi * power) / (sympy.pi * c))
    slope, first = as_function(sympy.diff(p.g[0], t)), number(sympy.limit(p.g[0], t, 0, "+"))
    q = number(power)

    def y(x: Num) -> Num:
        # \int_0^x g'(w)(x-w)^{q-1} dw with x-w = u^{1/q}
        area = mpmath.quad(lambda u: slope(x - u ** (1 / q)) / q, [0, x**q / 2, x**q])
        return front * (first * x ** (q - 1) + area)

    return y


__all__ = [
    "CannotFollowError",
    "Followed",
    "Linear",
    "as_function",
    "by_abel",
    "impulses",
    "number",
    "places_in",
    "read",
    "solved_for_y",
]
