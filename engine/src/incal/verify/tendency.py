r"""Statements about every whole number from some ``N`` on: ``a_n \le b_n``,
``b_{n+1} \le b_n``, ``a_n > 0``.

:class:`Tendency` finds the sign of an expression on ``[s, \infty)``, and
whether it increases or decreases there, from its form: a sum of increasing
terms increases, ``\frac{1}{u}`` falls where ``u > 0`` increases, ``\ln``
and ``\arctan`` increase, a quotient of polynomials has the signs of its
polynomials (whose roots are counted exactly), and an expression whose
derivative keeps a sign is monotone. An increasing expression that is
positive at ``s`` is positive, and so is a decreasing one with the limit 0.

:func:`sign_from` puts this together for whole numbers: from the first
``s`` where the form decides, and one number after the other before that.
Values are compared exactly or with interval arithmetic, so an answer is a
proof. ``None`` means that nothing was found, not that the statement is
false.
"""

from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from math import lcm
from typing import Final

import mpmath
from mpmath import iv

from incal.algebra import poly
from incal.algebra.factorials import cancel_factorials, has_combinatorial
from incal.algebra.simplify import CANCEL
from incal.algebra.terms import normalize
from incal.ir.build import add, mul, neg, num
from incal.ir.nodes import Add, Apply, Const, ConstKind, Expr, Frac, Int, Mul, Neg, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.verify.constants import UndecidedError
from incal.verify.convergence import UnsupportedError, sequence_limit
from incal.verify.evaluate import mp_value
from incal.verify.growth import OscillationError, answered, limit
from incal.verify.intervals import UnsupportedError as NoIntervalError
from incal.verify.intervals import derivative, enclose, precision

STARTS: Final = (0, 1, 2, 4, 8, 20, 60, 200)
"""Added to ``N`` for the starts of the interval that are tried."""
DERIVATIVES: Final = 2
"""How often the derivative is taken."""
SLOPES: Final = 12
"""The most derivatives in one question."""
WORK: Final = 1200
"""The most work on one sign, for all starts together: the sizes of the
functions whose derivatives are taken. (Measured on about 330 series: no
proof that was found needed more than 926, and no direction more than 46.)"""
COMPARE_WORK: Final = 3000
"""The most work on ``a_n \\le b_n`` by signs."""
FALL_WORK: Final = 300
"""The most work on ``b_{n+1} \\le b_n``."""
LARGE: Final = (mpmath.mpf(10**4), mpmath.mpf(10**6))
"""Numbers at which the sizes of terms are compared to guess the largest."""
TRIES: Final = 2
"""From how many places on a proof that a quotient falls is looked for. Each
one already tries the later starts, so more places seldom help."""
SIZE: Final = 400
"""Nodes of an expression that is still looked at."""

_INCREASING: Final = ("exp", "ln", "arctan", "arsinh", "sinh", "tanh", "erf", "arcsin", "artanh")
_ODD: Final = ("arctan", "arsinh", "sinh", "tanh", "erf", "arcsin", "artanh")

Quotient = tuple[poly.Poly, poly.Poly]

_E: Final = Const(ConstKind.E)
_PI: Final = Const(ConstKind.PI)


@lru_cache(maxsize=4096)
def sign_at(e: Expr, n: Sym, k: int) -> int | None:
    """The sign of ``e`` at ``n = k``."""
    at = substitute(e, {n: num(Fraction(k))})
    v = rational_value(at)
    if v is not None:
        return (v > 0) - (v < 0)
    at = _worked(at)
    try:
        with precision():
            box = enclose(at, n, iv.mpf(k))
    except NoIntervalError:
        return None
    if box is None:
        return None
    if box.a > 0:
        return 1
    if box.b < 0:
        return -1
    try:  # nearly 0: by the form of the constant
        return answered(n, lambda x: x.of(at).sign())
    except (UndecidedError, UnsupportedError):
        return None


def _worked(e: Expr) -> Expr:
    """Factorials and binomials of numbers worked out."""
    if isinstance(e, Apply) and has_combinatorial(e):
        v = rational_value(e)
        if v is not None:
            return num(v)
    kids = e.children()
    new = tuple(_worked(c) for c in kids)
    return e if new == kids else e.rebuild(new)


@lru_cache(maxsize=4096)
def _quotient_of_powers(a: Expr, b: Expr) -> Expr:
    """``\\frac{a}{b}``, with ``\\frac{2^n}{3^n}`` as ``(\\frac{2}{3})^n``."""
    if isinstance(a, Neg):
        return Neg(_quotient_of_powers(a.arg, b))
    if isinstance(a, Pow) and isinstance(b, Pow) and a.exp == b.exp:
        return Pow(normalize(Frac(a.base, b.base), CANCEL), a.exp)
    return normalize(Frac(a, b), CANCEL)


class Tendency:
    """Signs and directions on ``[start, \\infty)``."""

    def __init__(
        self,
        n: Sym,
        start: int,
        derivatives: int = DERIVATIVES,
        slopes: list[int] | None = None,
        work: list[int] | None = None,
    ) -> None:
        self.n = n
        self.start = start
        self.derivatives = derivatives
        self.slopes = slopes if slopes is not None else [SLOPES]
        self.work = work if work is not None else [WORK]
        self.inner: Tendency | None = None
        self._signs: dict[Expr, int | None] = {}
        self._ways: dict[Expr, int | None] = {}

    # -- signs ---------------------------------------------------------------------------------
    def sign(self, e: Expr) -> int | None:
        """1, -1 or 0 when ``e`` is positive, negative or 0 at every number
        (and has a value there)."""
        if e not in self._signs:
            self._signs[e] = None  # an answer that needs itself is none
            self._signs[e] = self._sign(e)
        return self._signs[e]

    def _sign(self, e: Expr) -> int | None:
        if e.free_of(self.n):
            return sign_at(e, self.n, self.start)
        if e == self.n:
            return 1 if self.start > 0 else None
        found = self._sign_by_form(e)
        if found is not None:
            return found
        if self._quotient(e) is not None:
            return self._rational_sign(e)
        if isinstance(e, Add) and (together := _together(e, self.n)) is not None:
            return self.sign(together)
        if isinstance(e, Add) and len(e.terms) == 2:
            found = self._sign_of_difference(*e.terms)
            if found is not None:
                return found
        if isinstance(e, Add):
            found = self._sign_by_largest(e)
            if found is not None:
                return found
        return self._sign_by_way(e)

    def _sign_by_largest(self, e: Add) -> int | None:
        """``3^n - 2^n = 3^n (1 - (\\frac{2}{3})^n)``: the largest power in
        front, when it grows faster than all other terms."""
        t = _largest(e, self.n)
        if t is None or not any(
            isinstance(p, Pow) and not p.exp.free_of(self.n) for _, p in t.walk()
        ):
            return None
        s = self.sign(t)
        if not s:
            return None
        others = []
        for o in e.terms:
            if o is not t:
                others.append(_quotient_of_powers(o, t))
                if not self._vanishes(others[-1]):
                    return None
        rest = self.sign(add(Int(1), *others))
        return None if rest is None else s * rest

    def _vanishes(self, e: Expr) -> bool:
        try:
            limit = sequence_limit(e, self.n)
        except (UndecidedError, UnsupportedError):
            return False
        return limit is not None and limit[0] == 0 and limit[1].sign() == 0

    def _sign_of_difference(self, a: Expr, b: Expr) -> int | None:
        """``u - v`` for positive roots of quotients ``u`` and ``v``: the sign
        of ``u^k - v^k``."""
        s, t = self.sign(a), self.sign(b)
        if not s or not t or s == t:
            return None
        if s < 0:
            a, b = b, a
        p, q = read_radical(a, self.n), read_radical(normalize(Neg(b), CANCEL), self.n)
        if p is None or q is None:
            return None
        k = lcm(p[1], q[1])
        (u, v), (w, z) = ((poly.power(r[0], k // m), poly.power(r[1], k // m)) for r, m in (p, q))
        top = poly.sub(poly.mul(u, z), poly.mul(w, v))
        return self._polynomial_signs((top, poly.mul(v, z)))

    def _sign_by_form(self, e: Expr) -> int | None:
        if isinstance(e, Neg):
            s = self.sign(e.arg)
            return None if s is None else -s
        if isinstance(e, (Mul, Frac)):
            out = 1
            for c in e.children():
                s = self.sign(c)
                if s is None or (s == 0 and isinstance(e, Frac) and c is e.den):
                    return None
                out *= s
            return out
        if isinstance(e, Add):
            signs = [self.sign(t) for t in e.terms]
            known = {s for s in signs if s}
            return known.pop() if None not in signs and len(known) == 1 else None
        if isinstance(e, Root):
            k = rational_value(e.index)
            s = self.sign(e.radicand)
            if k is None or k.denominator != 1 or s is None:
                return None
            return s if s >= 0 or k % 2 else None
        if isinstance(e, Pow):
            return self._sign_of_power(e)
        if isinstance(e, Apply) and e.fn == "binomial":
            return 1 if self._is_choice(e) else None
        if isinstance(e, Apply) and len(e.args) == 1:
            s = self.sign(e.args[0])
            if e.fn == "exp":
                return 1 if self.defined(e.args[0]) else None
            if e.fn == "factorial":
                return 1 if s == 1 else None
            if e.fn == "abs":
                return abs(s) if s is not None else None
            if e.fn in _ODD and self.defined(e):
                return s
            if e.fn == "sin" and s and self.sign(add(_PI, mul(Int(-s), e.args[0]))) == 1:
                return s  # an angle between 0 and \\pi
        return None

    def _sign_of_power(self, e: Pow) -> int | None:
        base = self.sign(e.base)
        if base is None or not self.defined(e.exp):
            return None
        if base > 0:
            return 1
        r = rational_value(e.exp)
        if r is None or r.denominator != 1 or (base == 0 and r <= 0):
            return None
        return base if r % 2 else abs(base)

    def _sign_by_way(self, e: Expr) -> int | None:
        way = self.way(e)
        if way is None:
            return None
        first = sign_at(e, self.n, self.start)
        if way == 0 or first is None or first == way:
            return first
        # it moves towards 0, so its limit decides
        try:
            infinite, limit = sequence_limit(e, self.n) or (0, None)
            if limit is None or infinite:
                return None
            end = limit.sign()
        except (UndecidedError, UnsupportedError):
            return None
        return first if first and end in (0, first) else None

    # -- directions ----------------------------------------------------------------------------
    def way(self, e: Expr) -> int | None:
        """1 when ``e`` increases (or stays the same), -1 when it decreases
        (or stays the same), 0 when it is constant."""
        if e not in self._ways:
            self._ways[e] = None
            self._ways[e] = self._way(e)
        return self._ways[e]

    def _way(self, e: Expr) -> int | None:
        if e.free_of(self.n):
            return 0
        if e == self.n:
            return 1
        if not self.defined(e):
            return None
        found = self._way_by_form(e)
        if found is None and not has_combinatorial(e) and self.derivatives > 0:
            found = self._way_by_derivative(e)
        return found

    def _way_by_form(self, e: Expr) -> int | None:
        if isinstance(e, Neg):
            w = self.way(e.arg)
            return None if w is None else -w
        if isinstance(e, Add):
            return _common([self.way(t) for t in e.terms])
        if isinstance(e, (Mul, Frac)):
            return self._way_of_product(e)
        if isinstance(e, Root):
            return self.way(e.radicand)
        if isinstance(e, Pow):
            return self._way_of_power(e)
        if isinstance(e, Apply) and len(e.args) == 1:
            u = e.args[0]
            if e.fn in _INCREASING:
                return self.way(u)
            if e.fn == "factorial":
                return self.way(u) if self.sign(u) == 1 else None
            if e.fn == "arccos":
                w = self.way(u)
                return None if w is None else -w
            if e.fn == "abs":
                s, w = self.sign(u), self.way(u)
                return None if s is None or w is None else s * w
            if e.fn in ("sin", "tan", "cos"):
                return self._way_of_angle(e.fn, u)
        return None

    def _way_of_product(self, e: Mul | Frac) -> int | None:
        """For factors with a sign: the direction of the sizes."""
        ways: list[int | None] = []
        sign = 1
        for c in e.children():
            s, w = self.sign(c), self.way(c)
            if s is None or w is None:
                return None
            sign *= s
            below = isinstance(e, Frac) and c is e.den
            ways.append(-s * w if below else s * w)
        common = _common(ways)
        return None if common is None else sign * common

    def _way_of_power(self, e: Pow) -> int | None:
        r = rational_value(e.exp)
        s, w = self.sign(e.base), self.way(e.base)
        if r is not None:
            if s is None or w is None:
                return None
            if s > 0:
                return w if r > 0 else -w
            if r.denominator != 1 or s == 0:
                return None
            size = -w if r > 0 else w  # of |u|^r for u < 0
            return -size if r % 2 else size
        above = self.sign(add(e.base, Int(-1)))  # ln of the base
        up = self.way(e.exp)
        if s != 1 or above is None or up is None:
            return None
        if w == 0:
            return above * up
        # e^{v ln u}: the product of v and ln u
        logs = _common([up * (self.sign(e.exp) or 0), (w or 0) * above])
        if w is None or self.sign(e.exp) is None or logs is None:
            return None
        return (self.sign(e.exp) or 0) * above * logs

    def _way_of_angle(self, fn: str, u: Expr) -> int | None:
        """Where the angle stays in ``[0, \\frac{\\pi}{2})``."""
        w = self.way(u)
        if w is None or self.sign(u) not in (0, 1):
            return None
        if self.sign(add(Frac(_PI, Int(2)), Neg(u))) != 1:
            return None
        return -w if fn == "cos" else w

    def _way_by_derivative(self, e: Expr) -> int | None:
        if self.slopes[0] <= 0:
            return None
        self.slopes[0] -= 1
        self.work[0] -= sum(1 for _ in e.walk())
        if self.work[0] < 0:
            return None
        slope = _slope(e, self.n)
        if slope is None:
            return None
        if self.inner is None:
            self.inner = Tendency(self.n, self.start, self.derivatives - 1, self.slopes, self.work)
        return self.inner.sign(slope)

    # -- values ----------------------------------------------------------------------------------
    def defined(self, e: Expr) -> bool:
        """``e`` has a real value, and changes continuously."""
        if e == self.n or not e.children():
            return not isinstance(e, Const) or sign_at(e, self.n, self.start) is not None
        if isinstance(e, Frac) and self.sign(e.den) in (None, 0):
            return False
        if isinstance(e, Root):
            k = rational_value(e.index)
            s = self.sign(e.radicand)
            if k is None or k.denominator != 1 or (k % 2 == 0 and s not in (0, 1)):
                return False
        if isinstance(e, Pow):
            r = rational_value(e.exp)
            s = self.sign(e.base)
            if r is None or r.denominator != 1:
                if s != 1 and not (s == 0 and r is not None and r > 0):
                    return False
            elif r <= 0 and s in (None, 0):
                return False
        if isinstance(e, Apply):
            if not self._function_defined(e):
                return False
        elif not isinstance(e, (Add, Mul, Neg, Frac, Pow, Root)):
            return False
        return all(self.defined(c) for c in e.children())

    def _is_choice(self, e: Apply) -> bool:
        """``\\binom{u}{v}`` with ``0 \\le v \\le u``, a positive number."""
        u, v = e.args
        return self.sign(v) in (0, 1) and self.sign(add(u, Neg(v))) in (0, 1)

    def _function_defined(self, e: Apply) -> bool:
        if e.fn == "binomial":
            return self._is_choice(e)
        if len(e.args) != 1:
            return False
        u = e.args[0]
        if e.fn == "ln":
            return self.sign(u) == 1
        if e.fn == "factorial":
            return self.sign(u) in (0, 1)
        if e.fn in ("exp", "sin", "cos", "arctan", "arsinh", "sinh", "cosh", "tanh", "abs", "erf"):
            return True
        if e.fn == "tan":
            return self._way_of_angle("tan", u) is not None
        if e.fn in ("arcsin", "arccos", "artanh"):
            return self.sign(add(Int(1), Neg(Pow(u, Int(2))))) == 1
        return False

    # -- quotients of polynomials ------------------------------------------------------------------
    def _quotient(self, e: Expr) -> Quotient | None:
        return read_quotient(e, self.n)

    def _rational_sign(self, e: Expr) -> int | None:
        q = self._quotient(e)
        assert q is not None
        return self._polynomial_signs(q)

    def _polynomial_signs(self, q: Quotient) -> int | None:
        """The sign of a quotient without a pole (its denominators are not
        cancelled, so none of them is 0 either)."""
        s = Fraction(self.start)
        out = 1
        for p in reversed(q):
            if not p:
                return 0 if out else None
            if poly.value(p, s) == 0 or poly.count_real_roots(p, s, None):
                return None
            out *= 1 if poly.value(p, s) > 0 else -1
        return out


def _common(ways: list[int | None]) -> int | None:
    """One direction for all (0 goes with both)."""
    if None in ways:
        return None
    known = {w for w in ways if w}
    if not known:
        return 0
    return known.pop() if len(known) == 1 else None


@lru_cache(maxsize=2048)
def _largest(e: Add, n: Sym) -> Expr | None:
    """The only term that can grow faster than all the others: by its values
    far out, so this proves nothing."""
    with mpmath.workdps(15):
        rows = [[v for k in LARGE if (v := mp_value(t, {n: k})) is not None] for t in e.terms]
        if any(len(row) < len(LARGE) for row in rows):
            return None
        near, far = ([abs(row[i]) for row in rows] for i in (0, 1))
        top = max(range(len(rows)), key=lambda i: far[i])
        if not far[top] or any(
            far[i] * near[top] > near[i] * far[top] for i in range(len(rows)) if i != top
        ):
            return None
    return e.terms[top]


@lru_cache(maxsize=2048)
def _together(e: Add, n: Sym) -> Expr | None:
    """``2\\ln n - \\pi\\ln n + 1`` as ``(2 - \\pi)\\ln n + 1``; ``None`` when no
    two terms differ only by a number."""
    groups: dict[Expr, list[Expr]] = {}
    for t in e.terms:
        number, rest = _number_first(t, n)
        groups.setdefault(rest, []).append(number)
    if len(groups) == len(e.terms):
        return None
    return add(*(mul(add(*numbers), rest) for rest, numbers in groups.items()))


def _number_first(e: Expr, n: Sym) -> tuple[Expr, Expr]:
    """The factor of ``e`` that is a number, and the rest."""
    if e.free_of(n):
        return e, Int(1)
    if isinstance(e, Neg):
        number, rest = _number_first(e.arg, n)
        return neg(number), rest
    if isinstance(e, Mul):
        numbers = [f for f in e.factors if f.free_of(n)]
        return mul(*numbers), mul(*(f for f in e.factors if not f.free_of(n)))
    if isinstance(e, Frac):
        (above, top), (below, bottom) = _number_first(e.num, n), _number_first(e.den, n)
        return (
            above if below == Int(1) else Frac(above, below),
            top if bottom == Int(1) else Frac(top, bottom),
        )
    return Int(1), e


@lru_cache(maxsize=4096)
def _slope(e: Expr, n: Sym) -> Expr | None:
    """The derivative, simplified. (Every start asks for the same ones.)"""
    try:
        slope = normalize(plain(derivative(e, n)), CANCEL)
    except NoIntervalError:
        return None
    return slope if sum(1 for _ in slope.walk()) <= SIZE else None


def plain(e: Expr) -> Expr:
    """``\\ln e = 1`` and ``\\sqrt[n]{2} = 2^{1/n}``."""
    kids = e.children()
    new = tuple(plain(c) for c in kids)
    out = e if new == kids else e.rebuild(new)
    if out == Apply("ln", (_E,)):
        return Int(1)
    if isinstance(out, Root) and rational_value(out.index) is None:
        return Pow(out.radicand, Frac(Int(1), out.index))
    if isinstance(out, Apply) and out.fn == "exp":
        return Pow(_E, out.args[0])
    return out


@lru_cache(maxsize=1024)
def read_radical(e: Expr, n: Sym) -> tuple[Quotient, int] | None:
    """``|e|^k`` as a quotient of polynomials, with the least ``k`` that the
    roots in the product ``e`` need."""
    q = read_quotient(e, n)
    if q is not None:
        return q, 1
    if isinstance(e, Neg):
        return read_radical(e.arg, n)
    if isinstance(e, (Mul, Frac)):
        parts = [read_radical(c, n) for c in e.children()]
        known = [p for p in parts if p is not None]
        if len(known) < len(parts):
            return None
        k = lcm(*(m for _, m in known))
        top: poly.Poly = (Fraction(1),)
        low = top
        for i, ((u, v), m) in enumerate(known):
            parts_ = poly.power(u, k // m), poly.power(v, k // m)
            up, down = parts_[::-1] if isinstance(e, Frac) and i else parts_
            top, low = poly.mul(top, up), poly.mul(low, down)
        return (top, low), k
    r = None
    if isinstance(e, Root):
        k_ = rational_value(e.index)
        r = (1 / k_) if k_ else None
        base = e.radicand
    elif isinstance(e, Pow):
        r, base = rational_value(e.exp), e.base
    if r is None or r.denominator > 12 or abs(r.numerator) > 60:
        return None
    inner = read_radical(base, n)
    if inner is None:
        return None
    (u, v), m = inner
    if r < 0:
        u, v = v, u
    size = abs(r.numerator)
    return (poly.power(u, size), poly.power(v, size)), m * r.denominator


@lru_cache(maxsize=1024)
def read_quotient(e: Expr, n: Sym) -> Quotient | None:
    """``e`` as a quotient of two polynomials in ``n`` with rational
    coefficients, not cancelled."""
    one: poly.Poly = (Fraction(1),)
    v = rational_value(e)
    if v is not None:
        return poly.trim([v]), one
    if e == n:
        return (Fraction(0), Fraction(1)), one
    if isinstance(e, Neg):
        q = read_quotient(e.arg, n)
        return None if q is None else (poly.scale(q[0], Fraction(-1)), q[1])
    if isinstance(e, (Add, Mul, Frac)):
        parts = [read_quotient(c, n) for c in e.children()]
        known = [q for q in parts if q is not None]
        if len(known) < len(parts):
            return None
        out = known[0]
        for q in known[1:]:
            if isinstance(e, Add):
                if out[1] == q[1]:
                    out = poly.add(out[0], q[0]), out[1]
                else:
                    top = poly.add(poly.mul(out[0], q[1]), poly.mul(q[0], out[1]))
                    out = top, poly.mul(out[1], q[1])
            elif isinstance(e, Mul):
                out = poly.mul(out[0], q[0]), poly.mul(out[1], q[1])
            else:
                out = poly.mul(out[0], q[1]), poly.mul(out[1], q[0])
        return out if out[1] else None
    if isinstance(e, Pow):
        k = rational_value(e.exp)
        base = read_quotient(e.base, n)
        if base is None or k is None or k.denominator != 1 or abs(k) > 60:
            return None
        if k < 0:
            base = base[1], base[0]
        if not base[1]:
            return None
        return poly.power(base[0], abs(int(k))), poly.power(base[1], abs(int(k)))
    return None


# -- statements for every whole number from N on ---------------------------------------------------
@lru_cache(maxsize=2048)
def sign_from(e: Expr, n: Sym, first: int, *, weak: bool = False) -> int | None:
    """The sign of ``e`` for every whole ``n \\ge first``; with ``weak`` it
    may also be 0 at some of them."""
    return _sign_with(e, n, first, [WORK], weak=weak)


def _sign_with(e: Expr, n: Sym, first: int, work: list[int], *, weak: bool) -> int | None:
    e = plain(e)
    forms = list(dict.fromkeys((e, normalize(e, CANCEL))))
    near = [sign_at(e, n, first + i) for i in range(4)]
    if None in near or len({s for s in near if s}) > 1 or (0 in near and any(near) and not weak):
        return None
    checked: list[int] = []
    for more in STARTS:
        for form in forms:
            s = Tendency(n, first + more, work=work).sign(form)
            if s is None or (s == 0 and more):
                continue
            while len(checked) < more:
                at = sign_at(e, n, first + len(checked))
                if at != s and not (weak and at == 0):
                    return None
                checked.append(at)
            return s
    return None


@lru_cache(maxsize=1024)
def _swings(e: Expr, n: Sym) -> bool:
    """A sine or a cosine of something without a finite limit, or a power
    of a negative number, ``(-1)^n`` or ``(-2)^n``."""
    if _signed_power(e, n):
        return True
    if not isinstance(e, Apply) or e.fn not in ("sin", "cos") or e.free_of(n):
        return False
    try:
        return answered(n, lambda x: limit(x.of(e.args[0])))[0] != 0
    except (OscillationError, UndecidedError, UnsupportedError):
        return True


def _signed_power(e: Expr, n: Sym) -> bool:
    base = rational_value(e.base) if isinstance(e, Pow) and not e.exp.free_of(n) else None
    return base is not None and base < 0


def _amplitude(e: Expr) -> Expr:
    """The size that a wave never exceeds: 1, and ``2^n`` for ``(-2)^n``."""
    base = rational_value(e.base) if isinstance(e, Pow) else Fraction(-1)
    return Int(1) if base == -1 or base is None else Pow(num(-base), e.children()[1])


def oscillates(e: Expr, n: Sym) -> bool:
    """A sine or a cosine of ``n``, or a power of a negative number, stands
    in ``e``."""
    return any(_swings(node, n) for _, node in e.walk())


def bound(e: Expr, n: Sym, first: int, *, up: bool) -> Expr | None:
    """An expression without the sines and cosines of ``e`` that is at least
    ``e`` (``up``) or at most ``e``: ``-1 \\le \\sin n \\le 1``."""
    if not oscillates(e, n):
        return e
    if _swings(e, n):
        return _amplitude(e) if up else neg(_amplitude(e))
    if isinstance(e, Neg):
        inner = bound(e.arg, n, first, up=not up)
        return None if inner is None else neg(inner)
    if isinstance(e, Add):
        parts = [bound(t, n, first, up=up) for t in e.terms]
        return None if None in parts else add(*(p for p in parts if p is not None))
    if isinstance(e, Apply) and e.fn == "abs":
        return _size(e.args[0], n, first) if up else Int(0)
    if isinstance(e, Apply) and e.fn in _INCREASING:
        inner = bound(e.args[0], n, first, up=up)
        return None if inner is None else Apply(e.fn, (inner,))
    if isinstance(e, Pow) and e.base.free_of(n) and not _signed_power(e, n):
        # e^{\\sin n} \\le e^1
        grows = sign_from(add(e.base, Int(-1)), n, first)
        if grows not in (1, -1) or sign_from(e.base, n, first) != 1:
            return None
        inner = bound(e.exp, n, first, up=up == (grows > 0))
        return None if inner is None else Pow(e.base, inner)
    if isinstance(e, Pow) and not oscillates(e.exp, n) and not e.exp.free_of(n):
        # 0 < u \\le h and k \\ge 0: u^k \\le h^k
        low, high = (bound(e.base, n, first, up=way) for way in (False, True))
        if low is None or high is None or sign_from(low, n, first) != 1:
            return None
        if sign_from(e.exp, n, first, weak=True) not in (0, 1):
            return None
        return Pow(high if up else low, e.exp)
    if isinstance(e, Pow) and not oscillates(e.exp, n):
        r = rational_value(e.exp)
        size = _size(e.base, n, first)
        if r is None or r.denominator != 1 or r <= 0 or size is None:
            return None
        whole = size if size == Int(1) else Pow(size, e.exp)
        return whole if up else (neg(whole) if r % 2 else Int(0))
    if isinstance(e, Frac) and oscillates(e.den, n):
        low, high = (bound(e.den, n, first, up=way) for way in (False, True))
        if low is None or high is None or sign_from(low, n, first) != 1:
            return None
        return bound(Frac(e.num, low if up else high), n, first, up=up)
    if isinstance(e, (Mul, Frac)):
        return _bound_of_product(e, n, first, up=up)
    return None


def _bound_of_product(e: Mul | Frac, n: Sym, first: int, *, up: bool) -> Expr | None:
    parts = e.children()
    moving = [c for c in parts if oscillates(c, n)]
    sign = 1
    for c in parts:
        if c not in moving:
            sign *= sign_from(c, n, first) or 0
    if sign == 0:
        return None
    if len(moving) == 1:
        inner = bound(moving[0], n, first, up=up == (sign > 0))
        if inner is None:
            return None
        return e.rebuild(tuple(inner if c is moving[0] else c for c in parts))
    size = _size(e, n, first)
    if size is None:
        return None
    return size if up else neg(size)


def _size(e: Expr, n: Sym, first: int) -> Expr | None:
    """A bound of ``|e|`` without sines and cosines."""
    if _swings(e, n):
        return _amplitude(e)
    if not oscillates(e, n):
        s = sign_from(e, n, first)
        return Apply("abs", (e,)) if s is None else (neg(e) if s < 0 else e)
    if isinstance(e, Neg) or (isinstance(e, Apply) and e.fn == "abs"):
        return _size(e.children()[0], n, first)
    if isinstance(e, Pow) and (k := rational_value(e.exp)) is not None and k > 0:
        inside = _size(e.base, n, first) if k.denominator == 1 else None
        if inside is not None:
            return inside if inside == Int(1) else Pow(inside, e.exp)
    below_is_known = not isinstance(e, Frac) or not _swings_in_size(e.den, n)
    if isinstance(e, (Mul, Frac)) and below_is_known:
        parts = [_size(c, n, first) for c in e.children()]
        return None if None in parts else e.rebuild(tuple(p for p in parts if p is not None))
    ends = [bound(e, n, first, up=way) for way in (False, True)]
    if ends[0] is not None and sign_from(ends[0], n, first) == 1:
        return ends[1]
    if isinstance(e, Add):  # |a + b| \\le |a| + |b|
        sizes = [_size(t, n, first) for t in e.terms]
        return None if None in sizes else add(*(s for s in sizes if s is not None))
    return None


def _swings_in_size(e: Expr, n: Sym) -> bool:
    """Whether ``|e|`` has a sine or a cosine of ``n`` in it: not so for a
    product with ``(-1)^n`` or ``(-2)^n``, whose size is known exactly."""
    if _signed_power(e, n):
        return False
    if isinstance(e, (Mul, Frac, Neg)):
        return any(_swings_in_size(c, n) for c in e.children())
    return oscillates(e, n)


@lru_cache(maxsize=1024)
def at_most(a: Expr, b: Expr, n: Sym, first: int) -> bool:
    """A proof of ``a \\le b`` for every whole ``n \\ge first``."""
    if oscillates(a, n) or oscillates(b, n):
        high, low = bound(a, n, first, up=True), bound(b, n, first, up=False)
        return high is not None and low is not None and at_most(high, low, n, first)
    return _by_sign(a, b, n, first, [COMPARE_WORK]) or stays_below(a, b, n, first)


def _by_sign(a: Expr, b: Expr, n: Sym, first: int, left: list[int]) -> bool:
    """The sign of ``b - a``, or of ``\\frac{b}{a} - 1`` for positive ones."""

    def sign(e: Expr, *, weak: bool = False) -> int | None:
        share = min(WORK, max(left[0], 0))
        own = [share]
        found = _sign_with(e, n, first, own, weak=weak)
        left[0] -= share - own[0]
        return found

    if sign(add(b, neg(a)), weak=True) in (0, 1):
        return True
    parts = [(x.num, x.den) if isinstance(x, Frac) else (x, Int(1)) for x in (a, b)]
    tops, lows = zip(*parts, strict=True)
    if all(sign(d) == 1 for d in lows):
        cross = add(mul(tops[1], lows[0]), neg(mul(tops[0], lows[1])))
        if sign(cross, weak=True) in (0, 1):
            return True
    if sign(a) != 1 or sign(b) != 1:
        return False
    quotient = normalize(cancel_factorials(Frac(b, a)), CANCEL)
    if sign(add(quotient, Int(-1)), weak=True) in (0, 1):
        return True
    if isinstance(quotient, Frac) and sign(quotient.den) == 1:
        cross = add(quotient.num, neg(quotient.den))
        if sign(cross, weak=True) in (0, 1):
            return True
    return False


@lru_cache(maxsize=512)
def stays_below(a: Expr, b: Expr, n: Sym, first: int) -> bool:
    """A proof of ``a \\le b`` for positive ``a`` and ``b`` by induction:
    ``\\frac{a}{b}`` is at most 1 up to some ``s`` and falls from there on."""
    if sign_from(a, n, first, weak=True) not in (0, 1) or sign_from(b, n, first) != 1:
        return False
    quotient = normalize(cancel_factorials(Frac(a, b)), CANCEL)
    left = TRIES
    for more in STARTS[:-1]:
        if sign_at(add(Int(1), neg(quotient)), n, first + more) not in (0, 1):
            return False
        if not _seems_to_fall(quotient, n, first + more):
            continue
        left -= 1
        if left < 0:
            return False
        if falls_from(quotient, n, first + more):
            checked = (sign_at(add(Int(1), neg(quotient)), n, first + i) for i in range(more))
            return all(s in (0, 1) for s in checked)
    return False


def _seems_to_fall(b: Expr, n: Sym, first: int) -> bool:
    """``b_{n+1} \\le b_n`` at the first four places."""
    drop = add(b, Neg(substitute(b, {n: add(n, Int(1))})))
    return all(sign_at(drop, n, first + i) in (0, 1) for i in range(4))


@lru_cache(maxsize=1024)
def falls_from(b: Expr, n: Sym, first: int) -> bool:
    """A proof of ``b_{n+1} \\le b_n`` for every whole ``n \\ge first``."""
    b = plain(b)
    after = substitute(b, {n: add(n, Int(1))})
    drop = add(b, Neg(after))
    work = [FALL_WORK]
    if not _seems_to_fall(b, n, first):
        return False
    if not has_combinatorial(b):
        for more in STARTS:
            if Tendency(n, first + more, work=work).way(b) in (0, -1):
                return all(sign_at(drop, n, first + i) in (0, 1) for i in range(more))
    if oscillates(b, n):
        return at_most(after, b, n, first)
    return _by_sign(after, b, n, first, work)


__all__ = [
    "Tendency",
    "at_most",
    "bound",
    "falls_from",
    "oscillates",
    "read_quotient",
    "sign_at",
    "sign_from",
    "stays_below",
]
