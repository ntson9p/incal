r"""What a limit rests on: the behaviour of each part of an expression as the
variable approaches the limit point (docs/06 §3).

:func:`analyze` reads an expression bottom up and returns a :class:`Fact`
for it: the limit (a finite exact value, ``∞`` or ``-∞``), from which side a
finite limit is approached, how fast a part tends to 0 or ``∞``, and the
rule that gives it. Facts are exact and deterministic: there is no guessing
and no sampling, and a part this module cannot read makes the whole
analysis give up (``None``); the caller then shows no limit steps. Every
step built from a fact is checked by the verifier, which evaluates the
limit numerically on its own.

The rules, cheapest first:

* **continuity**: constants, the variable at a finite point, sums,
  products, quotients with a nonzero denominator, powers and the
  elementary functions where they are continuous: the limit is the value
  (``\lim_{s\to 0^+} (2 - 2\sqrt{s}) = 2``; ``\sqrt{u}`` at ``u = 0`` needs
  ``u ≥ 0`` on the side of the approach);
* **rational functions** at ``±∞`` by their dominant terms, and at a
  finite point by the multiplicity of the zeros of the numerator and the
  denominator (``\frac{1}{(t-1)^2} → ∞``);
* **standard limits** of the elementary functions: ``e^u → ∞`` and ``→ 0``,
  ``\ln u → ∞`` (``u → ∞``) and ``→ -∞`` (``u → 0^+``),
  ``\arctan u → ±\frac{\pi}{2}``, ``\operatorname{erf} u → ±1``,
  ``\operatorname{Si} u → ±\frac{\pi}{2}``, ``\tanh u → ±1``; ``\sin u`` and
  ``\cos u`` have no limit as ``u → ±∞`` but stay bounded;
* **limit laws** for sums, products and quotients whose parts have limits
  that do not form an indeterminate expression: ``c + ∞ = ∞``,
  ``c · ∞ = ±∞`` (``c ≠ 0``), ``\frac{c}{0^±} = ±∞``, ``\frac{c}{∞} = 0``;
* **growth**: in a product of the form ``0 · ∞`` (or a quotient
  ``\frac{∞}{∞}``, ``\frac{0}{0}``) every part that tends to 0 or ``∞``
  behaves like ``e^{aT} T^b (\ln T)^c`` (:class:`Order`, ``T = |t|`` at
  ``±∞`` and ``T = \frac{1}{|t - p|}`` at ``p``), and the orders add up:
  exponentials dominate powers, which dominate logarithms
  (``t^2 e^{-t} → 0``, ``\frac{\ln t}{t} → 0``, ``s \ln s → 0``); for a
  sequence, ``n!`` and ``n^n`` dominate exponentials (``\frac{2^n}{n!} → 0``);
* **squeeze**: a bounded part (``2\sin t + \cos t``, ``|…| ≤ 3``) times a part
  that tends to 0 tends to 0;
* **the standard limits** of :mod:`.standard` (P3.4): a quotient
  ``\frac{N(u)}{u^m}`` or ``\frac{u^m}{N(u)}`` with ``u → 0`` and ``u ≠ 0``
  near the point (``\frac{\sin 3t}{3t} → 1``,
  ``\frac{1 - \cos t}{t^2} → \frac{1}{2}``); inside a product such a
  quotient is one factor.

``∞ - ∞`` and growth orders that cancel exactly are not resolved here
(Phase 3 adds common denominators, conjugates and L'Hôpital's rule).

A parameter (a symbol other than the variable) may be 0, so dividing by an
expression in the parameters, or by a part whose limit is one, holds only
where that expression is not 0: the fact states it as a condition
(``b ≠ 0`` for ``\frac{\cos ax}{b}``), and so does every fact that rests
on it. An expression whose normal form is 0 is 0 for every value, and is
never divided by.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field, replace
from fractions import Fraction
from functools import total_ordering

import mpmath

from incal.algebra import poly
from incal.algebra.terms import normalize, sign_of
from incal.algebra.values import evaluate
from incal.core.rules import Context
from incal.core.search import best
from incal.core.steps import Param
from incal.ir.build import PI, add, mul, num, sub
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Domain,
    Expr,
    Frac,
    Int,
    Limit,
    Mul,
    Ne,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.ir.subst import substitute
from incal.solvers.integral.common import FULL, as_poly, depends, rational
from incal.solvers.limit.standard import standard
from incal.verify.evaluate import mp_value
from incal.verify.given import sign_given
from incal.verify.limits import infinity_sign

INF = Const(ConstKind.INF)
NEG_INF = Const(ConstKind.NEG_INF)
E = Const(ConstKind.E)

DIGITS = 40
TINY = mpmath.mpf(10) ** (10 - DIGITS)
GRID = 10**30
"""Irrational exponents are compared as fractions with this denominator."""
CLOSE = Fraction(1, 10**20)
"""A sum of exponents smaller than this is 0 (or too close to 0 to tell)."""


# -- where the variable goes ----------------------------------------------------------------------
@dataclass(frozen=True)
class Approach:
    """``var → point``: ``direction`` is ``+1`` from above (``t → p^+``) or
    towards ``+∞``, ``-1`` from below or towards ``-∞``."""

    var: Sym
    point: Expr
    direction: int
    given: tuple[Expr, ...] = ()
    """What the question gives for its letters: ``a > 1``."""

    @property
    def infinite(self) -> bool:
        """True for ``±∞``."""
        return infinity_sign(self.point) != 0


MAX_FACTORED = 10**6
"""The largest base whose logarithm a rate takes apart into primes."""


@total_ordering
@dataclass(frozen=True)
class Rate:
    """An exponential rate ``q + Σ k_p \\ln p`` (``q`` and ``k_p`` rational,
    ``p`` prime): ``e^{qT}`` grows like ``e^{qT}``, ``3^T`` like
    ``e^{T \\ln 3}``. The logarithms of the primes and 1 are independent
    over the rationals (``e^q`` is transcendental for a rational ``q ≠ 0``),
    so a rate is 0 only when every coefficient is: equality is exact
    (``4^T`` and ``2^{2T}`` have the same rate), and the sign of a nonzero
    rate is read numerically."""

    q: Fraction = Fraction(0)
    logs: tuple[tuple[int, Fraction], ...] = ()
    """``(p, k_p)`` by increasing prime, no zero coefficient."""

    @staticmethod
    def of(q: Fraction | int) -> Rate:
        return Rate(Fraction(q))

    @staticmethod
    def log(a: Fraction) -> Rate | None:
        """``\\ln a`` for a rational ``a > 0`` (``None`` when ``a`` is too
        large to take apart)."""
        if a <= 0 or max(a.numerator, a.denominator) > MAX_FACTORED:
            return None
        logs: dict[int, Fraction] = {}
        for n, sign in ((a.numerator, 1), (a.denominator, -1)):
            for prime, k in prime_powers(n):
                logs[prime] = logs.get(prime, Fraction(0)) + sign * k
        return Rate(Fraction(0), _sorted_logs(logs))

    def __add__(self, other: Rate) -> Rate:
        logs = dict(self.logs)
        for prime, k in other.logs:
            logs[prime] = logs.get(prime, Fraction(0)) + k
        return Rate(self.q + other.q, _sorted_logs(logs))

    def __mul__(self, k: Fraction | int) -> Rate:
        return Rate(self.q * k, _sorted_logs({p: c * k for p, c in self.logs}))

    def __neg__(self) -> Rate:
        return self * -1

    def __bool__(self) -> bool:
        return bool(self.q) or bool(self.logs)

    def sign(self) -> int:
        """``1``, ``-1`` or ``0``."""
        if not self.logs:
            return (self.q > 0) - (self.q < 0)
        digits = 30
        while True:  # nonzero: enough digits show its sign
            with mpmath.workdps(digits):
                v = mpmath.mpf(self.q.numerator) / self.q.denominator
                for prime, k in self.logs:
                    v += mpmath.mpf(k.numerator) / k.denominator * mpmath.log(prime)
                if abs(v) > mpmath.mpf(10) ** (10 - digits):
                    return 1 if v > 0 else -1
            digits *= 2

    def __lt__(self, other: object) -> bool:
        other_rate = _as_rate(other)
        if other_rate is None:
            return NotImplemented
        return (self + -other_rate).sign() < 0

    def __eq__(self, other: object) -> bool:
        other_rate = _as_rate(other)
        if other_rate is None:
            return NotImplemented
        return self.q == other_rate.q and self.logs == other_rate.logs

    def __hash__(self) -> int:
        return hash((self.q, self.logs))


def _as_rate(e: object) -> Rate | None:
    if isinstance(e, Rate):
        return e
    if isinstance(e, (int, Fraction)):
        return Rate.of(e)
    return None


def _sorted_logs(logs: dict[int, Fraction]) -> tuple[tuple[int, Fraction], ...]:
    return tuple((p, k) for p, k in sorted(logs.items()) if k)


def prime_powers(n: int) -> list[tuple[int, int]]:
    """``n = ∏ p^k`` (trial division; ``n ≤`` :data:`MAX_FACTORED`)."""
    out: list[tuple[int, int]] = []
    p = 2
    while p * p <= n:
        k = 0
        while n % p == 0:
            n //= p
            k += 1
        if k:
            out.append((p, k))
        p += 1
    if n > 1:
        out.append((n, 1))
    return out


@dataclass(frozen=True, order=True)
class Order:
    """``|g| ≈ C e^{wT \\ln T} e^{aT} T^b (\\ln T)^c`` as ``T → ∞`` (compared
    lexicographically: factorials and ``T^T``, then exponentials, then
    powers, then logarithms; the exponential rate ``a`` may hold logarithms,
    ``3^T = e^{T \\ln 3}``)."""

    w: Fraction = Fraction(0)
    a: Rate = Rate()
    b: Fraction = Fraction(0)
    c: Fraction = Fraction(0)

    def plus(self, other: Order) -> Order:
        """The order of a product."""
        return Order(self.w + other.w, self.a + other.a, self.b + other.b, self.c + other.c)

    def times(self, k: Fraction) -> Order:
        """The order of a power."""
        return Order(self.w * k, self.a * k, self.b * k, self.c * k)

    def sign(self) -> int:
        """``-1``: tends to 0; ``1``: to ``∞``; ``0``: neither decides."""
        for part in (self.w, self.a, self.b, self.c):
            if part:
                if isinstance(part, Fraction) and abs(part) < CLOSE:
                    return 0  # rounded irrational exponents that cancel
                return 1 if part > 0 else -1
        return 0


FLAT = Order()
"""The order of a part with a finite nonzero limit."""


@dataclass(frozen=True)
class Fact:
    """What is known about ``expr`` near the point."""

    expr: Expr
    value: Expr | None
    """The limit: a finite exact value, ``∞`` or ``-∞``; ``None`` for a
    bounded part without a limit (``\\sin t`` as ``t → ∞``)."""
    combo: Expr | None = None
    """For a part whose limit follows from the limits of its own parts by
    the limit laws (``skeleton``): the expression with each part replaced by
    its limit (``1 - 0``); shown before it is worked out."""
    side: int = 0
    """A finite limit is approached from above (``1``), from below
    (``-1``), or this is not known or the part is constant (``0``)."""
    order: Order | None = None
    """For the limits 0 and ``±∞``: how fast (``None``: not known)."""
    bound: Fraction | None = None
    """For a part without a limit: ``|expr| ≤ bound`` near the point."""
    continuous: bool = False
    """The limit is the value at the (finite) point, by continuity."""
    skeleton: bool = False
    rule: str = ""
    message: str = ""
    params: tuple[tuple[str, Param], ...] = ()
    parts: tuple[Fact, ...] = ()
    """The facts this one rests on, to be shown as sub-steps."""
    shown: bool = True
    """False for facts too plain to show on their own (constants, the
    variable, linear expressions)."""
    constant: bool = False
    conditions: tuple[Expr, ...] = ()
    """What the parameters must satisfy for the fact to hold (``b ≠ 0``):
    its own and those of every fact it rests on, without repeats."""

    @property
    def infinite(self) -> int:
        """``1``/``-1`` for ``±∞``, else 0."""
        return 0 if self.value is None else infinity_sign(self.value)

    @property
    def finite(self) -> bool:
        """A finite limit."""
        return self.value is not None and not self.infinite


# -- entry point -------------------------------------------------------------------------------
def analyze(g: Expr, at: Approach) -> Fact | None:
    """The fact for ``g`` as ``at.var`` approaches ``at.point``, or ``None``
    when the rules here cannot tell."""
    return _Analyzer(at).fact(g)


@dataclass
class _Analyzer:
    at: Approach
    memo: dict[Expr, Fact | None] = field(default_factory=dict)
    frames: list[list[Expr]] = field(default_factory=list)
    """For each fact being worked out, the conditions of the facts it
    asked for so far (a fact holds only where those of its parts do)."""

    def fact(self, g: Expr) -> Fact | None:
        if g in self.memo:
            return self._used(self.memo[g])
        self.memo[g] = None  # no cycles
        self.frames.append([])
        try:
            found = self._fact(g)
            if found is not None and found.value is not None and rational(found.value) == 0:
                found = self._refined(g, found)
        finally:
            asked = self.frames.pop()
        if found is not None:
            conditions = tuple(dict.fromkeys((*found.conditions, *asked)))
            if conditions != found.conditions:
                found = replace(found, conditions=conditions)
        self.memo[g] = found
        return self._used(found)

    def _used(self, found: Fact | None) -> Fact | None:
        """``found``, its conditions noted for the fact that asked for it.
        A fact asked for and then not used still adds its conditions: the
        conditions stated may be more than needed, never fewer."""
        if found is not None and found.conditions and self.frames:
            self.frames[-1].extend(found.conditions)
        return found

    def _refined(self, g: Expr, found: Fact) -> Fact:
        """A part that tends to 0 and is the numerator of a standard limit,
        ``N(u) ≈ c u^m``: its order is ``m`` times that of ``u``, and its
        side that of ``c u^m`` (``e^t - 1`` tends to 0 like ``t``)."""
        if found.order is not None and found.side:
            return found
        s = standard(g, self.at.var)
        if s is None:
            return found
        inner = self.fact(s.u)
        if inner is None or inner.value is None or rational(inner.value) != 0:
            return found
        c = _sign(_exact(s.value))
        if not c:
            return found
        side = c * (inner.side if s.m % 2 else 1)
        order = None if inner.order is None else inner.order.times(Fraction(s.m))
        return replace(
            found,
            side=found.side or (side if inner.side or s.m % 2 == 0 else 0),
            order=found.order or order,
        )

    # -- dispatch --------------------------------------------------------------------------------
    def _fact(self, g: Expr) -> Fact | None:
        t = self.at.var
        if not depends(g, t):
            return Fact(g, g, combo=g, continuous=True, skeleton=True, shown=False, constant=True)
        if g == t:
            return self._variable()
        found = self._rational(g)
        if found is not None:
            return found
        if isinstance(g, Frac):
            found = self._standard_ratio(g)
            if found is not None:
                return found
        if isinstance(g, Neg):
            return self._negation(g)
        if isinstance(g, Add):
            return self._sum(g)
        if isinstance(g, (Mul, Frac)):
            return self._product(g)
        if isinstance(g, Pow):
            if g.base == E and depends(g.exp, t):
                return self._exponential(g, g.exp)
            if not depends(g.base, t):
                return self._constant_base(g)
            k = rational(g.exp)
            if k is None and not depends(g.exp, t):
                real = _real_number(g.exp)
                if real is None:
                    return self._parametric_power(g)
                return self._power(g, g.base, real, odd_root=False, real=True)
            if k is None and self.sequence:
                return self._tower(g)
            if k is None or depends(g.base, t) is False:
                return None
            return self._power(g, g.base, k, odd_root=False)
        if isinstance(g, Root):
            k = rational(g.index)
            if k is None or k.denominator != 1 or k < 2:
                return None
            return self._power(g, g.radicand, Fraction(1, int(k)), odd_root=k % 2 == 1)
        if isinstance(g, Apply) and len(g.args) == 1:
            if g.fn == "exp":
                return self._exponential(g, g.args[0])
            if g.fn == "factorial":
                return self._factorial(g) if self.sequence else None
            return self._function(g)
        if isinstance(g, Apply) and g.fn == "log" and not depends(g.args[0], t):
            return self._other_logarithm(g)
        return None

    # -- leaves ------------------------------------------------------------------------------------
    def _variable(self) -> Fact:
        at, t = self.at, self.at.var
        if at.infinite:
            value = INF if at.direction > 0 else NEG_INF
            return Fact(
                t,
                value,
                order=Order(b=Fraction(1)),
                rule="lim.variable",
                message="lim-variable",
                params=_params({"t": t, "value": value}),
                shown=False,
            )
        zero = rational(at.point) == 0
        order = Order(b=Fraction(-1)) if zero else (None if _parametric(at.point) else FLAT)
        return Fact(
            t,
            at.point,
            combo=at.point,
            side=at.direction,
            order=order,
            continuous=True,
            skeleton=True,
            shown=False,
        )

    def _rational(self, g: Expr) -> Fact | None:
        """A rational function of the variable with rational coefficients."""
        t, at = self.at.var, self.at
        top, bottom = (g.num, g.den) if isinstance(g, Frac) else (g, Int(1))
        p, q = as_poly(top, t), as_poly(bottom, t)
        if p is None or q is None or not q or (poly.degree(p) < 1 and poly.degree(q) < 1):
            return None
        if not p:
            return None  # the zero polynomial: a constant (handled elsewhere)
        linear = poly.degree(q) == 0 and poly.degree(p) == 1
        if at.infinite:
            return self._rational_at_infinity(g, p, q, linear=linear)
        point = rational(at.point)
        if point is None or _inner_pole((top, bottom), t, point):
            return None  # x/x reads as 1, but it is undefined at 0
        return self._rational_at_point(g, p, q, point, linear=linear)

    def _rational_at_infinity(self, g: Expr, p: poly.Poly, q: poly.Poly, *, linear: bool) -> Fact:
        t, d = self.at.var, self.at.direction
        dp, dq = poly.degree(p), poly.degree(q)
        lead = p[-1] / q[-1]
        excess = dp - dq
        lead_expr = (
            _monomial(lead, dp, t)
            if dq == 0
            else Frac(_monomial(p[-1], dp, t), _monomial(q[-1], dq, t))
        )
        size = t if d > 0 else Apply("abs", (t,))
        params: dict[str, Param] = {"f": g, "lead": lead_expr, "t": size}
        if excess > 0:
            sign = (1 if lead > 0 else -1) * d**excess
            value: Expr = INF if sign > 0 else NEG_INF
            order = Order(b=Fraction(excess))
            side = 0
        elif excess == 0:
            value = num(lead)
            order = FLAT
            rest = poly.sub(p, poly.scale(q, lead))
            if rest:
                gap = poly.degree(rest) - dq
                side = (1 if rest[-1] / q[-1] > 0 else -1) * d ** abs(gap)
            else:
                side = 0
        else:
            value = Int(0)
            order = Order(b=Fraction(excess))
            side = (1 if lead > 0 else -1) * d ** abs(excess)
        params["value"] = value
        return Fact(
            g,
            value,
            side=side,
            order=order,
            rule="lim.rational_infinity" if dp or not dq else "lim.quotient_zero",
            message="lim-rational-infinity" if dp or not dq else "lim-quotient-zero",
            params=_params(params),
            shown=not linear,
        )

    def _rational_at_point(
        self, g: Expr, p: poly.Poly, q: poly.Poly, point: Fraction, *, linear: bool
    ) -> Fact | None:
        t, d = self.at.var, self.at.direction
        m, p1 = _divide_out(p, point)
        n, q1 = _divide_out(q, point)
        c = _at(p1, point) / _at(q1, point)
        excess = m - n
        params: dict[str, Param] = {"f": g, "t": t, "p": self.at.point}
        if excess == 0:
            value = num(c)
            rest = poly.sub(p1, poly.scale(q1, c))
            if rest:
                k, r1 = _divide_out(rest, point)
                lead = _at(r1, point) / _at(q1, point)
                side = (1 if lead > 0 else -1) * d**k
            else:
                side = 0
            if n == 0:  # continuous at the point
                return Fact(
                    g,
                    value,
                    combo=substitute(g, {t: self.at.point}),
                    side=side,
                    order=FLAT if c else None,
                    continuous=True,
                    skeleton=True,
                    shown=False,
                )
            params["value"] = value
            params["factor"] = _power_of(t, point, n)
            return Fact(
                g,
                value,
                side=side,
                order=FLAT,
                rule="lim.rational_cancel",
                message="lim-rational-cancel",
                params=_params(params),
            )
        sign = (1 if c > 0 else -1) * d ** abs(excess)
        if excess > 0:
            continuous = n == 0
            fact = Fact(
                g,
                Int(0),
                combo=substitute(g, {t: self.at.point}) if continuous else None,
                side=sign,
                order=Order(b=Fraction(-excess)),
                continuous=continuous,
                skeleton=continuous,
                rule="" if continuous else "lim.rational_cancel",
                message="" if continuous else "lim-rational-cancel",
                shown=not (continuous or linear),
            )
            if not continuous:
                params["value"] = Int(0)
                params["factor"] = _power_of(t, point, n)
                fact = replace(fact, params=_params(params))
            return fact
        value = INF if sign > 0 else NEG_INF
        params["value"] = value
        params["denominator"] = poly_value_expr(g)
        return Fact(
            g,
            value,
            order=Order(b=Fraction(-excess)),
            rule="lim.rational_pole",
            message="lim-rational-pole",
            params=_params(params),
        )

    # -- sums -------------------------------------------------------------------------------------
    def _negation(self, g: Neg) -> Fact | None:
        inner = self.fact(g.arg)
        if inner is None:
            return None
        if inner.value is None:
            return replace(inner, expr=g, parts=(inner,) if inner.shown else inner.parts)
        if inner.infinite:
            value = NEG_INF if inner.infinite > 0 else INF
            return Fact(
                g,
                value,
                order=inner.order,
                rule="lim.negation",
                message="lim-negation",
                params=_params({"u": g.arg, "value": inner.value, "result": value}),
                parts=_shown(inner),
            )
        return Fact(
            g,
            _exact(Neg(inner.value)),
            combo=Neg(_combo(inner)),
            side=-inner.side,
            order=inner.order,
            continuous=inner.continuous,
            skeleton=True,
            parts=_parts_of(inner),
            shown=False,
        )

    def _sum(self, g: Add) -> Fact | None:
        facts = [self.fact(term) for term in g.terms]
        if any(f is None for f in facts):
            return None
        terms = [f for f in facts if f is not None]
        signs = {f.infinite for f in terms if f.infinite}
        if signs == {1, -1}:
            return None  # ∞ - ∞
        if signs:
            (sign,) = signs
            infinite = [f for f in terms if f.infinite]
            value: Expr = INF if sign > 0 else NEG_INF
            return Fact(
                g,
                value,
                order=_largest([f.order for f in infinite]),
                rule="lim.sum_infinite",
                message="lim-sum-infinite",
                params=_params({"u": _listed([f.expr for f in infinite]), "value": value}),
                parts=tuple(p for f in infinite for p in _shown(f)),
            )
        if any(f.value is None for f in terms):
            bound = Fraction(0)
            for f in terms:
                c = rational(f.expr) if f.constant else None
                if f.value is None and f.bound is not None:
                    bound += f.bound
                elif c is not None:
                    bound += abs(c)
                else:
                    return None
            return Fact(g, None, bound=bound, rule="lim.bounded", parts=())
        combo = Add(tuple(_combo(f) for f in terms))
        value = _exact(combo)
        moving = [f for f in terms if not f.constant]
        sides = {f.side for f in moving}
        side = sides.pop() if len(sides) == 1 else 0
        order: Order | None = None
        if rational(value) == 0:
            order = (
                _largest([f.order for f in moving])
                if all(rational(f.value or INF) == 0 for f in moving)
                else None
            )
        elif value != INF and not _unknown(value):
            order = FLAT
        return Fact(
            g,
            value,
            combo=combo,
            side=side,
            order=order,
            continuous=all(f.continuous for f in terms),
            skeleton=True,
            parts=tuple(p for f in terms for p in _parts_of(f)),
            shown=False,
        )

    # -- products and quotients ----------------------------------------------------------------
    def _product(self, g: Expr) -> Fact | None:
        t = self.at.var
        factors: list[tuple[Expr, int]] = []
        if not _factors(g, 1, factors, keep=lambda e: e is not g and self._kept_whole(e)):
            return None
        constants = [f for f, k in factors if not depends(f, t)]
        if any(k < 0 for f, k in factors if f in constants and rational(f) == 0):
            return None
        sign = 1
        divisors: list[Expr] = []
        for f, k in factors:
            if not depends(f, t):
                s = _sign(f)
                if s is None and _parametric(f):
                    # a parameter of unknown sign (possibly 0): the side of
                    # the product and the sign of an infinite one are unknown;
                    # dividing by it needs it not to be 0
                    if k < 0:
                        if _identically_zero(f):
                            return None
                        divisors.append(f)
                    sign = 0
                    continue
                if s is None or s == 0:
                    return None if s is None else self._zero_product(g)
                sign *= s
        moving: list[tuple[Fact, int]] = []
        for f, k in factors:
            if depends(f, t):
                fact = self.fact(f)
                if fact is None:
                    return None
                moving.append((fact, k))
        if not moving:
            return None
        kinds = [_kind(fact, k) for fact, k in moving]
        if any(kind is None for kind in kinds):
            return None
        divisors += [
            fact.value
            for fact, k in moving
            if k < 0 and fact.value is not None and _unknown(fact.value)
        ]
        found = self._product_of(g, factors, moving, kinds, sign)
        if found is None or not divisors:
            return found
        own = tuple(Ne(d, Int(0)) for d in divisors)
        return replace(found, conditions=tuple(dict.fromkeys((*found.conditions, *own))))

    def _product_of(
        self,
        g: Expr,
        factors: list[tuple[Expr, int]],
        moving: list[tuple[Fact, int]],
        kinds: list[str | None],
        sign: int,
    ) -> Fact | None:
        """The fact for a product whose factors are read: ``moving`` (with
        their ``kinds``) depend on the variable, the others are constants
        of sign ``sign`` (0: not known)."""
        bounded = [
            fact for (fact, _k), kind in zip(moving, kinds, strict=True) if kind == "bounded"
        ]
        zeros = [i for i, kind in enumerate(kinds) if kind == "zero"]
        infinities = [i for i, kind in enumerate(kinds) if kind == "inf"]
        if not infinities and not bounded and all(moving[i][1] > 0 for i in zeros):
            return self._finite_product(g, moving, sign)
        if bounded and not zeros and not infinities:
            return self._bounded_product(g, factors, bounded, kinds)
        orders: list[Order | None] = []
        signs: list[int] = []
        for (fact, k), kind in zip(moving, kinds, strict=True):
            if kind == "bounded":
                continue
            orders.append(None if fact.order is None else fact.order.times(Fraction(k)))
            signs.append(_near_sign(fact))
        if bounded:
            return self._squeeze(g, moving, kinds, orders, bounded)
        total_sign = sign
        for s in signs:
            total_sign *= s
        if zeros and infinities:
            return self._growth(g, moving, kinds, orders, total_sign)
        known = [o for o in orders if o is not None]
        total = _sum_orders(known) if len(known) == len(orders) else None
        if sign == 0:
            total = None  # a parameter that may be 0: maybe 0 near the point
        parts = tuple(p for (fact, _k) in moving for p in _shown(fact))
        if zeros:
            denominator = any(k < 0 for (_f, k), kind in zip(moving, kinds, strict=True))
            value: Expr = Int(0)
            return Fact(
                g,
                value,
                side=total_sign,
                order=total,
                rule="lim.quotient_zero" if denominator else "lim.product_zero",
                message="lim-quotient-zero" if denominator else "lim-product-zero",
                params=_params({"f": g, "value": value}),
                parts=parts,
            )
        if total_sign == 0:
            return None  # the sign of ±∞ is not known
        value = INF if total_sign > 0 else NEG_INF
        pole = any(fact.finite for fact, k in moving if k < 0)
        return Fact(
            g,
            value,
            order=total,
            rule="lim.pole" if pole else "lim.product_infinite",
            message="lim-pole" if pole else "lim-product-infinite",
            params=_params({"f": g, "value": value}),
            parts=parts,
        )

    def _bounded_product(
        self,
        g: Expr,
        factors: list[tuple[Expr, int]],
        bounded: list[Fact],
        kinds: list[str | None],
    ) -> Fact | None:
        """Constants times bounded parts without a limit (``2\\sin t``)."""
        if any(kind != "bounded" for kind in kinds):
            return None
        bound = Fraction(1)
        for f, k in factors:
            if not depends(f, self.at.var):
                c = rational(f)
                if c is None:
                    return None
                bound *= abs(c) ** k
        for fact in bounded:
            bound *= fact.bound or Fraction(0)
        return Fact(g, None, bound=bound, rule="lim.bounded")

    def _zero_product(self, g: Expr) -> Fact:
        return Fact(g, Int(0), combo=Int(0), continuous=True, skeleton=True, shown=False)

    def _finite_product(self, g: Expr, moving: list[tuple[Fact, int]], sign: int) -> Fact | None:
        """Factors with finite limits (nonzero in a denominator): the limit
        law for products and quotients."""
        mapping = {fact.expr: _combo(fact) for fact, _k in moving}
        combo = substitute(g, mapping)
        value = _exact(combo)
        side = 0
        order: Order | None = FLAT
        unknown = sign == 0 or any(_unknown(fact.value) for fact, _k in moving)
        if unknown or _unknown(value):
            order = None  # possibly 0, for some values of the parameters
        elif _sign(value) == 0:
            # the factors that tend to 0 decide the side and the speed
            side = sign
            orders: list[Order] = []
            for fact, _k in moving:
                near = _near_sign(fact)
                side *= near
                if _sign(fact.value or Int(1)) == 0:
                    if fact.order is None:
                        order = None
                    else:
                        orders.append(fact.order)
            if order is not None:
                order = _sum_orders(orders)
        elif len(moving) == 1 and not unknown:
            fact, k = moving[0]
            side = sign * fact.side * (1 if k > 0 else -1)
        return Fact(
            g,
            value,
            combo=combo,
            side=side,
            order=order,
            continuous=all(fact.continuous for fact, _k in moving),
            skeleton=True,
            parts=tuple(p for fact, _k in moving for p in _parts_of(fact)),
            shown=False,
        )

    def _squeeze(
        self,
        g: Expr,
        moving: list[tuple[Fact, int]],
        kinds: list[str | None],
        orders: list[Order | None],
        bounded: list[Fact],
    ) -> Fact | None:
        """A bounded part times parts whose product tends to 0."""
        if any(kind == "inf" for kind in kinds) or not any(kind == "zero" for kind in kinds):
            return None
        if any(o is None for o in orders) or any(f.bound is None for f in bounded):
            return None
        if _sum_orders([o for o in orders if o is not None]).sign() >= 0:
            return None
        bound = Fraction(1)
        for f in bounded:
            bound *= f.bound or Fraction(0)
        others = [fact for (fact, _k), kind in zip(moving, kinds, strict=True) if kind != "bounded"]
        return Fact(
            g,
            Int(0),
            rule="lim.squeeze",
            message="lim-squeeze",
            params=_params(
                {
                    "f": g,
                    "u": _listed([f.expr for f in bounded]),
                    "bound": num(bound),
                    "v": _listed([f.expr for f in others]),
                }
            ),
            parts=tuple(p for f in others for p in _shown(f)),
        )

    def _growth(
        self,
        g: Expr,
        moving: list[tuple[Fact, int]],
        kinds: list[str | None],
        orders: list[Order | None],
        total_sign: int,
    ) -> Fact | None:
        """``0 · ∞`` decided by the orders of growth."""
        if any(o is None for o in orders):
            return None
        known = [o for o in orders if o is not None]
        total = _sum_orders(known)
        decided = total.sign()
        if decided == 0:
            return None
        if decided > 0:
            if total_sign == 0:
                return None
            value: Expr = INF if total_sign > 0 else NEG_INF
        else:
            value = Int(0)
        if any(o.w for o in known):
            rule = "order" if _by_kind([fact.expr for fact, _k in moving], total) else "stirling"
        elif total.a and any(o.a for o in known):
            rule = "exp"
        elif total.b and any(o.c for o in known):
            rule = "log"
        else:
            rule = "power"
        # A part below the fraction bar that makes the product small is large.
        small: list[Expr] = []
        large: list[Expr] = []
        for (fact, k), kind in zip(moving, kinds, strict=True):
            if kind in {"zero", "inf"}:
                (small if (kind == "zero") == (k > 0) else large).append(fact.expr)
        params: dict[str, Param] = {"f": g, "value": value, "t": self.at.var}
        params |= {name: _listed(e) for name, e in (("u", small), ("v", large)) if e}
        message = f"lim-growth-{rule}"
        if rule in {"exp", "log", "power"} and not (small and large):
            message += "-large" if large else "-small"
        return Fact(
            g,
            value,
            side=total_sign if decided < 0 else 0,
            order=total,
            rule=f"lim.growth_{rule}",
            message=message,
            params=_params(params),
            parts=tuple(p for fact, _k in moving for p in _shown(fact)),
        )

    # -- standard limits -----------------------------------------------------------------------
    def _is_ratio(self, e: Expr) -> bool:
        return isinstance(e, Frac) and self._standard_ratio(e) is not None

    def _kept_whole(self, e: Expr) -> bool:
        """A quotient inside a product that is read as one factor: a
        standard limit, or a rational function (whose limit and order the
        rational rule knows; split up, its parts' orders could cancel)."""
        if not isinstance(e, Frac):
            return False
        t = self.at.var
        if depends(e.num, t) and depends(e.den, t):
            n, d = as_poly(e.num, t), as_poly(e.den, t)
            if n is not None and d is not None:
                return True
        return self._is_ratio(e)

    def _standard_ratio(self, g: Frac) -> Fact | None:
        """``\\frac{N(u)}{u^m}`` (or its reciprocal) for a standard limit
        (:mod:`.standard`) with ``u → 0``, ``u ≠ 0`` near the point."""
        t = self.at.var
        for top, bottom, flip in ((g.num, g.den, False), (g.den, g.num, True)):
            s = standard(top, t)
            if s is None or not _same(bottom, s.power()):
                continue
            inner = self._vanishing(s.u)
            if inner is None:
                continue
            params: dict[str, Param] = {"f": g, "u": s.u, "law": s.law}
            if flip:
                value = _exact(Frac(Int(1), s.value))
                message = "lim-standard-reciprocal"
                params["inverse"] = s.value
            else:
                value = s.value
                message = "lim-standard" if s.sign > 0 else "lim-standard-negative"
            params["value"] = value
            return Fact(
                g,
                value,
                order=FLAT,
                rule=s.rule,
                message=message,
                params=_params(params),
                parts=_shown(inner),
            )
        return None

    def _vanishing(self, u: Expr) -> Fact | None:
        """The fact for ``u`` when ``u → 0`` and ``u ≠ 0`` near the point
        (it keeps one sign, its order is known, or it is continuous there,
        hence analytic, and not identically 0)."""
        inner = self.fact(u)
        if inner is None or inner.value is None or rational(inner.value) != 0:
            return None
        if inner.side or inner.order is not None:
            return inner
        if inner.continuous and _nonzero_near(u, self.at):
            return inner
        return None

    # -- powers and exponentials ---------------------------------------------------------------
    def _power(
        self, g: Expr, base: Expr, k: Fraction, *, odd_root: bool, real: bool = False
    ) -> Fact | None:
        """``u^k``. With ``real`` the exponent is an irrational number near
        ``k``: ``u`` may not be negative, as for an even root."""
        inner = self.fact(base)
        if inner is None or inner.value is None:
            return None
        even = real or (k.denominator % 2 == 0 and not odd_root)
        if inner.infinite:
            if inner.infinite < 0 and even:
                return None
            negative = inner.infinite < 0 and k.numerator % 2 == 1
            order = None if inner.order is None else inner.order.times(k)
            if k > 0:
                value: Expr = NEG_INF if negative else INF
                side = 0
            else:
                value, side = Int(0), (-1 if negative else 1)
            return Fact(
                g,
                value,
                side=side,
                order=order,
                rule="lim.power_infinity",
                message="lim-power-infinity",
                params=_params({"u": base, "f": g, "value": value, "inner": inner.value}),
                parts=_shown(inner),
            )
        assert inner.value is not None
        v_sign = _sign(inner.value)
        if v_sign is None:
            if not (_parametric(inner.value) and k.denominator == 1 and k > 0):
                return None
            # a positive integer power of a value with parameters: continuous,
            # sign and side unknown
            rebuilt = _rebuild_power(g, _combo(inner))
            return Fact(
                g,
                _exact(rebuilt),
                combo=rebuilt,
                continuous=inner.continuous,
                skeleton=True,
                parts=_parts_of(inner),
                shown=False,
            )
        if v_sign < 0 and even:
            return None
        rebuilt = _rebuild_power(g, _combo(inner))
        if v_sign == 0:
            near = inner.side
            if even and near != 1:
                return None
            if k < 0:
                if near == 0:
                    return None
                sign = near if k.numerator % 2 == 1 else 1
                value = INF if sign > 0 else NEG_INF
                return Fact(
                    g,
                    value,
                    order=None if inner.order is None else inner.order.times(k),
                    rule="lim.power_pole",
                    message="lim-power-pole",
                    params=_params({"u": base, "f": g, "value": value}),
                    parts=_shown(inner),
                )
            side = 1 if (k.numerator % 2 == 0 and near) else near
            return Fact(
                g,
                Int(0),
                combo=Int(0) if real else rebuilt,  # not left as 0 to an irrational power
                side=side,
                order=None if inner.order is None else inner.order.times(k),
                continuous=inner.continuous,
                skeleton=True,
                parts=_parts_of(inner),
                shown=False,
            )
        side = inner.side if k > 0 else -inner.side
        if v_sign < 0 and k.numerator % 2 == 0:
            side = -side
        return Fact(
            g,
            _exact(rebuilt),
            combo=rebuilt,
            side=side,
            order=FLAT,
            continuous=inner.continuous,
            skeleton=True,
            parts=_parts_of(inner),
            shown=False,
        )

    def _exponential(self, g: Expr, u: Expr) -> Fact | None:
        inner = self.fact(u)
        if inner is None or inner.value is None:
            return None
        if inner.finite:
            rebuilt = substitute(g, {u: _combo(inner)}) if g != u else g
            return Fact(
                g,
                _exact(rebuilt),
                combo=rebuilt,
                side=inner.side,
                order=FLAT,
                continuous=inner.continuous,
                skeleton=True,
                parts=_parts_of(inner),
                shown=False,
            )
        order: Order | None = None
        line = as_poly(u, self.at.var) if self.at.infinite else None
        if line is not None and poly.degree(line) == 1:
            order = Order(a=Rate.of(line[1] * self.at.direction))
        if inner.infinite > 0:
            value: Expr = INF
            side = 0
        else:
            value, side = Int(0), 1
        return Fact(
            g,
            value,
            side=side,
            order=order,
            rule="lim.exp_infinity" if inner.infinite > 0 else "lim.exp_minus_infinity",
            message="lim-exp-infinity" if inner.infinite > 0 else "lim-exp-minus-infinity",
            params=_params({"u": u, "f": g, "value": value, "inner": inner.value}),
            parts=_shown(inner),
        )

    def _parametric_power(self, g: Pow) -> Fact | None:
        """``u^n`` with an exponent ``n`` that is not a number (a
        parameter): continuous where ``u`` tends to a positive number."""
        inner = self.fact(g.base)
        if inner is None or not inner.finite or inner.value is None or _sign(inner.value) != 1:
            return None
        rebuilt = Pow(_combo(inner), g.exp)
        return Fact(
            g,
            _exact(rebuilt),
            combo=rebuilt,
            order=FLAT,  # a positive number to any real power is not 0
            continuous=inner.continuous,
            skeleton=True,
            parts=_parts_of(inner),
            shown=False,
        )

    def _constant_base(self, g: Pow) -> Fact | None:
        """``a^u`` with a constant ``a > 0``, ``a ≠ 1``: continuous, and
        like ``e^{u \\ln a}`` as ``u → ±∞``. ``(-\\frac{1}{2})^n`` tends to 0
        for whole numbers ``n``."""
        a, u = g.base, g.exp
        if _sign(a) != 1:
            return self._small_negative_base(g)
        if rational(a) == 1:
            return None
        big = self._above_one(a)
        inner = self.fact(u)
        if inner is None or inner.value is None:
            return None
        if inner.finite:
            rebuilt = Pow(a, _combo(inner))
            return Fact(
                g,
                _exact(rebuilt),
                combo=rebuilt,
                side=0 if big is None else inner.side if big else -inner.side,
                order=FLAT,
                continuous=inner.continuous,
                skeleton=True,
                parts=_parts_of(inner),
                shown=False,
            )
        if big is None:
            return None
        grows = inner.infinite > 0 if big else inner.infinite < 0
        value: Expr = INF if grows else Int(0)
        order: Order | None = None
        line = as_poly(u, self.at.var) if self.at.infinite else None
        r = rational(a)
        rate = None if r is None else Rate.log(r)
        if line is not None and poly.degree(line) == 1 and rate is not None:
            order = Order(a=rate * (line[1] * self.at.direction))  # a^u = e^{u \ln a}
        message = "lim-exp-infinity" if grows else "lim-exp-minus-infinity"
        named: dict[str, Expr] = {}
        if a.free_symbols():  # only what is given for them decides
            message, named = "lim-exp-above-one" if big else "lim-exp-below-one", {"a": a}
        return Fact(
            g,
            value,
            side=0 if grows else 1,
            order=order,
            rule="lim.exp_infinity" if grows else "lim.exp_minus_infinity",
            message=message,
            params=_params({"u": u, "f": g, "value": value, "inner": inner.value, **named}),
            parts=_shown(inner),
        )

    def _above_one(self, a: Expr) -> bool | None:
        """``a > 1``, for a positive ``a`` (``None`` for 1, and when it is not seen)."""
        if a.free_symbols():
            sign = sign_given(sub(a, Int(1)), self.at.given)
            return sign > 0 if sign else None
        compared = _compare_one(a)
        return None if compared == 1 else compared is None

    def _small_negative_base(self, g: Pow) -> Fact | None:
        r = rational(g.base)
        line = as_poly(g.exp, self.at.var)
        if not self.sequence or line is None:
            return None
        if poly.degree(line) != 1 or line[1] <= 0 or any(c.denominator != 1 for c in line):
            return None
        rate: Rate | None = None
        size: Expr = Apply("abs", (g.base,))
        if r is not None:
            if not -1 < r < 0:
                return None
            size, rate = num(-r), Rate.log(-r)
        elif not self._between_ones(g.base):
            return None
        params = _params({"u": g.exp, "f": g, "r": size, "value": Int(0)})
        return Fact(
            g,
            Int(0),
            order=None if rate is None else Order(a=rate),
            rule="lim.small_power",
            message="lim-small-power",
            params=params,
        )

    def _between_ones(self, r: Expr) -> bool:
        """``-1 < r < 1`` follows from what is given."""
        given = self.at.given
        return all(sign_given(e, given) > 0 for e in (sub(Int(1), r), add(Int(1), r)))

    # -- sequences -----------------------------------------------------------------------------
    @property
    def sequence(self) -> bool:
        """The variable is a whole number that grows without bound."""
        return self.at.var.domain is Domain.INTEGER and infinity_sign(self.at.point) > 0

    def _factorial(self, g: Apply) -> Fact | None:
        """``(kn + c)! \\to \\infty``. By Stirling's formula it grows like
        ``e^{kn\\ln n + (k\\ln k - k)n} n^{c + \\frac{1}{2}}``."""
        u = g.args[0]
        inner = self.fact(u)
        if inner is None or inner.infinite <= 0:
            return None
        line = as_poly(u, self.at.var)
        order: Order | None = None
        if line is not None and poly.degree(line) == 1:
            c, k = line
            logs = Rate.log(k)
            if logs is not None:
                order = Order(k, logs * k + Rate.of(-k), c + Fraction(1, 2))
        return Fact(
            g,
            INF,
            order=order,
            rule="lim.factorial_infinity",
            message="lim-factorial-infinity",
            params=_params({"u": u, "f": g, "value": INF, "inner": INF}),
            parts=_shown(inner),
        )

    def _tower(self, g: Pow) -> Fact | None:
        """``n^n``, ``(2n+1)^{-n}``: a base that tends to ``\\infty`` with an
        exponent that tends to ``\\pm\\infty``."""
        first, second = self.fact(g.base), self.fact(g.exp)
        if first is None or second is None or first.infinite <= 0 or not second.infinite:
            return None
        grows = second.infinite > 0
        order: Order | None = None
        base, exp = as_poly(g.base, self.at.var), as_poly(g.exp, self.at.var)
        logs = Rate.log(base[-1]) if base else None
        if base and exp and logs is not None and poly.degree(exp) == 1:
            c, k = exp
            d = poly.degree(base)
            order = Order(k * d, logs * k, c * d)
        value: Expr = INF if grows else Int(0)
        return Fact(
            g,
            value,
            side=0 if grows else 1,
            order=order,
            rule="lim.tower_infinity",
            message="lim-tower-infinity" if grows else "lim-tower-zero",
            params=_params({"u": g.base, "v": g.exp, "f": g, "value": value}),
            parts=(*_shown(first), *_shown(second)),
        )

    # -- functions -----------------------------------------------------------------------------
    def _function(self, g: Apply) -> Fact | None:
        (u,) = g.args
        inner = self.fact(u)
        if inner is None:
            return None
        if inner.value is None:
            if g.fn in ("abs",) and inner.bound is not None:
                return replace(inner, expr=g)
            return None
        if inner.infinite:
            return self._function_at_infinity(g, inner)
        return self._continuous_function(g, inner)

    def _other_logarithm(self, g: Apply) -> Fact | None:
        """``\\log_b u = \\frac{\\ln u}{\\ln b}``: like ``\\ln u``, with the
        other sign for ``b < 1``."""
        b, u = g.args
        sign = _sign(Apply("ln", (b,))) if _sign(b) == 1 else None
        found = self.fact(Apply("ln", (u,)))
        if not sign or found is None or found.value is None:
            return None
        params = dict(found.params)
        if found.infinite:
            value: Expr = INF if found.infinite * sign > 0 else NEG_INF
            params |= {"f": g, "value": value}
            return replace(found, expr=g, value=value, params=_params(params))
        combo = Apply("log", (b, found.combo.args[0])) if isinstance(found.combo, Apply) else None
        if combo is None:
            return None
        return replace(found, expr=g, value=_exact(combo), combo=combo, side=sign * found.side)

    def _function_at_infinity(self, g: Apply, inner: Fact) -> Fact | None:
        sign = inner.infinite
        params: dict[str, Param] = {"u": g.args[0], "f": g, "inner": inner.value or INF}
        value: Expr | None
        side = 0
        order: Order | None = None
        if g.fn == "ln":
            if sign < 0:
                return None
            value, order = INF, _log_order(inner.order)
        elif g.fn == "abs":
            value, order = INF, inner.order
        elif g.fn == "arctan":
            value, side = _half_pi(sign), -sign
        elif g.fn in ("erf", "tanh"):
            value, side = (Int(1) if sign > 0 else Neg(Int(1))), -sign
        elif g.fn == "Si":
            value = _half_pi(sign)
        elif g.fn in ("sin", "cos"):
            bound = Fact(g, None, bound=Fraction(1), rule="lim.bounded", parts=_shown(inner))
            return bound
        else:
            found = self._other_at_infinity(g, sign)
            if found is None:
                return None
            value, side, order = found
        params["value"] = value
        own = g.fn in ("ln", "abs", "arctan", "erf", "tanh", "Si")
        return Fact(
            g,
            value,
            side=side,
            order=order,
            rule=f"lim.{g.fn.lower()}_infinity",
            message=f"lim-{g.fn.lower()}-infinity" if own else "lim-function-infinity",
            params=_params(params),
            parts=_shown(inner),
        )

    def _other_at_infinity(self, g: Apply, sign: int) -> tuple[Expr, int, Order | None] | None:
        """Hyperbolic and special functions as their argument tends to
        ``±∞`` (``sign``): the limit, the side and the order."""
        line = as_poly(g.args[0], self.at.var) if self.at.infinite else None
        slope = line[1] * self.at.direction if line is not None and poly.degree(line) == 1 else None
        grows: Expr = INF if sign > 0 else NEG_INF
        if g.fn == "sinh":
            return grows, 0, None if slope is None else Order(a=Rate.of(abs(slope)))
        if g.fn == "cosh":
            return INF, 0, None if slope is None else Order(a=Rate.of(abs(slope)))
        if g.fn in ("arsinh", "erfi", "Shi"):
            return grows, 0, None
        if g.fn == "erfc":
            return (Int(0), 1, None) if sign > 0 else (Int(2), -1, FLAT)
        if g.fn == "Ei":
            return (INF, 0, None) if sign > 0 else (Int(0), -1, None)
        if sign < 0:
            return None  # Chi, Ci and li are not real for large negative arguments
        if g.fn in ("Chi", "li"):
            return INF, 0, None
        if g.fn == "Ci":
            return Int(0), 0, None
        return None

    def _continuous_function(self, g: Apply, inner: Fact) -> Fact | None:
        assert inner.value is not None
        L = inner.value
        s = _sign(L)
        rebuilt = Apply(g.fn, (_combo(inner),))
        if s is None:
            if not (_parametric(L) and g.fn in _CONTINUOUS_EVERYWHERE):
                return None
            # a value with parameters: continuous at every real number, but
            # its sign (and the side of approach) is not known
            return Fact(
                g,
                _exact(rebuilt),
                combo=rebuilt,
                continuous=inner.continuous,
                skeleton=True,
                parts=_parts_of(inner),
                shown=False,
            )
        base: Fact | None = None
        if g.fn == "ln":
            if s > 0:
                base = Fact(g, _exact(rebuilt), side=inner.side, order=_flat_or_none(rebuilt))
            elif s == 0 and inner.side > 0:
                return Fact(
                    g,
                    NEG_INF,
                    order=_log_order(inner.order),
                    rule="lim.ln_zero",
                    message="lim-ln-zero",
                    params=_params({"u": g.args[0], "f": g, "value": NEG_INF}),
                    parts=_shown(inner),
                )
            else:
                return None
        elif g.fn == "abs":
            if s != 0:
                base = Fact(g, _exact(rebuilt), side=s * inner.side, order=FLAT)
            else:
                base = Fact(g, Int(0), side=1 if inner.side else 0, order=inner.order)
        elif g.fn in _INCREASING or (g.fn == "Si" and s == 0):
            # odd, increasing and 0 only at 0
            zero_at_zero = s == 0
            base = Fact(
                g,
                _exact(rebuilt),
                side=inner.side,
                order=inner.order if zero_at_zero else FLAT,
            )
        elif g.fn == "erfc":
            base = Fact(g, _exact(rebuilt), side=-inner.side, order=FLAT)
        elif g.fn in ("Ci", "Chi", "Ei", "li") and _log_pole(g.fn, L, s):
            if g.fn in ("Ci", "Chi") and inner.side <= 0:
                return None  # not real on the left of 0
            return Fact(
                g,
                NEG_INF,
                rule="lim.log_pole",
                message="lim-log-pole",
                params=_params({"u": g.args[0], "f": g, "inner": L, "value": NEG_INF}),
                parts=_shown(inner),
            )
        elif g.fn in ("sin", "cos", "cosh", "Si", "Ci", "Chi", "Ei", "li"):
            if g.fn in ("Ci", "Chi", "li") and s <= 0:
                return None
            value = _exact(rebuilt)
            slope = _slope(g.fn, L)
            vs = _sign(value)
            order = inner.order if (s == 0 and vs == 0 and g.fn == "sin") else None
            base = Fact(
                g,
                value,
                side=0 if slope is None else slope * inner.side,
                order=FLAT if vs else order,
            )
        elif g.fn == "tan":
            if _near_zero(Apply("cos", (L,))):
                return None  # a pole of tan (P3.6)
            value = _exact(rebuilt)
            vs = _sign(value)
            # increasing on each branch; tan u ≈ u at u = 0
            order = inner.order if s == 0 else (FLAT if vs else None)
            base = Fact(g, value, side=inner.side, order=order)
        elif g.fn in ("arcsin", "arccos"):
            limit = _compare_one(L)
            if limit is None:
                return None
            if limit == 0 or (limit > 0 and inner.side < 0) or (limit < 0 and inner.side > 0):
                value = _exact(rebuilt)
                direction = 1 if g.fn == "arcsin" else -1
                vs = _sign(value)
                base = Fact(g, value, side=direction * inner.side, order=FLAT if vs else None)
            else:
                return None
        if base is None:
            return None
        return replace(
            base,
            combo=rebuilt,
            continuous=inner.continuous,
            skeleton=True,
            parts=_parts_of(inner),
            shown=False,
        )


# -- helpers ---------------------------------------------------------------------------------------
def approach_of(goal: Limit, given: tuple[Expr, ...] = ()) -> Approach | None:
    """The approach of a one-sided limit or a limit at ``±∞`` (``None`` for
    a two-sided limit at a finite point)."""
    sign = infinity_sign(goal.point)
    if sign:
        return Approach(goal.var, goal.point, sign, given)
    if goal.side is None:
        return None
    return Approach(goal.var, goal.point, 1 if goal.side == "+" else -1, given)


def positive_near(e: Expr, at: Approach) -> bool:
    """``e > 0`` near the point (its limit is positive, ``∞``, or 0 from
    above)."""
    return _is_positive(analyze(e, at))


def positivity(at: Approach) -> Callable[[Expr], bool]:
    """:func:`positive_near` for many parts of one expression: the facts of
    what they share are worked out once. Only for what is positive whatever
    the letters are, with no condition on them."""
    analyzer = _Analyzer(at)

    def positive(e: Expr) -> bool:
        fact = analyzer.fact(e)
        return _is_positive(fact) and not (fact and fact.conditions)

    return positive


def _is_positive(fact: Fact | None) -> bool:
    if fact is None or fact.value is None:
        return False
    if fact.infinite:
        return fact.infinite > 0
    v = rational(fact.value)
    if v == 0:
        return fact.side > 0
    if v is not None:
        return v > 0
    return _sign(fact.value) == 1


def _same(a: Expr, b: Expr) -> bool:
    """Equal after normalizing (``(2t)^2`` and ``4t^2``)."""
    return a == b or normalize(a, FULL) == normalize(b, FULL)


def _near_zero(e: Expr) -> bool:
    """A constant that is 0, or too close to 0 to tell."""
    with mpmath.workdps(DIGITS):
        v = mp_value(e, {})
    return v is None or abs(v) < TINY


NEAR = Fraction(1, 10**6)
"""How far from the point :func:`_nonzero_near` looks."""


def _nonzero_near(u: Expr, at: Approach) -> bool:
    """``u`` is not 0 at one point close to the point, on the side of the
    approach."""
    step = num(NEAR * at.direction)
    point = num(at.direction / NEAR) if at.infinite else Add((at.point, step))
    with mpmath.workdps(DIGITS):
        v = mp_value(substitute(u, {at.var: point}), {})
    return v is not None and abs(v) > TINY


def _params(params: dict[str, Param]) -> tuple[tuple[str, Param], ...]:
    return tuple(sorted(params.items()))


def _shown(f: Fact) -> tuple[Fact, ...]:
    """``f`` as a sub-step, or the sub-steps it rests on when it is too
    plain to show."""
    if f.constant:
        return ()
    return (f,) if f.shown else f.parts


def _parts_of(f: Fact) -> tuple[Fact, ...]:
    """The sub-steps a part of a combination contributes."""
    if f.skeleton:
        return f.parts
    return _shown(f)


def _combo(f: Fact) -> Expr:
    if f.skeleton and f.combo is not None:
        return f.combo
    assert f.value is not None
    return f.value


def condition_param(conditions: tuple[Expr, ...]) -> Expr:
    """Conditions on the parameters as one message parameter: ``b \\neq 0``,
    or a list of them."""
    return _listed(list(conditions))


def _listed(items: list[Expr]) -> Expr:
    from incal.ir.nodes import Meta, Tuple  # noqa: PLC0415 - only for messages

    return items[0] if len(items) == 1 else Tuple(tuple(items), Meta(hints=("bare",)))


def _exact(e: Expr) -> Expr:
    """The exact value, worked out (``\\arctan 1 → \\frac{\\pi}{4}``)."""
    d = best(evaluate, e, Context())
    return d.result if d is not None else normalize(e, FULL)


def _parametric(e: Expr) -> bool:
    """``e`` holds parameters (symbols other than the variable, whose
    values are not known)."""
    return bool(e.free_symbols())


def _identically_zero(e: Expr) -> bool:
    """``e`` is 0 for every value of the parameters (its normal form is 0)."""
    return normalize(e, FULL) == Int(0)


def _unknown(e: Expr | None) -> bool:
    """A limit with parameters whose sign is not known (it may be 0)."""
    return e is not None and _parametric(e) and _sign(e) is None


def _real_number(e: Expr) -> Fraction | None:
    """An irrational exponent (``\\sqrt{2}``, ``\\ln 2``) as a fraction next
    to it, to compare powers."""
    if _parametric(e) or not _sign(e):
        return None
    with mpmath.workdps(DIGITS):
        x = mp_value(e, {})
        return None if x is None else Fraction(int(mpmath.nint(mpmath.re(x) * GRID)), GRID)


def _sign(e: Expr) -> int | None:
    """The sign of a number (``None`` when it is not a real number or too
    close to 0 to tell)."""
    v = rational(e)
    if v is not None:
        return (v > 0) - (v < 0)
    if infinity_sign(e):
        return infinity_sign(e)
    if e.free_symbols():  # letters with a sign that the question gives
        return sign_of(e) or None
    with mpmath.workdps(DIGITS):
        x = mp_value(e, {})
        if x is None or not mpmath.isfinite(x) or mpmath.im(x) != 0:
            return None
        x = mpmath.re(x)
        if abs(x) <= TINY:
            return 0 if normalize(e, FULL) == Int(0) else None
        return 1 if x > 0 else -1


def _compare_one(e: Expr) -> int | None:
    """``|e| < 1`` (0), ``e = 1`` (1), ``e = -1`` (-1); ``None`` otherwise."""
    v = rational(e)
    if v is not None:
        if abs(v) < 1:
            return 0
        if abs(v) == 1:
            return 1 if v > 0 else -1
        return None
    with mpmath.workdps(DIGITS):
        x = mp_value(e, {})
        if x is None or mpmath.im(x) != 0 or abs(abs(mpmath.re(x)) - 1) <= TINY:
            return None
        return 0 if abs(mpmath.re(x)) < 1 else None


_INCREASING = frozenset({"arctan", "erf", "tanh", "sinh", "arsinh", "erfi", "Shi"})
"""Odd increasing functions, 0 only at 0."""

_CONTINUOUS_EVERYWHERE = frozenset({"sin", "cos", "cosh", "Si", "erfc", "exp", *_INCREASING})
"""Functions continuous at every real number (no pole, no edge of the
domain): their limit at a value with parameters is their value there."""


def _log_pole(fn: str, at: Expr, sign: int) -> bool:
    """``\\operatorname{Ci}``, ``\\operatorname{Chi}``, ``\\operatorname{Ei}``
    tend to ``-∞`` where their argument tends to 0, ``\\operatorname{li}``
    where it tends to 1."""
    return rational(at) == 1 if fn == "li" else sign == 0


def _slope(fn: str, at: Expr) -> int | None:
    """The sign of the derivative of ``fn`` at the number ``at`` (``None``
    at a turning point)."""
    derivative: dict[str, Callable[[Expr], Expr]] = {
        "sin": lambda u: Apply("cos", (u,)),
        "cos": lambda u: Neg(Apply("sin", (u,))),
        "cosh": lambda u: Apply("sinh", (u,)),
        "Si": lambda u: Frac(Apply("sin", (u,)), u),
        "Ci": lambda u: Frac(Apply("cos", (u,)), u),
        "Chi": lambda u: Frac(Apply("cosh", (u,)), u),
        "Ei": lambda u: Frac(Apply("exp", (u,)), u),
        "li": lambda u: Frac(Int(1), Apply("ln", (u,))),
    }
    s = _sign(derivative[fn](at))
    return s or None


def _near_sign(f: Fact) -> int:
    """The sign of a part near the point (0 when not known)."""
    if f.infinite:
        return f.infinite
    assert f.value is not None
    s = _sign(f.value)
    if s is None:
        return 0
    return s if s else f.side


def _kind(f: Fact, k: int) -> str | None:
    """How a factor ``f^k`` behaves: ``finite`` (nonzero limit), ``zero``,
    ``inf`` or ``bounded``."""
    if f.value is None:
        return "bounded" if k > 0 and f.bound is not None else None
    if f.infinite:
        return "inf" if k > 0 else "zero"
    s = _sign(f.value)
    if s is None:
        # a limit with parameters (possibly 0): divided by only where it is
        # not 0, a condition the product states
        if not _parametric(f.value) or (k < 0 and _identically_zero(f.value)):
            return None
        return "finite"
    if s == 0:
        return "zero" if k > 0 else "inf"
    return "finite"


def _factors(
    e: Expr, k: int, out: list[tuple[Expr, int]], keep: Callable[[Expr], bool] | None = None
) -> bool:
    """``e`` as a product of factors with exponents ``±1``; a part for which
    ``keep`` holds (a standard quotient) stays one factor."""
    if keep is not None and keep(e):
        out.append((e, k))
        return True
    if isinstance(e, Mul):
        return all(_factors(f, k, out, keep) for f in e.factors)
    if isinstance(e, Frac):
        return _factors(e.num, k, out, keep) and _factors(e.den, -k, out, keep)
    if isinstance(e, Neg):
        out.append((Neg(Int(1)), 1))
        return _factors(e.arg, k, out, keep)
    out.append((e, k))
    return True


def _sum_orders(orders: list[Order]) -> Order:
    total = FLAT
    for o in orders:
        total = total.plus(o)
    return total


def _largest(orders: list[Order | None]) -> Order | None:
    """The largest order when it is known and attained once (else ``None``)."""
    if not orders or any(o is None for o in orders):
        return None
    known = [o for o in orders if o is not None]
    top = max(known)
    return top if known.count(top) == 1 else None


def _by_kind(factors: list[Expr], total: Order) -> bool:
    """Whether the kinds of the factors decide: ``n^n`` beats ``n!``, and both
    beat exponentials. ``\\frac{(2n)!}{(n!)^2}`` needs Stirling's formula."""
    if total.w:
        return True
    plain: list[Expr] = []
    for e in factors:
        if isinstance(e, Apply) and e.fn == "factorial":
            plain.append(e.args[0])
        elif isinstance(e, Pow) and e.base == e.exp:
            plain.append(e.base)
    return len(plain) == 2 and all(isinstance(e, Sym) for e in plain)


def _log_order(order: Order | None) -> Order | None:
    """The order of ``\\ln u`` when ``u`` tends to 0 or ``∞`` with ``order``."""
    if order is None:
        return None
    if order.w:
        return Order(b=Fraction(1), c=Fraction(1))
    if order.a:
        return Order(b=Fraction(1))
    if order.b:
        return Order(c=Fraction(1))
    return None


def _flat_or_none(e: Expr) -> Order | None:
    s = _sign(_exact(e))
    return FLAT if s else None


def _half_pi(sign: int) -> Expr:
    half = Frac(PI, Int(2))
    return half if sign > 0 else Neg(half)


def _monomial(c: Fraction, degree: int, t: Sym) -> Expr:
    power: Expr = Int(1) if degree == 0 else (t if degree == 1 else Pow(t, Int(degree)))
    if degree == 0:
        return num(c)
    if c == 1:
        return power
    if c == -1:
        return Neg(power)
    return mul(num(c), power) if c > 0 else Neg(mul(num(-c), power))


def _divide_out(p: poly.Poly, point: Fraction) -> tuple[int, poly.Poly]:
    """``p = (t - point)^m p_1`` with ``p_1(point) ≠ 0``: ``(m, p_1)``."""
    m = 0
    factor = (-point, Fraction(1))
    while p and _at(p, point) == 0:
        p, rest = poly.divide(p, factor)
        assert not rest
        m += 1
    return m, p


def _inner_pole(parts: tuple[Expr, ...], t: Sym, point: Fraction) -> bool:
    """Whether a denominator inside ``parts`` (a fraction or a negative
    power) may vanish at ``point``: reading them as polynomials cancels it."""
    for part in parts:
        for _, n in part.walk():
            if isinstance(n, Frac):
                inner = n.den
            elif isinstance(n, Pow) and (rational(n.exp) or 0) < 0:
                inner = n.base
            else:
                continue
            if not depends(inner, t):
                continue
            q = as_poly(inner, t)
            if q is None or _at(q, point) == 0:
                return True
    return False


def _at(p: poly.Poly, x: Fraction) -> Fraction:
    total = Fraction(0)
    for c in reversed(p):
        total = total * x + c
    return total


def _power_of(t: Sym, point: Fraction, n: int) -> Expr:
    base: Expr = t if point == 0 else Add((t, num(-point)))
    return base if n == 1 else Pow(base, Int(n))


def poly_value_expr(g: Expr) -> Expr:
    """The denominator of a quotient (for messages)."""
    return g.den if isinstance(g, Frac) else Int(1)


def _rebuild_power(g: Expr, inner: Expr) -> Expr:
    if isinstance(g, Pow):
        return Pow(inner, g.exp)
    assert isinstance(g, Root)
    return Root(inner, g.index)


__all__ = [
    "FLAT",
    "MAX_FACTORED",
    "Approach",
    "Fact",
    "Order",
    "Rate",
    "analyze",
    "approach_of",
    "condition_param",
    "positive_near",
    "positivity",
    "prime_powers",
]
