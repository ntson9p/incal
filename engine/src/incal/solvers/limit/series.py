r"""Limits by Taylor series (docs/06 §3, Phase 3 work package P3.5d).

Where L'Hôpital's rule would need to differentiate again and again
(``\frac{\cos x - 1 + x^2/2}{x^4}``) or a difference of two infinities
cancels (``\frac{1}{x^2} - \frac{1}{x\sin x}``), the body is expanded in
powers of ``u = t - p`` (``u = 1/|t|`` at ``±∞``, so that ``u > 0``) from
the Taylor series of ``\sin``, ``\cos``, ``\tan``, ``\cot``, ``\sec``,
``\csc``, their hyperbolic forms, ``e^u``, ``\ln(1 + u)``, ``(1 + u)^k``,
``\arctan``, ``\arcsin``, ``\operatorname{artanh}`` and
``\operatorname{arsinh}``, and its leading term gives the limit.

The series are exact: rational coefficients, a valuation (the power of
the first term) and an order (the series is known up to ``O(u^o)``). An
expansion that would need an irrational coefficient (``e^{1 + u}``,
``\ln(2 + u)``, ``\sin(1 + u)``), a fractional power of ``u`` or an
absolute value is refused, and so is a limit whose leading term the
precision cap does not reach. The step goes from the limit to its value,
and is verified like every limit step, against the limit evaluated
numerically.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from math import factorial

from incal.core.steps import Derivation, Param
from incal.ir.build import INF, num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Eq,
    Expr,
    Frac,
    Int,
    Limit,
    Meta,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
    Tuple,
)
from incal.solvers.integral.common import depends, rational, rewrite_step
from incal.verify.limits import infinity_sign

SERIES_COST = 5.0
"""More than any solution with at most one L'Hôpital step in the limit
corpus (4.6), so that a chain of rewrites that ends in series never
displaces one: the series replace a solution only by the policy of
:data:`incal.solvers.limit.solver.SERIES_AFTER`."""

PRECISIONS = (6, 10, 16)
"""Relative precisions (numbers of terms) tried in turn."""

_INF = 10**9
"""The order of an exact series (a polynomial)."""

NEG_INF = Const(ConstKind.NEG_INF)

MAX_SHOWN = 3
"""Terms of an expansion shown before its ``O(·)``."""

MAX_EXPONENT = 64
"""The largest numerator or denominator of an exponent that is expanded
(``(2 + u)^{10^9}`` would need a number of a billion bits)."""


class NoExpansionError(Exception):
    """The body has no expansion here (an irrational coefficient, a
    fractional power, a function without a series)."""


class PrecisionLostError(Exception):
    """Every known coefficient cancelled: more terms are needed."""


@dataclass(frozen=True)
class Series:
    """``Σ c_k u^{v + k} + O(u^o)``, with ``c_0 ≠ 0`` unless no coefficient
    is known (then the series is ``O(u^o)`` and ``v = o``)."""

    v: int
    c: tuple[Fraction, ...]
    o: int

    @staticmethod
    def make(v: int, c: list[Fraction] | tuple[Fraction, ...], o: int, cap: int) -> Series:
        if o > _INF // 2:
            o = _INF  # u^{-3} times an exact series is exact too
        coefs = list(c)
        while coefs and coefs[0] == 0:
            coefs.pop(0)
            v += 1
        if not coefs:
            return Series(o, (), o)
        coefs = coefs[: max(0, o - v)]
        if o >= _INF:
            while coefs and coefs[-1] == 0:
                coefs.pop()  # an exact series: the zeros at its end say nothing
            if len(coefs) > cap:
                o = v + cap  # a polynomial cut at the precision
        else:
            o = min(o, v + cap)
        coefs = coefs[: o - v]
        return Series(v, tuple(coefs), o)

    @property
    def end(self) -> int:
        """One past the power of the last known coefficient."""
        return self.v + len(self.c)

    def coef(self, k: int) -> Fraction:
        """The coefficient of ``u^k`` (0 below the valuation)."""
        i = k - self.v
        return self.c[i] if 0 <= i < len(self.c) else Fraction(0)

    @property
    def known(self) -> bool:
        return bool(self.c)


@dataclass(frozen=True)
class _Shown:
    """An expansion to show: a function of the variable and its series."""

    expr: Expr
    series: Series


class Expansions:
    """Expands expressions near a point, with ``cap`` terms, and remembers the
    functions with a Taylor series on the way."""

    def __init__(self, t: Sym, point: Expr, side: str | None, cap: int) -> None:
        self.t = t
        self.cap = cap
        self.shown: list[_Shown] = []
        sign = infinity_sign(point)
        self.positive = bool(sign) or side == "+"
        """Whether ``u > 0`` near the point (at ``±∞``, ``u = 1/|t|``)."""
        if sign:
            self.var = Series(-1, (Fraction(sign),), _INF)  # t = ±1/u
        else:
            p = rational(point)
            if p is None:
                raise NoExpansionError
            self.var = self._make(0, [p, Fraction(1)], _INF)
        self.memo: dict[Expr, Series] = {}

    def _make(self, v: int, c: list[Fraction] | tuple[Fraction, ...], o: int) -> Series:
        return Series.make(v, c, o, self.cap)

    # -- arithmetic -----------------------------------------------------------------------------
    def add(self, a: Series, b: Series) -> Series:
        o = min(a.o, b.o)
        v = min(a.v, b.v)
        end = min(o, max((x.end for x in (a, b) if x.known), default=v))
        return self._make(v, [a.coef(k) + b.coef(k) for k in range(v, end)], o)

    def neg(self, a: Series) -> Series:
        return Series(a.v, tuple(-x for x in a.c), a.o)

    def mul(self, a: Series, b: Series) -> Series:
        if not a.known or not b.known:
            v = a.v + b.v
            return self._make(v, [], min(a.v + b.o, b.v + a.o))
        v = a.v + b.v
        o = min(a.v + b.o, b.v + a.o)
        n = min(o - v, len(a.c) + len(b.c) - 1)
        out = [Fraction(0)] * max(n, 0)
        for i, x in enumerate(a.c[:n]):
            if x == 0:
                continue
            for j, y in enumerate(b.c[: n - i]):
                out[i + j] += x * y
        return self._make(v, out, o)

    def inv(self, a: Series) -> Series:
        if not a.known:
            raise PrecisionLostError
        c0 = a.c[0]
        if len(a.c) == 1 and a.o >= _INF:
            return Series(-a.v, (1 / c0,), _INF)  # 1/(c u^v) exactly
        length = min(a.o - a.v, self.cap)
        b = [Fraction(1) / c0]
        for n in range(1, length):
            s = sum((a.coef(a.v + k) * b[n - k] for k in range(1, n + 1)), Fraction(0))
            b.append(-s / c0)
        return self._make(-a.v, b, -a.v + length)

    def power(self, a: Series, k: Fraction, *, odd_root: bool = False) -> Series:
        r"""``a^k``: an integer ``k``, or a rational one when the leading
        term has a rational ``k``-th power (``(4 + u)^{1/2}``, not ``u^{1/2}``).

        With ``k`` not an integer the base must be positive near the point,
        and ``(u^v)^k = u^{vk}`` must hold: it does for ``u > 0``, for an odd
        root (``\sqrt[3]{u^3} = u``), and for an even ``vk`` from an even
        ``v`` (``\sqrt{u^4} = u^2``, but ``\sqrt{u^2} = |u|``)."""
        if abs(k.numerator) > MAX_EXPONENT or k.denominator > MAX_EXPONENT:
            raise NoExpansionError
        if k.denominator == 1:
            n = int(k)
            if n < 0:
                return self.inv(self.power(a, Fraction(-n)))
            out = self._make(0, [Fraction(1)], _INF)
            base = a
            while n:
                if n & 1:
                    out = self.mul(out, base)
                n >>= 1
                if n:
                    base = self.mul(base, base)
            return out
        if not a.known:
            raise PrecisionLostError
        vk = a.v * k
        if vk.denominator != 1 or a.c[0] < 0:
            raise NoExpansionError  # a fractional power of u, or of a negative number
        if a.v and not (self.positive or odd_root or (a.v % 2 == 0 and vk.numerator % 2 == 0)):
            raise NoExpansionError  # √(u²) = |u|
        lead = _rational_power(a.c[0], k)
        if lead is None:
            raise NoExpansionError
        # a = c0 u^v (1 + h)
        h = self._make(1, list(x / a.c[0] for x in a.c[1:]), a.o - a.v)
        unit = self.compose(lambda n: _binomial(k, n), h)
        shift = int(vk)
        return self._make(unit.v + shift, [lead * x for x in unit.c], unit.o + shift)

    def compose(self, coef: Callable[[int], Fraction], g: Series) -> Series:
        """``Σ coef(n) g^n`` for ``g → 0``."""
        if not g.known:
            if g.o < 1:
                raise PrecisionLostError  # g may not tend to 0
            return self._make(0, [coef(0)], g.o)  # g = O(u^o): coef(0) + O(u^o)
        if g.v < 1:
            raise NoExpansionError
        terms = self.cap // g.v + 1
        total = self._make(0, [coef(0)], _INF) if coef(0) else self._make(_INF, [], _INF)
        power = self._make(0, [Fraction(1)], _INF)
        for n in range(1, terms + 1):
            power = self.mul(power, g)
            a = coef(n)
            if a:
                total = self.add(total, Series(power.v, tuple(a * x for x in power.c), power.o))
        # the terms left out are O(g^{terms+1}); an error O(u^{g.o}) in g
        # changes the sum by as much
        o = min(g.o, (terms + 1) * g.v)
        return self._make(total.v, total.c, min(total.o, o))

    # -- expressions ----------------------------------------------------------------------------
    def expand(self, e: Expr) -> Series:
        if e in self.memo:
            return self.memo[e]
        s = self._expand(e)
        self.memo[e] = s
        return s

    def _expand(self, e: Expr) -> Series:
        t = self.t
        if not depends(e, t):
            c = rational(e)
            if c is None:
                raise NoExpansionError  # π, e, √2, a parameter: not a rational coefficient
            return self._make(0, [c], _INF)
        if e == t:
            return self.var
        if isinstance(e, Neg):
            return self.neg(self.expand(e.arg))
        if isinstance(e, Add):
            out = self.expand(e.terms[0])
            for term in e.terms[1:]:
                out = self.add(out, self.expand(term))
            return out
        if isinstance(e, Mul):
            out = self.expand(e.factors[0])
            for f in e.factors[1:]:
                out = self.mul(out, self.expand(f))
            return out
        if isinstance(e, Frac):
            return self.mul(self.expand(e.num), self.inv(self.expand(e.den)))
        if isinstance(e, Pow):
            if isinstance(e.base, Const) and e.base.kind is ConstKind.E:
                return self._function(Apply("exp", (e.exp,)), "exp", e.exp, shown=e)
            k = rational(e.exp)
            if k is None:
                raise NoExpansionError
            s = self.power(self.expand(e.base), k)
            if k.denominator != 1:
                self._show(e, s)
            return s
        if isinstance(e, Root):
            n = rational(e.index)
            if n is None or n.denominator != 1 or n < 2:
                raise NoExpansionError
            base = self.expand(e.radicand)
            odd = n % 2 == 1
            if odd and base.known and base.c[0] < 0:
                s = self.neg(self.power(self.neg(base), Fraction(1, int(n)), odd_root=True))
            else:
                s = self.power(base, Fraction(1, int(n)), odd_root=odd)
            self._show(e, s)
            return s
        if isinstance(e, Apply) and len(e.args) == 1:
            return self._function(e, e.fn, e.args[0], shown=e)
        raise NoExpansionError

    def _function(self, e: Expr, fn: str, arg: Expr, *, shown: Expr) -> Series:
        g = self.expand(arg)
        if fn == "ln":
            if not g.known:
                raise PrecisionLostError
            if g.v != 0 or g.c[0] != 1:
                raise NoExpansionError  # ln of a number other than 1 is irrational
            h = self.add(g, self._make(0, [Fraction(-1)], _INF))
            s = self.compose(_ln1p, h)
        elif fn in QUOTIENTS:
            top, bottom = QUOTIENTS[fn]
            above = self._make(0, [Fraction(1)], _INF) if top is None else self._near_zero(top, g)
            s = self.mul(above, self.inv(self._near_zero(bottom, g)))
        elif fn in _COEFS:
            if g.known and g.v == 0 and fn != "exp":
                raise NoExpansionError
            if fn == "exp" and g.known and g.v <= 0:
                raise NoExpansionError  # e^{c + …} with c ≠ 0: irrational
            s = self.compose(_COEFS[fn], g)
        else:
            raise NoExpansionError
        self._show(shown, s)
        return s

    def _near_zero(self, fn: str, g: Series) -> Series:
        if g.known and g.v == 0:
            raise NoExpansionError  # sin, cos, … of a number other than 0 are irrational
        return self.compose(_COEFS[fn], g)

    def _show(self, e: Expr, s: Series) -> None:
        if all(x.expr != e for x in self.shown):
            self.shown.append(_Shown(e, s))


# -- coefficients ---------------------------------------------------------------------------------
def _exp(n: int) -> Fraction:
    return Fraction(1, factorial(n))


def _sin(n: int) -> Fraction:
    return Fraction((-1) ** ((n - 1) // 2), factorial(n)) if n % 2 else Fraction(0)


def _cos(n: int) -> Fraction:
    return Fraction((-1) ** (n // 2), factorial(n)) if n % 2 == 0 else Fraction(0)


def _sinh(n: int) -> Fraction:
    return Fraction(1, factorial(n)) if n % 2 else Fraction(0)


def _cosh(n: int) -> Fraction:
    return Fraction(1, factorial(n)) if n % 2 == 0 else Fraction(0)


def _ln1p(n: int) -> Fraction:
    return Fraction((-1) ** (n + 1), n) if n else Fraction(0)


def _arctan(n: int) -> Fraction:
    return Fraction((-1) ** ((n - 1) // 2), n) if n % 2 else Fraction(0)


def _arcsin(n: int) -> Fraction:
    if n % 2 == 0:
        return Fraction(0)
    k = (n - 1) // 2
    return Fraction(factorial(2 * k), 4**k * factorial(k) ** 2 * (2 * k + 1))


def _artanh(n: int) -> Fraction:
    return Fraction(1, n) if n % 2 else Fraction(0)


def _arsinh(n: int) -> Fraction:
    return _arcsin(n) * (-1) ** ((n - 1) // 2) if n % 2 else Fraction(0)


_COEFS: dict[str, Callable[[int], Fraction]] = {
    "exp": _exp,
    "sin": _sin,
    "cos": _cos,
    "sinh": _sinh,
    "cosh": _cosh,
    "arctan": _arctan,
    "arcsin": _arcsin,
    "artanh": _artanh,
    "arsinh": _arsinh,
}

QUOTIENTS: dict[str, tuple[str | None, str]] = {
    "tan": ("sin", "cos"),
    "cot": ("cos", "sin"),
    "sec": (None, "cos"),
    "csc": (None, "sin"),
    "tanh": ("sinh", "cosh"),
    "coth": ("cosh", "sinh"),
    "sech": (None, "cosh"),
    "csch": (None, "sinh"),
}
r"""The functions that are quotients of two series: ``\tan = \frac{\sin}{\cos}``."""


def _binomial(k: Fraction, n: int) -> Fraction:
    out = Fraction(1)
    for i in range(n):
        out = out * (k - i) / (i + 1)
    return out


def _rational_power(c: Fraction, k: Fraction) -> Fraction | None:
    """``c^k`` when it is rational and real (``4^{1/2} = 2``)."""
    if c < 0 and k.denominator % 2 == 0:
        return None
    root = k.denominator
    sign = -1 if c < 0 else 1
    num_root = _int_root(abs(c.numerator), root)
    den_root = _int_root(c.denominator, root)
    if num_root is None or den_root is None:
        return None
    base = Fraction(sign * num_root, den_root)
    return base**k.numerator


def _int_root(n: int, k: int) -> int | None:
    """The exact ``k``-th root of ``n ≥ 0`` (integer Newton steps: no
    floating point, whatever the size of ``n``)."""
    if n < 2:
        return n
    x = 1 << -(-n.bit_length() // k)  # at least the root
    while True:
        y = ((k - 1) * x + n // x ** (k - 1)) // k
        if y >= x:
            break
        x = y
    return x if x**k == n else None


# -- the method -----------------------------------------------------------------------------------
def series_limit(goal: Limit) -> Derivation | None:
    """The limit from the leading term of the body's expansion, when the
    body has one and it holds a function with a Taylor series."""
    t, p = goal.var, goal.point
    at_infinity = infinity_sign(p)
    for cap in PRECISIONS:
        top: Series | None = None
        bottom: Series | None = None
        try:
            ex = Expansions(t, p, goal.side, cap)
            body = goal.expr
            if isinstance(body, Frac):
                top, bottom = ex.expand(body.num), ex.expand(body.den)
                s = ex.mul(top, ex.inv(bottom))
            else:
                s = ex.expand(body)
        except NoExpansionError:
            return None
        except PrecisionLostError:
            continue
        if not s.known:
            continue
        if not ex.shown:
            return None  # no function to expand: the algebraic methods' work
        value = _value(s, goal, at_infinity)
        if value is None:
            return None
        return _derivation(goal, ex, s, value, top=top, bottom=bottom)
    return None


def _value(s: Series, goal: Limit, at_infinity: int) -> Expr | None:
    if s.v > 0:
        return Int(0)
    if s.v == 0:
        return num(s.c[0])
    sign = 1 if s.c[0] > 0 else -1
    if not at_infinity and s.v % 2:
        if goal.side is None:
            return None  # ±∞ from the two sides: the one-sided limits differ
        sign *= 1 if goal.side == "+" else -1
    return INF if sign > 0 else NEG_INF


def _derivation(
    goal: Limit,
    ex: Expansions,
    s: Series,
    value: Expr,
    *,
    top: Series | None,
    bottom: Series | None,
) -> Derivation:
    t, p = goal.var, goal.point
    known = [Eq(x.expr, printed(x.series, t, p, MAX_SHOWN)) for x in ex.shown]
    params: dict[str, Param] = {
        "t": t,
        "p": p,
        "small": Frac(Int(1), t),
        "known": known[0] if len(known) == 1 else Tuple(tuple(known), Meta(hints=("bare",))),
        "value": value,
    }
    at_infinity = bool(infinity_sign(p))
    if top is not None and bottom is not None:
        params["top"] = printed(top, t, p, 1)
        params["bottom"] = printed(bottom, t, p, 1)
        message = "lim-series-infinity" if at_infinity else "lim-series"
    else:
        params["expansion"] = Eq(goal.expr, printed(s, t, p, 1))
        message = "lim-series-sum-infinity" if at_infinity else "lim-series-sum"
    step = rewrite_step("lim.series", message, goal, value, params, cost=SERIES_COST)
    return Derivation(goal, value, (step,), step.cost)


def printed(s: Series, t: Sym, p: Expr, terms: int) -> Expr:
    """The first ``terms`` nonzero terms of ``s`` and an ``O(·)`` of the
    next power, in powers of ``t - p`` (of ``\\frac{1}{t}`` at ``±∞``); an
    exact series (a polynomial) of at most :data:`MAX_SHOWN` terms in full."""
    if s.o >= _INF and sum(1 for c in s.c if c) <= MAX_SHOWN:
        terms = MAX_SHOWN
    shown: list[Expr] = []
    last = s.v - 1
    flip = infinity_sign(p) < 0  # t = -1/u: u^k = (-1)^k t^{-k}
    for i, c in enumerate(s.c):
        if c == 0:
            continue
        if len(shown) == terms:
            break
        k = s.v + i
        shown.append(_term(-c if flip and k % 2 else c, k, t, p))
        last = k
    rest = next((s.v + i for i, c in enumerate(s.c) if s.v + i > last and c != 0), s.o)
    if rest >= _INF:
        return shown[0] if len(shown) == 1 else Add(tuple(shown))
    shown.append(Apply("O", (_monomial(rest, t, p),)))
    return shown[0] if len(shown) == 1 else Add(tuple(shown))


def _monomial(k: int, t: Sym, p: Expr) -> Expr:
    sign = infinity_sign(p)
    if sign:
        base: Expr = t
        k = -k
    else:
        base = t if rational(p) == 0 else Add((t, Neg(p)))
    if k == 0:
        return Int(1)
    if k > 0:
        return base if k == 1 else Pow(base, Int(k))
    return Frac(Int(1), base if k == -1 else Pow(base, Int(-k)))


def _term(c: Fraction, k: int, t: Sym, p: Expr) -> Expr:
    m = _monomial(k, t, p)
    magnitude = abs(c)
    if m == Int(1):
        body: Expr = num(magnitude)
    elif isinstance(m, Frac):
        body = Frac(Int(magnitude.numerator), _times(magnitude.denominator, m.den))
    elif magnitude == 1:
        body = m
    elif magnitude.denominator == 1:
        body = Mul((Int(magnitude.numerator), m))
    else:
        top = m if magnitude.numerator == 1 else Mul((Int(magnitude.numerator), m))
        body = Frac(top, Int(magnitude.denominator))
    return Neg(body) if c < 0 else body


def _times(n: int, e: Expr) -> Expr:
    return e if n == 1 else Mul((Int(n), e))


__all__ = [
    "PRECISIONS",
    "QUOTIENTS",
    "SERIES_COST",
    "Expansions",
    "NoExpansionError",
    "PrecisionLostError",
    "Series",
    "printed",
    "series_limit",
]
