r"""A function near one number, as an exact power series: ``e^{\sin x} = 1 + t
+ \frac{t^2}{2} - \frac{t^4}{8} + \cdots`` for ``x = t``.

The coefficients are constants in closed form (:mod:`incal.verify.constants`):
``\sin x`` about ``x = 1`` has the coefficients ``\sin 1``, ``\cos 1``,
``-\frac{1}{2}\sin 1``, .... They come from recurrences: for ``h = e^g`` the
equation ``h' = g'h`` gives ``n h_n = \sum_k k g_k h_{n-k}``, and in the same
way for powers, logarithms, sines and cosines. The other functions are
integrals of these: ``(\arctan g)' = \frac{g'}{1+g^2}``. No derivative of the
function itself is formed, so this is a second way to the numbers
``\frac{f^{(k)}(a)}{k!}``, independent of a solution that differentiates.

A series may begin with a negative power on the way (``\frac{\sin x}{x}``). A
function that has no power series at the number raises :class:`NoSeriesError`
with the reason.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Final, Literal

import mpmath

from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Derivative,
    Expr,
    Frac,
    Int,
    Mul,
    Neg,
    Pow,
    Root,
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.verify.constants import (
    ONE,
    PI,
    ZERO,
    Num,
    UndecidedError,
    UnsupportedError,
    arctangent,
    exponential,
    inverse,
    logarithm,
    of,
    power,
    sine_cosine,
    special,
)
from incal.verify.convergence import constant_value
from incal.verify.power_series import read_powers

type Reason = Literal["undefined", "not-smooth"]

_FAR: Final = 10**6
"""The first power of the series 0."""
_EXTRA: Final = (4, 14, 40)
"""How many more terms are kept, for those that cancel or are divided away."""
MAX_EXPONENT: Final = 10**5
"""``(1+x)^{100000}`` is no harder than ``(1+x)^4``: the coefficients come
from a recurrence."""
_HALF: Final = Fraction(1, 2)


class NoSeriesError(UnsupportedError):
    """The function has no power series about the number: it has no value
    there (``undefined``), or a derivative does not exist
    (``not-smooth``)."""

    def __init__(self, reason: Reason) -> None:
        super().__init__(reason)
        self.reason: Reason = reason


class TooShortError(Exception):
    """The known terms cancel."""


@dataclass(frozen=True, slots=True)
class Local:
    """``\\sum_i c_i t^{v+i}``, known below the power ``t^{end}``; the first
    coefficient is not 0."""

    v: int
    c: tuple[Num, ...]

    @property
    def end(self) -> int:
        return self.v + len(self.c)

    def at(self, k: int) -> Num:
        """The coefficient of ``t^k``."""
        return self.c[k - self.v] if self.v <= k < self.end else ZERO

    @property
    def is_nothing(self) -> bool:
        """The number 0."""
        return self.v >= _FAR


NOTHING: Final = Local(_FAR, ())


def _made(v: int, c: list[Num]) -> Local:
    first = next((i for i, x in enumerate(c) if not x.is_nothing and x.settled()), len(c))
    return Local(v + first, tuple(c[first:]))


class Expansion:
    """Reads expressions in ``x`` as series in ``t = x - a`` with ``size``
    terms."""

    def __init__(self, x: Sym, a: Num, size: int) -> None:
        self.x = x
        self.size = size
        self.line = self.add(self.number(a), Local(1, (ONE, *[ZERO] * (size - 1))))
        self.known: dict[Expr, Local] = {}
        self.functions: set[Sym] = set()
        """Letters that stand for functions of ``x``, with their series."""

    # -- arithmetic --------------------------------------------------------------------------
    def number(self, c: Num) -> Local:
        return NOTHING if c.is_nothing else Local(0, (c, *[ZERO] * (self.size - 1)))

    def add(self, *parts: Local) -> Local:
        real = [p for p in parts if not p.is_nothing]
        if not real:
            return NOTHING
        v, end = min(p.v for p in real), min(p.end for p in real)
        out = []
        for k in range(v, end):
            total = ZERO
            for p in real:
                total += p.at(k)
            out.append(total)
        return _made(v, out) if end > v else Local(end, ())

    def negative(self, a: Local) -> Local:
        return Local(a.v, tuple(-x for x in a.c))

    def scaled(self, a: Local, c: Num) -> Local:
        return NOTHING if c == ZERO else Local(a.v, tuple(x * c for x in a.c))

    def times(self, a: Local, b: Local) -> Local:
        if a.is_nothing or b.is_nothing:
            return NOTHING
        n = min(len(a.c), len(b.c))
        out = []
        for k in range(n):
            total = ZERO
            for i in range(k + 1):
                if a.c[i] != ZERO and b.c[k - i] != ZERO:
                    total += a.c[i] * b.c[k - i]
            out.append(total)
        return _made(a.v + b.v, out)

    def inverse(self, a: Local) -> Local:
        return self.power(a, Fraction(-1))

    def power(self, a: Local, r: Fraction) -> Local:
        """``a^r`` for the real root."""
        if r == 0:
            return self.number(ONE)
        if a.is_nothing:
            if r > 0 and r.denominator == 1:
                return NOTHING
            raise NoSeriesError("undefined" if r < 0 else "not-smooth")
        if max(abs(r.numerator), r.denominator) > MAX_EXPONENT:
            raise UnsupportedError("a power that is too high")
        if not a.c:
            if r < 0 or r.denominator != 1 or a.v * r >= _FAR:
                raise TooShortError
            return Local(a.v * r.numerator, ())  # O(t^3)^2 = O(t^6)
        s = a.c[0].sign()
        if r.denominator != 1 and a.v:
            self._is_smooth(a.v, s, r)
        if abs(a.v * r) >= _FAR:
            raise UnsupportedError("a power that is too high")
        if s < 0 and r.denominator % 2 == 0:
            raise NoSeriesError("undefined")
        first = power(a.c[0] if s > 0 else -a.c[0], r)
        if s < 0 and r.numerator % 2:
            first = -first
        unit = inverse(a.c[0])
        h = [x * unit for x in a.c]
        out = [ONE]
        for n in range(1, len(h)):
            total = ZERO
            for k in range(1, n + 1):
                if h[k] != ZERO:
                    total += (h[k] * out[n - k]).scaled(r * k - (n - k))
            out.append(total.scaled(Fraction(1, n)))
        return self.scaled(Local(int(a.v * r), tuple(out)), first)

    def _is_smooth(self, v: int, s: int, r: Fraction) -> None:
        """``(c t^v)^r`` is a power of ``t`` on both sides of 0."""
        even = r.denominator % 2 == 0
        one_side = even and (s < 0 or v % 2 == 1)
        if r < 0 or (even and s < 0 and v % 2 == 0):
            raise NoSeriesError("undefined")
        k = v * r
        if one_side or k.denominator != 1 or (even and k.numerator % 2 == 1):
            raise NoSeriesError("not-smooth")

    def slope(self, a: Local) -> Local:
        """The derivative."""
        if a.is_nothing:
            return NOTHING
        return _made(a.v - 1, [x.scaled(Fraction(a.v + i)) for i, x in enumerate(a.c)])

    def integral(self, a: Local, first: Num) -> Local:
        """The integral with the value ``first`` at ``t = 0``."""
        if a.is_nothing:
            return self.number(first)
        if a.v < 0:
            raise NoSeriesError("undefined")
        rest = [x.scaled(Fraction(1, a.v + i + 1)) for i, x in enumerate(a.c)]
        return _made(0, [first, *[ZERO] * a.v, *rest])

    def start(self, a: Local) -> Num:
        """The value at ``t = 0``."""
        if a.is_nothing:
            return ZERO
        if a.v < 0:
            raise NoSeriesError("undefined")
        if a.end <= 0:
            raise TooShortError
        return a.at(0)

    def exponential(self, a: Local) -> Local:
        first = exponential(self.start(a))
        out = [ONE]
        for n in range(1, min(a.end, self.size) if not a.is_nothing else self.size):
            total = ZERO
            for k in range(1, n + 1):
                g = a.at(k)
                if g != ZERO:
                    total += (g * out[n - k]).scaled(Fraction(k, n))
            out.append(total)
        return self.scaled(Local(0, tuple(out)), first)

    def logarithm(self, a: Local) -> Local:
        if a.is_nothing or a.v:
            raise NoSeriesError("undefined")
        if not a.c:
            raise TooShortError
        if a.c[0].sign() < 0:
            raise NoSeriesError("undefined")
        return self.integral(self.times(self.slope(a), self.inverse(a)), logarithm(a.c[0]))

    def sine_cosine(self, a: Local) -> tuple[Local, Local]:
        s0, c0 = sine_cosine(self.start(a))
        sin, cos = [ZERO], [ONE]
        for n in range(1, min(a.end, self.size) if not a.is_nothing else self.size):
            s = c = ZERO
            for k in range(1, n + 1):
                g = a.at(k)
                if g != ZERO:
                    s += (g * cos[n - k]).scaled(Fraction(k, n))
                    c += (g * sin[n - k]).scaled(Fraction(-k, n))
            sin.append(s)
            cos.append(c)
        # the angle is a.at(0) plus the rest
        up, right = _made(0, sin), _made(0, cos)
        return (
            self.add(self.scaled(right, s0), self.scaled(up, c0)),
            self.add(self.scaled(right, c0), self.negative(self.scaled(up, s0))),
        )

    # -- reading -----------------------------------------------------------------------------
    def put(self, letter: Sym, series: Local) -> None:
        """``letter`` stands for a function with this series: ``y`` in ``\\sin(xy)``."""
        self.known[letter] = series
        self.functions.add(letter)

    def is_constant(self, e: Expr) -> bool:
        return e.free_of(self.x) and not (self.functions and free_letters(e) & self.functions)

    def of(self, e: Expr) -> Local:
        if e not in self.known:
            self.known[e] = self._read(e)
        return self.known[e]

    def _read(self, e: Expr) -> Local:
        if e == self.x:
            return self.line
        if self.is_constant(e):
            found = constant_value(e)
            if found is None or found[0]:
                raise UnsupportedError("not a number")
            return self.number(found[1])
        if isinstance(e, Neg):
            return self.negative(self.of(e.arg))
        if isinstance(e, Add):
            return self.add(*(self.of(t) for t in e.terms))
        if isinstance(e, Mul):
            out = self.of(e.factors[0])
            for f in e.factors[1:]:
                out = self.times(out, self.of(f))
            return out
        if isinstance(e, Frac):
            return self.times(self.of(e.num), self.inverse(self.of(e.den)))
        if isinstance(e, Root):
            k = rational_value(e.index)
            if k is None or k.denominator != 1 or k < 1:
                raise UnsupportedError("a root with this index")
            return self.power(self.of(e.radicand), 1 / k)
        if isinstance(e, Pow):
            return self._power(e.base, e.exp)
        if isinstance(e, Apply):
            return self._apply(e)
        if isinstance(e, Sum) and e.is_infinite:
            return self._series(e)
        if isinstance(e, Derivative) and e.var == self.x:
            out = self.of(e.expr)
            for _ in range(e.order):
                out = self.slope(out)
            return out
        raise UnsupportedError(f"{type(e).__name__} has no expansion")

    def _series(self, s: Sum) -> Local:
        """A series in powers of ``x - a``: its terms up to the power that is
        needed, put together."""
        n = s.var
        p = read_powers(s.expr, n)
        first = rational_value(s.lower)
        if p is None or first is None or first.denominator != 1:
            raise UnsupportedError("not a power series")
        front, base = self.of(p.front), self.of(p.base)
        if base.is_nothing or not base.c or base.v < 1 or front.is_nothing or not front.c:
            raise UnsupportedError("not a series about this number")
        out = NOTHING
        k = int(first)
        while front.v + k * base.v < min(self.size, out.end):
            out = self.add(out, self.of(substitute(s.expr, {n: Int(k)})))
            k += 1
        # the terms left out have no lower power than this
        rest = Local(front.v + k * base.v, ())
        return self.add(out, rest)

    def _power(self, base: Expr, exp: Expr) -> Local:
        if isinstance(base, Const) and base.kind is ConstKind.E:
            return self.exponential(self.of(exp))
        r = rational_value(exp)
        inner = self.of(base)
        if r is not None:
            if r.denominator != 1 and not inner.is_nothing and inner.c and inner.c[0].sign() < 0:
                raise NoSeriesError("undefined")  # x^{1/3} for x < 0, unlike \sqrt[3]{x}
            if r.denominator != 1 and not inner.is_nothing and inner.v % 2:
                raise NoSeriesError("undefined" if r < 0 else "not-smooth")
            return self.power(inner, r)
        above = self.of(exp)
        if above.is_nothing:  # x^{0\pi}
            return self.number(ONE)
        if self.is_constant(exp) and (inner.is_nothing or inner.v):
            raise NoSeriesError("undefined" if above.c[0].sign() < 0 else "not-smooth")
        return self.exponential(self.times(above, self.logarithm(inner)))

    def _apply(self, e: Apply) -> Local:
        if e.fn == "O":  # nothing is known from this power on
            return Local(self.of(e.args[0]).v, ())
        if e.fn == "log":
            base, arg = (self.logarithm(self.of(a)) for a in e.args)
            return self.times(arg, self.inverse(base))
        if len(e.args) != 1:
            raise UnsupportedError(f"{e.fn} has no expansion")
        return self._applied(e.fn, self.of(e.args[0]))

    def _applied(self, fn: str, u: Local) -> Local:
        if fn == "ln":
            return self.logarithm(u)
        if fn == "exp":
            return self.exponential(u)
        if fn == "abs":
            return self._size(u)
        if fn in ("sin", "cos", "tan", "cot", "sec", "csc"):
            sin, cos = self.sine_cosine(u)
            return self._ratio(fn, sin, cos)
        if fn in ("sinh", "cosh", "tanh", "coth", "sech", "csch"):
            up = self.exponential(u)
            down = self.exponential(self.negative(u))
            half = of(_HALF)
            sinh = self.scaled(self.add(up, self.negative(down)), half)
            return self._ratio(_PLAIN[fn], sinh, self.scaled(self.add(up, down), half))
        if fn in ("arcsec", "arccsc"):
            return self._applied("arccos" if fn == "arcsec" else "arcsin", self.inverse(u))
        if fn in _INVERSE:
            return self._inverse_function(fn, u)
        if fn in _INTEGRALS:
            return self._integral_function(fn, u)
        raise UnsupportedError(f"{fn} has no expansion")

    def _ratio(self, fn: str, sin: Local, cos: Local) -> Local:
        if fn in ("sin", "cos"):
            return sin if fn == "sin" else cos
        top = {"tan": sin, "cot": cos}.get(fn, self.number(ONE))
        return self.times(top, self.inverse(cos if fn in ("tan", "sec") else sin))

    def _size(self, u: Local) -> Local:
        if u.is_nothing:
            return NOTHING
        if not u.c:
            raise TooShortError
        if u.v % 2:
            raise NoSeriesError("undefined" if u.v < 0 else "not-smooth")
        return u if u.c[0].sign() > 0 else self.negative(u)

    def _inverse_function(self, fn: str, u: Local) -> Local:
        one = self.number(ONE)
        c = self.start(u)
        square = self.times(u, u)
        slope = self.slope(u)
        if fn in ("arctan", "arccot"):
            turned = self.times(slope, self.inverse(self.add(one, square)))
            out = self.integral(turned, arctangent(c))
            if fn == "arctan":
                return out
            # \operatorname{arccot} u = \arctan\frac{1}{u}, and \frac{\pi}{2} at 0
            quarter = PI.scaled(_HALF)
            if not u.is_nothing:
                if u.v and (u.v % 2 or u.c[0].sign() < 0):
                    raise NoSeriesError("not-smooth")
                quarter = quarter if u.c[0].sign() > 0 else -quarter
            return self.add(self.number(quarter), self.negative(out))
        if fn in ("arcsin", "arccos"):
            side = (ONE - c * c).sign()
            if side <= 0:
                raise NoSeriesError("undefined" if side < 0 else "not-smooth")
            below = self.power(self.add(one, self.negative(square)), -_HALF)
            out = self.integral(self.times(slope, below), _arcsine(c))
            if fn == "arcsin":
                return out
            return self.add(self.number(PI.scaled(_HALF)), self.negative(out))
        if fn == "artanh":
            above, below = self.add(one, u), self.add(one, self.negative(u))
            both = self.add(self.logarithm(above), self.negative(self.logarithm(below)))
            return self.scaled(both, of(_HALF))
        unit = one if fn == "arsinh" else self.negative(one)
        if fn == "arcosh":
            side = (c - ONE).sign()
            if side <= 0:
                raise NoSeriesError("undefined" if side < 0 else "not-smooth")
        return self.logarithm(self.add(u, self.power(self.add(square, unit), _HALF)))

    def _integral_function(self, fn: str, u: Local) -> Local:
        """A function that is an integral: ``\\operatorname{Si}' u =
        \\frac{\\sin u}{u}``."""
        c = self.start(u)
        slope = self.slope(u)
        value = ZERO if c == ZERO else special(fn, c, _VALUES[fn])
        if fn in ("erf", "erfc", "erfi"):
            square = self.times(u, u)
            inner = self.exponential(square if fn == "erfi" else self.negative(square))
            front = power(PI, -_HALF).scaled(Fraction(-2 if fn == "erfc" else 2))
            if fn == "erfc" and c == ZERO:
                value = ONE
            return self.integral(self.scaled(self.times(inner, slope), front), value)
        if fn in ("FresnelS", "FresnelC"):
            angle = self.scaled(self.times(u, u), PI.scaled(_HALF))
            inner = self.sine_cosine(angle)[0 if fn == "FresnelS" else 1]
            return self.integral(self.times(inner, slope), value)
        if fn == "li":
            if c == ZERO:
                raise NoSeriesError("undefined")
            return self.integral(self.times(slope, self.inverse(self.logarithm(u))), value)
        if fn == "Ei":
            top = self.exponential(u)
        elif fn in ("Si", "Ci"):
            top = self.sine_cosine(u)[0 if fn == "Si" else 1]
        else:
            up, down = self.exponential(u), self.exponential(self.negative(u))
            sign = -1 if fn == "Shi" else 1
            top = self.scaled(self.add(up, self.scaled(down, of(sign))), of(_HALF))
        if c == ZERO and fn not in ("Si", "Shi"):
            raise NoSeriesError("undefined")
        if u.is_nothing:
            return NOTHING
        return self.integral(self.times(self.times(top, slope), self.inverse(u)), value)


_PLAIN: Final = {
    "sinh": "sin",
    "cosh": "cos",
    "tanh": "tan",
    "coth": "cot",
    "sech": "sec",
    "csch": "csc",
}
_INVERSE: Final = ("arctan", "arccot", "arcsin", "arccos", "arsinh", "arcosh", "artanh")
_VALUES: Final[dict[str, Callable[[Any], Any]]] = {
    "erf": mpmath.erf,
    "erfc": mpmath.erfc,
    "erfi": mpmath.erfi,
    "Si": mpmath.si,
    "Ci": mpmath.ci,
    "Shi": mpmath.shi,
    "Chi": mpmath.chi,
    "Ei": mpmath.ei,
    "li": mpmath.li,
    "FresnelS": mpmath.fresnels,
    "FresnelC": mpmath.fresnelc,
}
_INTEGRALS: Final = tuple(_VALUES)


def _arcsine(c: Num) -> Num:
    """``\\arcsin c = \\arctan\\frac{c}{\\sqrt{1-c^2}}`` for ``|c| < 1``."""
    return arctangent(c * power(ONE - c * c, -_HALF))


def coefficients(f: Expr, x: Sym, a: Expr, degree: int) -> tuple[Num, ...]:
    """``c_0, \\ldots, c_n`` with ``f(x) = \\sum c_k (x-a)^k`` near ``a``. Where
    ``f`` has only a hole at ``a`` (``\\frac{\\sin x}{x}`` at 0), the hole is
    filled."""
    centre = constant_value(a)
    if centre is None or centre[0]:
        raise UnsupportedError("the centre is not a number")
    for extra in _EXTRA:
        try:
            found = Expansion(x, centre[1], degree + extra).of(f)
        except TooShortError:
            continue
        if found.is_nothing:
            return (ZERO,) * (degree + 1)
        if found.v < 0:
            raise NoSeriesError("undefined")
        if found.end > degree:
            return tuple(found.at(k) for k in range(degree + 1))
    raise UndecidedError("the first terms cancel")


__all__ = ["Expansion", "Local", "NoSeriesError", "Reason", "TooShortError", "coefficients"]
