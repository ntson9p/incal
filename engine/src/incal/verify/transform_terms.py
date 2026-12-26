r"""Functions of ``t`` as sums of known terms, and their Laplace transforms (ADR-0021 §4).

A *term* is ``c\,t^p e^{\lambda t}\cos(\omega t)`` (or with a sine, or without a wave),
from ``t = a`` on: ``u(t - a)`` in front of it. Its transform is computed here with
``\mu = s - \lambda - i\omega``:

* ``\int_a^\infty t^n e^{-\mu t}\,dt = e^{-\mu a} \sum_{k=0}^{n} \frac{n!}{k!}
  \frac{a^k}{\mu^{n-k+1}}`` for a whole number ``n \ge 0``;
* ``\int_0^\infty t^p e^{-\mu t}\,dt = \Gamma(p+1)\,\mu^{-p-1}`` for ``p > -1``;
* for ``p \le -1`` only a sum of terms has a transform, one that is small enough near
  ``t = 0``: ``\frac{\sin t}{t}``. There ``\mu^{-p-1}`` still holds, and for a whole
  number ``p = -m`` the value ``\frac{(-1)^m}{(m-1)!} \mu^{m-1} (\ln\mu - H_{m-1})``
  with ``H_k = 1 + \frac12 + \dots + \frac1k`` (the finite part of ``\Gamma(p+1)\,
  \mu^{-p-1}``; what is left out is the same multiple of the coefficient of ``t^{-1}``
  in ``f(t)e^{-st}``, which is 0).

A *spike* is ``g(t)\,\delta^{(n)}(t - a)`` with the transform ``(-1)^n
\frac{d^n}{dt^n}\left[e^{-st} g(t)\right]_{t=a}``. The integral begins just before 0:
``\mathcal{L}\{\delta(t)\} = 1``.

The transform exists for ``s > \lambda`` for every term without an end. Letters are
allowed in every place. What is assumed of them is reported (:attr:`Image.needs`).
Nothing here comes from the solver. A function that is not such a sum raises
:class:`UnsupportedError`.
"""

from __future__ import annotations

from collections.abc import Iterable, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from itertools import pairwise
from math import comb, factorial
from typing import Final

from incal.algebra.simplify import tidy
from incal.ir.build import add, frac, mul, neg, num
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Claim,
    Const,
    ConstKind,
    Derivative,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Integral,
    Le,
    Lt,
    Mul,
    Neg,
    Or,
    Piecewise,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.ir.transforms import step
from incal.verify import intervals
from incal.verify.constants import UnsupportedError
from incal.verify.intervals import derivative
from incal.verify.positive import sign_where
from incal.verify.signs import number_sign

MAX_TERMS: Final = 200
MAX_POWER: Final = 24
MAX_ORDER: Final = 12
"""The highest derivative of an impulse."""

_ZERO: Final[Expr] = Int(0)
_ONE: Final[Expr] = Int(1)
_E: Final = Const(ConstKind.E)


# -- small constructors ----------------------------------------------------------------
def plus(*parts: Expr) -> Expr:
    """A sum without zeros, its rational numbers added up."""
    number = Fraction(0)
    rest: list[Expr] = []
    for p in parts:
        q = rational_value(p)
        if q is None:
            rest.append(p)
        else:
            number += q
    if number:
        rest.append(num(number))
    return add(*rest)


def times(*parts: Expr) -> Expr:
    """A product without ones, its rational numbers multiplied; 0 when a factor is 0."""
    number = Fraction(1)
    rest: list[Expr] = []
    for p in parts:
        q = rational_value(p)
        if q is None:
            rest.append(p)
        else:
            number *= q
    if number == 0:
        return _ZERO
    if number == 1:
        return mul(*rest)
    if number == -1 and rest:
        return neg(mul(*rest))
    return mul(num(number), *rest)


def raised(base: Expr, n: Expr) -> Expr:
    """``base^n``"""
    q = rational_value(n)
    if q == 0:
        return _ONE
    if q == 1:
        return base
    b = rational_value(base)
    if b is not None and q is not None and q.denominator == 1 and (b != 0 or q > 0):
        return num(b ** int(q))
    return Pow(base, n)


def over(top: Expr, below: Expr) -> Expr:
    return top if below == _ONE else frac(top, below)


def minus(e: Expr) -> Expr:
    return times(Int(-1), e)


def is_zero(e: Expr) -> bool:
    """``e`` is 0 for all values of its letters (a comparison of values, exact for
    rational expressions)."""
    q = rational_value(e)
    if q is not None:
        return q == 0
    q = rational_value(tidy(e))
    if q is not None:
        return q == 0
    from incal.verify.check import equivalent  # noqa: PLC0415 - cycle

    return equivalent(e, _ZERO).status.value in {"passed", "numeric"}


# -- terms -----------------------------------------------------------------------------
@dataclass(frozen=True, slots=True)
class Term:
    """``c t^p e^{\\lambda t} \\cos(\\omega t) u(t - a)``."""

    c: Expr = _ONE
    p: Expr = _ZERO
    rate: Expr = _ZERO
    """``\\lambda``"""
    wave: str = ""
    """``"cos"``, ``"sin"``, or ``""``."""
    speed: Expr = _ZERO
    """``\\omega``"""
    start: Expr | None = None
    """``a > 0``; ``None``: from 0 on."""

    @property
    def is_constant(self) -> bool:
        return self.start is None and not self.wave and self.p == _ZERO and is_zero(self.rate)

    def expression(self, t: Sym) -> Expr:
        parts = [self.c, raised(t, self.p)]
        if self.rate != _ZERO:
            parts.append(Pow(_E, times(self.rate, t)))
        if self.wave:
            parts.append(Apply(self.wave, (times(self.speed, t),)))
        if self.start is not None:
            parts.append(step(plus(t, minus(self.start))))
        return times(*parts)


@dataclass(frozen=True, slots=True)
class Spike:
    """``g(t)\\,\\delta^{(n)}(t - a)``."""

    g: Expr
    order: int
    at: Expr


@dataclass(frozen=True)
class Parts:
    """A function as a sum of terms and spikes."""

    terms: tuple[Term, ...] = ()
    spikes: tuple[Spike, ...] = ()

    def plus(self, other: Parts) -> Parts:
        return _checked(Parts(self.terms + other.terms, self.spikes + other.spikes))

    def scaled(self, c: Expr) -> Parts:
        return Parts(
            tuple(replace(x, c=times(c, x.c)) for x in self.terms),
            tuple(replace(x, g=times(c, x.g)) for x in self.spikes),
        )

    def expression(self, t: Sym) -> Expr:
        """The terms as a function (without the spikes)."""
        return plus(*(x.expression(t) for x in self.terms))


def _checked(p: Parts) -> Parts:
    if len(p.terms) + len(p.spikes) > MAX_TERMS:
        raise UnsupportedError("too many terms")
    return p


@dataclass(frozen=True)
class Image:
    """A Laplace transform."""

    value: Expr
    above: tuple[Expr, ...]
    """It exists for every ``s`` above all of these, and formula and integral agree
    there; no numbers: for every ``s``."""
    needs: tuple[Expr, ...] = ()
    """What is assumed of letters: ``n > -1``, ``a \\ge 0``."""


# -- reading ---------------------------------------------------------------------------
@dataclass
class Reader:
    """Reads functions of ``t \\ge 0`` as sums of terms."""

    t: Sym
    conditions: tuple[Expr, ...] = ()
    needs: list[Expr] = field(default_factory=list)

    def read(self, e: Expr) -> Parts:
        t = self.t
        if e.free_of(t):
            _check_number(e)
            return Parts((Term(e),)) if e != _ZERO else Parts()
        if e == t:
            return Parts((Term(p=_ONE),))
        if isinstance(e, Neg):
            return self.read(e.arg).scaled(Int(-1))
        if isinstance(e, Add):
            out = Parts()
            for x in e.terms:
                out = out.plus(self.read(x))
            return out
        if isinstance(e, Mul):
            return self._product(e.factors)
        if isinstance(e, Frac):
            return self._product((e.num, *([] if e.den == _ONE else [Pow(e.den, Int(-1))])))
        if isinstance(e, Pow):
            return self._power(e.base, e.exp)
        if isinstance(e, Root):
            return self._power(e.radicand, frac(_ONE, e.index))
        if isinstance(e, Apply):
            return self._apply(e)
        if isinstance(e, Piecewise):
            return self._pieces(e)
        if isinstance(e, Integral):
            return self._integral(e)
        if isinstance(e, Derivative) and e.var == t:
            f = e.expr
            try:
                for _ in range(e.order):
                    f = derivative(f, t)
            except intervals.UnsupportedError as why:
                raise UnsupportedError(str(why)) from None
            return self.read(f)
        raise UnsupportedError(type(e).__name__)

    # products
    def _product(self, factors: Sequence[Expr]) -> Parts:
        out, done = Parts((Term(),)), _ONE
        for f in factors:
            other = self.read(f)
            if out.spikes and other.spikes:
                raise UnsupportedError("a product of impulses")
            spikes = [self._beside(x, f, other.terms) for x in out.spikes]
            spikes += [self._beside(x, done, out.terms) for x in other.spikes]
            terms = [r for a in out.terms for b in other.terms for r in self._times(a, b)]
            out = _checked(Parts(tuple(terms), tuple(spikes)))
            done = times(done, f)
        return out

    def _beside(self, x: Spike, f: Expr, terms: tuple[Term, ...]) -> Spike:
        """An impulse times a function that has no jump at the same place."""
        for y in terms:
            if y.start is not None and is_zero(plus(y.start, minus(x.at))):
                raise UnsupportedError("an impulse at a jump")
        return replace(x, g=times(x.g, f))

    def _times(self, a: Term, b: Term) -> list[Term]:
        start = self._later(a.start, b.start)
        whole = Term(
            times(a.c, b.c),
            plus(a.p, b.p),
            plus(a.rate, b.rate),
            start=start,
        )
        if not (a.wave and b.wave):
            one = a if a.wave else b
            return [replace(whole, wave=one.wave, speed=one.speed)]
        # cos A cos B = (cos(A-B) + cos(A+B))/2, and so on
        less, more = plus(a.speed, minus(b.speed)), plus(a.speed, b.speed)
        half = num(Fraction(1, 2))
        if a.wave == b.wave:
            sign = _ONE if a.wave == "cos" else Int(-1)
            made = [("cos", less, _ONE), ("cos", more, sign)]
        else:
            sign = _ONE if a.wave == "sin" else Int(-1)
            made = [("sin", more, _ONE), ("sin", less, sign)]
        return [replace(whole, c=times(half, k, whole.c), wave=w, speed=v) for w, v, k in made]

    def _later(self, a: Expr | None, b: Expr | None) -> Expr | None:
        if a is None or b is None or a == b:
            return b if a is None else a
        return a if self.sign(plus(a, minus(b))) >= 0 else b

    def sign(self, e: Expr) -> int:
        """The sign of a number or of an expression in letters with conditions."""
        q = rational_value(e)
        if q is not None:
            return (q > 0) - (q < 0)
        e = tidy(e)
        q = rational_value(e)
        if q is not None:
            return (q > 0) - (q < 0)
        if not e.free_symbols():
            found = number_sign(e)
            if found is None:
                raise UnsupportedError("the sign of a number is not known")
            return found[0]
        found_sign = sign_where(e, self.conditions)
        if not found_sign:
            raise UnsupportedError("the sign of a letter is not known")
        return found_sign

    # powers and exponentials
    def _power(self, base: Expr, exp: Expr) -> Parts:
        t = self.t
        if base.free_of(t):
            rate, front = self.line(exp)
            log = _ONE if base == _E else Apply("ln", (base,))
            if base != _E and self.sign(base) <= 0:
                raise UnsupportedError("a power of a negative number")
            return Parts((Term(raised(base, front), rate=times(rate, log)),))
        if not exp.free_of(t):
            raise UnsupportedError("a variable base with a variable exponent")
        n = rational_value(exp)
        inner = self.read(base)
        if n is not None and n.denominator == 1 and n > 0:
            if n > MAX_POWER:
                raise UnsupportedError("a high power")
            return self._product([base] * int(n))
        if inner.spikes or len(inner.terms) != 1:
            raise UnsupportedError("a power of a sum")
        (one,) = inner.terms
        if one.wave or one.start is not None:
            raise UnsupportedError("a power of a wave")
        if (n is None or n.denominator != 1) and one.c != _ONE and self.sign(one.c) <= 0:
            raise UnsupportedError("a root of a negative number")
        return Parts((Term(raised(one.c, exp), times(one.p, exp), times(one.rate, exp)),))

    def line(self, u: Expr) -> tuple[Expr, Expr]:
        """``u = kt + b`` as ``(k, b)``."""
        slope, rest = _ZERO, _ZERO
        got = self.read(u)
        for x in got.terms:
            if x.wave or x.start is not None or x.rate != _ZERO or x.p not in (_ZERO, _ONE):
                raise UnsupportedError("not a linear function")
            if x.p == _ONE:
                slope = plus(slope, x.c)
            else:
                rest = plus(rest, x.c)
        if got.spikes:
            raise UnsupportedError("not a linear function")
        return slope, rest

    # functions
    def _apply(self, e: Apply) -> Parts:
        half = num(Fraction(1, 2))
        u = e.args[0]
        match e.fn:
            case "exp":
                return self._power(_E, u)
            case "sin" | "cos":
                k, b = self.line(u)
                if b == _ZERO:
                    return Parts((Term(wave=e.fn, speed=k),))
                sine, cosine = Apply("sin", (b,)), Apply("cos", (b,))
                if e.fn == "sin":  # sin(kt)cos b + cos(kt)sin b
                    parts = (Term(cosine, wave="sin", speed=k), Term(sine, wave="cos", speed=k))
                else:
                    parts = (
                        Term(cosine, wave="cos", speed=k),
                        Term(minus(sine), wave="sin", speed=k),
                    )
                return Parts(parts)
            case "sinh" | "cosh":
                sign = half if e.fn == "cosh" else minus(half)
                rising = self._power(_E, u).scaled(half)
                return rising.plus(self._power(_E, minus(u)).scaled(sign))
            case "step":
                return Parts(tuple(self._step(u)))
            case "impulse":
                return self._impulse(e)
            case "abs":  # |u| = 2u\,u(u) - u
                whole = self.read(u).scaled(Int(-1))
                return whole.plus(self._product((Int(2), u, step(u))))
            case _:
                raise UnsupportedError(f"the function {e.fn}")

    def _step(self, u: Expr) -> list[Term]:
        """``u(kt + b)`` for ``t \\ge 0``"""
        k, b = self.line(u)
        if is_zero(k):
            raise UnsupportedError("a step function of a constant")
        rising = self.sign(k) > 0
        at = tidy(over(minus(b), k))
        start = self._place(at)
        after = Term(start=start)
        if rising:
            return [after]
        return [Term(), replace(after, c=Int(-1))] if start is not None else []

    def _place(self, at: Expr) -> Expr | None:
        """``a`` as a place after 0: ``None`` for ``a \\le 0``."""
        try:
            return at if self.sign(at) > 0 else None
        except UnsupportedError:
            if not at.free_symbols():
                raise
        self.needs.append(Ge(at, _ZERO))
        return at

    def _impulse(self, e: Apply) -> Parts:
        k, b = self.line(e.args[0])
        order = rational_value(e.args[1]) if len(e.args) > 1 else Fraction(0)
        if order is None or order.denominator != 1 or not 0 <= order <= MAX_ORDER:
            raise UnsupportedError("an impulse of this order")
        n = int(order)
        at = tidy(over(minus(b), k))
        if not at.free_symbols() and self.sign(at) < 0:
            return Parts()
        if at.free_symbols():
            self._place(at)
        size = k if self.sign(k) > 0 else minus(k)
        front = over(_ONE, times(size, raised(k, Int(n))))
        return Parts((), (Spike(front, n, at),))

    # functions in pieces
    def _pieces(self, e: Piecewise) -> Parts:
        cells = self._cells(e)
        out = Parts()
        for value, low, high in cells:
            front = _ONE if low is None else step(plus(self.t, minus(low)))
            if high is not None:
                front = plus(front, minus(step(plus(self.t, minus(high)))))
            out = out.plus(self._product((value, front)))
        return out

    def _cells(self, e: Piecewise) -> list[tuple[Expr, Expr | None, Expr | None]]:
        """The pieces with their ends for ``t \\ge 0``, from left to right."""
        found: list[tuple[Expr, Expr | None, Expr | None]] = []
        other: Expr | None = None
        for value, condition in e.pieces:
            if other is not None:
                raise UnsupportedError("a piece after the last one")
            if condition == Claim("otherwise", ()):
                other = value
                continue
            for low, high in self.intervals(condition):
                first = None if low is None else self._place(low)
                if high is not None and self._ends_before_zero(high):
                    continue
                found.append((value, first, high))
        return self._joined(found, other)

    def _ends_before_zero(self, high: Expr) -> bool:
        return not high.free_symbols() and self.sign(high) <= 0

    def _joined(
        self, found: list[tuple[Expr, Expr | None, Expr | None]], other: Expr | None
    ) -> list[tuple[Expr, Expr | None, Expr | None]]:
        """The pieces one after the other; ``other`` stands in the gaps."""
        left = list(found)
        out: list[tuple[Expr, Expr | None, Expr | None]] = []
        at: Expr | None = None
        while True:
            here = [p for p in left if self._same_place(p[1], at)]
            if len(here) > 1:
                raise UnsupportedError("two pieces at the same place")
            if here:
                left.remove(here[0])
                out.append(here[0])
                at = here[0][2]
                if at is None:
                    break
                continue
            if other is None:
                raise UnsupportedError("the function has no value somewhere")
            following = self._first(left)
            out.append((other, at, following))
            if following is None:
                break
            at = following
        if left:
            raise UnsupportedError("pieces that overlap")
        return out

    @staticmethod
    def _same_place(a: Expr | None, b: Expr | None) -> bool:
        if a is None or b is None:
            return a is b
        return a == b or is_zero(plus(a, minus(b)))

    def _first(self, left: list[tuple[Expr, Expr | None, Expr | None]]) -> Expr | None:
        """The place where the next piece begins."""
        places = [p[1] for p in left]
        best: Expr | None = None
        for p in places:
            if p is None:
                raise UnsupportedError("pieces that overlap")
            if best is None or self.sign(plus(p, minus(best))) < 0:
                best = p
        return best

    def intervals(self, c: Expr) -> list[tuple[Expr | None, Expr | None]]:
        """The intervals of ``t`` for a condition; whether their ends belong to them
        makes no difference for an integral."""
        t = self.t
        if isinstance(c, Or):
            return [i for item in c.items for i in self.intervals(item)]
        if isinstance(c, And):
            low: Expr | None = None
            high: Expr | None = None
            for item in c.items:
                got = self.intervals(item)
                if len(got) != 1:
                    raise UnsupportedError("a condition of this form")
                (a, b), *_ = got
                low = a if low is None else (low if a is None else self._later(low, a))
                high = b if high is None else (high if b is None else self._earlier(high, b))
            return [(low, high)]
        if isinstance(c, (Lt, Le, Gt, Ge)):
            a, b = c.children()
            if isinstance(c, (Gt, Ge)):
                a, b = b, a  # a < b
            if b == t and a.free_of(t):
                return [(a, None)]
            if a == t and b.free_of(t):
                return [(None, b)]
            slope, rest = self.line(plus(b, minus(a)))  # slope t + rest > 0
            edge = tidy(over(minus(rest), slope))
            return [(edge, None)] if self.sign(slope) > 0 else [(None, edge)]
        if isinstance(c, Eq) and t in c.children():
            return []  # one number
        raise UnsupportedError("a condition of this form")

    def _earlier(self, a: Expr, b: Expr) -> Expr:
        return b if self.sign(plus(a, minus(b))) >= 0 else a

    # integrals from 0 to t
    def _integral(self, e: Integral) -> Parts:
        """``\\int_0^t h(t, v)\\,dv``, worked out exactly."""
        v, t = e.var, self.t
        if e.lower != _ZERO or e.upper != t or v == t:
            raise UnsupportedError("an integral with other bounds")
        inner = Reader(v, self.conditions)
        got = inner.read(e.expr)
        self.needs += inner.needs
        if got.spikes:
            raise UnsupportedError("an integral of an impulse")
        out = Parts()
        for x in got.terms:
            for front, value in _from_zero(x, t):
                out = out.plus(self._product((front, value)))
        return out


def _check_number(e: Expr) -> None:
    for _, n in e.walk():
        if isinstance(n, Const) and n.kind not in (ConstKind.E, ConstKind.PI):
            raise UnsupportedError("not a real number")
        if isinstance(n, Apply) and n.fn in ("step", "impulse"):
            raise UnsupportedError("a step function of a constant")


def _from_zero(x: Term, t: Sym) -> list[tuple[Expr, Expr]]:
    """``\\int_0^t c v^n e^{\\lambda v} \\cos(\\omega v)\\,dv`` as products ``c \\cdot F(t)``.

    With ``\\mu = -\\lambda - i\\omega``: ``\\frac{n!}{\\mu^{n+1}} - e^{-\\mu t} \\sum_k
    \\frac{n!}{k!} \\frac{t^k}{\\mu^{n-k+1}}``."""
    n = rational_value(x.p)
    if n is None or n.denominator != 1 or not 0 <= n <= MAX_POWER or x.start is not None:
        raise UnsupportedError("an integral of this term")
    speed = x.speed if x.wave else _ZERO
    if x.wave and is_zero(speed):
        return [] if x.wave == "sin" else _from_zero(replace(x, wave="", speed=_ZERO), t)
    if not x.wave and is_zero(x.rate):
        return [(x.c, over(raised(t, Int(int(n) + 1)), Int(int(n) + 1)))]
    size = int(n)
    m = minus(x.rate)
    grows = Pow(_E, times(x.rate, t))
    angle = times(speed, t)
    whole = _inverse_power(m, speed, size + 1)
    parts = [(times(Int(factorial(size)), whole[_part(x)]), _ONE)]
    for k in range(size + 1):
        re, im = _inverse_power(m, speed, size - k + 1)
        front = times(num(Fraction(-factorial(size), factorial(k))), raised(t, Int(k)), grows)
        if not x.wave:
            parts.append((re, front))
            continue
        cosine, sine = Apply("cos", (angle,)), Apply("sin", (angle,))
        if x.wave == "cos":
            parts += [(re, times(front, cosine)), (minus(im), times(front, sine))]
        else:
            parts += [(re, times(front, sine)), (im, times(front, cosine))]
    return [(times(x.c, a), b) for a, b in parts]


def _part(x: Term) -> int:
    return 1 if x.wave == "sin" else 0


def _inverse_power(m: Expr, w: Expr, n: int) -> tuple[Expr, Expr]:
    """``\\frac{1}{(m - iw)^n}`` as its real and imaginary part."""
    if w == _ZERO:
        return over(_ONE, raised(m, Int(n))), _ZERO
    re: list[Expr] = []
    im: list[Expr] = []
    for j in range(n + 1):  # (m + iw)^n
        c = comb(n, j) * (-1) ** (j // 2)
        (im if j % 2 else re).append(times(num(c), raised(m, Int(n - j)), raised(w, Int(j))))
    below = raised(plus(raised(m, Int(2)), raised(w, Int(2))), Int(n))
    return over(plus(*re), below), over(plus(*im), below)


# -- transforms ------------------------------------------------------------------------
def image(
    f: Expr, t: Sym, s: Expr, conditions: tuple[Expr, ...] = (), *, period: Expr | None = None
) -> Image:
    """The Laplace transform of ``f`` at ``s``. With a period only the values of ``f`` for
    ``0 \\le t < T`` count."""
    reader = Reader(t, conditions)
    if period is None:
        return transformed(reader.read(f), t, s, reader)
    if reader.sign(period) <= 0:
        raise UnsupportedError("the period is not a positive number")
    first = plus(_ONE, minus(step(plus(t, minus(period)))))
    once = transformed(reader.read(_one_period(f, t, period, first)), t, s, reader)
    if once.above:
        raise UnsupportedError("one period without an end")
    below = plus(_ONE, minus(Pow(_E, minus(times(period, s)))))
    return Image(over(once.value, below), (_ZERO,), once.needs)


def _one_period(f: Expr, t: Sym, period: Expr, first: Expr) -> Expr:
    """``f`` up to the end of its period. A function in pieces that ends there is not
    known after it."""
    if isinstance(f, Piecewise) and f.pieces[-1][1] != Claim("otherwise", ()):
        f = Piecewise((*f.pieces, (_ZERO, Claim("otherwise", ()))))
    return mul(first, f)


def transformed(parts: Parts, t: Sym, s: Expr, reader: Reader) -> Image:
    """The transform of a sum of terms."""
    needs = list(reader.needs)
    values = [_spike(x, t, s) for x in parts.spikes]
    groups = _near_zero(parts.terms)
    for x in groups:
        if rational_value(x.p) is None and _unknown_power(x, reader):
            needs.append(Gt(x.p, Int(-1)))
        values.append(_term(x, s))
    return Image(plus(*values), _bounds(parts.terms), tuple(dict.fromkeys(needs)))


def _unknown_power(x: Term, reader: Reader) -> bool:
    try:
        if reader.sign(plus(x.p, _ONE)) > 0:
            return False
    except UnsupportedError:
        return True
    raise UnsupportedError("not integrable at 0")


def _near_zero(terms: tuple[Term, ...]) -> tuple[Term, ...]:
    """Check that the sum of the terms with ``t^{-1}``, ``t^{-3/2}``, … can be integrated
    at ``t = 0``: every power ``t^q`` with ``q \\le -1`` in its expansion has the
    coefficient 0."""
    low = [
        (p, x)
        for x in terms
        for p in [rational_value(x.p)]
        if p is not None and p <= -1 and x.c != _ZERO
    ]
    if any(x.start is not None for _, x in low):
        raise UnsupportedError("a negative power after a step")
    for q in sorted({p % 1 for p, _ in low}):
        family = [(p, x) for p, x in low if p % 1 == q]
        lowest = min(p for p, _ in family)
        power = lowest
        while power <= -1:
            total = plus(
                *(times(x.c, _coefficient(x, int(power - p))) for p, x in family if power >= p)
            )
            if not is_zero(total):
                raise NotIntegrableError(f"like t^({power}) near 0")
            power += 1
    return terms


class NotIntegrableError(UnsupportedError):
    """The function is too large near ``t = 0``: it has no transform."""


def _coefficient(x: Term, j: int) -> Expr:
    """The coefficient of ``t^j`` in ``e^{\\lambda t}\\cos(\\omega t)``: a part of
    ``\\frac{(\\lambda + i\\omega)^j}{j!}``."""
    speed = x.speed if x.wave else _ZERO
    out: list[Expr] = []
    for i in range(j + 1):
        if i % 2 == _part(x):
            c = Fraction(comb(j, i) * (-1) ** (i // 2), factorial(j))
            out.append(times(num(c), raised(x.rate, Int(j - i)), raised(speed, Int(i))))
    return plus(*out)


def _spike(x: Spike, t: Sym, s: Expr) -> Expr:
    f: Expr = times(x.g, Pow(_E, minus(times(s, t))))
    for _ in range(x.order):
        f = derivative(f, t)
    value = substitute(f, {t: x.at})
    return minus(value) if x.order % 2 else value


def _term(x: Term, s: Expr) -> Expr:
    """``\\int_a^\\infty`` of a term times ``e^{-st}``."""
    m = plus(s, minus(x.rate))
    w = x.speed if x.wave else _ZERO
    p = rational_value(x.p)
    if p is not None and p.denominator == 1 and p >= 0:
        return times(x.c, _whole(x, m, w, int(p)))
    if x.start is not None:
        raise UnsupportedError("this power after a step")
    if p is not None and p.denominator == 1:
        size = -int(p)
        front = Fraction((-1) ** size, factorial(size - 1))
        steps = sum((Fraction(1, k) for k in range(1, size)), Fraction(0))
        part = _power(m, w, size - 1)[_part(x)]
        value = plus(_times_log(m, w, size - 1)[_part(x)], times(num(-steps), part))
        return times(num(front), x.c, value)
    q = plus(x.p, _ONE)
    front_g = Apply("Gamma", (q,))
    if w == _ZERO:
        return times(x.c, front_g, Pow(m, minus(q)))
    below = plus(raised(m, Int(2)), raised(w, Int(2)))
    angle = times(q, Apply("arctan", (over(w, m),)))
    wave = Apply("sin" if x.wave == "sin" else "cos", (angle,))
    return times(x.c, front_g, Pow(below, over(minus(q), Int(2))), wave)


def _whole(x: Term, m: Expr, w: Expr, n: int) -> Expr:
    """A whole power of ``t``."""
    if x.start is None:
        return times(Int(factorial(n)), _inverse_power(m, w, n + 1)[_part(x)])
    a = x.start
    re, im = _ZERO, _ZERO
    for k in range(n + 1):
        front = times(num(Fraction(factorial(n), factorial(k))), raised(a, Int(k)))
        u, v = _inverse_power(m, w, n - k + 1)
        re, im = plus(re, times(front, u)), plus(im, times(front, v))
    fall = Pow(_E, minus(times(m, a)))
    if not x.wave:
        return times(fall, re)
    cosine, sine = Apply("cos", (times(w, a),)), Apply("sin", (times(w, a),))
    if x.wave == "cos":
        return times(fall, plus(times(cosine, re), minus(times(sine, im))))
    return times(fall, plus(times(cosine, im), times(sine, re)))


def _times_log(m: Expr, w: Expr, k: int) -> tuple[Expr, Expr]:
    """``\\mu^k \\ln\\mu`` for ``\\mu = m - iw``, ``m > 0``."""
    if w == _ZERO:
        return times(raised(m, Int(k)), Apply("ln", (m,))), _ZERO
    size = plus(raised(m, Int(2)), raised(w, Int(2)))
    log = times(num(Fraction(1, 2)), Apply("ln", (size,)))
    angle = minus(Apply("arctan", (over(w, m),)))
    a, b = _power(m, w, k)
    return plus(times(a, log), minus(times(b, angle))), plus(times(a, angle), times(b, log))


def _power(m: Expr, w: Expr, k: int) -> tuple[Expr, Expr]:
    """``(m - iw)^k``"""
    if w == _ZERO:
        return raised(m, Int(k)), _ZERO
    re: list[Expr] = []
    im: list[Expr] = []
    for j in range(k + 1):
        c = comb(k, j) * (1, -1, -1, 1)[j % 4]
        (im if j % 2 else re).append(times(num(c), raised(m, Int(k - j)), raised(w, Int(j))))
    return plus(*re), plus(*im)


def _bounds(terms: tuple[Term, ...]) -> tuple[Expr, ...]:
    """The rates of the terms that do not end: a rate counts when the terms with it do
    not cancel for large ``t``."""
    kept: list[Expr] = []
    for rate, members in _by_rate(terms):
        if not _cancel(members):
            kept.append(rate)
    return largest(kept)


def _by_rate(terms: Iterable[Term]) -> list[tuple[Expr, list[Term]]]:
    groups: list[tuple[Expr, list[Term]]] = []
    for x in terms:
        for rate, members in groups:
            if rate == x.rate or is_zero(plus(rate, minus(x.rate))):
                members.append(x)
                break
        else:
            groups.append((x.rate, [x]))
    return groups


def _cancel(members: list[Term]) -> bool:
    """The terms add up to 0 where all of them have begun."""
    left = list(members)
    while left:
        first = left[0]
        same: list[Term] = []
        rest: list[Term] = []
        for x in left:
            alike = (
                x.wave == first.wave
                and is_zero(plus(x.p, minus(first.p)))
                and (not x.wave or is_zero(plus(x.speed, minus(first.speed))))
            )
            (same if alike else rest).append(x)
        gone = is_zero(plus(*(x.c for x in same)))
        if not gone and not (first.wave == "sin" and is_zero(first.speed)):
            return False
        left = rest
    return True


def largest(rates: Sequence[Expr]) -> tuple[Expr, ...]:
    """The rates without those that are known to be smaller than another one."""
    numbers = [r for r in rates if not r.free_symbols()]
    letters = [r for r in rates if r.free_symbols()]
    best: Expr | None = None
    for r in numbers:
        if best is None:
            best = r
            continue
        found = number_sign(tidy(plus(r, minus(best))))
        if found is None:
            letters.append(r)
        elif found[0] > 0:
            best = r
    return tuple([*([] if best is None else [best]), *letters])


def in_order(places: Sequence[Expr]) -> bool:
    """The numbers grow from left to right."""
    for a, b in pairwise(places):
        found = number_sign(tidy(plus(b, minus(a))))
        if found is None or found[0] <= 0:
            return False
    return True


__all__ = [
    "Image",
    "NotIntegrableError",
    "Parts",
    "Reader",
    "Spike",
    "Term",
    "image",
    "in_order",
    "is_zero",
    "largest",
    "minus",
    "over",
    "plus",
    "raised",
    "times",
    "transformed",
]
