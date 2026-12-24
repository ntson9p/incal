r"""Expansions of a function of a real number near a point or at infinity
(ADR-0019 §6, P5.6): ``\frac{1}{\sin x} = \frac{1}{x} + \frac{x}{6} +
O(x^3)``, ``\sqrt{x^2+x} = x + \frac{1}{2} + O(\frac{1}{x})`` for
``x \to \infty``.

The arithmetic is the one of :mod:`incal.verify.growth`, with ``x = a \pm
\frac{1}{n}`` or ``x = \pm n`` for a **real** ``n \to \infty``. So nothing may
repeat over the whole numbers here: ``\sin(\pi n)`` oscillates, and
``(-1)^n`` has no value. The special functions that are integrals are added.

* :func:`missing` tells whether a function has values and an expansion on one
  side of the point, and if not, why.
* :class:`Checker` checks statements. ``f = P + O(m)`` holds when no term of the
  expansion of ``f - P`` is larger than ``m``. In an answer the first term that
  is left out has exactly the order ``m``, so ``O(m)`` cannot be made better.
  An equality without ``O`` has to hold as an equality of functions on the side
  of the point that is looked at, and the expansions have to agree.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache, reduce
from typing import Any, Final, Literal

import mpmath

from incal.core.steps import VStatus
from incal.ir.nodes import (
    Apply,
    Const,
    ConstKind,
    Domain,
    Expr,
    Frac,
    Gt,
    Int,
    Lt,
    Mul,
    Pow,
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.verify.constants import (
    ONE,
    PI,
    ZERO,
    Num,
    TooLongError,
    UndecidedError,
    UnsupportedError,
    inverse,
    of,
    power,
)
from incal.verify.convergence import constant_value
from incal.verify.evaluate import mp_value
from incal.verify.growth import (
    NOTHING,
    UNIT,
    Expander,
    Mono,
    MoreTermsError,
    N,
    OscillationError,
    Series,
    Work,
    compare,
    constant,
    direction,
    larger,
    times,
    to_power,
)
from incal.verify.local import Expansion, NoSeriesError, TooShortError
from incal.verify.real_values import Need, needs

TERMS: Final = (8, 16, 30)
"""How many terms are kept; the next number when the first ones cancel."""
FEWER: Final = (6, 5, 4, 3)
"""The same when the constants in the terms are very long."""
MAX_WORK: Final = 600_000
_HALF: Final = Fraction(1, 2)
_E: Final = Const(ConstKind.E)
_OK: Final = (VStatus.PASSED, VStatus.NUMERIC)
_RANK: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)
_NEAR: Final = (Fraction(1, 8), Fraction(1, 200))
"""An equality that does not hold on the whole half-line is looked at this
close to the point (at infinity: beyond the inverse)."""
_INSIDE: Final = tuple(Fraction(*q) for q in ((1, 7), (2, 9), (3, 8), (5, 9), (7, 10), (9, 11)))
_DPS: Final = 50
_SMALL: Final = mpmath.mpf(10) ** -35

type Reason = Literal["undefined", "oscillates", "unknown"]


# -- from where x comes close to the point ---------------------------------------------------------
@dataclass(frozen=True)
class Side:
    """``x \\to a^+`` (``sign`` 1) or ``a^-`` (-1); for ``a = \\pm\\infty`` the
    sign of ``a``."""

    x: Sym
    a: Expr
    sign: int

    @property
    def infinite(self) -> bool:
        return isinstance(self.a, Const) and self.a.kind in (ConstKind.INF, ConstKind.NEG_INF)

    @property
    def condition(self) -> Expr:
        """``x > a`` or ``x < a``; ``x > 0`` or ``x < 0`` at infinity."""
        a = Int(0) if self.infinite else self.a
        return Gt(self.x, a) if self.sign > 0 else Lt(self.x, a)

    def near(self, size: Fraction) -> list[Any]:
        """Numbers closer to the point than ``size``; at infinity larger than
        its inverse."""
        gaps = [q / size + 1 / size if self.infinite else q * size for q in _INSIDE]
        at = mpmath.mpf(0) if self.infinite else mp_value(self.a, {})
        if at is None:
            raise UnsupportedError("the point is not a number")
        return [at + self.sign * mpmath.mpf(g.numerator) / g.denominator for g in gaps]

    def letter(self) -> Series:
        """``x`` as an expansion in ``n``."""
        if self.infinite:
            return Series(((of(self.sign), N),))
        found = constant_value(self.a)
        if found is None or found[0]:
            raise UnsupportedError("the point is not a number")
        small = (of(self.sign), to_power(N, -ONE))
        return Series(((found[1], UNIT), small) if found[1] != ZERO else (small,))


def sides_of(x: Sym, a: Expr, side: str | None = None) -> tuple[Side, ...]:
    """Both sides of a number, or the one asked for."""
    if isinstance(a, Const) and a.kind in (ConstKind.INF, ConstKind.NEG_INF):
        return (Side(x, a, 1 if a.kind is ConstKind.INF else -1),)
    if side is not None:
        return (Side(x, a, 1 if side == "+" else -1),)
    return Side(x, a, 1), Side(x, a, -1)


# -- the expansions --------------------------------------------------------------------------------
class RealWork(Work):
    """The arithmetic for a real ``n``."""

    def __init__(self, terms: int) -> None:
        super().__init__(terms)
        self.left = MAX_WORK

    @property
    def key(self) -> tuple[int, ...]:
        return (self.terms, -1)

    # The coefficients of late terms are long, so terms below the bound of the
    # result are not computed at all.
    def times(self, a: Series, b: Series, above: Mono | None = None) -> Series:
        """The product, with the terms larger than ``above``."""
        if a.is_zero or b.is_zero:
            return NOTHING
        self.spend(len(a.terms) * len(b.terms) + 1)
        rest = above
        tops = [s.terms[0][1] if s.terms else s.rest for s in (a, b)]
        for s, other in ((a, tops[1]), (b, tops[0])):
            if s.rest is not None:
                assert other is not None
                rest = larger(rest, times(s.rest, other))
        out: dict[Mono, Num] = {}
        for c, m in a.terms:
            for d, k in b.terms:
                p = times(m, k)
                if rest is not None and compare(p, rest) <= 0:
                    break
                out[p] = out[p] + c * d if p in out else c * d
        return self.made(out, rest)

    def _limit(self, eps: Series, first: int = 1) -> Mono:
        """The size of what is left out of a power series in ``eps`` that
        starts with ``eps^first``."""
        top = eps.terms[0][1] if eps.terms else eps.rest
        assert top is not None
        if direction(top) >= 0:
            raise MoreTermsError
        rest = None if eps.rest is None else times(eps.rest, to_power(top, of(first - 1)))
        limit = larger(rest, to_power(top, of(self.terms + 1)))
        assert limit is not None
        return limit

    def composed(self, eps: Series, coefficient: Callable[[int], Num], growth: Any = 1) -> Series:
        out = constant(coefficient(0))
        if eps.is_zero:
            return out
        some = (j for j in range(1, self.terms + 1) if coefficient(j) != ZERO)
        limit = self._limit(eps, next(some, 1))
        current = constant(ONE)
        for j in range(1, self.terms + 1):
            current = self.times(current, eps, limit)
            if not current.terms:
                break
            out = self.add(out, self.scaled(current, coefficient(j)))
        return self.add(out, Series((), limit))

    def inverse(self, s: Series) -> Series:
        """The terms one after the other, as in a long division."""
        if s.is_zero:
            raise UnsupportedError("a division by 0")
        c, m, eps = self.small_part(s)
        front = Series(((inverse(c), to_power(m, -ONE)),))
        if eps.is_zero:
            return front
        limit = self._limit(eps)
        left: dict[Mono, Num] = {UNIT: ONE}
        done: list[tuple[Num, Mono]] = []
        while left and len(done) < self.terms:
            k = reduce(lambda a, b: a if compare(a, b) > 0 else b, left)
            d = left.pop(k)
            if d == ZERO:
                continue
            self.spend(len(eps.terms) + 1)
            done.append((d, k))
            for e, small in eps.terms:
                p = times(k, small)
                if compare(p, limit) <= 0:
                    break
                left[p] = left[p] + -(d * e) if p in left else -(d * e)
        for k in left:
            limit = larger(limit, k) or limit
        return self.times(front, Series(tuple(done), limit))

    def power(self, s: Series, r: Num) -> Series:
        """A power with a small whole exponent has no terms left out."""
        q = r.rational
        if q is None or q.denominator != 1 or not 0 < q <= self.terms:
            return super().power(s, r)
        out = s
        for _ in range(int(q) - 1):
            out = self.times(out, s)
        return out

    def sine_cosine(self, s: Series) -> tuple[Series, Series]:
        if any(direction(m) > 0 and c.settled() for c, m in s.terms):
            raise OscillationError("the sine or cosine of an angle that grows")
        return super().sine_cosine(s)


class Reader(Expander):
    """The expansion of expressions in ``x`` on one side of a point. The
    expansion of a part can be given in :attr:`known`; it is used for
    ``\\frac{1}{d}`` in every fraction over ``d`` too."""

    def __init__(self, side: Side, terms: int) -> None:
        super().__init__(side.x, terms, RealWork(terms))
        self.side = side
        self.known[side.x] = side.letter()

    def _shared(self, e: Expr) -> Series:
        """Nothing is kept for other readers: ``x`` means another expansion
        at another point."""
        return self._read(e)

    def _read(self, e: Expr) -> Series:
        w = self.work
        if isinstance(e, Frac):
            if e.num != Int(1):
                return w.times(self.of(e.num), self.of(Frac(Int(1), e.den)))
            if isinstance(e.den, Mul):
                out = constant(ONE)
                for f in e.den.factors:
                    out = w.times(out, self.of(Frac(Int(1), f)))
                return out
            return w.inverse(self.of(e.den))
        if isinstance(e, Sum):
            raise UnsupportedError("a sum")
        if isinstance(e, Apply) and e.fn == "binomial" and self.n.domain is not Domain.INTEGER:
            k = rational_value(e.args[1])
            if k is None or k.denominator != 1 or k < 0:
                raise UnsupportedError("a binomial coefficient of numbers that are not whole")
        return super()._read(e)

    def _power(self, base: Expr, exp: Expr) -> Series:
        if base != _E and not exp.free_of(self.n) and self.of(base).sign() <= 0:
            raise UnsupportedError("a power of a number that is not positive")
        return super()._power(base, exp)

    def _apply(self, e: Apply) -> Series:
        if e.fn == "O":
            return Series((), self.of(e.args[0]).leading[1])
        return super()._apply(e)

    # -- functions that are integrals --------------------------------------------------------
    def applied(self, fn: str, u: Series) -> Series:
        if fn == "arccot" and u.is_zero:
            return constant(PI.scaled(_HALF))
        if fn in ("arcsec", "arccsc"):
            return super().applied("arccos" if fn == "arcsec" else "arcsin", self.work.inverse(u))
        if fn == "digamma":
            return self.work.digamma(u) if _grows(u) else self._refused(fn)
        if fn in ("sinh", "cosh") and u.terms and direction(u.leading[1]) < 0:
            odd = fn == "sinh"  # with e^u the error of \\cosh u would be that of u
            return self.work.composed(u, lambda k: _one_over_factorial(k, odd=odd))
        if fn not in INTEGRALS:
            return super().applied(fn, u)
        if u.terms and direction(u.leading[1]) > 0:
            return self._far(fn, u)
        large, middle, eps = self.work.split(u)
        assert not large
        found = coefficients_at(fn, middle, self.work.terms + 1)
        return self.work.composed(eps, found.__getitem__)

    def _refused(self, fn: str) -> Series:
        raise UnsupportedError(f"{fn} has no expansion here")

    def _far(self, fn: str, u: Series) -> Series:
        """For an argument that grows: ``\\operatorname{Ei}(u) = \\frac{e^u}{u}
        \\sum_k \\frac{k!}{u^k}`` and the like, which are asymptotic series."""
        w = self.work
        if fn in ("Si", "Ci", "FresnelS", "FresnelC"):
            raise OscillationError(f"{fn} of an argument that grows")
        if fn == "li":
            return self._far("Ei", w.logarithm(u))
        back = w.inverse(u)
        if fn == "Ei":
            return w.times(w.times(w.exponential(u), back), w.composed(back, _whole_factorial))
        if fn in ("Shi", "Chi"):
            both = [self._far("Ei", u), self._far("Ei", w.negative(u))]
            if fn == "Shi":
                both[1] = w.negative(both[1])
            return w.scaled(w.add(*both), of(_HALF))
        if u.sign() < 0 and fn != "erfc":
            return w.negative(self._far(fn, w.negative(u)))
        square = w.times(back, back)
        s = 1 if fn == "erfi" else -1
        tail = w.composed(square, lambda k: of(_odd_product(k) * Fraction(s, 2) ** k))
        front = w.exponential(w.times(u, u) if s > 0 else w.negative(w.times(u, u)))
        whole = w.scaled(w.times(w.times(front, back), tail), power(PI, -_HALF))
        if fn == "erfi":
            return whole
        if fn == "erfc":  # the same terms, with e^{-u^2}, on both sides
            return whole if u.sign() > 0 else w.add(constant(of(2)), whole)
        return w.minus(constant(ONE), whole)


def _one_over_factorial(k: int, *, odd: bool) -> Num:
    return inverse(_whole_factorial(k)) if k % 2 == odd else ZERO


def _grows(u: Series) -> bool:
    return bool(u.terms) and direction(u.leading[1]) > 0 and u.sign() > 0


def _whole_factorial(k: int) -> Num:
    return of(int(mpmath.factorial(k)) if k < 20 else _product(range(2, k + 1)))


def _product(values: Iterable[int]) -> int:
    out = 1
    for v in values:
        out *= v
    return out


def _odd_product(k: int) -> int:
    """``1 \\cdot 3 \\cdots (2k-1)``."""
    return _product(range(1, 2 * k, 2))


ASYMPTOTIC: Final = (
    "erf",
    "erfc",
    "erfi",
    "Ei",
    "li",
    "Shi",
    "Chi",
    "Gamma",
    "factorial",
    "digamma",
)
"""Functions with a known expansion for a large argument."""
INTEGRALS: Final = (
    "erf",
    "erfc",
    "erfi",
    "Ei",
    "li",
    "Si",
    "Ci",
    "Shi",
    "Chi",
    "FresnelS",
    "FresnelC",
)


@lru_cache(maxsize=256)
def coefficients_at(fn: str, c: Num, size: int) -> tuple[Num, ...]:
    """The Taylor coefficients of a function at the number ``c``."""
    t = Sym("t")
    for extra in (2, 8, 24):
        try:
            own = Expansion(t, c, size + extra).of(Apply(fn, (t,)))
        except TooShortError:
            continue
        if own.is_nothing or own.end >= size:
            return tuple(own.at(k) for k in range(size))
    raise UnsupportedError(f"{fn} has no expansion here")


def asked[T](side: Side, question: Callable[[Reader], T], first: tuple[int, ...] = ()) -> T:
    """The answer of ``question``, asked again with more terms as long as
    those that were kept cancel, and with fewer when the constants in them get
    too long. A question that needs few terms is asked with ``first`` of them."""
    for terms in (*first, *TERMS):
        try:
            return question(Reader(side, terms))
        except MoreTermsError:
            continue
        except TooLongError:
            if first or terms != TERMS[0]:
                raise
            return _asked_for_fewer(side, question)
        except (ZeroDivisionError, OverflowError, RecursionError) as error:
            raise UnsupportedError(str(error)) from error
    raise UndecidedError("the leading terms cancel")


def _asked_for_fewer[T](side: Side, question: Callable[[Reader], T]) -> T:
    for terms in FEWER:
        try:
            return question(Reader(side, terms))
        except MoreTermsError as error:
            raise UndecidedError("the leading terms cancel") from error
        except TooLongError:
            continue
        except (ZeroDivisionError, OverflowError, RecursionError) as error:
            raise UnsupportedError(str(error)) from error
    raise TooLongError("constants that are too long")


def sign_of(e: Expr, side: Side) -> int:
    """The sign of ``e`` close to the point."""
    return asked(side, lambda x: x.of(e).sign(), (3,))


# -- does an expansion exist? ----------------------------------------------------------------------
@dataclass(frozen=True)
class Missing:
    """Why a function has no expansion on one side of a point: a part of it
    has no real value there, or oscillates."""

    reason: Reason
    part: Expr | None = None
    need: Need | None = None


def missing(f: Expr, side: Side) -> Missing | None:
    """``None`` when ``f`` has an expansion on this side."""
    for n in _parts(f):
        for need in _needs(n, side.x):
            try:
                s = sign_of(need.expr, side)
            except OscillationError:
                return Missing("oscillates", n)
            except (UndecidedError, UnsupportedError):
                return Missing("unknown", n)
            if _fails(need.kind, s):
                return Missing("undefined", n, need)
    try:
        sign_of(f, side)
    except OscillationError:
        return Missing("oscillates", f)
    except NoSeriesError:
        return Missing("undefined", f)
    except (UndecidedError, UnsupportedError):
        return Missing("unknown", f)
    return None


def _fails(kind: str, sign: int) -> bool:
    if kind == "positive":
        return sign <= 0
    return sign < 0 if kind == "not negative" else kind == "not zero" and not sign


def _parts(f: Expr) -> list[Expr]:
    """Every part once, the inner ones first."""
    return list(dict.fromkeys(n for _, n in reversed(list(f.walk()))))


def _needs(n: Expr, x: Sym) -> Iterable[Need]:
    if isinstance(n, Pow) and not n.exp.free_of(x):
        if n.base != _E:
            yield Need("positive", n.base, "power")
        return
    yield from needs(n)


def same_on_both_sides(f: Expr, right: Side, left: Side) -> bool:
    """The expansions on the two sides of a number are the same Laurent
    series: only whole powers of ``x - a``, with equal coefficients (as far as
    twelve terms go, or as many as have short constants)."""
    for terms in (12, TERMS[0], *FEWER):
        try:
            u, v = (Reader(side, terms).of(f) for side in (right, left))
            break
        except TooLongError:
            continue
        except (MoreTermsError, UndecidedError, UnsupportedError):
            return False
    else:
        return False
    if len(u.terms) != len(v.terms):
        return False
    for (c, m), (d, k) in zip(u.terms, v.terms, strict=True):
        power_ = whole_power(m)
        if m != k or power_ is None or c != (d if power_ % 2 == 0 else -d):
            return False
    return True


def whole_power(m: Mono) -> int | None:
    """``k`` for ``n^k`` with a whole ``k``."""
    if m == UNIT:
        return 0
    if len(m.log) != 1 or m.log[0][0] != N.log[0][0]:
        return None
    q = m.log[0][1].rational
    return int(q) if q is not None and q.denominator == 1 else None


# -- what is asked ---------------------------------------------------------------------------------
@dataclass(frozen=True)
class Asked:
    """What is expanded: ``f`` in ``x`` at ``a``, on ``side`` or on both; with
    a ``degree``, all terms up to ``(x-a)^n`` (``\\frac{1}{x^n}`` at infinity)."""

    f: Expr
    x: Sym
    a: Expr
    side: str | None = None
    degree: int | None = None
    name: str = "f"

    @property
    def sides(self) -> tuple[Side, ...]:
        return sides_of(self.x, self.a, self.side)


__all__ = [
    "ASYMPTOTIC",
    "FEWER",
    "TERMS",
    "Asked",
    "Missing",
    "Reader",
    "Side",
    "asked",
    "coefficients_at",
    "missing",
    "same_on_both_sides",
    "sides_of",
    "sign_of",
    "whole_power",
]
