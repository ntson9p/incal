r"""Shared parts of the solver for Fourier transforms: the definition, steps, powers of i.

Both directions and all definitions are one formula,

.. math:: T\{f\}(y) = A \int_{-\infty}^{\infty} f(x)\,e^{-i\sigma bxy}\,dx

with a number ``A``, a number ``b > 0`` and a sign ``\sigma``: ``A = b = \sigma = 1`` for
``\mathcal{F}\{f(t)\}`` and ``A = \frac{1}{2\pi}``, ``b = 1``, ``\sigma = -1`` for
``\mathcal{F}^{-1}\{F(\omega)\}``. So every rule is written once, with ``W = \sigma by``.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from typing import Final

from incal.core.steps import Derivation, Level, Param, Step
from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Expr,
    Frac,
    Int,
    Integral,
    Meta,
    Mul,
    Neg,
    Pow,
    Transform,
)
from incal.ir.normal import rational_value
from incal.ir.sequences import CALL
from incal.ir.transforms import forward_kind, impulse, is_inverse, opposite
from incal.solvers.analysis.common import fact
from incal.solvers.laplace.common import (
    INF,
    ONE,
    PI,
    ZERO,
    E,
    Found,
    LaplaceError,
    depends,
    less,
    minus,
    product,
    quotient,
    root,
    split_constant,
    tidy,
    total,
)
from incal.solvers.laplace.common import Work as LaplaceWork
from incal.solvers.odes.common import terms_of

I: Final = Const(ConstKind.I)  # noqa: E741 - its usual name
TWO: Final[Expr] = Int(2)
MINUS_INF: Final[Expr] = Neg(INF)
MAX_DEPTH: Final = 14

type Integrate = Callable[[Integral], Derivation | None]


class FourierError(LaplaceError):
    """There is no answer, or none that is known: ``key`` is the message."""


def _no_integrals(_: Integral) -> Derivation | None:
    return None


@dataclass
class Work(LaplaceWork):
    """One problem: ``t`` is the variable of the function inside and ``s`` that of the
    result, for both directions."""

    kind: str = "fourier"
    integrate: Integrate = _no_integrals
    """Integrals over a bounded interval by the usual rules"""
    spread: bool = False
    """The function does not fall to 0: the transform is a generalized function."""
    seen: list[Expr] = field(default_factory=list)
    """Functions on the way to this one, so that no rule goes round in circles."""

    @property
    def sign(self) -> int:
        return -1 if is_inverse(self.kind) else 1

    @property
    def rate(self) -> Expr:
        """``b``"""
        return product(TWO, PI) if forward_kind(self.kind) == "fourier_frequency" else ONE

    @property
    def front(self) -> Expr:
        """``A``"""
        if forward_kind(self.kind) == "fourier_unitary":
            return quotient(ONE, root(product(TWO, PI)))
        if self.kind == "inverse_fourier":
            return quotient(ONE, product(TWO, PI))
        return ONE

    @property
    def mass(self) -> Expr:
        """``K = \\frac{2\\pi A}{b}``: the constant 1 has the transform ``K\\delta(y)``."""
        if forward_kind(self.kind) == "fourier_unitary":
            return root(product(TWO, PI))
        return product(TWO, PI) if self.kind == "fourier" else ONE

    @property
    def speed(self) -> Expr:
        """``by``: ``\\omega`` or ``2\\pi\\xi``"""
        return product(self.rate, self.s) if self.rate != ONE else self.s

    @property
    def turning(self) -> Expr:
        """``iW``: ``i\\omega``, or ``-it`` for an inverse transform"""
        return self.with_sign(times_i(self.speed))

    def with_sign(self, e: Expr) -> Expr:
        """``\\sigma e``"""
        return minus(e) if self.sign < 0 else e

    def goal(self, f: Expr) -> Transform:
        return Transform(self.kind, f, self.t, self.s)

    def image(self, e: Expr) -> Expr:
        """``Ae``, for the value ``e`` of the integral"""
        return fold(product(self.front, e))

    def spike(self, a: Expr, order: int = 0) -> Expr:
        """``\\delta(W - a)`` without its factor ``\\frac{1}{b}``: an impulse at ``W = a``"""
        return impulse(less(self.s, self.with_sign(tidy(quotient(a, self.rate)))), order)

    def kernel(self, x: Expr) -> Expr:
        """``e^{-iWx}``"""
        return Pow(E, minus(self.with_sign(fold(tidy(product(I, x, self.speed))))))

    def definition(self, f: Expr) -> Expr:
        """``A\\int_{-\\infty}^\\infty f(x)e^{-iWx}\\,dx``"""
        area = Integral(product(f, self.kernel(self.t)), self.t, MINUS_INF, INF)
        return product(self.front, area) if self.front != ONE else area

    # -- functions without a formula ---------------------------------------------------------
    @property
    def pair(self) -> tuple[str, str]:
        """Names for a rule: ``g`` and ``G``, or ``G`` and ``g`` for an inverse transform"""
        small = next(n for n in ("g", "h", "p", "q") if n not in self.used)
        both = small, small.upper()
        return (both[1], both[0]) if is_inverse(self.kind) else both

    def inner(self, u: Expr | None = None) -> Apply:
        """``g(x)`` in a rule"""
        return call(self.pair[0], self.t if u is None else u)

    def outer(self, u: Expr | None = None) -> Apply:
        """``G(y)`` in a rule"""
        return call(self.pair[1], self.s if u is None else u)

    def image_of(self, name: str, at: Expr | None = None) -> Apply:
        """``F(y)`` for the function ``f`` in the problem"""
        u = self.s if at is None else at
        if is_inverse(self.kind):
            return call(self._function_of(name), u)
        return call(self.transform_name(name), u)

    def _function_of(self, name: str) -> str:
        for own, big in self.names.items():
            if big == name:
                return own
        small = name.lower() if len(name) == 1 else name[:1].lower() + name[1:]
        for choice in (small, "f", "g", "h", "q", "r"):
            if choice != name and choice not in self.used and choice not in self.names:
                self.names[choice] = name
                self.used.add(choice)
                return choice
        raise FourierError("fourier-no-letter")

    def back_front(self) -> Expr:
        """``A`` of the opposite transform"""
        return replace(self, kind=opposite(self.kind)).front


def surd(e: Expr) -> Expr:
    """``\\frac{\\sqrt 2}{2}`` for ``\\sqrt{\\frac12}``"""
    q = rational_value(e)
    if q is None or q < 0:
        return root(e)
    n, front = q.numerator * q.denominator, 1
    k = 2
    while k * k <= n:
        while n % (k * k) == 0:
            n, front = n // (k * k), front * k
        k += 1
    number = num(Fraction(front, q.denominator))
    if n == 1:
        return number
    if isinstance(number, Frac):
        above = [] if number.num == ONE else [number.num]
        return quotient(product(*above, root(Int(n))), number.den)
    return root(Int(n)) if number == ONE else product(number, root(Int(n)))


def surd_power(e: Expr, k: int) -> Expr:
    """``e^k``: ``2\\sqrt 2`` for ``(\\sqrt 2)^3``"""
    square = tidy(Pow(e, TWO))
    q = rational_value(square)
    if q is None or isinstance(e, Int) or rational_value(e) is not None:
        return e if k == 1 else Pow(e, Int(k))
    whole = num(q ** (k // 2))
    if k % 2 == 0:
        return whole
    return e if whole == ONE else tidy(product(whole, e))


def call(name: str, u: Expr) -> Apply:
    return Apply(name, (u,), Meta(hints=(CALL,)))


# -- steps ---------------------------------------------------------------------------------
def step(
    rule: str,
    before: Expr,
    after: Expr,
    params: Mapping[str, Param] | None = None,
    children: Iterable[Step] = (),
    *,
    level: Level = Level.MAJOR,
) -> Step:
    """The step ``fourier.<rule>`` with the message ``fourier-<rule>``."""
    return fact(
        f"fourier.{rule}",
        f"fourier-{rule}",
        before,
        after,
        params,
        children=tuple(children),
        level=level,
    )


def one_step(
    w: Work, f: Expr, value: Expr, rule: str, params: Mapping[str, Param] | None = None
) -> Found:
    goal = w.goal(f)
    return Found(goal, value, (step(rule, goal, value, params),))


# -- powers of i --------------------------------------------------------------------------
def times_i(e: Expr) -> Expr:
    """``i\\omega`` for ``\\omega``"""
    return fold(product(I, e))


def turned(e: Expr, n: int) -> Expr:
    """``i^n e``"""
    n %= 4
    out = times_i(e) if n % 2 else e
    return minus(out) if n > 1 else out


def on_circle(e: Expr) -> Expr:
    """``-1`` for ``e^{i\\pi}`` and ``i`` for ``e^{i\\pi/2}``, also inside of ``e``"""
    if isinstance(e, Pow) and e.base == E:
        turns = complex_parts(tidy(quotient(e.exp, PI)))
        if turns is None or turns[0] != ZERO:
            return e
        q = rational_value(turns[1])
        if q is None or (2 * q).denominator != 1:
            return e
        return (ONE, I, Int(-1), minus(I))[int(2 * q) % 4]
    children = e.children()
    new = tuple(on_circle(c) for c in children)
    return e if new == children else fold(tidy(e.rebuild(new)))


def fold(e: Expr) -> Expr:
    """``i^2 = -1`` everywhere, and ``i`` behind the numbers: ``-\\omega^2`` for
    ``(i\\omega)^2``. One ``i`` can stay below: ``\\frac{1}{i\\omega}``."""
    children = e.children()
    if children:
        new = tuple(fold(c) for c in children)
        e = e if new == children else e.rebuild(new)
    if isinstance(e, Pow):
        return _power(e)
    if isinstance(e, Add):
        return total(*e.terms)
    if not isinstance(e, (Mul, Frac, Neg)):
        return e
    sign = 1
    above: list[Expr] = []
    below: list[Expr] = []
    for f, is_below in _factors(e):
        if isinstance(f, Neg):  # pragma: no cover - taken apart by _factors
            sign = -sign
        (below if is_below else above).append(f)
    sign *= -1 if sum(f == Int(-1) for f in (*above, *below)) % 2 else 1
    above = [f for f in above if f not in (ONE, Int(-1))]
    below = [f for f in below if f not in (ONE, Int(-1))]
    up, low = above.count(I), below.count(I)
    if not up and not low:
        return e
    above, below = [f for f in above if f != I], [f for f in below if f != I]
    k = (up - low) % 4
    if low and not up and k == 3:  # 1/i stays
        below = _placed(below)
        k = 0
    if k >= 2:
        sign, k = -sign, k - 2
    if k:
        above = _placed(above)
    out = quotient(product(*above), product(*below))
    return minus(out) if sign < 0 else out


def _placed(factors: Sequence[Expr]) -> list[Expr]:
    """``2i\\omega``, ``i\\pi\\omega``, ``2\\pi i\\xi``"""
    numbers = [f for f in factors if rational_value(f) is not None]
    rest = [f for f in factors if rational_value(f) is None]
    if rest[:1] == [PI] and len(rest) > 1 and numbers == [TWO]:
        return [*numbers, PI, I, *rest[1:]]
    return [*numbers, I, *rest]


def _factors(e: Expr) -> list[tuple[Expr, bool]]:
    if isinstance(e, Neg):
        return [(Int(-1), False), *_factors(e.arg)]
    if isinstance(e, Mul):
        return [y for x in e.factors for y in _factors(x)]
    if isinstance(e, Frac):
        return [*_factors(e.num), *((x, not b) for x, b in _factors(e.den))]
    return [(e, False)]


def _power(e: Pow) -> Expr:
    n = rational_value(e.exp)
    if n is None or n.denominator != 1:
        return e
    k = int(n)
    if e.base == I:
        return turned(ONE, k)
    if k < 2 or not isinstance(e.base, (Mul, Neg)):
        return e
    parts = _factors(e.base)
    if (I, False) not in parts:
        return e
    rest = [f for f, _ in parts if f not in (I, Int(-1))]
    sign = (-1) ** (k * sum(f == Int(-1) for f, _ in parts))
    out = turned(product(*(Pow(f, Int(k)) for f in rest)), k * parts.count((I, False)))
    return minus(out) if sign < 0 else out


def has_i(e: Expr) -> bool:
    return any(n == I for _, n in e.walk())


def complex_parts(e: Expr) -> tuple[Expr, Expr] | None:
    """``a`` and ``b`` for ``a + ib``; ``None`` when ``i`` is somewhere else, as in ``e^i``"""
    real: list[Expr] = []
    other: list[Expr] = []
    for x in terms_of(fold(tidy(e))):
        parts = _factors(x)
        rest = [(f, b) for f, b in parts if f != I]
        if any(has_i(f) for f, _ in rest):
            return None
        above = product(*(f for f, b in rest if not b))
        value = quotient(above, product(*(f for f, b in rest if b)))
        value = _signed(value)
        if len(rest) == len(parts):
            real.append(value)
        elif (I, True) in parts:  # 1/i = -i
            other.append(minus(value))
        else:
            other.append(value)
    return tidy(total(*real)), tidy(total(*other))


def _signed(e: Expr) -> Expr:
    """``-2a`` for ``(-1) \\cdot 2a``"""
    return tidy(e)


__all__ = [
    "INF",
    "MAX_DEPTH",
    "MINUS_INF",
    "ONE",
    "PI",
    "TWO",
    "ZERO",
    "E",
    "Found",
    "FourierError",
    "I",
    "Work",
    "call",
    "complex_parts",
    "depends",
    "fold",
    "has_i",
    "less",
    "minus",
    "one_step",
    "product",
    "quotient",
    "root",
    "split_constant",
    "step",
    "surd",
    "surd_power",
    "tidy",
    "times_i",
    "total",
    "turned",
]
