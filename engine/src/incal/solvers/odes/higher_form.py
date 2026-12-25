r"""Linear equations of order ``n`` in the form ``a_n y^{(n)} + … + a_1 y' + a_0 y = g(x)``
(P5.11), and the kinds that have a method of their own: constant coefficients, and
``c_n u^n y^{(n)} + … + c_1 u y' + c_0 y = g`` with ``u = x`` or ``u = x - c`` (Cauchy and
Euler)."""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import dataclass, replace

from incal.core.steps import Step
from incal.ir.nodes import Eq, Expr, Frac, Int, Neg, Pow
from incal.ir.subst import free_letters, substitute
from incal.solvers.integral.common import constant_coefficients
from incal.solvers.odes.common import (
    ONE,
    ZERO,
    Question,
    factors_of,
    linear_in,
    minus,
    neat,
    product,
    quotient,
    same,
    total,
)
from incal.solvers.odes.waves import in_front, times, worked
from incal.verify.odes import Ode


@dataclass(frozen=True)
class Linear:
    """The equation as it is written, and what it consists of."""

    q: Question
    a: tuple[Expr, ...]
    """``a_0, a_1, …, a_n``"""
    g: Expr
    lhs: Expr
    """The left side with the function in it."""
    steps: tuple[Step, ...] = ()
    """The steps to this form."""

    @property
    def order(self) -> int:
        return len(self.a) - 1

    @property
    def equation(self) -> Eq:
        return Eq(self.lhs, self.g)

    @property
    def last(self) -> Expr:
        """The equation as the last step left it."""
        return self.steps[-1].after if self.steps else self.q.ode.equations[0]

    def named(self, name: str) -> Ode:
        """The same question about another function."""
        return replace(self.q.ode, names=(name,), given=())

    def equation_for(self, name: str, right: Expr) -> Eq:
        """The equation for another function: ``y_p'' - 3y_p' + 2y_p = e^x``"""
        ode = self.q.ode
        function: dict[Expr, Expr] = {ode.function(ode.names[0]): ode.function(name)}
        return Eq(substitute(self.lhs, function), right)

    def times(self, factor: Expr, key: str) -> Linear:
        """The whole equation multiplied by a factor."""
        a = tuple(neat(product(e, factor)) for e in self.a)
        g = neat(product(self.g, factor))
        lhs = left_side(self.q, a)
        by = neat(quotient(ONE, factor)) if key == "arrange-over" else factor
        step = self.q.fact("arrange", self.last, Eq(lhs, g), {"factor": by}, key=key)
        return Linear(self.q, a, g, lhs, (*self.steps, step))


def linear_form(q: Question) -> Linear | None:
    """The equation as a linear one; ``None`` for others."""
    letters = [q.letter(k) for k in range(q.order + 1)]
    eq = q.equation
    rest = total(eq.lhs, minus(eq.rhs))
    a: list[Expr] = []
    for s in reversed(letters):
        found = linear_in(rest, s)
        if found is None or free_letters(found[0]) & set(letters):
            return None
        front, rest = found
        a.append(ZERO if same(front, ZERO) else front)
    a.reverse()
    if a[-1] == ZERO:
        return None
    nothing: dict[Expr, Expr] = dict.fromkeys(letters, ZERO)
    given = q.ode.equations[0]
    if not free_letters(eq.rhs) & set(letters) and neat(substitute(eq.lhs, nothing)) == ZERO:
        shown = q.eq(eq.lhs, eq.rhs)
        return Linear(q, tuple(a), eq.rhs, shown.lhs if shown != given else given.lhs)
    a = [e if e in {ZERO, ONE} else neat(e) for e in a]
    g = neat(minus(rest))
    if _is_minus(a[-1]):
        a, g = [neat(minus(e)) for e in a], neat(minus(g))
    lhs = left_side(q, a)
    step = q.fact("arrange", given, Eq(lhs, g))
    return Linear(q, tuple(a), g, lhs, (step,))


def _is_minus(e: Expr) -> bool:
    return isinstance(e, Neg) or (isinstance(e, Int) and e.value < 0)


def left_side(q: Question, a: Sequence[Expr]) -> Expr:
    """``x^2 y'' + 3xy' + y``"""
    terms = [
        _times(c, q.ode.derivative(q.ode.names[0], k))
        for k, c in reversed(list(enumerate(a)))
        if c != ZERO
    ]
    return total(*terms)


def _times(c: Expr, d: Expr) -> Expr:
    """``\\frac{1}{x}y'``, ``\\frac{x^2}{2}y''``: a fraction stays in front."""
    if isinstance(c, Neg):
        return minus(_times(c.arg, d))
    return product(c, d) if isinstance(c, Frac) else in_front(c, d)


# -- constant coefficients -------------------------------------------------------------------------
def with_constants(f: Linear) -> Linear | None:
    """The equation with constant coefficients: ``y'' + y = 0`` for ``xy'' + xy = 0``."""
    x = f.q.x
    if all(e.free_of(x) for e in f.a):
        return f
    lead = f.a[-1]
    ratios = [neat(quotient(e, lead)) for e in f.a]
    if not all(e.free_of(x) for e in ratios):
        return None
    return f.times(neat(quotient(ONE, lead)), "arrange-over")


# -- Cauchy and Euler ------------------------------------------------------------------------------
@dataclass(frozen=True)
class Euler:
    """``\\sum b_k u^k y^{(k)} = g``"""

    form: Linear
    c: tuple[Expr, ...]
    """``b_k a^k`` for ``u = ax + b``: each derivative of ``u^r`` brings the factor ``ra``."""
    u: Expr
    slope: Expr = ONE
    """``a``"""


def euler_form(f: Linear) -> Euler | None:
    x, n = f.q.x, f.order
    for u in _shifts(f):
        c = [worked(_over_power(quotient(e, f.a[-1]), u, k - n)) for k, e in enumerate(f.a)]
        if not all(e.free_of(x) for e in c):
            continue
        own = [worked(_over_power(e, u, k)) for k, e in enumerate(f.a)]
        line = constant_coefficients(u, x)
        assert line is not None
        slopes = [worked(_power(line[1], k)) for k in range(n + 1)]
        if all(e.free_of(x) for e in own):
            return Euler(f, tuple(map(times, own, slopes)), u, line[1])
        factor = neat(quotient(_power(u, n), f.a[-1]))
        done = f.times(factor, "arrange-times")
        return Euler(done, tuple(map(times, c, slopes)), u, line[1])
    return None


def _over_power(e: Expr, u: Expr, k: int) -> Expr:
    """``\\frac{e}{u^k}``"""
    if e == ZERO or k == 0:
        return e
    return neat(quotient(e, _power(u, k)) if k > 0 else product(e, _power(u, -k)))


def _power(u: Expr, k: int) -> Expr:
    return ONE if not k else u if k == 1 else Pow(u, Int(k))


def _shifts(f: Linear) -> Iterator[Expr]:
    """``x``, and lines that the coefficients have as factors: ``x - 1`` and ``2x + 1``."""
    x = f.q.x
    seen: list[Expr] = [x]
    yield x
    for e in (f.a[-1], *(neat(quotient(e, f.a[-1])) for e in f.a[:-1])):
        for _, n in e.walk():
            for part in factors_of(n):
                if part.free_of(x) or part in seen:
                    continue
                line = constant_coefficients(part, x)
                if line is not None and len(line) == 2:
                    seen.append(part)
                    yield part


__all__ = ["Euler", "Linear", "euler_form", "left_side", "linear_form", "with_constants"]
