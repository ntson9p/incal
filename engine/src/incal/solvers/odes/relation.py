r"""From the relation ``G(y) = H(x) + C`` to a formula for ``y`` (ADR-0020 §4).

What stands around ``y`` is taken away from the outside. The right side is either
linear in the constant, ``a(x) + C\,e(x)``, where numbers and signs may be drawn into
``C``, or an expression with one function around the constant, ``\sqrt{x^2 + C}``.
A second function around it, or a ``y`` that stays in more than one place, ends the
way: then the last relation is the answer."""

from __future__ import annotations

import math
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from typing import Final

from incal.algebra.simplify import tidy
from incal.algebra.terms import expand, is_positive, read_sum
from incal.core.steps import Step
from incal.ir.build import PI, frac, num, power
from incal.ir.nodes import (
    Add,
    Apply,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Lt,
    Mul,
    Neg,
    Or,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.integral.common import constant_coefficients, split_constant
from incal.solvers.odes.common import (
    ONE,
    PM,
    ZERO,
    E,
    Question,
    functions,
    minus,
    neat,
    product,
    quotient,
    same,
    size,
    terms_of,
    total,
    turned,
)

MAX_STAGES: Final = 12
TWO: Final = Int(2)
INVERSES: Final = {"arctan": "tan", "arcsin": "sin", "arccos": "cos", "arsinh": "sinh"}
"""Functions around ``y`` and what takes them away."""


def spread(m: Expr, e: Expr, v: Sym | None = None) -> Expr:
    """``m\\,e``, term by term: ``x + \\frac{\\sin 2x}{2}`` for ``\\frac{2x + \\sin 2x}{2}``.
    With ``v`` everything without it is taken as a number."""

    def fixed(f: Expr) -> bool:
        return not f.free_symbols() if v is None else f.free_of(v)

    if isinstance(e, Neg):
        return spread(minus(m), e.arg, v)
    if isinstance(e, Frac) and fixed(e.den):
        return spread(quotient(m, e.den), e.num, v)
    if isinstance(e, Mul):
        sums = [f for f in e.factors if isinstance(f, Add)]
        others = [f for f in e.factors if not isinstance(f, Add)]
        if len(sums) == 1 and all(fixed(f) for f in others):
            return spread(product(m, *others), sums[0], v)
    return total(*(tidy(product(m, t)) for t in terms_of(e)))


# -- the right side --------------------------------------------------------------------------------
@dataclass(frozen=True)
class Right:
    """``a + C\\,e``, or any other expression with the constant (``whole``)."""

    c: Sym
    a: Expr = ZERO
    e: Expr = ONE
    whole: Expr | None = None
    taken: bool = False
    """A number went into the constant on the way."""

    @property
    def is_linear(self) -> bool:
        return self.whole is None

    @property
    def is_sum(self) -> bool:
        """``a + C``: a function around it can be undone without a trace."""
        return self.whole is None and self.e == ONE

    @property
    def is_product(self) -> bool:
        return self.whole is None and self.a == ZERO

    @property
    def expr(self) -> Expr:
        if self.whole is not None:
            return self.whole
        if self.a == ZERO:
            return tidy(product(self.c, self.e))
        with_c = tidy(product(self.c, self.e))
        first = terms_of(self.a)[0]
        if isinstance(first, Neg) or (rational_value(first) or 0) < 0:
            return total(with_c, self.a)  # C - x^2
        return total(self.a, with_c)

    def times(self, m: Expr) -> Right:
        """The whole side times ``m``, a number; ``C`` takes it up."""
        if self.whole is not None:
            new = tidy(product(m, self.whole))
            if isinstance(new, Neg) and isinstance(new.arg, Add) and m != ONE:
                new = turned(new.arg)  # 2 - (x + C)^2 for -((x + C)^2 - 2)
            return replace(self, whole=new)
        return replace(self, a=spread(m, self.a), taken=self.taken or m != ONE)

    def plus(self, b: Expr) -> Right:
        if self.whole is not None:  # 1 - \frac{1}{x + C} and 1 \pm \sqrt{x + C}
            before = isinstance(self.whole, (Neg, Root))
            return replace(self, whole=total(b, self.whole) if before else total(self.whole, b))
        if self.is_sum and not b.free_symbols():
            return replace(self, taken=self.taken or b != ZERO)
        return replace(self, a=tidy(total(self.a, b)))

    def cleared(self) -> tuple[Expr, Expr]:
        """``(r, u)`` with ``r\\,u`` for the side and whole numbers in ``u``:
        ``\\frac{x^2}{2} + C = \\frac{1}{2}(x^2 + C)`` and ``2x + C = 2(x + C)``."""
        if self.whole is not None:
            return ONE, self.whole
        terms = read_sum(self.a) if self.a != ZERO else []
        lowest = math.lcm(*(t.coef.denominator for t in terms))
        common = math.gcd(*(t.coef.numerator for t in terms)) or 1
        sign = -1 if terms and all(t.coef < 0 for t in terms) else 1
        scale = Fraction(sign * lowest, common)
        return num(1 / scale), self.times(num(scale)).expr


# -- a relation on its way -------------------------------------------------------------------------
@dataclass(frozen=True)
class Stage:
    """``left = right``, how it was found, and what it needs."""

    left: Expr
    right: Right
    steps: tuple[Step, ...] = ()
    around: int = 0
    """How many functions stand around the constant."""
    other: Right | None = None
    """The right side with the other sign, for ``y = \\pm\\sqrt{x}``."""
    conditions: tuple[Expr, ...] = ()


@dataclass(frozen=True)
class Outcome:
    """An answer: ``y = …`` or a relation, with the steps to it."""

    parts: tuple[Expr, ...]
    steps: tuple[Step, ...]
    conditions: tuple[Expr, ...]
    lost: tuple[Eq, ...]
    """The constant solutions that no value of the constant gives back."""


@dataclass
class _Way:
    q: Question
    c: Sym
    lost: Sequence[Eq]
    stages: list[Stage] = field(default_factory=list)

    @property
    def y(self) -> Sym:
        return self.q.y

    def said(self, s: Stage) -> Expr:
        """The relation as it is shown."""
        right = s.right.expr
        if s.other is None:
            return self.q.eq(s.left, right)
        return Or((self.q.eq(s.left, right), self.q.eq(s.left, s.other.expr)), PM)

    def go(
        self,
        s: Stage,
        left: Expr,
        right: Right,
        key: str,
        params: Mapping[str, Expr | str | int] | None = None,
        *,
        around: int = 0,
        other: Right | None = None,
        conditions: tuple[Expr, ...] = (),
        shown: tuple[tuple[str, Expr], ...] = (),
    ) -> Stage:
        new = replace(
            s,
            left=left,
            right=replace(right, taken=False),
            around=s.around + around,
            other=other,
            conditions=(*s.conditions, *conditions),
        )
        step = self.q.fact(
            "solve",
            self.said(s),
            self.said(new),
            {"c": self.c, **(params or {})},
            key=key,
            conditions=conditions,
        )
        return replace(new, steps=(*s.steps, replace(step, bindings=shown)))


def solve_relation(q: Question, start: Stage, lost: Sequence[Eq] = ()) -> Iterator[Outcome]:
    """The answers that a relation gives, the best one first."""
    way = _Way(q, start.right.c, lost)
    stages = [start]
    while len(stages) < MAX_STAGES:
        following = _next(way, stages[-1])
        if following is None:
            break
        stages.append(following)
    for s in reversed(stages):
        formula = s.left == q.y
        if s.around <= (1 if formula else 0) and (formula or s.other is None):
            yield _outcome(way, s)


def _outcome(way: _Way, s: Stage) -> Outcome:
    left = tuple(eq for eq in way.lost if not _is_member(way, s, eq))
    said = way.said(s)
    return Outcome((said,), s.steps, s.conditions, left)


def _is_member(way: _Way, s: Stage, eq: Eq) -> bool:
    """``C = 0`` gives this constant solution."""
    left = substitute(s.left, {way.y: eq.rhs})
    right = substitute(s.right.expr, {way.c: ZERO})
    signs = (right,) if s.other is None else (right, substitute(s.other.expr, {way.c: ZERO}))
    return _has_value(left) and _has_value(right) and any(same(left, r) for r in signs)


def _has_value(e: Expr) -> bool:
    return not any(isinstance(n, Frac) and same(n.den, ZERO) for _, n in e.walk())


# -- one step --------------------------------------------------------------------------------------
def _next(way: _Way, s: Stage) -> Stage | None:
    """The next relation; ``None`` when ``y`` stands alone or cannot be freed."""
    y = way.y
    if s.left == y:
        return None
    if s.other is not None:  # only signs and numbers are left around y, or there is no formula
        left, right = _strip(s.left, s.right, y)
        other = _strip(s.left, s.other, y)[1]
        return way.go(s, y, right, "solve-y", other=other) if left == y else None
    logs = _logarithms(s.left, y)
    if logs is not None and len(logs) > 1:
        return _one_logarithm(way, s, logs)
    left, right = _strip(s.left, s.right, y)
    if left == y:
        return way.go(s, y, right, _taken_up("solve-y", right))
    if isinstance(left, Add) and left != s.left and _logarithms(left, y) is not None:
        return way.go(s, left, right, _taken_up("solve-scale", right))
    under = _power_of(left, y)
    if under is not None:
        return _undo_power(way, s, *under, right)
    square = _square(left, y) if right.is_sum else None
    if square is not None:
        u, scale = square
        return way.go(s, power(u, 2), right.times(scale), "solve-complete-square")
    quotient_ = _moebius(left, y)
    if quotient_ is not None:
        w, value = quotient_
        whole = tidy(value(right.expr))
        if isinstance(w, Pow) and rational_value(w.exp) == 2:
            whole = _minus_below(whole)
        return way.go(s, w, replace(right, whole=whole), "solve-y")
    over_root = _over_root(left, y)
    if over_root is not None:
        r = right.expr
        both = Eq(power(way.q.said(y), 2), over_root[1](power(r, 2)))
        new = replace(right, whole=over_root[0](r, power(r, 2)))
        return way.go(s, y, new, "solve-over-root", {"square": both})
    if isinstance(left, Add) and all(isinstance(t, Neg) for t in left.terms):
        return way.go(s, minus(left), right.times(num(-1)), _taken_up("solve-scale", right))
    if not isinstance(left, (Apply, Pow)):
        return None
    if (left, right) != (s.left, s.right):
        return way.go(s, left, right, _taken_up("solve-scale", right))
    return _undo_function(way, s)


def _square(left: Expr, y: Sym) -> tuple[Expr, Expr] | None:
    """``(y + 1, 2)`` for ``\\frac{y^2}{2} + y``: twice this is ``(y + 1)^2`` and a number."""
    found = constant_coefficients(left, y)
    if found is None or len(found) != 3 or found[1] == ZERO:
        return None
    scale = quotient(ONE, found[2])
    return total(y, neat(quotient(product(scale, found[1]), TWO))), scale


def _taken_up(key: str, right: Right) -> str:
    """Another message when a number went into the constant."""
    return f"{key}-constant" if right.taken else key


def _strip(left: Expr, right: Right, y: Sym) -> tuple[Expr, Right]:
    """Signs, numbers and factors around ``y`` on the other side."""
    while True:
        if isinstance(left, Neg):
            left, right = left.arg, right.times(num(-1))
            continue
        if isinstance(left, Add):
            with_y = [t for t in left.terms if not t.free_of(y)]
            shared = _shared_factor(left, y) if len(with_y) > 1 else None
            if shared is not None:
                left, right = shared[1], right.times(quotient(ONE, shared[0]))
                continue
            if len(with_y) != 1:
                return left, right
            others = [minus(t) for t in left.terms if t.free_of(y)]
            left, right = with_y[0], right.plus(total(*others))
            continue
        factor = split_constant(left, y)
        if factor is None or factor[0] == ONE:
            return left, right
        left, right = factor[1], right.times(quotient(ONE, factor[0]))


def _shared_factor(left: Add, y: Sym) -> tuple[Expr, Expr] | None:
    """``\\frac{1}{a - b}`` in ``\\frac{\\ln|y - a|}{a - b} - \\frac{\\ln|y - b|}{a - b}``, and the
    rest: a factor with letters that every term has."""
    front: Expr | None = None
    rest: list[Expr] = []
    for t in left.terms:
        inner = t.arg if isinstance(t, Neg) else t
        c, g = split_constant(inner, y) or (ONE, inner)
        if not c.free_symbols() or (front is not None and not same(front, c)):
            return None
        front = c
        rest.append(minus(g) if isinstance(t, Neg) else g)
    return None if front is None else (front, total(*rest))


# -- logarithms ------------------------------------------------------------------------------------
def _logarithms(left: Expr, y: Sym) -> list[tuple[Fraction, Expr]] | None:
    """``[(1, y), (-1, y - 1)]`` for ``\\ln|y| - \\ln|y - 1|``"""
    out = []
    for t in terms_of(expand(left)):
        factor = split_constant(t.arg if isinstance(t, Neg) else t, y)
        c, log = (ONE, t.arg if isinstance(t, Neg) else t) if factor is None else factor
        inner = _under_logarithm(log)
        value = rational_value(c)
        if inner is None or value is None or inner.free_of(y):
            return None
        out.append((-value if isinstance(t, Neg) else value, inner))
    return out


def _under_logarithm(e: Expr) -> Expr | None:
    """``u`` for ``\\ln|u|`` and ``\\ln u``"""
    if not (isinstance(e, Apply) and e.fn == "ln" and len(e.args) == 1):
        return None
    u = e.args[0]
    return u.args[0] if isinstance(u, Apply) and u.fn == "abs" else u


def _one_logarithm(way: _Way, s: Stage, logs: list[tuple[Fraction, Expr]]) -> Stage | None:
    """``\\ln|y| - \\ln|y - 1| = x + C`` as ``\\ln\\left|\\frac{y}{y - 1}\\right| = x + C``"""
    if not s.right.is_sum:
        return None
    scale = Fraction(math.lcm(*(c.denominator for c, _ in logs)))
    scale /= math.gcd(*(int(c * scale) for c, _ in logs))
    powers = [(int(c * scale), u) for c, u in logs]
    ways = [(sign, _product_of(powers, sign)) for sign in (1, -1)]
    best = min(ways, key=lambda w: _length_when_solved(way, s, *w))
    sign, p = best
    log = Apply("ln", (Apply("abs", (p,)),))
    return way.go(s, log, s.right.times(num(sign * scale)), "solve-logs")


def _product_of(powers: Sequence[tuple[int, Expr]], sign: int) -> Expr:
    above = [power(u, sign * k) if sign * k > 1 else u for k, u in powers if sign * k > 0]
    below = [power(u, -sign * k) if sign * k < -1 else u for k, u in powers if sign * k < 0]
    return quotient(product(*above), product(*below))


def _length_when_solved(way: _Way, s: Stage, sign: int, p: Expr) -> int:
    """How long the formula for ``y`` will be."""
    y = way.y
    raised = replace(s.right.times(num(sign)), a=ZERO, e=exponential(s.right.times(num(sign)).a))
    freed = _moebius(p, y)
    return size(p) if freed is None else size(neat(freed[1](raised.expr)))


def _undo_logarithm(way: _Way, s: Stage, u: Expr, *, sure: bool) -> Stage:
    """``\\ln|u| = a + C`` gives ``u = \\pm e^C e^a``, and ``\\pm e^C`` is again a constant."""
    if not s.right.is_sum:
        raised = Pow(E, s.right.expr)
        right = Right(s.right.c, whole=raised)
        if sure:
            return way.go(s, u, right, "solve-exp", around=1)
        other = replace(right, whole=Neg(raised))
        return way.go(s, u, right, "solve-exp-signs", around=1, other=other)
    if not sure:
        u = _turned(way, s, u)
    right = replace(s.right, a=ZERO, e=exponential(s.right.a))
    shown = u if sure else Apply("abs", (u,))
    between = Eq(way.q.said(shown), product(Pow(E, s.right.c), Pow(E, s.right.a)))
    if s.right.a == ZERO:
        between = Eq(way.q.said(shown), Pow(E, s.right.c))
    back = [eq for eq in way.lost if _is_zero_at(u, way.y, eq.rhs)]
    key = "solve-ln-positive" if sure else "solve-ln"
    params: dict[str, Expr | str | int] = {"between": between}
    if back and not sure:
        key, params["back"] = "solve-ln-back", _all_of(back)
    return way.go(s, u, right, key, params, shown=(("between", between),))


def _all_of(eqs: Sequence[Eq]) -> Expr:
    return eqs[0] if len(eqs) == 1 else Or(tuple(eqs))


def _is_zero_at(u: Expr, y: Sym, value: Expr) -> bool:
    at = substitute(u, {y: value})
    return _has_value(at) and same(at, ZERO)


def _turned(way: _Way, s: Stage, u: Expr) -> Expr:
    """``\\frac{1 - y}{y}`` for ``\\frac{y - 1}{y}`` when the formula for ``y`` gets shorter:
    the sign goes into the constant."""
    freed = _moebius(u, way.y)
    if freed is None or not isinstance(u, Frac):
        return u
    right = replace(s.right, a=ZERO, e=exponential(s.right.a)).expr
    turned = Frac(positive_first(neat(minus(u.num))), u.den)
    other = _moebius(turned, way.y)
    if other is None or size(neat(other[1](right))) >= size(neat(freed[1](right))):
        return u
    return turned


def positive_first(e: Expr) -> Expr:
    """``1 - y`` for ``-y + 1``"""
    return total(*sorted(terms_of(e), key=lambda t: isinstance(t, Neg)))


def exponential(a: Expr) -> Expr:
    """``e^a`` with powers for its logarithms: ``x^2`` for ``2\\ln|x|``. The sign of an odd
    power is one of the constant, so ``|x|`` becomes ``x``."""
    if a == ZERO:
        return ONE
    rest, factors = [], []
    for t in _split_logs(tidy(a)):
        sign = isinstance(t, Neg)
        c, log = _log_term(t.arg if isinstance(t, Neg) else t)
        inner = None if log is None else log.args[0]
        if inner is None:
            rest.append(t)
            continue
        exponent = minus(c) if sign else c
        value = rational_value(exponent)
        whole = value is not None and value.denominator == 1
        if whole and isinstance(inner, Apply) and inner.fn == "abs":
            inner = inner.args[0]
        factors.append(inner if exponent == ONE else Pow(inner, exponent))
    if rest:
        factors.append(Pow(E, total(*rest)))
    return tidy(product(*factors))


def _split_logs(a: Expr) -> tuple[Expr, ...]:
    """The terms, also ``\\frac{x}{2}`` and ``\\frac{\\ln|x|}{2}`` for ``\\frac{x + \\ln|x|}{2}``"""
    out: list[Expr] = []
    for t in terms_of(a):
        inner = t.arg if isinstance(t, Neg) else t
        if isinstance(inner, Frac) and isinstance(inner.num, Add) and "ln" in functions(inner.num):
            parts = [neat(quotient(e, inner.den)) for e in inner.num.terms]
            out += [minus(e) for e in parts] if isinstance(t, Neg) else parts
        else:
            out.append(t)
    return tuple(out)


def _log_term(t: Expr) -> tuple[Expr, Apply | None]:
    """``(2, \\ln|x|)`` for ``2\\ln|x|``; the factor is a number or has only letters."""
    logs = [f for f in _factors(t) if isinstance(f, Apply) and f.fn == "ln"]
    if len(logs) != 1:
        return t, None
    c = neat(quotient(t, logs[0]))
    letters = set(c.free_symbols()) & set(logs[0].free_symbols())
    return (t, None) if letters or functions(c) else (c, logs[0])


def _factors(t: Expr) -> tuple[Expr, ...]:
    if isinstance(t, Mul):
        return tuple(x for f in t.factors for x in _factors(f))
    if isinstance(t, Frac):
        return _factors(t.num)
    return (t,)


# -- powers and roots ------------------------------------------------------------------------------
def _power_of(left: Expr, y: Sym) -> tuple[Expr, Fraction] | None:
    """``(u, n)`` for ``u^n``, roots and ``\\frac{1}{u^n}``"""
    if isinstance(left, Frac) and left.num == ONE:
        inner = _power_of(left.den, y)
        return (left.den, Fraction(-1)) if inner is None else (inner[0], -inner[1])
    if isinstance(left, Pow):
        n = rational_value(left.exp)
        return None if n is None or left.base.free_of(y) else (left.base, n)
    if isinstance(left, Root):
        n = rational_value(left.index)
        if n is None:
            return None
        inner = _power_of(left.radicand, y)
        if inner is not None and (inner[1].numerator % 2 or n.numerator % 2):
            return inner[0], inner[1] / n
        return left.radicand, 1 / n
    return None


def _undo_power(way: _Way, s: Stage, u: Expr, n: Fraction, right: Right) -> Stage | None:
    if n < 0:
        return _undo_reciprocal(way, s, u, -n, right)
    if n.numerator == 1:  # a root
        return _undo_root(way, s, u, n.denominator, right)
    if n.denominator == 1:
        scaled = power(u, int(n))
        if s.left != scaled:
            return way.go(s, scaled, right, _taken_up("solve-scale", right))
        return _take_root(way, s, u, int(n))
    # y^{3/2} = R, or y^{2/3} = R with the real cube root
    raised = Right(s.right.c, whole=Pow(right.expr, num(1 / n)))
    params = {"n": num(1 / n)}
    if n.denominator % 2 == 0:
        where = (_not_negative(right.expr, right.c),)
        said = {**params, "where": where[0]}
        return way.go(s, u, raised, "solve-power", said, around=1, conditions=where)
    if n.numerator % 2 == 0:
        other = replace(raised, whole=Neg(raised.expr))
        return way.go(s, u, raised, "solve-power-signs", params, around=1, other=other)
    return None


def _take_root(way: _Way, s: Stage, u: Expr, n: int) -> Stage:
    """``u^n = R``"""
    r = s.right
    root = Right(r.c, whole=_root(r.expr, n))
    index: dict[str, Expr | str | int] = {"n": Int(n)}
    if n % 2:
        return way.go(s, u, root, "solve-root", index, around=1)
    key = "solve-square-root" if n == 2 else "solve-even-root"
    other = Right(r.c, whole=minus(root.expr))
    return way.go(s, u, root, key, index, around=1, other=other)


def _root(e: Expr, n: int) -> Expr:
    """``\\frac{1}{\\sqrt{w}}`` for ``\\sqrt{\\frac{1}{w}}``; and ``\\pm x\\sqrt{w}`` for
    ``\\pm\\sqrt{x^2w}``, which are the same two solutions"""
    if isinstance(e, Frac) and e.num == ONE:
        return Frac(ONE, Root(e.den, Int(n)))
    if n != 2:
        return Root(e, Int(n))
    if isinstance(e, Frac):
        front, above = _square_in(e.num)
        if above == ONE:
            return Frac(front, Root(e.den, TWO))
        return Root(e, TWO) if front == ONE else product(front, Root(Frac(above, e.den), TWO))
    front, rest = _square_in(e)
    return Root(e, TWO) if ONE in (front, rest) else product(front, Root(rest, TWO))


def _square_in(e: Expr) -> tuple[Expr, Expr]:
    """``(x, w)`` for ``x^2w``, with powers of letters only"""
    front: list[Expr] = []
    rest: list[Expr] = []
    for f in e.factors if isinstance(e, Mul) else (e,):
        n = rational_value(f.exp) if isinstance(f, Pow) and isinstance(f.base, Sym) else None
        if n is not None and n > 0 and n.denominator == 1 and n % 2 == 0:
            assert isinstance(f, Pow)
            front.append(f.base if n == 2 else power(f.base, int(n) // 2))
        else:
            rest.append(f)
    return product(*front), product(*rest)


def _minus_below(e: Expr) -> Expr:
    """``\\frac{x^2}{C - x^2}`` for ``-\\frac{x^2}{x^2 - C}``"""
    if isinstance(e, Neg) and isinstance(e.arg, Frac) and isinstance(e.arg.den, Add):
        below = e.arg.den
        if any(isinstance(t, Neg) for t in below.terms):
            return Frac(e.arg.num, turned(below))
    return e


def _undo_root(way: _Way, s: Stage, u: Expr, n: int, right: Right) -> Stage:
    """``2\\sqrt{u} = x + C`` gives ``\\sqrt{u} = \\frac{x + C}{2}`` and then
    ``u = \\frac{(x + C)^2}{4}``."""
    r, inner = right.cleared()
    side = tidy(product(r, inner))
    principal = any(isinstance(e, Pow) and not _is_whole(e.exp) for _, e in s.left.walk())
    root = Pow(u, frac(ONE, Int(n))) if principal and n > 2 else Root(u, Int(n))
    if s.left != root and s.right.whole is None:
        return way.go(s, root, Right(right.c, whole=side), "solve-scale")
    side = s.right.expr
    sure = n % 2 == 1 and not principal
    where: tuple[Expr, ...] = () if sure else (_not_negative(side, s.right.c),)
    raised = Right(right.c, whole=tidy(Pow(side, Int(n))))
    key = "solve-raise" if sure else "solve-raise-where"
    params: dict[str, Expr | str | int] = {"n": Int(n)}
    if where:
        params["where"] = where[0]
    return way.go(s, u, raised, key, params, conditions=where)


def _is_whole(e: Expr) -> bool:
    n = rational_value(e)
    return n is None or n.denominator == 1


def _not_negative(side: Expr, c: Sym) -> Expr:
    """``x > -C`` for ``\\frac{x + C}{2} \\ge 0``"""
    a = neat(substitute(side, {c: ZERO}))
    slope = neat(total(substitute(side, {c: ONE}), minus(a)))
    value = rational_value(slope)
    if value is None or value == 0 or not same(side, total(a, product(slope, c))):
        return Ge(side, ZERO)
    alone = neat(quotient(a, slope))
    return Gt(alone, Neg(c)) if value > 0 else Lt(alone, Neg(c))


def _undo_reciprocal(way: _Way, s: Stage, u: Expr, n: Fraction, right: Right) -> Stage | None:
    """``-\\frac{1}{u} = x + C`` gives ``u = -\\frac{1}{x + C}``."""
    if n == 1:
        r, inner = right.cleared()
        value = tidy(quotient(quotient(ONE, r), inner))
        taken = right.taken or right.times(quotient(ONE, r)).taken
        stripped, new = _strip(u, Right(right.c, whole=value, taken=taken), way.y)
        key = "solve-y" if stripped == way.y else "solve-invert"
        return way.go(s, stripped, new, _taken_up(key, new))
    if n.denominator == 1:
        value = Frac(ONE, right.expr)
        new = Right(right.c, whole=tidy(value), taken=right.taken)
        return way.go(s, power(u, int(n)), new, _taken_up("solve-invert", new))
    return None


# -- other functions -------------------------------------------------------------------------------
def _undo_function(way: _Way, s: Stage) -> Stage | None:
    left, right = s.left, s.right
    if isinstance(left, Pow):  # e^u
        if not left.base.free_of(way.y):
            return None
        value: Expr = Apply("ln", (right.expr,))
        if left.base != E:
            value = quotient(value, Apply("ln", (left.base,)))
        return way.go(s, left.exp, replace(right, whole=value), "solve-take-ln", around=1)
    assert isinstance(left, Apply)
    if left.fn == "exp":
        value = Apply("ln", (right.expr,))
        return way.go(s, left.args[0], replace(right, whole=value), "solve-take-ln", around=1)
    if left.fn == "ln":
        found = _inverse_sinh(left.args[0], way.y)
        if found is not None and right.is_sum:
            w, a = found
            value = product(a, Apply("sinh", (right.expr,)))
            new = replace(right, whole=value)
            return way.go(s, w, new, "solve-sinh", {"f": left, "a": a}, around=1)
        u = left.args[0]
        if isinstance(u, Apply) and u.fn == "abs":
            return _undo_logarithm(way, s, u.args[0], sure=False)
        return _undo_logarithm(way, s, u, sure=True)
    fn = INVERSES.get(left.fn)
    if fn is None:
        return None
    where = _where_inverse(left.fn, right.expr)
    params: dict[str, Expr | str | int] = {"f": left, "g": Apply(fn, (Sym("u"),))}
    new = replace(right, whole=Apply(fn, (right.expr,)))
    key = "solve-inverse-where" if where else "solve-inverse"
    if where:
        params["where"] = where[0]
    return way.go(s, left.args[0], new, key, params, around=1, conditions=where)


def _where_inverse(fn: str, side: Expr) -> tuple[Expr, ...]:
    """The values of ``\\arcsin`` are between ``-\\frac{\\pi}{2}`` and ``\\frac{\\pi}{2}``."""
    half = Frac(PI, TWO)
    if fn == "arcsin":
        return (Lt(Apply("abs", (side,)), half),)
    if fn == "arccos":
        return (Gt(side, ZERO), Lt(side, PI))
    return ()


def _inverse_sinh(u: Expr, y: Sym) -> tuple[Expr, Expr] | None:
    """``(w, a)`` for ``w + \\sqrt{w^2 + a^2}``: its logarithm is ``\\operatorname{arsinh}
    \\frac{w}{a} + \\ln a``."""
    if isinstance(u, Apply) and u.fn == "abs":
        u = u.args[0]
    if not isinstance(u, Add) or len(u.terms) != 2:
        return None
    for w, root in (u.terms, u.terms[::-1]):
        if isinstance(root, Root) and root.index == TWO and not w.free_of(y):
            a2 = neat(total(root.radicand, minus(Pow(w, TWO))))
            if a2.free_of(y) and is_positive(a2):
                return w, tidy(Root(a2, TWO))
    return None


# -- quotients of linear expressions ---------------------------------------------------------------
@dataclass(frozen=True)
class _Moebius:
    """``\\frac{aw + b}{cw + d} = R`` solved for ``w``."""

    a: Expr
    b: Expr
    c: Expr
    d: Expr

    def __call__(self, r: Expr) -> Expr:
        top, under = (r.num, r.den) if isinstance(r, Frac) else (r, ONE)
        ratio = rational_value(neat(quotient(self.b, self.d))) if self.d != ZERO else None
        if ratio is not None and abs(ratio) == 1:  # 2(Ce^x + 1), not 2Ce^x + 2
            above = product(self.d, total(product(num(-ratio), under), top))
        else:
            above = total(minus(product(self.b, under)), product(self.d, top))
        below = total(product(self.a, under), minus(product(self.c, top)))
        if all(isinstance(t, Neg) or (rational_value(t) or 0) < 0 for t in terms_of(below)):
            above, below = minus(above), minus(below)
        return quotient(above, below)


def _moebius(left: Expr, y: Sym) -> tuple[Expr, _Moebius] | None:
    """``w`` (``y``, ``y^2`` or ``e^y``) and the way to it."""
    if not isinstance(left, Frac):
        return None
    for atom in _atoms(left, y):
        w = Sym("w#")
        inner = left if atom == y else substitute(left, {atom: w})
        v = y if atom == y else w
        if atom != y and not inner.free_of(y):
            continue
        assert isinstance(inner, Frac)
        above, below = constant_coefficients(inner.num, v), constant_coefficients(inner.den, v)
        if above is None or below is None:
            continue
        found = _of_one_power(above, below)
        if found is not None:
            n, way = found
            return (atom if n == 1 else power(atom, n)), way
    return None


type _OverRoot = tuple[Callable[[Expr, Expr], Expr], Callable[[Expr], Expr]]


def _over_root(left: Expr, y: Sym) -> _OverRoot | None:
    """``y`` from ``\\frac{y}{\\sqrt{p + qy^2}} = r``: this is
    ``\\frac{\\sqrt p\\,r}{\\sqrt{1 - qr^2}}``, which has the sign of ``r``; and ``y^2`` from
    ``r^2``."""
    if not isinstance(left, Frac) or left.num != y:
        return None
    under = left.den
    if isinstance(under, Root) and under.index == TWO:
        inner = under.radicand
    elif isinstance(under, Pow) and rational_value(under.exp) == Fraction(1, 2):
        inner = under.base
    else:
        return None
    found = constant_coefficients(inner, y)
    known = [rational_value(c) for c in found or ()]
    if len(known) != 3 or known[1] != 0 or known[0] is None or not known[0] or not known[2]:
        return None
    p, q = known[0], known[2]
    sign = 1 if p > 0 else -1

    def below(square: Expr) -> Expr:
        """``1 - qr^2``, or ``qr^2 - 1`` for a negative ``p``"""
        term = product(num(sign * -q), square)
        return total(ONE, term) if sign > 0 else total(term, minus(ONE))

    return (
        lambda r, square: neat(
            quotient(product(neat(Root(num(abs(p)), TWO)), r), Root(below(square), TWO))
        ),
        lambda square: quotient(product(num(abs(p)), square), below(square)),
    )


def _atoms(left: Expr, y: Sym) -> list[Expr]:
    found = [n for _, n in left.walk() if isinstance(n, Pow) and n.base == E and n.exp == y]
    return [y, *dict.fromkeys(found)]


def _of_one_power(above: list[Expr], below: list[Expr]) -> tuple[int, _Moebius] | None:
    top = max(len(above), len(below)) - 1
    if top < 1:
        return None

    def at(coefficients: list[Expr], i: int) -> Expr:
        return coefficients[i] if i < len(coefficients) else ZERO

    if any(at(p, i) != ZERO for p in (above, below) for i in range(1, top)):
        return None
    return top, _Moebius(at(above, top), at(above, 0), at(below, top), at(below, 0))


__all__ = ["Outcome", "Right", "Stage", "exponential", "positive_first", "solve_relation", "spread"]
