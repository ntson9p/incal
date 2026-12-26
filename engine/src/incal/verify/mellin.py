r"""Checks of Mellin transforms and of the steps to them (ADR-0022 §7).

.. math:: F(s) = \int_0^\infty x^{s-1}f(x)\,dx \qquad (a < s < b)

Two functions of ``s`` are compared at three numbers in the strip, for random numbers in the
place of the letters and random functions ``(a + bx)e^{-cx}`` in the place of ``f(x)``;
:mod:`incal.verify.mellin_values` works out the integrals. Two functions of ``x`` are equal
when their transforms are equal in the strip, and this is how inverse transforms are checked:
``\mathcal{M}^{-1}\{F\}`` stands for a function with the transform ``F(s)``. The strip of an
answer is compared with the one in which the integral exists.
"""

from __future__ import annotations

import random
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from typing import Final

import mpmath

from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import add, mul, num
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    At,
    Const,
    ConstKind,
    Derivative,
    Domain,
    Eq,
    Expr,
    Frac,
    Gt,
    Int,
    Integral,
    Lt,
    Mul,
    Neg,
    Pow,
    Sym,
    Transform,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.ir.transforms import is_inverse, step
from incal.verify.check import seed_for, verify_step
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.draws import Draws, rows_for
from incal.verify.evaluate import mp_value
from incal.verify.fourier_transforms import DiffersError
from incal.verify.intervals import derivative
from incal.verify.mellin_values import DIGITS, Env, NoTransformError, Number, Strip, Values

CLOSE: Final = mpmath.mpf(10) ** -11
DRAWS: Final = 2
SPOTS: Final = (mpmath.mpf("0.35"), mpmath.mpf("0.52"), mpmath.mpf("0.63"))
"""Three places in a strip of width 1"""
STEPS: Final = (mpmath.mpf("0.7"), mpmath.mpf("1.3"), mpmath.mpf("2.1"))
"""… and next to the end of a strip without another end"""
NEAR: Final = mpmath.mpf(1) / 50
"""The measured ends of a strip"""
_LN: Final = "ln"
E: Final = Const(ConstKind.E)

type Line = tuple[Number, Number]
"""``ks + m``"""


# -- values of expressions with transforms ------------------------------------------------------
@dataclass
class Reader:
    """Values for numbers in the place of the letters"""

    x: Sym
    s: Sym
    principal: bool = False
    values: Values = field(init=False)
    _known: dict[object, Number] = field(default_factory=dict)

    def __post_init__(self) -> None:
        self.values = Values(self.x, self.principal)

    # functions of s
    def value(self, e: Expr, env: Env) -> Number:
        found: dict[Sym, Number] = {}
        plain = self._without(e, env, found)
        v = mp_value(plain, {**env, **found})
        if v is None:
            raise UnsupportedError("an expression without a value")
        return v

    def _without(self, e: Expr, env: Env, found: dict[Sym, Number]) -> Expr:
        """``e`` with a new letter for every transform, derivative and integral"""
        if isinstance(e, (Transform, Derivative, At, Integral)):
            letter = Sym(f"~{len(found)}", Domain.COMPLEX)
            found[letter] = mpmath.mpf(0)  # keeps the name
            found[letter] = self._structure(e, env)
            return letter
        children = e.children()
        if not children:
            return e
        new = tuple(self._without(c, env, found) for c in children)
        return e if new == children else e.rebuild(new)

    def _structure(self, e: Expr, env: Env) -> Number:
        if isinstance(e, Transform):
            if is_inverse(e.kind):
                raise UnsupportedError("an inverse transform in a function of s")
            at = self.value(e.target, env)
            return self.forward(e.expr, e.var, at, {k: v for k, v in env.items() if k != e.var})
        if isinstance(e, At):
            return self.value(e.expr, {**env, e.var: self.value(e.point, env)})
        if isinstance(e, Derivative):
            return self._slope(e, env)
        assert isinstance(e, Integral)
        if e.lower is None or e.upper is None:
            raise UnsupportedError("an integral without bounds")
        return self._integral(e, env)

    def _integral(self, e: Integral, env: Env) -> Number:
        """An integral over a part of ``x > 0``"""
        assert e.lower is not None
        assert e.upper is not None
        parts = [e.expr]
        if e.lower != Int(0):
            parts.append(step(Add((e.var, Neg(e.lower)))))
        if e.upper != Const(ConstKind.INF):
            parts.append(step(Add((e.upper, Neg(e.var)))))
        inner = {k: v for k, v in env.items() if k != e.var}
        return self.forward(Mul(tuple(parts)), e.var, mpmath.mpf(1), inner)

    def _slope(self, e: Derivative, env: Env) -> Number:
        """The derivative for ``s``: ``\\ln x`` in the integral"""
        inside = e.expr
        if e.var not in env:
            raise UnsupportedError("a derivative at an unknown place")
        if isinstance(inside, Transform) and e.var not in free_letters(inside.expr):
            shift = add_to(inside.target, e.var)
            if shift is not None:
                more = Pow(Apply(_LN, (inside.var,)), Int(e.order))
                return self.value(replace(inside, expr=Mul((more, inside.expr))), env)
        at = env[e.var]
        with mpmath.workdps(2 * DIGITS):
            return mpmath.diff(
                lambda v: self.value(inside, {**env, e.var: v}),
                at,
                e.order,
                h=mpmath.mpf(10) ** -12,
            )

    def forward(self, f: Expr, x: Sym, s: Number, env: Env) -> Number:
        """``F(s)``"""
        if x != self.x:
            f = substitute(f, {x: self.x})
        f = worked(f)
        pair = convolved(f, self.x)
        if pair is not None:
            a, b = pair
            return self.forward(a, self.x, s, env) * self.forward(b, self.x, s, env)
        return self.values.at(f, s, env)

    def strip(self, f: Expr, x: Sym, env: Env) -> Strip:
        if x != self.x:
            f = substitute(f, {x: self.x})
        f = worked(f)
        pair = convolved(f, self.x)
        if pair is not None:
            ends = [self.strip(g, self.x, env) for g in pair]
            return max(a for a, _ in ends), min(b for _, b in ends)
        return self.values.strip(f, env)

    # functions of x
    def image(self, e: Expr, s: Number, env: Env) -> Number:
        """The transform of a function of ``x`` that may have inverse transforms in it"""
        if not _has_back(e):
            return self.forward(e, self.x, s, env)
        key = (e, mpmath.nstr(s, 25), tuple((k, str(v)) for k, v in env.items()))
        if key not in self._known:
            self._known[key] = self._image(e, s, env)
        return self._known[key]

    def _image(self, e: Expr, s: Number, env: Env) -> Number:
        if isinstance(e, Neg):
            return -self.image(e.arg, s, env)
        if isinstance(e, Add):
            rest = [t for t in e.terms if not _has_back(t)]
            total = mpmath.fsum(self.image(t, s, env) for t in e.terms if _has_back(t))
            other = Add(tuple(rest)) if len(rest) > 1 else rest[0] if rest else None
            return total + (0 if other is None else self.forward(other, self.x, s, env))
        if isinstance(e, Transform):
            return self._back(e, s, env)
        if isinstance(e, At) and isinstance(e.expr, (Transform, Derivative)) and e.var == self.x:
            return self._scaled(lambda v: self.image(e.expr, v, env), e.point, s, env)
        if isinstance(e, Derivative) and e.var == self.x:
            front = mpmath.mpf(1)
            for k in range(1, e.order + 1):
                front *= k - s
            return front * self.image(e.expr, s - e.order, env)
        if isinstance(e, Integral):
            pair = _merged_pair(e, self.x)
            if pair is None:
                raise UnsupportedError("an integral of another form")
            return self.image(pair[0], s, env) * self.image(pair[1], s, env)
        return self._product(e, s, env)

    def _product(self, e: Expr, s: Number, env: Env) -> Number:
        """``c x^p`` times one inverse transform"""
        front, below, inner, logs = mpmath.mpf(1), mpmath.mpf(0), None, 0
        for f, is_below in _factors(e):
            sign = -1 if is_below else 1
            if f.free_of(self.x):
                front *= self.value(f, env) ** sign
            elif _has_back(f) and not is_below and inner is None:
                inner = f
            elif isinstance(f, Apply) and f.fn == _LN and f.args == (self.x,) and not is_below:
                logs += 1
            else:
                base, exp = (f.base, f.exp) if isinstance(f, Pow) else (f, Int(1))
                if base != self.x:
                    raise UnsupportedError("an inverse transform times a function")
                below += sign * self.value(exp, env)
        if inner is None or logs > 1:
            raise UnsupportedError("a product of another form")
        found = inner
        if logs:
            return front * self._diff(lambda v: self.image(found, v, env), s + below)
        return front * self.image(found, s + below, env)

    @staticmethod
    def _diff(f: Callable[[Number], Number], at: Number) -> Number:
        with mpmath.workdps(2 * DIGITS):
            return mpmath.diff(f, at, h=mpmath.mpf(10) ** -12)

    def _back(self, e: Transform, s: Number, env: Env) -> Number:
        if not is_inverse(e.kind):
            raise UnsupportedError("a transform in a function of x")
        inner = {k: v for k, v in env.items() if k != e.var}
        return self._scaled(lambda v: self.value(e.expr, {**inner, e.var: v}), e.target, s, env)

    def _scaled(self, f: Callable[[Number], Number], u: Expr, s: Number, env: Env) -> Number:
        """``g(u)`` for ``u = cx^p``, where ``f`` is the transform of ``g(x)``"""
        c, p = self._monomial(u, env)
        return c ** (-s / p) * f(s / p) / abs(p)

    def _monomial(self, u: Expr, env: Env) -> Line:
        if u == self.x:
            return mpmath.mpf(1), mpmath.mpf(1)
        at: list[Number] = [mp_value(u, {**env, self.x: mpmath.mpf(k)}) for k in (1, 2, 5)]
        if any(v is None or mpmath.im(v) or v <= 0 for v in at):
            raise UnsupportedError("a place that is not a power of x")
        c = at[0]
        p = mpmath.log(at[1] / at[0], 2)
        if abs(at[2] - c * mpmath.mpf(5) ** p) > CLOSE * at[2]:
            raise UnsupportedError("a place that is not a power of x")
        return c, p

    # where all transforms in an expression exist
    def windows(self, e: Expr, env: Env, line: Line) -> Iterator[Strip]:
        """For every transform in ``e`` the numbers ``s`` that it allows; ``line`` is what
        stands for ``s`` here."""
        k, m = line
        if isinstance(e, Transform) and not is_inverse(e.kind):
            a, b = self._line(e.target, env, line)
            low, high = self.strip(e.expr, e.var, env)
            if a == 0:
                return
            ends = sorted(((low - b) / a, (high - b) / a))
            yield ends[0], ends[1]
            return
        if isinstance(e, At) and e.var == self.s:
            yield from self.windows(e.expr, env, self._line(e.point, env, line))
            return
        if isinstance(e, Integral) and self.s in free_letters(e.expr):
            yield from self._integral_window(e, env, (k, m))
            return
        for c in e.children():
            yield from self.windows(c, env, line)

    def _integral_window(self, e: Integral, env: Env, line: Line) -> Iterator[Strip]:
        """``\\int_0^c x^{s-1}g(x)\\,dx``: the strip of ``g(x)`` between 0 and ``c``"""
        k, m = line
        inside = Mul((Pow(e.var, num(1)), Pow(e.var, Neg(self.s)), e.expr))
        here = {**env, self.s: m + k * mpmath.mpf("0.37")}
        parts: list[Expr] = [inside]
        if e.lower is not None and e.lower != Int(0):
            parts.append(step(Add((e.var, Neg(e.lower)))))
        if e.upper is not None and e.upper != Const(ConstKind.INF):
            parts.append(step(Add((e.upper, Neg(e.var)))))
        low, high = self.strip(Mul(tuple(parts)), e.var, here)
        ends = sorted(((low - m) / k, (high - m) / k))
        yield ends[0], ends[1]

    def _line(self, u: Expr, env: Env, line: Line) -> Line:
        k, m = line
        at = [self.value(u, {**env, self.s: k * j + m}) for j in range(3)]
        if abs(at[0] - 2 * at[1] + at[2]) > CLOSE:
            raise UnsupportedError("a transform at a place that is not a line")
        return at[1] - at[0], at[0]


def add_to(e: Expr, s: Sym) -> Expr | None:
    """``m`` for ``s + m``"""
    if e == s:
        return Int(0)
    if isinstance(e, Add) and s in e.terms:
        rest = [t for t in e.terms if t != s]
        if len(rest) == len(e.terms) - 1 and all(t.free_of(s) for t in rest):
            return Add(tuple(rest)) if len(rest) > 1 else rest[0]
    return None


def worked(f: Expr) -> Expr:
    """``f`` without derivatives: ``2x`` for ``\\frac{d}{dx}x^2``"""
    children = f.children()
    if not children:
        return f
    if isinstance(f, Derivative):
        inside = worked(f.expr)
        for _ in range(f.order):
            inside = _slope_of_wave(inside, f.var) or derivative(inside, f.var)
        return inside
    if isinstance(f, At):
        return substitute(worked(f.expr), {f.var: f.point})
    new = tuple(worked(c) for c in children)
    return f if new == children else f.rebuild(new)


def convolved(f: Expr, x: Sym) -> tuple[Expr, Expr] | None:
    """``a`` and ``b`` for ``\\int_0^\\infty a\\left(\\frac xv\\right)b(v)\\frac{dv}{v}``"""
    if not isinstance(f, Integral) or f.lower != Int(0) or f.upper != Const(ConstKind.INF):
        return None
    pair = _merged_pair(f, x)
    if pair is not None:
        return pair
    crossed = with_product(f, x)
    if crossed is None:
        return None
    a, b = crossed
    return a, Frac(substitute(b, {x: Frac(Int(1), x)}), x)


def with_product(f: Expr, x: Sym) -> tuple[Expr, Expr] | None:
    """``a`` and ``b`` for ``\\int_0^\\infty a(xv)b(v)\\,dv``, the integral above with
    ``\\frac1v`` in place of ``v``: its transform is ``A(s)B(1-s)``"""
    if not isinstance(f, Integral) or f.lower != Int(0) or f.upper != Const(ConstKind.INF):
        return None
    found = _merged_pair(f, x, quotient=False)
    if found is None:
        return None
    return found[0], found[1]


def _merged_pair(f: Integral, x: Sym, *, quotient: bool = True) -> tuple[Expr, Expr] | None:
    v = f.var
    if f.lower != Int(0) or f.upper != Const(ConstKind.INF) or not isinstance(f.expr, (Mul, Frac)):
        return None
    left: list[Expr] = []
    right: list[Expr] = []
    for e, is_below in _factors(f.expr):
        part = Frac(Int(1), e) if is_below else e
        (left if x in free_letters(part) else right).append(part)
    # a(x/v) is a function of x/v alone when v = 1 and then x/v give it back
    here = mul(*left)
    a = substitute(here, {v: Int(1)})
    again = substitute(a, {x: Frac(x, v) if quotient else Mul((x, v))})
    b = substitute(mul(*right, v) if quotient else mul(*right), {v: x})
    spots = [{x: mpmath.mpf(p) / 7, v: mpmath.mpf(q) / 5} for p, q in ((3, 4), (11, 2), (5, 9))]
    named = any(isinstance(n, Apply) and not n.is_known for _, n in here.walk())
    if named or _has_back(here) or free_letters(here) - {x, v}:
        return (a, b) if _together(here, x, v, quotient=quotient) else None
    for env in spots:
        one, two = mp_value(here, env), mp_value(again, env)
        if one is None or two is None or abs(one - two) > CLOSE * max(1, abs(one)):
            return None
    return a, b


def _slope_of_wave(f: Expr, x: Sym) -> Expr | None:
    """The derivative of ``P(x)e^{-cx}`` as ``Q(x)e^{-cx}``, so that also a second one is short"""
    if not isinstance(f, Mul):
        return None
    *front, wave = f.factors
    if not (isinstance(wave, Pow) and wave.base == E and isinstance(wave.exp, Neg)):
        return None
    rate = wave.exp.arg
    c = (
        rational_value(rate.factors[0])
        if isinstance(rate, Mul) and rate.factors[1:] == (x,)
        else None
    )
    p = _coefficients(mul(*front), x)
    if c is None or p is None:
        return None
    new = [
        (k + 1) * p.get(k + 1, Fraction(0)) - c * p.get(k, Fraction(0)) for k in range(max(p) + 1)
    ]
    terms = [mul(num(a), Pow(x, Int(k))) if k else num(a) for k, a in enumerate(new) if a]
    return Mul((add(*terms), wave)) if terms else None


def _coefficients(e: Expr, x: Sym) -> dict[int, Fraction] | None:
    """``{k: a_k}`` for a polynomial written out"""
    if isinstance(e, Add):
        out: dict[int, Fraction] = {}
        for t in e.terms:
            part = _coefficients(t, x)
            if part is None:
                return None
            for k, a in part.items():
                out[k] = out.get(k, Fraction(0)) + a
        return out
    if isinstance(e, Mul):
        whole = {0: Fraction(1)}
        for f in e.factors:
            part = _coefficients(f, x)
            if part is None:
                return None
            whole = {
                n: sum((whole[i] * part[n - i] for i in whole if n - i in part), Fraction(0))
                for n in range(max(whole) + max(part) + 1)
            }
        return whole
    if e == x:
        return {1: Fraction(1)}
    if isinstance(e, Pow) and e.base == x and isinstance(e.exp, Int) and e.exp.value >= 0:
        return {e.exp.value: Fraction(1)}
    q = rational_value(e)
    return None if q is None else {0: q}


def _together(e: Expr, x: Sym, v: Sym, *, quotient: bool) -> bool:
    """``x`` and ``v`` are only in ``\\frac{x}{v}``, or only in ``xv``."""
    if e in ((Frac(x, v),) if quotient else (Mul((x, v)), Mul((v, x)))):
        return True
    if e in (x, v):
        return False
    return all(_together(c, x, v, quotient=quotient) for c in e.children())


def _has_back(e: Expr) -> bool:
    return any(isinstance(n, Transform) and is_inverse(n.kind) for _, n in e.walk())


def _factors(e: Expr, below: bool = False) -> Iterator[tuple[Expr, bool]]:
    if isinstance(e, Neg):
        yield Int(-1), below
        yield from _factors(e.arg, below)
    elif isinstance(e, Mul):
        for f in e.factors:
            yield from _factors(f, below)
    elif isinstance(e, Frac):
        yield from _factors(e.num, below)
        yield from _factors(e.den, not below)
    else:
        yield e, below


def drawn(f: Expr, x: Sym, s: Sym, conditions: tuple[Expr, ...]) -> Iterator[dict[Sym, Number]]:
    """Numbers for the letters of ``f`` for which the conditions hold"""
    checker = Checker("mellin", x, s, conditions)
    draws = checker._draws(f, f)
    letters = checker._letters([f])
    for _ in range(rows_for(letters) if letters else 1):
        yield checker._draw(letters, draws, waves=_has_waves(f))


# -- the solution ---------------------------------------------------------------------------------
@dataclass
class Checker:
    """Checks the steps of a solution with Mellin transforms."""

    kind: str
    x: Sym
    s: Sym
    conditions: tuple[Expr, ...] = ()
    names: Mapping[str, str] = field(default_factory=dict)
    """``F``: ``f``. The transforms of functions without a formula"""
    strip: tuple[Expr | None, Expr | None] | None = None
    """``a < s < b`` for an inverse transform, or the strip of the answer"""
    principal: bool = False
    """The integral is the principal value at a pole."""
    _reader: Reader = field(init=False)
    _seed: int | None = None

    def __post_init__(self) -> None:
        self._reader = Reader(self.x, self.s, self.principal)

    def derivation(self, d: Derivation) -> Derivation:
        return replace(d, steps=tuple(self.step(x) for x in d.steps))

    def step(self, x: Step) -> Step:
        if not x.rule_id.startswith("mellin."):
            return verify_step(x, conditions=self.conditions)
        children = tuple(self.step(c) for c in x.children)
        return replace(x, children=children, verification=self.holds(x.before, x.after))

    def holds(self, a: Expr, b: Expr) -> Verification:
        """Both sides are the same."""
        if a == b:
            return Verification(VStatus.PASSED, "identical")
        return self._said(lambda: self._holds(a, b))

    def answer(self, goal: Transform, value: Expr, region: Sequence[Expr]) -> Verification:
        """The value of the transform and the strip in which it exists; for an inverse
        transform the function has a transform in the whole strip that was given."""
        if is_inverse(goal.kind):
            where = self._said(lambda: self._exists(value))
            if where.status in (VStatus.FAILED, VStatus.UNKNOWN):
                return where
            return self.holds(goal, value)
        found = self.holds(goal, value)
        if found.status is VStatus.FAILED or self._unknown(goal):
            return found
        where = self._said(lambda: self._region(goal, tuple(region)))
        return where if where.status in (VStatus.FAILED, VStatus.UNKNOWN) else found

    def none(self, goal: Transform) -> bool:
        """The integral exists for no ``s``."""
        try:
            with mpmath.workdps(DIGITS):
                draws = self._draws(goal, goal)
                letters = self._letters([goal])
                for _ in range(rows_for(letters)):
                    env = self._draw(letters, draws, waves=_has_waves(goal))
                    low, high = self._reader.strip(goal.expr, goal.var, env)
                    if low < high - NEAR:
                        return False
        except (UnsupportedError, UndecidedError, ZeroDivisionError, ValueError, OverflowError):
            return False
        return True

    @staticmethod
    def _said(way: Callable[[], int]) -> Verification:
        try:
            with mpmath.workdps(DIGITS):
                seen = way()
        except DiffersError as why:
            return Verification(VStatus.FAILED, str(why))
        except (UnsupportedError, UndecidedError) as unknown:
            return Verification(VStatus.UNKNOWN, str(unknown))
        except (ZeroDivisionError, ValueError, OverflowError, TypeError) as unknown:
            return Verification(VStatus.UNKNOWN, f"a value that is not known: {unknown}")
        return Verification(VStatus.NUMERIC, f"the same values at {seen} places")

    def _draws(self, a: Expr, b: Expr) -> Draws:
        """The numbers are the same for all steps of a solution: the integrals that they share
        are worked out once."""
        if self._seed is None:
            self._seed = seed_for(a, b)
        return Draws(self.conditions, random.Random(self._seed), whole=True)

    def _holds(self, a: Expr, b: Expr) -> int:
        if isinstance(a, Eq) and isinstance(b, Eq):
            return self._holds(a.lhs, b.lhs) + self._holds(a.rhs, b.rhs)
        if isinstance(a, Eq) or isinstance(b, Eq):
            raise UnsupportedError("an equation next to an expression")
        draws = self._draws(a, b)
        unknown = self._unknown(a, b)
        of_x = any(_is_function_of(e, self.x) for e in (a, b))
        seen = 0
        for _ in range(DRAWS):
            bodies = {name: self._body(draws.rng) for name in unknown}
            sides = [self._with_bodies(e, bodies) for e in (a, b)]
            letters = self._letters([*sides, *self._ends()])
            env = self._draw(letters, draws, waves=any(map(_has_waves, sides)))
            reader = self._reader
            for at in self._places(reader, sides, env, of_x=of_x, named=bool(bodies)):
                if of_x:
                    u, v = (reader.image(e, at, env) for e in sides)
                else:
                    u, v = (reader.value(e, {**env, self.s: at}) for e in sides)
                same(u, v, f"{self.s.name} = {mpmath.nstr(at, 6)}")
                seen += 1
            if not letters and not bodies:
                break
        return seen

    def _places(
        self, reader: Reader, sides: Sequence[Expr], env: Env, *, of_x: bool, named: bool
    ) -> tuple[Number, ...]:
        found: list[Strip] = []
        one = (mpmath.mpf(1), mpmath.mpf(0))
        if not of_x:
            for e in sides:
                found += reader.windows(e, env, one)
        if self.strip is not None and (of_x or not found):
            found.append(self._numbers(env))
        if of_x and (named or self.strip in (None, (None, None))):
            # functions without a formula have their own strips
            for e in sides:
                found += self._own_strips(reader, e, env)
        low = max((a for a, _ in found), default=mpmath.mpf(0))
        high = min((b for _, b in found), default=mpmath.mpf(1))
        return spots(low, high)

    def _own_strips(self, reader: Reader, e: Expr, env: Env) -> Iterator[Strip]:
        """Where the transforms inside of the inverse transforms exist, and where the
        function has one"""
        if not _has_back(e):
            yield reader.strip(e, self.x, env)
            return
        for _, n in e.walk():
            if isinstance(n, Transform) and is_inverse(n.kind):
                yield from reader.windows(n.expr, env, (mpmath.mpf(1), mpmath.mpf(0)))

    def _ends(self) -> list[Expr]:
        return [e for e in self.strip or () if e is not None]

    def _numbers(self, env: Env) -> Strip:
        assert self.strip is not None
        low, high = self.strip
        return (
            -mpmath.inf if low is None else _number(low, env),
            mpmath.inf if high is None else _number(high, env),
        )

    # where the transform exists
    def _exists(self, value: Expr) -> int:
        """The function has a transform in the whole strip of the problem."""
        if self.strip is None or self._unknown(value):
            return 0
        draws = self._draws(value, value)
        letters = self._letters([value, *self._ends()])
        for _ in range(rows_for(letters)):
            env = self._draw(letters, draws, waves=_has_waves(value))
            low, high = self._numbers(env)
            a, b = self._reader.strip(value, self.x, env)
            if a > low + NEAR or b < high - NEAR:
                raise DiffersError(
                    f"the function has a transform only for {_text(a)} < s < {_text(b)}"
                )
        return rows_for(letters)

    def _region(self, goal: Transform, said: tuple[Expr, ...]) -> int:
        """The strip of the answer is the largest one."""
        draws = self._draws(goal, goal.target)
        parts = [c for c in said if not c.free_of(self.s)]
        letters = self._letters([goal.expr, *said])
        for _ in range(rows_for(letters)):
            env = self._draw(letters, draws, waves=_has_waves(goal))
            low, high = self._claimed(parts, env)
            a, b = self._reader.strip(goal.expr, goal.var, env)
            if not (_near(a, low) and _near(b, high)):
                raise DiffersError(f"the integral exists for {_text(a)} < s < {_text(b)}")
        return rows_for(letters)

    def _claimed(self, said: Sequence[Expr], env: Env) -> Strip:
        low, high = -mpmath.inf, mpmath.inf
        for c in said:
            for x in c.items if isinstance(c, And) else (c,):
                if not isinstance(x, (Gt, Lt)):
                    raise UnsupportedError("a strip that is not read")
                small, large = (x.rhs, x.lhs) if isinstance(x, Gt) else (x.lhs, x.rhs)
                if large == self.s:
                    low = max(low, _number(small, env))
                elif small == self.s:
                    high = min(high, _number(large, env))
                else:
                    raise UnsupportedError("a strip that is not read")
        return low, high

    # numbers for letters and functions
    def _letters(self, parts: Sequence[Expr]) -> list[Sym]:
        found = {s for e in parts for s in free_letters(e)} - {self.x, self.s}
        return sorted(found, key=lambda s: s.name)

    @staticmethod
    def _draw(letters: Sequence[Sym], draws: Draws, *, waves: bool) -> dict[Sym, Number]:
        rng = draws.rng

        def size(s: Sym) -> Fraction:
            if s.domain is Domain.INTEGER:
                return Fraction(rng.randint(1, 4))
            if waves:  # waves that come back together after a short time
                return Fraction(rng.randint(1, 5), 2)
            return Fraction(rng.randint(3, 25), rng.randint(7, 13))

        point = draws.row(letters, size)
        if point is None:
            raise UnsupportedError("no numbers for the letters")
        return {s: mpmath.mpf(v.numerator) / v.denominator for s, v in point.items()}

    def _unknown(self, *parts: Expr) -> list[str]:
        found = {
            n.fn for e in parts for _, n in e.walk() if isinstance(n, Apply) and not n.is_known
        }
        return sorted({self.names.get(name, name) for name in found})

    def _body(self, rng: random.Random) -> Expr:
        """``(a + bx)e^{-cx}``, and ``x^m`` times this for a strip of negative ``s``"""
        a, b, c = (num(Fraction(rng.randint(2, 9), rng.randint(3, 5))) for _ in range(3))
        parts = (Add((a, Mul((b, self.x)))), Pow(E, Neg(Mul((c, self.x)))))
        high = None if self.strip is None else self.strip[1]
        end = None if high is None or free_letters(high) else _number(high, {})
        if end is None or end > 1:
            return Mul(parts)
        return Mul((Pow(self.x, Int(int(mpmath.ceil(2 - end)))), *parts))

    def _with_bodies(self, e: Expr, bodies: Mapping[str, Expr]) -> Expr:
        if not bodies:
            return e
        if isinstance(e, Apply) and not e.is_known:
            (u,) = e.args
            u = self._with_bodies(u, bodies)
            if e.fn in self.names:
                return Transform("mellin", bodies[self.names[e.fn]], self.x, u)
            return substitute(bodies[e.fn], {self.x: u})
        if isinstance(e, Integral) and e.lower is not None and e.upper is not None:
            area = self._area(e, bodies)
            if area is not None:
                return area
        children = e.children()
        new = tuple(self._with_bodies(c, bodies) for c in children)
        return e if new == children else e.rebuild(new)

    def _area(self, e: Integral, bodies: Mapping[str, Expr]) -> Expr | None:
        """``\\int_0^x f(v)\\,dv`` for ``f(v) = (a + bv)e^{-cv}``"""
        f = e.expr
        if not (isinstance(f, Apply) and f.fn in bodies and f.args == (e.var,)):
            return None
        body = bodies[f.fn]
        assert isinstance(body, Mul)
        if len(body.factors) != 2:
            return None
        line, wave = body.factors
        assert isinstance(line, Add)
        assert isinstance(wave, Pow)
        assert isinstance(wave.exp, Neg)
        assert isinstance(wave.exp.arg, Mul)
        a, (b, _) = line.terms[0], line.terms[1].children()
        c = wave.exp.arg.factors[0]
        whole = Neg(Mul((Add((Frac(line, c), Frac(b, Pow(c, Int(2))))), wave)))
        ends: list[Expr] = []
        assert e.lower is not None
        assert e.upper is not None
        for end in (e.upper, e.lower):
            if end == Const(ConstKind.INF):
                ends.append(Int(0))
            elif end == Int(0):
                ends.append(Neg(Add((Frac(a, c), Frac(b, Pow(c, Int(2)))))))
            else:
                ends.append(substitute(whole, {self.x: end}))
        return Add((ends[0], Neg(ends[1])))


def spots(low: Number, high: Number) -> tuple[Number, ...]:
    """Three places between ``low`` and ``high``"""
    if high - low < NEAR:
        raise NoTransformError("there is no place at which all transforms exist")
    if mpmath.isinf(low) and mpmath.isinf(high):
        return tuple(v - 1 for v in STEPS)
    if mpmath.isinf(high):
        return tuple(low + v for v in STEPS)
    if mpmath.isinf(low):
        return tuple(high - v for v in STEPS)
    return tuple(low + v * (high - low) for v in SPOTS)


def _is_function_of(e: Expr, x: Sym) -> bool:
    return x in free_letters(e)


def _has_waves(e: Expr) -> bool:
    return any(isinstance(n, Apply) and n.fn in ("sin", "cos", "besselj") for _, n in e.walk())


def _number(e: Expr, env: Env) -> Number:
    v = mp_value(e, env)
    if v is None:
        raise UnsupportedError("an end without a value")
    return v


def _near(a: Number, b: Number) -> bool:
    if mpmath.isinf(a) or mpmath.isinf(b):
        return bool(a == b)
    return bool(abs(a - b) < NEAR)


def _text(v: Number) -> str:
    return str(mpmath.nstr(v, 5))


def same(u: Number, v: Number, where: str) -> None:
    if abs(u - v) > CLOSE * max(1, abs(u)):
        raise DiffersError(f"another value at {where}: {mpmath.nstr(u, 8)}, {mpmath.nstr(v, 8)}")


__all__ = [
    "Checker",
    "DiffersError",
    "NoTransformError",
    "Reader",
    "convolved",
    "drawn",
    "spots",
    "with_product",
]
