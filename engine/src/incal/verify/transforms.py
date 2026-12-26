r"""Checks of Laplace transforms, their inverses and their steps (ADR-0021 §4).

* ``\mathcal{L}\{f\} = F``: the transform is computed again from the integrals in
  :mod:`incal.verify.transform_terms` and compared with ``F``. For other functions
  (``\operatorname{erf}\sqrt t``) the integral ``\int_0^\infty e^{-st} f(t)\,dt`` is
  computed at several ``s``, and a bound for the growth of ``f`` shows that it exists.
* ``\mathcal{L}^{-1}\{F\} = f``: the transform of ``f`` is ``F``. Two functions with the
  same transform are equal (except at single points, Lerch's theorem), so this is the
  whole proof.
* The region ``s > a`` of the answer is the largest one for sums of known terms.
* A step holds when both sides have the same values after every transform in it is
  replaced by its value. A function without a formula, ``f(t)`` or ``y(t)``, is replaced
  by functions that satisfy what is given of it (``y(0) = 1``), and ``Y(s)`` by the
  transform of the same function.
"""

from __future__ import annotations

import random
from collections.abc import Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from math import ceil, factorial
from typing import Any, Final

import mpmath

from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import num
from incal.ir.nodes import (
    SWITCHES,
    Add,
    Apply,
    At,
    Claim,
    Const,
    ConstKind,
    Derivative,
    Eq,
    Expr,
    Frac,
    Gt,
    Int,
    Integral,
    Mul,
    Neg,
    Piecewise,
    Pow,
    Root,
    Sym,
    Transform,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.verify.check import conditions_hold, equivalent, seed_for, verify_step
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.convergence import sequence_limit
from incal.verify.evaluate import mp_value
from incal.verify.growth import OscillationError
from incal.verify.intervals import UnsupportedError as NoIntervalError
from incal.verify.intervals import derivative
from incal.verify.transform_terms import (
    Image,
    Parts,
    Reader,
    Term,
    image,
    is_zero,
    largest,
    minus,
    over,
    plus,
    raised,
    times,
    transformed,
)

DIGITS: Final = 25
"""Working precision of the integrals."""
AGREE: Final = mpmath.mpf(10) ** -11
POINTS: Final = 3
MAX_DRAWS: Final = 60
TESTS: Final = 2
"""The number of functions that stand for one without a formula."""

MAX_LOW: Final = 8
MAX_CORNERS: Final = 40
_ZERO: Final[Expr] = Int(0)
_ONE: Final[Expr] = Int(1)
_E: Final = Const(ConstKind.E)
_GOOD: Final = (VStatus.PASSED, VStatus.NUMERIC)
_ORDER: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)
_UNDECIDED: Final = (UnsupportedError, UndecidedError)

type Mpf = Any


def worst(found: Sequence[Verification]) -> Verification:
    """The weakest of several results."""
    return min(found, key=lambda v: _ORDER.index(v.status))


# -- the question and the answer -------------------------------------------------------
@dataclass(frozen=True)
class Question:
    """``\\mathcal{L}\\{f\\}`` or ``\\mathcal{L}^{-1}\\{F\\}``."""

    goal: Transform
    conditions: tuple[Expr, ...] = ()
    """What the input says of its letters."""
    period: Expr | None = None

    @property
    def letters(self) -> tuple[Sym, Sym]:
        """``t`` and ``s``"""
        at = self.goal.target
        assert isinstance(at, Sym)
        return (self.goal.var, at) if self.goal.kind == "laplace" else (at, self.goal.var)


@dataclass(frozen=True)
class Answer:
    """``F(s)`` for ``s > a``, or ``f(t)``."""

    value: Expr
    above: tuple[Expr, ...] = ()
    needs: tuple[Expr, ...] = ()
    """What the answer says of its letters."""


# -- integrals -------------------------------------------------------------------------
def convolved(area: Integral, t: Sym, conditions: tuple[Expr, ...]) -> tuple[Expr, Expr] | None:
    """``a(t)`` and ``b(t)`` for ``\\int_0^t a(v)b(t - v)\\,dv``"""
    v = area.var
    if area.lower != _ZERO or area.upper != t:
        return None
    inside = _factors(area.expr)
    left = [substitute(x, {v: t}) for x in inside if t not in free_letters(x)]
    right: list[Expr] = []
    for x in (x for x in inside if t in free_letters(x)):
        b = _without_zeros(substitute(x, {v: _ZERO}))  # b(t), for x = b(t - v)
        later = substitute(b, {t: plus(t, minus(v))})
        where = (*conditions, Gt(v, _ZERO), Gt(t, v))
        if later != x and equivalent(x, later, conditions=where).status not in _GOOD:
            return None
        right.append(b)
    return times(*left), times(*right)


def growth(f: Expr, t: Sym) -> tuple[Expr, ...]:
    """Numbers ``a`` so that ``|f(t)| \\le C e^{(a + \\varepsilon) t}`` with the largest of
    them, for all large ``t``; none: ``f`` falls faster than every exponential
    function."""
    if f.free_of(t):
        return (_ZERO,)
    if isinstance(f, Neg):
        return growth(f.arg, t)
    if isinstance(f, Add):
        return tuple(dict.fromkeys(r for x in f.terms for r in growth(x, t)))
    if isinstance(f, Mul):
        return _products([growth(x, t) for x in f.factors])
    if isinstance(f, Frac):
        return _products([growth(f.num, t), _reciprocal(f.den, t)])
    if isinstance(f, Piecewise):
        return tuple(dict.fromkeys(r for x, _ in f.pieces for r in growth(x, t)))
    if isinstance(f, Root):
        return tuple(over(r, f.index) for r in growth(f.radicand, t))
    if isinstance(f, Pow):
        return _power_growth(f, t)
    if isinstance(f, Apply):
        return _function_growth(f, t)
    if isinstance(f, Integral):  # not faster than the faster one of the two functions
        pair = convolved(f, t, ())
        if pair is not None:
            return tuple(dict.fromkeys(r for x in pair for r in growth(x, t)))
    if f == t:
        return (_ZERO,)
    raise UnsupportedError(type(f).__name__)


def _products(found: Sequence[tuple[Expr, ...]]) -> tuple[Expr, ...]:
    out: tuple[Expr, ...] = (_ZERO,)
    for rates in found:
        out = tuple(dict.fromkeys(plus(a, b) for a in out for b in rates))
    return out


def _power_growth(f: Pow, t: Sym) -> tuple[Expr, ...]:
    if f.base.free_of(t):
        log = _ONE if f.base == _E else Apply("ln", (f.base,))
        degree, front = _leading(f.exp, t)
        if degree > 1:
            q = rational_value(front)
            if q is None or q > 0:
                raise UnsupportedError("grows faster than every exponential function")
            return ()
        return (times(front, log),) if degree == 1 else (_ZERO,)
    n = rational_value(f.exp)
    if n is None:
        raise UnsupportedError("a power with a letter")
    if n < 0:
        return tuple(times(num(-n), r) for r in _reciprocal(f.base, t))
    return tuple(times(num(n), r) for r in growth(f.base, t))


def _leading(u: Expr, t: Sym) -> tuple[Fraction, Expr]:
    """The highest power of ``t`` in ``u`` and the number in front of it."""
    got = Reader(t).read(u)
    best, front = Fraction(0), _ZERO
    for x in got.terms:
        p = rational_value(x.p)
        if p is None or x.wave or x.start is not None or x.rate != _ZERO:
            raise UnsupportedError("not a polynomial")
        if p > best:
            best, front = p, x.c
        elif p == best and p > 0:
            front = plus(front, x.c)
    if got.spikes:
        raise UnsupportedError("not a polynomial")
    return best, front


def _reciprocal(d: Expr, t: Sym) -> tuple[Expr, ...]:
    """The growth of ``1/d`` for a ``d`` that does not come near 0 for large ``t``."""
    if d.free_of(t):
        return (_ZERO,)
    if isinstance(d, Root):
        return tuple(over(r, d.index) for r in _reciprocal(d.radicand, t))
    if isinstance(d, Pow) and not d.base.free_of(t):
        n = rational_value(d.exp)
        if n is not None and n > 0:
            return tuple(times(num(n), r) for r in _reciprocal(d.base, t))
    if isinstance(d, Mul):
        return _products([_reciprocal(x, t) for x in d.factors])
    got = Reader(t).read(d)
    if got.spikes or any(x.wave or x.start is not None for x in got.terms):
        raise UnsupportedError("a denominator with waves")
    if len(got.terms) == 1:
        return (minus(got.terms[0].rate),)
    if all(x.rate == _ZERO for x in got.terms) and _leading(d, t)[0] > 0:
        return (_ZERO,)
    raise UnsupportedError("a denominator of this form")


_BOUNDED: Final = frozenset(
    {"sin", "cos", "arctan", "arccot", "erf", "erfc", "tanh", "sech", "step", "Si"}
    | {"FresnelS", "FresnelC", "Ci"}
)
_SLOW: Final = frozenset({"ln", "arsinh", "abs"})


def _function_growth(f: Apply, t: Sym) -> tuple[Expr, ...]:
    if f.fn == "exp":
        return _power_growth(Pow(_E, f.args[0]), t)
    if f.fn in _BOUNDED and len(f.args) == 1:
        return (_ZERO,)
    if f.fn == "abs":
        return growth(f.args[0], t)
    if f.fn in {"sinh", "cosh", "Ei", "Shi", "Chi"}:
        degree, front = _leading(f.args[0], t)
        if degree == 1:  # Ei(at) is about e^{at}/(at) for both signs of a
            return (front,) if f.fn == "Ei" else (front, minus(front))
    if f.fn in _SLOW and growth(f.args[0], t) == (_ZERO,):
        return (_ZERO,)
    raise UnsupportedError(f"the growth of {f.fn}")


def _integral(f: Expr, t: Sym, s: Mpf, env: Mapping[Sym, Mpf], rate: Mpf) -> Mpf | None:
    """``\\int_0^\\infty e^{-st} f(t)\\,dt`` for numbers."""

    def g(x: Mpf) -> Mpf:
        value = mp_value(f, {**env, t: x})
        if value is None:
            raise ValueError("no value")
        return value * mpmath.exp(-s * x)

    try:
        cuts = sorted({mpmath.mpf(0), *_places(f, t, env)})
        end = cuts[-1] + (mpmath.mp.dps + 5) * mpmath.log(10) / (s - rate)
        at = cuts[-1]
        length = mpmath.mpf(1) / 2
        while at < end:
            at += length
            length *= mpmath.mpf(3) / 2
            cuts.append(at)
        value, error = mpmath.quad(g, cuts, error=True)
    except (ValueError, ZeroDivisionError, OverflowError, TypeError):
        return None
    if not mpmath.isfinite(value) or error > AGREE * max(1, abs(value)):
        return None
    return value


def _places(f: Expr, t: Sym, env: Mapping[Sym, Mpf]) -> Iterator[Mpf]:
    """Where a step function, an absolute value or a function in pieces changes."""
    reader = Reader(t)
    for _, n in f.walk():
        found: list[Expr] = []
        if isinstance(n, Apply) and n.fn == "abs" and _is_wave(n.args[0]):
            yield from _corners(reader, n.args[0], env)
        elif isinstance(n, Apply) and n.fn in ("step", "abs") and not n.args[0].free_of(t):
            slope, rest = reader.line(n.args[0])
            found.append(over(minus(rest), slope))
        elif isinstance(n, Piecewise):
            for _, condition in n.pieces:
                if not isinstance(condition, Claim):
                    ends = [e for i in reader.intervals(condition) for e in i]
                    found += [e for e in ends if e is not None]
        for e in found:
            value = mp_value(e, dict(env))
            if value is None:
                raise UnsupportedError("a place without a value")
            if value > 0:
                yield value


def _is_wave(e: Expr) -> bool:
    return isinstance(e, Apply) and e.fn in ("sin", "cos")


def _corners(reader: Reader, wave: Expr, env: Mapping[Sym, Mpf]) -> Iterator[Mpf]:
    """The zeros of ``\\sin(kt+b)`` for ``t > 0``, as far as they count."""
    assert isinstance(wave, Apply)
    k, b = (mp_value(x, dict(env)) for x in reader.line(wave.args[0]))
    if k is None or b is None or k == 0:
        raise UnsupportedError("a place without a value")
    first = mpmath.mpf(0) if wave.fn == "sin" else mpmath.pi / 2
    zeros = ((first + n * mpmath.pi - b) / k for n in range(-MAX_CORNERS, MAX_CORNERS))
    yield from (x for x in zeros if x > 0)


def by_integral(
    q: Question, f: Expr, value: Expr, above: Sequence[Expr], conditions: tuple[Expr, ...]
) -> Verification:
    """``\\int_0^\\infty e^{-st} f(t)\\,dt`` is ``F(s)`` at several ``s``, and it exists for
    all ``s`` above the numbers in ``above``."""
    t, s = q.letters
    if q.period is not None:
        return Verification(VStatus.UNKNOWN, "a periodic function of another kind")
    rates = growth(f, t)
    letters = [x for x in _letters(f, value, *above, *conditions) if x not in (t, s)]
    agreed = 0
    rng = random.Random(seed_for(f, value))
    with mpmath.workdps(DIGITS):
        for env in _draws(letters, conditions, rng):
            bound, own = _maximum(above, env), _maximum(rates, env)
            if own is None or bound is None:
                continue
            if own > bound + AGREE:
                return Verification(VStatus.FAILED, "the region is too large")
            lowest = max(bound, mpmath.mpf(-3))
            at = lowest + mpmath.mpf(rng.randint(6, 30)) / 10
            whole = _integral(f, t, at, env, max(own, mpmath.mpf(-3)))
            said = mp_value(value, {**env, s: at})
            if whole is None or said is None:
                continue
            if abs(whole - said) > AGREE * max(1, abs(whole)):
                return Verification(VStatus.FAILED, "the integral has another value")
            agreed += 1
            if agreed == POINTS:
                method = f"the integral has the same value at {agreed} points"
                return Verification(VStatus.NUMERIC, method)
    return Verification(VStatus.UNKNOWN, "the integral cannot be computed")


def _letters(*parts: Expr) -> list[Sym]:
    found = {x for p in parts for x in free_letters(p) if isinstance(x, Sym)}
    return sorted(found, key=lambda x: (x.name, x.domain.value))


def _draws(
    letters: Sequence[Sym], conditions: tuple[Expr, ...], rng: random.Random
) -> Iterator[dict[Sym, Mpf]]:
    """Values of the letters for which the conditions hold."""
    names = set(letters)
    said = tuple(c for c in conditions if set(_letters(c)) <= names)
    for _ in range(MAX_DRAWS):
        point = {x: Fraction(rng.randint(1, 30), rng.randint(7, 11)) for x in letters}
        if rng.random() < 0.3:
            point = {x: v if rng.random() < 0.6 else -v for x, v in point.items()}
        if not said or conditions_hold(said, point):
            yield {x: mpmath.mpf(v.numerator) / v.denominator for x, v in point.items()}


def _maximum(values: Sequence[Expr], env: Mapping[Sym, Mpf]) -> Mpf | None:
    """The largest value; ``-\\infty`` for no values."""
    found = [mp_value(v, dict(env)) for v in values]
    if any(v is None or mpmath.im(v) for v in found):
        return None
    return max((mpmath.re(v) for v in found), default=mpmath.ninf)


def same_region(
    said: Sequence[Expr], own: Sequence[Expr], conditions: tuple[Expr, ...]
) -> Verification:
    """``s > |a|`` is the same as ``s > a`` and ``s > -a``."""
    if set(said) == set(own):
        return Verification(VStatus.PASSED, "the same region")
    letters = _letters(*said, *own)
    rng = random.Random(11 + len(letters))
    seen = 0
    with mpmath.workdps(DIGITS):
        for env in _draws(letters, conditions, rng):
            a, b = _maximum(said, env), _maximum(own, env)
            if a is None or b is None:
                continue
            near = mpmath.isfinite(a - b) and abs(a - b) <= AGREE * max(1, abs(a))
            if a != b and not near:
                return Verification(VStatus.FAILED, "the region is another one")
            seen += 1
            if seen >= POINTS + len(letters):
                return Verification(VStatus.NUMERIC, f"the same region at {seen} points")
            if not letters:
                return Verification(VStatus.NUMERIC, "the same region")
    return Verification(VStatus.UNKNOWN, "the region cannot be compared")


# -- the checks of transforms ----------------------------------------------------------
def check_answer(q: Question, a: Answer) -> Verification:
    """The transform, or the function for an inverse transform, is right."""
    conditions = tuple(dict.fromkeys((*q.conditions, *a.needs)))
    try:
        if q.goal.kind == "laplace":
            return _check_forward(q, a, conditions)
        return _check_inverse(q, a, conditions)
    except _UNDECIDED as unknown:
        return Verification(VStatus.UNKNOWN, str(unknown))


def _check_forward(q: Question, a: Answer, conditions: tuple[Expr, ...]) -> Verification:
    t, s = q.letters
    f = q.goal.expr
    try:
        own = image(f, t, s, conditions, period=q.period)
    except UnsupportedError:
        return by_integral(q, f, a.value, a.above, conditions)
    return worst(
        [
            _same(own, a.value, s, conditions),
            same_region(a.above, own.above, conditions),
            _states(conditions, own.needs),
        ]
    )


def _same(
    own: Image, value: Expr, s: Sym, conditions: tuple[Expr, ...], above: Sequence[Expr] = ()
) -> Verification:
    where = tuple(Gt(s, b) for b in dict.fromkeys((*own.above, *above)))
    return equivalent(own.value, value, conditions=(*conditions, *own.needs, *where))


def _states(said: tuple[Expr, ...], needs: Iterable[Expr]) -> Verification:
    """The answer says what is assumed of letters, or something stronger."""
    from incal.verify.positive import sign_where  # noqa: PLC0415 - kept next to its use

    for c in needs:
        assert isinstance(c, Eq) or len(c.children()) == 2
        a, b = c.children()
        gap = plus(a, minus(b))
        if c in said or sign_where(gap, said) > 0:
            continue
        if any(type(d) is type(c) and is_zero(plus(gap, minus(_gap(d)))) for d in said):
            continue
        return Verification(VStatus.FAILED, "a condition on a letter is missing")
    return Verification(VStatus.PASSED, "the conditions are stated")


def _without_impulses(e: Expr, t: Sym) -> tuple[dict[Expr, Expr], Expr]:
    """The numbers in front of the impulses of a sum, and the sum without them."""
    fronts: dict[Expr, Expr] = {}
    rest: list[Expr] = []
    for x in _terms(e):
        found = [y for y in _factors(x) if isinstance(y, Apply) and y.fn == "impulse"]
        front = times(*(y for y in _factors(x) if y not in found))
        if any(isinstance(n, Apply) and n.fn == "impulse" for _, n in front.walk()):
            raise UnsupportedError("an impulse inside a function")
        if not found:
            rest.append(x)
            continue
        if len(found) > 1 or not front.free_of(t):
            raise UnsupportedError("an impulse times a function")
        fronts[found[0]] = plus(fronts.get(found[0], _ZERO), front)
    return fronts, plus(*rest)


def _gap(c: Expr) -> Expr:
    children = c.children()
    return plus(children[0], minus(children[1])) if len(children) == 2 else _ONE


def _check_inverse(q: Question, a: Answer, conditions: tuple[Expr, ...]) -> Verification:
    t, s = q.letters
    f = q.goal.expr
    try:
        own = image(a.value, t, s, conditions)
    except UnsupportedError:
        back = Question(Transform("laplace", a.value, t, s), q.conditions)
        return by_integral(back, a.value, f, growth(a.value, t), conditions)
    return worst([_same(own, f, s, conditions), _states(conditions, own.needs)])


# -- steps -----------------------------------------------------------------------------
@dataclass
class Checker:
    """Checks the steps of a solution with transforms."""

    t: Sym
    s: Sym
    conditions: tuple[Expr, ...] = ()
    names: Mapping[str, str] = field(default_factory=dict)
    """``Y``: ``y``. The names of transforms and of their functions."""
    given: Mapping[str, tuple[Expr, ...]] = field(default_factory=dict)
    """``y``: ``(y(0), y'(0))``"""
    known: Mapping[Expr, Answer] = field(default_factory=dict)
    """The values of transforms that the solution found; each of them is checked."""
    period: Expr | None = None
    periodic: Expr | None = None
    """``f(t)``: the function with this period."""
    once: Expr | None = None
    """Its values on one period."""
    _values: dict[Expr, Image] = field(default_factory=dict)
    _status: list[Verification] = field(default_factory=list)

    # the solution
    def derivation(self, d: Derivation) -> Derivation:
        return replace(d, steps=self.steps(d.steps))

    def steps(self, steps: tuple[Step, ...]) -> tuple[Step, ...]:
        return tuple(self.step(x) for x in steps)

    def step(self, x: Step) -> Step:
        if not x.rule_id.startswith("laplace."):  # a derivative, an integral
            return verify_step(x, conditions=self.conditions)
        return replace(
            x, children=self.steps(x.children), verification=self.holds(x.before, x.after)
        )

    def holds(self, a: Expr, b: Expr) -> Verification:
        """The step from ``a`` to ``b`` is right."""
        try:
            self._status = []
            found = self._holds(a, b)
        except _UNDECIDED as unknown:
            return Verification(VStatus.UNKNOWN, str(unknown))
        return worst([found, *self._status])

    def answer(self, q: Question, a: Answer) -> Verification:
        """The answer is right. A convolution with a function that has no exact transform
        here is checked part by part: an integral of an integral takes too long."""
        own = self._parts(q, a) if q.goal.kind == "laplace" and q.period is None else None
        if own is None:
            return check_answer(q, a)
        conditions = tuple(dict.fromkeys((*q.conditions, *a.needs)))
        same = _same(own, a.value, self.s, conditions)
        region = same_region(a.above, own.above, conditions)
        return worst([same, region, _states(conditions, own.needs), *self._status])

    def _parts(self, q: Question, a: Answer) -> Image | None:
        """The transform of a sum with convolutions that :func:`image` cannot read."""
        conditions = tuple(dict.fromkeys((*q.conditions, *a.needs)))
        if not any(isinstance(n, Integral) for _, n in q.goal.expr.walk()):
            return None
        try:
            image(q.goal.expr, self.t, self.s, conditions)
        except UnsupportedError:
            self._status = []
            try:
                return self._folded(q.goal)
            except _UNDECIDED:
                return None
        except UndecidedError:
            return None
        return None

    def _holds(self, a: Expr, b: Expr) -> Verification:
        if a == b:
            return Verification(VStatus.PASSED, "identical")
        if isinstance(a, Eq) and isinstance(b, Eq):
            return self._equations(a, b)
        if isinstance(a, Eq) or isinstance(b, Eq):
            raise UnsupportedError("an equation next to an expression")
        found = [self._same_value(a, b, i) for i in range(self._tests(a, b))]
        return worst(found)

    def _tests(self, *parts: Expr) -> int:
        return TESTS if any(self._unknown(p) for p in parts) else 1

    def _unknown(self, e: Expr) -> list[str]:
        """The functions without a formula in ``e``."""
        found = {n.fn for _, n in e.walk() if isinstance(n, Apply) and not n.is_known}
        if isinstance(self.periodic, Apply):
            found.discard(self.periodic.fn)
        return sorted({self.names.get(name, name) for name in found})

    # equations
    def _equations(self, a: Eq, b: Eq) -> Verification:
        in_t, in_s = self._in_time(a), self._in_time(b)
        if in_t and not in_s:  # both sides are transformed
            found = []
            for i in range(self._tests(a, b)):
                found += [
                    self._same_value(self._transform_of(x), y, i)
                    for x, y in ((a.lhs, b.lhs), (a.rhs, b.rhs))
                ]
            return worst(found)
        if in_s and not in_t:  # Y(s) = F(s), so y(t) = f(t)
            return self._same_value(a.rhs, self._transform_of(b.rhs), 0)
        if not in_t:
            left, right = self._opened(a), self._opened(b)
            assert isinstance(left, Eq) and isinstance(right, Eq)
            return equivalent(left, right, conditions=self._where())
        found = [self._same_value(x, y, 0) for x, y in ((a.lhs, b.lhs), (a.rhs, b.rhs))]
        return worst(found)

    def _in_time(self, e: Expr) -> bool:
        """``e`` is an equation for functions of ``t``."""
        return self.s not in free_letters(e)

    def _transform_of(self, f: Expr) -> Transform:
        return Transform("laplace", f, self.t, self.s)

    # values
    def _same_value(self, a: Expr, b: Expr, number: int) -> Verification:
        bodies = self._bodies(number, a, b)
        a, b = self._with_bodies(a, bodies), self._with_bodies(b, bodies)
        if self.s in free_letters(a) or self.s in free_letters(b):
            return self._compare(self._opened(a), self._opened(b))
        # functions of t: their transforms are the same
        try:
            left, right = self._lifted(a), self._lifted(b)
        except UnsupportedError:
            a, b = self._with_known(a), self._with_known(b)
            return self._same_function(a, b)
        return self._compare(left, right)

    def _same_function(self, a: Expr, b: Expr) -> Verification:
        """The values for ``t > 0``, and the same impulses. An impulse has no values."""
        where = (*self.conditions, Gt(self.t, _ZERO))
        (left, f), (right, g) = (_without_impulses(e, self.t) for e in (a, b))
        found = [equivalent(f, g, conditions=where)]
        for x in dict.fromkeys((*left, *right)):
            sides = left.get(x, _ZERO), right.get(x, _ZERO)
            found.append(equivalent(*sides, conditions=self.conditions))
        return worst(found)

    def _compare(self, a: Expr, b: Expr) -> Verification:
        found = equivalent(a, b, conditions=self._where())
        if found.status is VStatus.UNKNOWN:
            for value, other in ((a, b), (b, a)):
                if isinstance(other, Integral) and self._is_area(value, other):
                    return Verification(VStatus.PASSED, "the derivative and the limit 0")
        return found

    def _is_area(self, value: Expr, area: Integral) -> bool:
        """``V(s) = \\int_s^\\infty g(u)\\,du``: this follows from ``V' = -g``, ``V \\to 0``
        over the whole numbers, and ``g \\to 0``."""
        s, upper = self.s, area.upper
        if area.lower != s or upper != Const(ConstKind.INF) or area.var == s:
            return False
        if s in free_letters(area.expr) or free_letters(value) != {s}:
            return False
        g = substitute(area.expr, {area.var: s})
        try:
            slope = derivative(value, s)
            limits = [sequence_limit(e, s) for e in (value, g)]
        except (UnsupportedError, UndecidedError, NoIntervalError, OscillationError):
            return False
        if any(x is None or x[0] != 0 or x[1].sign() != 0 for x in limits):
            return False
        same = equivalent(slope, minus(g), conditions=self._where())
        return same.status in {VStatus.PASSED, VStatus.NUMERIC}

    def _where(self) -> tuple[Expr, ...]:
        """Where all the transforms exist that were computed."""
        bounds = [b for i in self._values.values() for b in i.above]
        needs = [c for i in self._values.values() for c in i.needs]
        return (*self.conditions, *needs, *(Gt(self.s, b) for b in dict.fromkeys(bounds)))

    # transforms
    def _opened(self, e: Expr) -> Expr:
        """``e`` with the value of every transform in it."""
        if isinstance(e, Transform):
            if e.kind != "laplace":
                raise UnsupportedError("an inverse transform next to a transform")
            return self._image(e)
        children = e.children()
        new = tuple(self._opened(c) for c in children)
        return e if new == children else e.rebuild(new)

    def _image(self, e: Transform) -> Expr:
        found = self._values.get(e)
        if found is None:
            period, f = None, e.expr
            if self.once is not None and f == self.periodic:
                period, f = self.period, self.once
            try:
                found = image(f, e.var, e.target, self.conditions, period=period)
            except UnsupportedError:
                found = self._folded(e) or self._found(e)
            self._values[e] = found
        return found.value

    def _folded(self, e: Transform) -> Image | None:
        """A sum with convolutions: ``\\mathcal{L}\\{\\int_0^t a(v)b(t - v)\\,dv\\}`` is
        ``A(s)B(s)``, for the kernel ``\\frac{1}{\\sqrt{t - v}}`` too."""
        f, t = e.expr, e.var
        if not any(isinstance(n, Integral) for _, n in f.walk()):
            return None
        if isinstance(f, (Neg, Add)):
            parts = [replace(e, expr=x) for x in f.children()]
            values = [self._image(x) for x in parts]
            above = largest([b for x in parts for b in self._values[x].above])
            needs = tuple(c for x in parts for c in self._values[x].needs)
            return Image(minus(values[0]) if isinstance(f, Neg) else plus(*values), above, needs)
        constant = [x for x in _factors(f) if t not in free_letters(x)]
        areas = [x for x in _factors(f) if t in free_letters(x)]
        if len(areas) != 1 or not isinstance(areas[0], Integral):
            return None
        pair = convolved(areas[0], t, self.conditions)
        if pair is None:
            return None
        (a, b), start = pair, times(*constant)
        images = [replace(e, expr=x) for x in (a, b)]
        value = times(start, *(self._image(x) for x in images))
        above = largest([b for x in images for b in self._values[x].above])
        needs = tuple(c for x in images for c in self._values[x].needs)
        return Image(value, above, needs)

    def _found(self, e: Transform) -> Image:
        """The value that the solution gives, after a check."""
        said = self.known.get(e)
        if said is None:
            raise UnsupportedError("a transform without a value")
        self._status.append(check_answer(Question(e, self.conditions, self.period), said))
        return Image(said.value, said.above, said.needs)

    def _lifted(self, e: Expr) -> Expr:
        """The transform of an expression in ``t`` with inverse transforms in it:
        ``\\mathcal{L}\\{3\\mathcal{L}^{-1}\\{F\\} + e^{t}\\mathcal{L}^{-1}\\{G\\}\\} = 3F(s) +
        G(s-1)``."""
        if isinstance(e, Neg):
            return minus(self._lifted(e.arg))
        if isinstance(e, Add):
            return plus(*(self._lifted(x) for x in e.terms))
        if not _has_inverse(e):
            return self._image(self._transform_of(e))
        if isinstance(e, Transform):
            return self._at_s(e, self.s)
        factors = _factors(e)
        inverse = [x for x in factors if _has_inverse(x)]
        if len(inverse) != 1:
            raise UnsupportedError("a product of inverse transforms")
        (one,) = inverse
        if isinstance(one, Add):
            rest = [x for x in factors if x is not one]
            return plus(*(self._lifted(times(*rest, x)) for x in one.terms))
        if not isinstance(one, Transform):
            raise UnsupportedError("an inverse transform inside a function")
        out: list[Expr] = []
        reader = Reader(self.t, self.conditions)
        rest_parts = reader.read(times(*(x for x in factors if x is not one)))
        if rest_parts.spikes:
            raise UnsupportedError("an impulse next to an inverse transform")
        for x in rest_parts.terms:
            out.append(self._moved(x, one))
        return plus(*out)

    def _at_s(self, e: Transform, s: Expr) -> Expr:
        """``F(s)`` for ``\\mathcal{L}^{-1}\\{F\\}(t)``"""
        if e.target != self.t:
            raise UnsupportedError("an inverse transform at another place")
        return self._opened(substitute(e.expr, {e.var: s}))

    def _moved(self, x: Term, e: Transform) -> Expr:
        """The transform of ``c t^n e^{at} f(t)``: ``c (-1)^n F^{(n)}(s - a)``"""
        n = rational_value(x.p)
        if x.wave or x.start is not None or n is None or n.denominator != 1 or n < 0:
            raise UnsupportedError("another factor of an inverse transform")
        f = self._at_s(e, self.s)
        for _ in range(int(n)):
            f = minus(derivative(f, self.s))
        return times(x.c, substitute(f, {self.s: plus(self.s, minus(x.rate))}))

    def _with_known(self, e: Expr) -> Expr:
        """``e`` with the functions that the solution found for inverse transforms."""
        if isinstance(e, Transform):
            said = self.known.get(e)
            if said is None or e.kind != "inverse_laplace":
                raise UnsupportedError("an inverse transform without a value")
            self._status.append(check_answer(Question(e, self.conditions), said))
            return said.value
        children = e.children()
        new = tuple(self._with_known(c) for c in children)
        return e if new == children else e.rebuild(new)

    # functions without a formula
    def _bodies(self, number: int, *parts: Expr) -> dict[str, Expr]:
        names = sorted({n for p in parts for n in self._unknown(p)})
        rng = random.Random(seed_for(parts[0], parts[-1]) + number)
        low = max((self._divided(p) for p in parts), default=0)
        first = (_ZERO,) * low  # \\frac{f(t)}{t} has a transform only for f(0) = 0
        return {name: self._body(self.given.get(name, first), rng) for name in names}

    def _divided(self, e: Expr) -> int:
        """The power of ``t`` below a function without a formula."""
        found = 0
        for _, n in e.walk():
            if isinstance(n, Frac) and self._unknown(n.num) and self.t in free_letters(n.den):
                below = n.den.exp if isinstance(n.den, Pow) else _ONE
                q = rational_value(below)
                found = max(found, ceil(q) if q is not None and q <= MAX_LOW else 0)
        return found

    def _body(self, first: tuple[Expr, ...], rng: random.Random) -> Expr:
        """A function with these first values ``f(0), f'(0), …``."""
        t = self.t
        n = len(first)
        start = [times(over(c, Int(factorial(k))), raised(t, Int(k))) for k, c in enumerate(first)]
        a, b, c, d = (Fraction(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(4))
        wave = Apply("cos", (times(num(c), t),))
        rest = plus(times(num(a), Pow(_E, times(num(-b), t))), times(num(d), wave))
        return plus(*start, times(raised(t, Int(n)), rest))

    def _with_bodies(self, e: Expr, bodies: Mapping[str, Expr]) -> Expr:
        """``e`` with a formula for every unknown function and for its transform."""
        if not bodies:
            return e
        if isinstance(e, Apply) and not e.is_known:
            (u,) = e.args
            if e.fn in self.names:
                body = bodies[self.names[e.fn]]
                whole = Transform("laplace", body, self.t, self.s)
                return substitute(self._image(whole), {self.s: self._with_bodies(u, bodies)})
            if e.fn in bodies:
                return substitute(bodies[e.fn], {self.t: self._with_bodies(u, bodies)})
        if isinstance(e, Derivative):
            f = self._with_bodies(e.expr, bodies)
            for _ in range(e.order):
                f = derivative(f, e.var)
            return f
        if isinstance(e, At):
            f = self._with_bodies(e.expr, bodies)
            return substitute(f, {e.var: self._with_bodies(e.point, bodies)})
        children = e.children()
        new = tuple(self._with_bodies(c, bodies) for c in children)
        return e if new == children else e.rebuild(new)


def _without_zeros(e: Expr) -> Expr:
    """``t`` for ``t - 0``"""
    children = e.children()
    new = tuple(_without_zeros(c) for c in children)
    if isinstance(e, Add):
        return plus(*new)
    if isinstance(e, Neg) and new[0] == _ZERO:
        return _ZERO
    return e if new == children else e.rebuild(new)


def _has_inverse(e: Expr) -> bool:
    return any(isinstance(n, Transform) and n.kind == "inverse_laplace" for _, n in e.walk())


def _terms(e: Expr) -> list[Expr]:
    if isinstance(e, Add):
        return [x for y in e.terms for x in _terms(y)]
    if isinstance(e, Neg):
        return [minus(x) for x in _terms(e.arg)]
    return [e]


def _factors(e: Expr) -> list[Expr]:
    if isinstance(e, Mul):
        return [x for f in e.factors for x in _factors(f)]
    if isinstance(e, Neg):
        return [Int(-1), *_factors(e.arg)]
    if isinstance(e, Frac):
        return [*_factors(e.num), Pow(e.den, Int(-1))]
    return [e]


def has_switch(e: Expr) -> bool:
    """A step function, an impulse or a function in pieces."""
    return any(
        isinstance(n, Piecewise) or (isinstance(n, Apply) and n.fn in SWITCHES) for _, n in e.walk()
    )


__all__ = [
    "Answer",
    "Checker",
    "Integral",
    "Parts",
    "Question",
    "by_integral",
    "check_answer",
    "convolved",
    "growth",
    "has_switch",
    "same_region",
    "transformed",
    "worst",
]
