r"""Solutions on an interval (P5.11): ``(1 - x^2)y' - xy = 1`` has the solutions
``y = \frac{\arcsin x + C}{\sqrt{1 - x^2}}`` for ``-1 < x < 1``. The factor of the highest
derivative is 0 at ``x = \pm 1``, and between these places ``|1 - x^2|`` is ``1 - x^2``, which
turns an integral without a formula into one that has one."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, field, replace
from itertools import islice
from typing import Final

import mpmath

from incal.core.steps import Step
from incal.ir.nodes import And, Apply, Expr, Frac, Gt, Lt, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.integral.common import constant_coefficients
from incal.solvers.odes.characteristic import zeros_of
from incal.solvers.odes.common import (
    ZERO,
    Method,
    Question,
    Solution,
    factors_of,
    neat,
    product,
    quotient,
    total,
    turned,
)
from incal.solvers.odes.higher_form import linear_form
from incal.solvers.odes.reading import slope_of
from incal.solvers.odes.starting import places_in, sign_at
from incal.verify.evaluate import Mpc, mp_value

WAYS: Final = 3
"""Solutions of the equation on one interval that are looked at."""
PLACES: Final = 3
"""Intervals that are looked at."""
HIGHEST: Final = 4
"""The degree of the factors whose zeros are looked for."""


@dataclass
class Place:
    """Where the solutions are looked for."""

    x: Sym
    u: Expr
    """The factor of the highest derivative, ``1 - x^2``."""
    where: Expr
    """``-1 < x < 1``"""
    places: list[Mpc]
    """Some numbers there; none when there are letters in ``u``."""
    sign: int
    """The one of ``u``."""
    dropped: list[Expr] = field(default_factory=list)
    """The bars that were left out: without any, the solutions are not new."""

    def plain(self, e: Expr) -> Expr:
        """``\\ln(1 - x^2)`` for ``\\ln|1 - x^2|``"""
        put: dict[Expr, Expr] = {}
        for _, n in e.walk():
            if isinstance(n, Apply) and n.fn == "abs" and not n.free_of(self.x) and n not in put:
                sign = self._sign(n.args[0])
                if sign:
                    put[n] = n.args[0] if sign > 0 else turned(n.args[0])
        self.dropped += put
        return self._split_roots(neat(substitute(e, put))) if put else e

    def _split_roots(self, e: Expr) -> Expr:
        """``\\frac{\\sqrt{x + 1}}{\\sqrt{x - 1}}`` for ``\\sqrt{\\frac{x + 1}{x - 1}}``, and
        ``\\ln(x + 1) - \\ln(x - 1)``, where both are positive"""
        put: dict[Expr, Expr] = {}
        for _, n in e.walk():
            f = n.args[0] if isinstance(n, Apply) and n.fn == "ln" else None
            if isinstance(f, Frac) and self._sign(f.num) == self._sign(f.den) == 1:
                put[n] = total(Apply("ln", (f.num,)), turned(Apply("ln", (f.den,))))
            inner = n.radicand if isinstance(n, Root) else n.base if isinstance(n, Pow) else None
            if not isinstance(inner, Frac) or n in put or n.free_of(self.x):
                continue
            if self._sign(inner.num) == self._sign(inner.den) == 1:
                kids = n.children()[1:]
                put[n] = quotient(*(n.rebuild((f, *kids)) for f in (inner.num, inner.den)))
        return neat(substitute(e, put)) if put else e

    def _sign(self, e: Expr) -> int:
        ratio = rational_value(neat(quotient(e, self.u)))
        if ratio is not None:
            return self.sign if ratio > 0 else -self.sign
        if free_letters(e) != {self.x} or not self.places:
            return 0
        signs = {sign_at(e, self.x, v) for v in self.places}
        return signs.pop() if len(signs) == 1 else 0


def on_an_interval(q: Question, solve: Method) -> Iterator[Solution]:
    """The solutions with constants, where the factor of the highest derivative is not 0:
    around the starting place, if there is one."""
    general = replace(q, ode=replace(q.ode, given=()))
    for place in islice(_places(q), PLACES):
        here = replace(general, plain=place.plain, integrals={}, missing=[])
        for found in islice(solve(here), WAYS):
            if not place.dropped:
                return
            steps = (_said(q, place), *found.steps)
            where = (place.where, *found.conditions)
            yield replace(found, steps=steps, conditions=where)


def has_places(q: Question) -> bool:
    """There is a place at which the factor of the highest derivative is 0."""
    return next(_places(q), None) is not None


def _said(q: Question, place: Place) -> Step:
    sign = Gt(place.u, ZERO) if place.sign > 0 else Lt(place.u, ZERO)
    params = {"u": place.u, "where": place.where, "sign": sign}
    step = q.fact("place", q.ode.equations[0], place.where, params, conditions=(place.where,))
    return replace(step, bindings=(("sign", sign),))


def _front(q: Question) -> Expr | None:
    """The factor of the highest derivative."""
    if q.order > 1:
        form = linear_form(q)
        return None if form is None else form.a[-1]
    s = slope_of(q)
    if s is None or not s.n.free_of(q.y):
        return None
    if not s.n.free_of(q.x):
        return s.n
    # y' = (x^2 - y) / (x(x^2 - 1)): the factor is in the denominators
    below = [n.den for _, n in s.g.walk() if isinstance(n, Frac)]
    parts = {f: None for d in below if d.free_of(q.y) for f in factors_of(d) if f != q.x}
    return product(s.n, *parts)


def _places(q: Question) -> Iterator[Place]:
    front = _front(q)
    if front is None or front.free_of(q.x):
        return
    factors = [f for f in factors_of(front) if not f.free_of(q.x)]
    ends: dict[Expr, Mpc] = {}
    kept: list[Expr] = []
    for f in factors:
        c = constant_coefficients(f, q.x)
        if c is None or len(c) > HIGHEST + 1:
            continue
        zeros = zeros_of(c, q)
        real = [] if zeros is None else [z.a for z in zeros.items if z.is_real]
        env = {s: ONE_AND_MORE for z in real for s in free_letters(z)}
        for z in real:
            v = mp_value(z, env)
            if v is not None:
                ends[z] = mpmath.re(v)
        kept += [f] if real else []
    if not ends:
        return
    u = product(*kept)
    ordered = sorted(ends, key=lambda z: ends[z])
    for where in _wanted(q, u, ordered, [ends[z] for z in ordered]):
        yield from _place(q, u, where)


ONE_AND_MORE: Final = mpmath.mpf(17) / 11
"""The value of the letters with which the ends are put in order."""


def _wanted(q: Question, u: Expr, ends: list[Expr], values: list[Mpc]) -> Iterator[Expr]:
    """The conditions for ``x``: around the starting place, or else where ``u`` is positive
    as it is written, ``x^2 - 1 > 0``, or else to the right of the last place."""
    x = q.x
    if q.ode.given:
        at = mp_value(q.ode.given[0].at, {})
        if at is None or mpmath.im(at) or any(v == at for v in values):
            return
        k = sum(1 for v in values if v < mpmath.re(at))
        yield _between(x, ends, k)
        return
    env = {s: ONE_AND_MORE for s in free_letters(u)}
    if len(ends) == 1:
        right = sign_at(u, x, values[0] + 1, env) > 0
        yield _between(x, ends, 1 if right else 0)
        return
    if len(ends) == 2:
        if sign_at(u, x, (values[0] + values[1]) / 2, env) > 0:
            yield _between(x, ends, 1)
            return
        yield Gt(u, ZERO)
    for k in [i for i, v in enumerate(values[:-1]) if v >= 0][:1]:
        yield _between(x, ends, k + 1)
    yield _between(x, ends, len(ends))
    if len(ends) == 2:
        yield _between(x, ends, 1)


def _between(x: Sym, ends: list[Expr], k: int) -> Expr:
    """The interval after ``k`` of the ends."""
    if k == 0:
        return Lt(x, ends[0])
    if k == len(ends):
        return Gt(x, ends[-1])
    return And((Lt(ends[k - 1], x), Lt(x, ends[k])))


def _place(q: Question, u: Expr, where: Expr) -> Iterator[Place]:
    if free_letters(u) == {q.x}:
        places = places_in(q, (where,))
        signs = {sign_at(u, q.x, v) for v in places}
        if signs in ({1}, {-1}):
            yield Place(q.x, u, where, places, signs.pop())
        return
    env = {s: ONE_AND_MORE for s in free_letters(u)}
    signs = set()
    for k in range(-40, 41):
        v = mpmath.mpf(k) / 7 + mpmath.mpf(1) / 90
        if _holds(where, {**env, q.x: v}):
            signs.add(sign_at(u, q.x, v, env))
    if signs in ({1}, {-1}):
        yield Place(q.x, u, where, [], signs.pop())


def _holds(c: Expr, env: dict[Sym, Mpc]) -> bool:
    if isinstance(c, And):
        return all(_holds(i, env) for i in c.items)
    assert isinstance(c, (Lt, Gt))
    a, b = mp_value(c.lhs, env), mp_value(c.rhs, env)
    if a is None or b is None or mpmath.im(a) or mpmath.im(b):
        return False
    a, b = mpmath.re(a), mpmath.re(b)
    return bool(a < b if isinstance(c, Lt) else a > b)


__all__ = ["has_places", "on_an_interval"]
