r"""The check of an answer of an integral equation (ADR-0021 §7).

``y(t) = t + \int_0^t y(\tau)\sin(t - \tau)\,d\tau``: the formula of ``y`` is put in, and the
integrals are computed by quadrature at random places between the places 0, a, b, … where
something changes. Both sides must agree to 25 digits. Impulses in ``y`` or in the equation
have to cancel: ``c\,\delta(t - a)`` in ``y`` puts ``c`` times the kernel in the place of the
integral. Derivatives and starting values are checked as in :mod:`incal.verify.ode_pieces`.

A linear equation of this kind has exactly one solution (Volterra, Titchmarsh). The check does
not use transforms."""

from __future__ import annotations

from collections.abc import Iterator, Mapping
from dataclasses import dataclass
from itertools import pairwise
from typing import Final

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.build import add, mul, num, sub
from incal.ir.nodes import Add, Apply, Expr, Int, Integral, Piecewise, Pow, Root, Sym
from incal.ir.subst import substitute
from incal.verify.check import equivalent
from incal.verify.evaluate import mp_value
from incal.verify.intervals import UnsupportedError, derivative
from incal.verify.ode_pieces import (
    DIGITS,
    Place,
    at_place,
    derivatives,
    given_values,
    middle_of,
    on_piece,
    places_of,
    points_for,
    weight_at,
)
from incal.verify.odes import Ode, in_letters, jet, worst

_ZERO = Int(0)
_SHOWN: Final = (VStatus.PASSED, VStatus.NUMERIC)
AGREE: Final = 25
"""Digits to which both sides agree."""
INSIDE: Final = (mpmath.mpf("0.3719"), mpmath.mpf("0.8143"))
"""Where the places are taken in each interval."""


def solves_with_areas(
    ode: Ode,
    formulas: Mapping[str, Expr],
    first: Mapping[str, tuple[Expr, ...]],
    conditions: tuple[Expr, ...] = (),
) -> Verification:
    """``formulas`` solve the integral equations ``ode`` for ``t > 0``."""
    parts = [*(e for eq in ode.equations for e in (eq.lhs, eq.rhs)), *formulas.values()]
    parts += [v for values in first.values() for v in values]
    parts += [e for g in ode.given for e in (g.at, g.value)]
    found: list[Verification] = []
    for point in points_for(ode, parts, conditions):
        put: dict[Expr, Expr] = {s: num(q) for s, q in point.items()}
        found.append(_Numbers.of(ode, formulas, first, put).check())
        if found[-1].status not in _SHOWN:
            return found[-1]
    return worst(found) if found else Verification(VStatus.UNKNOWN, "no values for the letters")


@dataclass
class _Numbers:
    """The equations and the answers without letters."""

    ode: Ode
    gaps: list[Expr]
    """``lhs - rhs``, with the names :func:`jet` for ``y^{(k)}(t)`` outside integrals."""
    areas: list[Integral]
    """The integrals, each a letter in ``gaps``."""
    answers: dict[str, Expr]
    first: dict[str, tuple[Expr, ...]]
    put: Mapping[Expr, Expr]
    places: list[Place]

    @classmethod
    def of(
        cls,
        ode: Ode,
        formulas: Mapping[str, Expr],
        first: Mapping[str, tuple[Expr, ...]],
        put: Mapping[Expr, Expr],
    ) -> _Numbers:
        whole = [substitute(sub(eq.lhs, eq.rhs), put) for eq in ode.equations]
        areas = list(
            dict.fromkeys(
                n
                for gap in whole
                for _, n in gap.walk()
                if isinstance(n, Integral) and _has_functions(n, ode)
            )
        )
        for area in areas:
            if any(isinstance(n, Piecewise) or _is_switch(n) for _, n in area.expr.walk()):
                raise UnsupportedError("a switch under an integral")
        names: dict[Expr, Expr] = {a: _area(i) for i, a in enumerate(areas)}
        gaps = [in_letters(substitute(gap, names), ode) for gap in whole]
        answers = {name: substitute(f, put) for name, f in formulas.items()}
        start = {n: tuple(substitute(v, put) for v in values) for n, values in first.items()}
        places = places_of([*gaps, *answers.values()], ode.x)
        return cls(ode, gaps, areas, answers, start, put, places)

    def check(self) -> Verification:
        found: list[Verification] = [*self._sides_agree(), *self._jumps()]
        slopes = [self._slopes(low, high) for low, high in self._intervals()]
        found += given_values(self.ode, self.places, slopes, self.put)
        bad = next((v for v in found if v.status not in _SHOWN), None)
        return bad or Verification(
            VStatus.NUMERIC,
            f"solves the equation on {len(self.places)} intervals; its integrals by quadrature",
        )

    def _intervals(self) -> list[tuple[Place, Place | None]]:
        ends: list[Place | None] = [*self.places, None]
        return [(low, high) for low, high in pairwise(ends) if low is not None]

    def _slopes(self, low: Place, high: Place | None) -> dict[str, list[Expr]]:
        t, middle = self.ode.x, middle_of(low, high)
        orders = zip(self.ode.names, self.ode.orders, strict=True)
        return {n: derivatives(on_piece(self.answers[n], t, middle), t, k) for n, k in orders}

    # -- both sides at a place ------------------------------------------------------------
    def _sides_agree(self) -> Iterator[Verification]:
        t = self.ode.x
        for low, high in self._intervals():
            slopes = self._slopes(low, high)
            jets: dict[Expr, Expr] = {
                jet(name, k): f for name, row in slopes.items() for k, f in enumerate(row)
            }
            for part in INSIDE:
                with mpmath.workdps(DIGITS):
                    width = 3 if high is None else high.value - low.value
                    at = low.value + part * width
                    env = {
                        t: at,
                        **{_area(i): self._value(a, at) for i, a in enumerate(self.areas)},
                    }
                    for gap in self.gaps:
                        yield _is_small(substitute(on_piece(gap, t, at), jets), env, at)

    def _value(self, area: Integral, at: mpmath.mpf) -> mpmath.mpf:
        """``\\\\int_0^t`` at ``t = at``, with the impulses of the answer."""
        t, v = self.ode.x, area.var
        ends = {mpmath.mpf(0), at}
        for p in self.places:
            ends |= {x for x in (p.value, at - p.value) if 0 < x < at}
        whole = mpmath.mpf(0)
        for a, b in pairwise(sorted(ends)):
            f = self._with_answers(area.expr, t, at, (a + b) / 2)
            whole += _quadrature(f, {t: at}, v, a, b)
        for n in dict.fromkeys(n for _, n in area.expr.walk() if isinstance(n, Apply)):
            if n.fn not in self.answers:
                continue
            letter = Sym("y_inside")
            front = derivative(substitute(area.expr, {n: letter}), letter)
            for p in self.places:
                weight = weight_at(self.answers[n.fn], t, p)
                if weight == _ZERO or p.value > at:
                    continue
                inside = p.value if n.args == (v,) else at - p.value
                whole += _number(weight, {}) * _number(front, {t: at, v: inside})
        return whole

    def _with_answers(self, e: Expr, t: Sym, at: mpmath.mpf, middle: mpmath.mpf) -> Expr:
        """The integrand with the formulas that hold around ``v = middle``."""
        put: dict[Expr, Expr] = {}
        for _, n in e.walk():
            if isinstance(n, Apply) and n.fn in self.answers:
                (arg,) = n.args
                where = middle if isinstance(arg, Sym) else at - middle
                put[n] = substitute(on_piece(self.answers[n.fn], t, where), {t: arg})
        return substitute(e, put)

    # -- jumps and impulses ---------------------------------------------------------------
    def _jumps(self) -> Iterator[Verification]:
        """At each place: no jump below the order ``n - 1``, and the impulses cancel."""
        t = self.ode.x
        rows = [self._slopes(low, high) for low, high in self._intervals()]
        for i, place in enumerate(self.places):
            right = at_place(rows[i], t, place.at)
            left = (
                at_place(rows[i - 1], t, place.at)
                if i
                else {n: list(self.first[n]) for n in self.ode.names}
            )
            weights: dict[str, Expr] = {}
            for name, order in zip(self.ode.names, self.ode.orders, strict=True):
                own = weight_at(self.answers[name], t, place)
                if order == 0:
                    weights[name] = own
                    continue
                yield equivalent(own, _ZERO)
                for k in range(order - 1):
                    yield equivalent(right[name][k], left[name][k])
                weights[name] = sub(right[name][order - 1], left[name][order - 1])
            for gap in self.gaps:
                parts = [weight_at(gap, t, place)]
                for name, order in zip(self.ode.names, self.ode.orders, strict=True):
                    front = derivative(on_piece(gap, t, middle_of(place, None)), jet(name, order))
                    if not front.free_of(t):
                        raise UnsupportedError("a coefficient that is not constant")
                    parts.append(mul(front, weights[name]))
                yield equivalent(add(*parts), _ZERO)


def _area(i: int) -> Sym:
    return Sym(f"area_{i}")


def _has_functions(e: Expr, ode: Ode) -> bool:
    return any(isinstance(n, Apply) and n.fn in ode.names for _, n in e.walk())


def _is_switch(e: Expr) -> bool:
    return isinstance(e, Apply) and e.fn in {"step", "impulse", "abs"}


def _is_rough(f: Expr) -> bool:
    """A root or a logarithm: the function can have no bound, or no slope, at an end."""
    return any(
        isinstance(n, Root)
        or (isinstance(n, Pow) and not isinstance(n.exp, Int) and bool(n.base.free_symbols()))
        or (isinstance(n, Apply) and n.fn == "ln")
        for _, n in f.walk()
    )


def _number(e: Expr, env: Mapping[Sym, mpmath.mpf]) -> mpmath.mpf:
    value = mp_value(e, dict(env))
    if value is None or not mpmath.isfinite(value) or mpmath.im(value) != 0:
        raise UnsupportedError("a formula without a value")
    return mpmath.re(value)


def _is_small(gap: Expr, env: Mapping[Sym, mpmath.mpf], at: mpmath.mpf) -> Verification:
    terms = gap.terms if isinstance(gap, Add) else (gap,)
    values = [_number(x, env) for x in terms]
    size = max(mpmath.mpf(1), *(abs(x) for x in values))
    if abs(mpmath.fsum(values)) <= size * mpmath.mpf(10) ** -AGREE:
        return Verification(VStatus.NUMERIC, "both sides agree")
    place = mpmath.nstr(at, 6)
    return Verification(VStatus.FAILED, f"the sides of the integral equation differ at {place}")


def _quadrature(
    f: Expr, env: Mapping[Sym, mpmath.mpf], v: Sym, a: mpmath.mpf, b: mpmath.mpf
) -> mpmath.mpf:
    # near the end of \\frac{1}{\\sqrt{t - v}} half of the digits are lost
    with mpmath.workdps(2 * DIGITS + 10 if _is_rough(f) else DIGITS + 5):
        value, error = mpmath.quad(lambda x: _number(f, {**env, v: x}), [a, b], error=True)
    if error > mpmath.mpf(10) ** -(AGREE + 5) * max(mpmath.mpf(1), abs(value)):
        raise UnsupportedError("an integral that quadrature does not find")
    return value


__all__ = ["solves_with_areas"]
