r"""The pipeline for infinite series with a letter besides the index
(ADR-0019 §5, P5.4): ``\sum_{n=1}^{\infty} \frac{x^n}{n}``.

:func:`where_it_converges` answers ``convergence``: the numbers ``x`` for which
the series converges, with its radius of convergence.
:mod:`incal.solvers.series.power` finds the steps, and
:mod:`incal.verify.power_series` checks each of them, and the answer against the
growth of the coefficients and against the series of numbers at single values
of ``x``.

:func:`for_which_exponents` does the same for a letter in an exponent
(``\sum \frac{1}{n^p}``), with :mod:`incal.solvers.series.exponents` and
:mod:`incal.verify.exponents`.

:func:`sum_as_function` answers ``auto``: the function that the series is equal
to there. The steps come from :mod:`incal.solvers.series.functions` and are
checked by :mod:`incal.verify.series_functions`. Where the function has no value
or another one, the answer leaves the number out, and the series of numbers at
that place is worked out on its own.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import dataclass, replace
from typing import Final

import mpmath

from incal.algebra.terms import expand
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Msg, Param, Step, StepKind, Verification, VStatus
from incal.ir.build import neg
from incal.ir.nodes import REALS, And, Domain, Eq, Expr, Ge, Gt, In, Le, Lt, Ne, Sum, Sym
from incal.ir.subst import substitute
from incal.solvers.integral.common import rewrite_step
from incal.solvers.series.convergence import Integrate
from incal.solvers.series.exponents import solve_exponents
from incal.solvers.series.functions import part_with_sign, solve_function
from incal.solvers.series.power import solve_region
from incal.solvers.series.terms import tidy_term
from incal.verify import series_functions
from incal.verify.check import worst_status
from incal.verify.evaluate import mp_value
from incal.verify.exponents import verify_exponents
from incal.verify.power_series import (
    claims_of,
    conditions_on_letters,
    ends_of,
    linear_in,
    main_letter,
    read_powers,
    verify_power,
    zeros_of,
)
from incal.verify.series_tests import verified_step
from incal.verify.signs import number_sign

_SHOWN: Final = (VStatus.PASSED, VStatus.NUMERIC)

Number = Callable[[Sum], Derivation | None]
"""The verified value of a series of numbers."""


def variable_of(series: Sum, letters: set[Sym]) -> Sym | None:
    """The letter for which the question is asked: the one in the base of the
    ``n``-th power, or the only one."""
    p = read_powers(series.expr, series.var)
    inside = None if p is None else main_letter(p.base)
    if inside is not None:
        return inside
    real = sorted((s for s in letters if s.domain is not Domain.INTEGER), key=lambda s: s.name)
    usual = [s for s in real if s.name in ("x", "y", "z", "w", "t")]
    found = real if len(real) == 1 else usual
    return found[0] if len(found) == 1 else None


def where_it_converges(
    series: Sum, x: Sym, ctx: Context, integrate: Integrate
) -> tuple[Derivation, Verification] | None:
    """The verified steps to the numbers ``x`` for which ``series``
    converges."""
    found = solve_region(series, x, replace(ctx, variable=x), integrate)
    if found is None:
        return None
    d = verify_power(found, x)
    status = worst_status(d.steps)
    if status not in _SHOWN:
        return None
    return d, Verification(status, "every step; the growth of the coefficients")


def for_which_exponents(
    series: Sum, p: Sym, ctx: Context, integrate: Integrate
) -> tuple[Derivation, Verification] | None:
    """The same for a letter in an exponent: ``\\sum \\frac{1}{n^p}``."""
    found = solve_exponents(series, p, replace(ctx, variable=p), integrate)
    if found is None:
        return None
    d = verify_exponents(found, p)
    status = worst_status(d.steps)
    if status not in _SHOWN:
        return None
    return d, Verification(status, "every step; the growth of the terms")


@dataclass(frozen=True)
class Function:
    """The sum of a series as a function."""

    d: Derivation
    status: Verification
    singles: tuple[tuple[Eq, Expr], ...]
    """The numbers ``x`` that the answer leaves out, with the value of the
    series there."""
    other: tuple[Expr, Expr] | None = None
    """Where another formula holds, and this formula."""


def sum_as_function(
    region: Derivation, x: Sym, ctx: Context, integrate: Integrate, number: Number
) -> Function | None:
    """The verified steps from the series to a function, on the set where it
    converges (the result of ``region``). When the formula depends on the sign
    of the base, as in ``\\cosh\\sqrt{x}`` and ``\\cos\\sqrt{-x}``, the first
    one is the answer and the other one is named next to it."""
    series = region.start
    assert isinstance(series, Sum)
    where = _where(region.result, x)
    if where is None:
        return None
    work = _Work(series, x, ctx, integrate)
    found = work.on(where, positive=True)
    parts = [] if found is None else [found]
    if found is None:
        part = part_with_sign(series, x)
        halves = [] if part is None else _halves(part, x, where)
        for i, half in enumerate(halves):
            one = work.on(half, positive=i == 0)
            if one is None:
                return None
            parts.append(one)
    if not parts:
        return None
    main = parts[0]
    steps = [_first(region, x, main.where)]
    if len(parts) == 1:
        steps += main.d.steps
    else:
        assert part is not None
        steps += [_case(p, part, positive=i == 0) for i, p in enumerate(parts)]
    singles = []
    for v in _in_order({v: None for p in parts for v in p.gone}):
        value = _at_number(series, {x: v}, number)
        if value is not None:
            singles.append((Eq(x, v), value.result))
            steps.append(_single(value, singles[-1][0]))
    status = worst_status(tuple(s for p in parts for s in p.d.steps))
    checked = "every step; proven enclosures for numbers all over the interval"
    if status is VStatus.PASSED:
        checked = "every step is proven"
    return Function(
        replace(main.d, steps=tuple(steps)),
        Verification(status, checked),
        tuple(singles),
        None if len(parts) == 1 else (parts[1].where, parts[1].d.result),
    )


@dataclass(frozen=True)
class _Part:
    """The verified steps to a formula and where it holds."""

    d: Derivation
    where: Expr
    gone: tuple[Expr, ...]


@dataclass(frozen=True)
class _Work:
    series: Sum
    x: Sym
    ctx: Context
    integrate: Integrate

    def on(self, where: Expr, *, positive: bool) -> _Part | None:
        """The formula for the numbers of the set ``where``."""
        series, x = self.series, self.x
        found = solve_function(series, x, self.ctx, self.integrate, positive=positive)
        if found is None:
            return None
        states = [s.after for s in found.steps]
        others = series_functions.other_conditions(states, x)
        others = tuple(dict.fromkeys((*conditions_on_letters(series, x), *others)))
        whole = series_functions.Domain(x, where, (), others)
        gone = series_functions.exceptions(series, states, whole)
        if gone is None:
            return None
        ends = tuple(v for v in ends_of(where, x) if v not in gone)
        ends = tuple(v for v in ends if _without_end(where, v) != where)
        done = self._checked(found, where, gone, others)
        if done is None and ends:
            return self._checked(found, where, (*gone, *ends), others)
        return done

    def _checked(
        self, found: Derivation, where: Expr, gone: tuple[Expr, ...], others: tuple[Expr, ...]
    ) -> _Part | None:
        """The steps verified on the set without the numbers ``gone``."""
        x = self.x
        inside = [v for v in gone if _without_end(where, v) == where]
        for v in gone:
            where = _without_end(where, v)
        domain = series_functions.Domain(x, where, tuple(inside), others)
        d = series_functions.verify_functions(_with_conditions(found, domain), domain)
        return _Part(d, where, gone) if worst_status(d.steps) in _SHOWN else None


def _in_order(numbers: Iterable[Expr]) -> list[Expr]:
    """From the smallest on; as they stand when a letter is in one of them."""
    found = list(numbers)
    if any(v.free_symbols() for v in found):
        return found
    return sorted(found, key=lambda v: mpmath.re(mp_value(v, {}) or 0))


def _halves(part: Expr, x: Sym, where: Expr) -> list[Expr]:
    """``x \\ge 1`` and ``x < 1`` in the set, for the part ``x - 1`` of the
    base of the powers."""
    line = linear_in(part, x)
    slope = None if line is None else number_sign(line)
    zeros = zeros_of(part, x)
    if slope is None or not zeros:
        return []
    middle = zeros[0]
    low: list[Expr] = []
    high: list[Expr] = []
    if isinstance(where, And):
        if len(where.items) != 2:
            return []
        low, high = [where.items[0]], [where.items[1]]
    elif where != In(x, REALS):
        return []
    above, below = [Le(middle, x), *high], [*low, Lt(x, middle)]
    if slope[0] < 0:
        above, below = [*low, Le(x, middle)], [Lt(middle, x), *high]
    return [_alone(s[0], x) if len(s) == 1 else And(tuple(s)) for s in (above, below)]


def _alone(s: Expr, x: Sym) -> Expr:
    """``x \\ge 0`` for ``0 \\le x``."""
    if isinstance(s, (Le, Lt)) and s.rhs == x:
        return (Ge if isinstance(s, Le) else Gt)(x, s.lhs)
    return s


def _first(region: Derivation, x: Sym, where: Expr) -> Step:
    """Where the series converges, with the steps to that."""
    return Step(
        rule_id="function.where",
        kind=StepKind.INFO,
        level=Level.MAJOR,
        title=Msg.of("function-where.title"),
        explanation=Msg.of("function-where", {"x": x}),
        before=region.start,
        after=_without_radius(region.result),
        conditions_added=() if where == In(x, REALS) else (where,),
        children=tuple(_plain(s) for s in region.steps),
        verification=region.steps[-1].verification,
    )


def _without_radius(answer: Expr) -> Expr:
    """Only the set: the radius ``\\frac{1}{|a|}`` needs ``a \\ne 0``, but
    the sum does not."""
    claims = claims_of(answer)
    if "radius" in claims and claims["radius"].free_symbols():
        return claims["converges_for"]
    return answer


def _plain(s: Step) -> Step:
    after = _without_radius(s.after)
    return s if after == s.after else replace(s, after=after, conditions_added=())


def _case(p: _Part, part: Expr, *, positive: bool) -> Step:
    """The steps for one sign of the base."""
    key = "function-case" if positive else "function-case-other"
    params: dict[str, Param] = {"case": p.where, "base": part}
    if not isinstance(part, Sym):
        key += "-base"
    params["minus"] = expand(neg(part))
    return Step(
        rule_id="function.case",
        kind=StepKind.GROUP,
        level=Level.MAJOR,
        title=Msg.of(f"{key}.title", {"case": p.where}),
        explanation=Msg.of(key, params),
        before=p.d.start,
        after=p.d.result,
        children=p.d.steps,
        verification=Verification(worst_status(p.d.steps), "every step"),
    )


def _where(answer: Expr, x: Sym) -> Expr | None:
    """The set in the answer; ``None`` for a single number."""
    claims = claims_of(answer)
    if "converges_everywhere" in claims:
        return In(x, REALS)
    claim = claims.get("converges_for")
    return None if claim is None or len(claim.items) != 1 else claim.items[0]


def _without_end(where: Expr, v: Expr) -> Expr:
    """``-1 \\le x < 1`` for ``-1 \\le x \\le 1`` and ``v = 1``."""
    if isinstance(where, And):
        return And(tuple(_without_end(i, v) for i in where.items))
    if isinstance(where, (Le, Ge)) and v in (where.lhs, where.rhs):
        return (Lt if isinstance(where, Le) else Gt)(where.lhs, where.rhs)
    return where


def _with_conditions(d: Derivation, domain: series_functions.Domain) -> Derivation:
    """The conditions ``x \\ne 0`` and ``a \\ne 0``, at the first step whose
    result needs them."""
    steps = list(d.steps)
    needed = [*(Ne(domain.x, v) for v in domain.without), *domain.conditions]
    for c in (c for c in needed if isinstance(c, Ne)):  # the others belong to the problem
        i = next(
            (i for i, s in enumerate(steps) if series_functions.needs(s.after, c)), len(steps) - 1
        )
        steps[i] = replace(steps[i], conditions_added=(*steps[i].conditions_added, c))
    return replace(d, steps=tuple(steps))


def _at_number(series: Sum, place: dict[Expr, Expr], number: Number) -> Derivation | None:
    """The value at a number, with ``1^n`` worked out first."""
    here = replace(series, expr=substitute(series.expr, place))
    short = replace(here, expr=tidy_term(here.expr))
    value = number(short)
    if value is None or short == here:
        return value or number(here)
    first = rewrite_step(
        "conv.tidy", "conv-tidy", here.expr, short.expr, {"n": series.var}, level=Level.MINOR
    )
    return replace(value, start=here, steps=(verified_step(first), *value.steps))


def _single(value: Derivation, at: Eq) -> Step:
    """The series at a number that the answer leaves out."""
    return Step(
        rule_id="function.single",
        kind=StepKind.INFO,
        level=Level.MAJOR,
        title=Msg.of("function-single.title"),
        explanation=Msg.of("function-single", {"at": at}),
        before=value.start,
        after=value.result,
        children=value.steps,
        verification=Verification(worst_status(value.steps), "every step"),
    )


__all__ = ["Function", "sum_as_function", "variable_of", "where_it_converges"]
