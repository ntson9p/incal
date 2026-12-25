r"""Linear equations whose characteristic equation has no simple roots (P5.13):
``y''' + y' + y = 0`` leads to ``r^3 + r + 1 = 0``, and its solutions are ``y \approx
C_1e^{-0.6823x} + e^{0.3412x}(C_2\cos 1.1615x + C_3\sin 1.1615x)``.

The roots that have a simple form stay exact. The other ones are found with many digits and
are shown with a few; the numbers from starting values too. A formula is built with a letter for
each such number, and the decimals are put in at the end, so that nothing is worked out with
rounded numbers."""

from __future__ import annotations

from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from typing import Final

import mpmath

from incal.algebra import poly
from incal.core.steps import Step
from incal.ir.build import num
from incal.ir.nodes import Approx, Dec, Eq, Expr, Gt, Lt, Or, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.odes.characteristic import Zero, Zeros, solutions_of, zeros_of
from incal.solvers.odes.common import ZERO, Question, Solution, minus, neat, total
from incal.solvers.odes.higher import (
    Kind,
    characteristic_step,
    solutions_key,
    split,
    with_exponentials,
    with_powers,
    with_unknown_numbers,
)
from incal.solvers.odes.starting_higher import given_list
from incal.solvers.odes.undetermined import listed
from incal.solvers.odes.waves import World
from incal.solvers.recurrences.exact import factors
from incal.verify.evaluate import Mpc, mp_value
from incal.verify.intervals import UnsupportedError, decimal_text, decimals_for, rounded
from incal.verify.ode_decimals import DIGITS, front_numbers, is_rounded, number_of, roots_of
from incal.verify.odes import affine_root

SIGNIFICANT: Final = 4
MORE: Final = 10
"""Digits of the longer form of the answer"""
MOST: Final = 14
"""Digits with which two different numbers must look different"""
NOTHING: Final = mpmath.mpf(10) ** -40
SIMPLE: Final = 100
"""``\\frac{1}{2}`` is written for a number from starting values that is exactly this."""


@dataclass
class Numbers:
    """The letters that stand for numbers without a simple form"""

    name: str = "#r"
    values: dict[Sym, Mpc] = field(default_factory=dict)
    known: list[Mpc] = field(default_factory=list)
    """The other numbers in exponents and angles, which must look different too."""

    def of(self, v: Mpc) -> Expr:
        """``-s`` for a negative number"""
        if abs(v) < NOTHING:
            return ZERO
        for s, w in self.values.items():
            if abs(abs(v) - w) < NOTHING:
                return s if v > 0 else minus(s)
        s = Sym(f"{self.name}{len(self.values)}")
        self.values[s] = abs(v)
        return s if v > 0 else minus(s)

    def accurate(self, e: Expr) -> Expr:
        return substitute(e, {s: number_of(v) for s, v in self.values.items()})

    def shown(self, significant: int) -> Callable[[Expr], Expr]:
        """The decimals put in, with so many digits that no two numbers look the same."""
        for digits in range(significant, MOST + 1):
            texts = [(s, _decimal(v, digits)) for s, v in self.values.items()]
            every = [*self.values.values(), *self.known]
            if all(sum(is_rounded(t, v) for v in every) == 1 for _, t in texts):
                put: dict[Expr, Expr] = dict(texts)
                return lambda e: substitute(e, put)
        raise UnsupportedError("numbers that are nearly the same")


def _decimal(v: Mpc, significant: int) -> Dec:
    q = Fraction(int(mpmath.nint(v * 10**DIGITS)), 10**DIGITS)
    places = decimals_for(q, q, significant)
    return Dec(decimal_text(rounded(q, places), places))


# -- the roots -------------------------------------------------------------------------------------
def _zeros(c: Sequence[Expr], q: Question, numbers: Numbers) -> tuple[Zeros, Zeros] | None:
    """The roots, with letters for the ones without a simple form; and only the simple ones.
    ``None`` when the polynomial has other numbers than rational ones in it."""
    known = [rational_value(e) for e in c]
    rational = [v for v in known if v is not None]
    if len(rational) < len(known):
        return None
    simple: list[Zero] = []
    other: list[Zero] = []
    for p, times in factors(poly.monic(poly.trim(rational))):
        exact = zeros_of([num(v) for v in p], q)
        if exact is not None and exact.count == poly.degree(p):
            simple += [replace(z, times=z.times * times) for z in exact.items]
            continue
        if poly.squarefree(p) != p:
            return None
        for r in sorted(roots_of(p), key=lambda r: (abs(mpmath.im(r)), mpmath.re(r))):
            a, b = mpmath.re(r), mpmath.im(r)
            if b > -NOTHING:
                other.append(Zero(numbers.of(a), numbers.of(b), times))
    for z in simple:
        numbers.known += [abs(v) for e in (z.a, z.b) if (v := mp_value(e, {}))]
    items = sorted([*simple, *other], key=lambda z: not z.is_real)
    return Zeros(tuple(items)), Zeros(tuple(simple))


def _said(zeros: Zeros, r: Sym, put: Callable[[Expr], Expr]) -> Expr:
    """``r = 1 \\text{ or } r \\approx -0.6823``"""
    out: list[Expr] = []
    for z in zeros.items:
        for v in z.values():
            shown = put(v)
            out.append(Eq(r, v) if shown == v else Approx(r, shown))
    return out[0] if len(out) == 1 else Or(tuple(out))


# -- the solutions ---------------------------------------------------------------------------------
def decimal_roots(q: Question) -> Iterator[Solution]:
    """The solutions with rounded numbers, with the given starting values"""
    if len(q.ode.names) > 1 or q.ode.letters:
        return
    names = replace(q.names.copy(), several=q.order > 1)
    general = replace(q, ode=replace(q.ode, given=()), names=names)
    for read in (with_exponentials, with_powers):
        kind = read(general)
        if kind is None:
            continue
        with mpmath.workdps(2 * DIGITS):
            try:
                yield from _solutions(q, kind)
            except UnsupportedError:
                return


def _side(q: Question, world: World) -> tuple[World, tuple[Expr, ...]]:
    """``x > 0`` for a Cauchy-Euler equation with ``y(1) = 1``: then ``|x|`` is ``x``."""
    end = None if world.u is None else affine_root(world.u, q.x)
    at = rational_value(q.ode.given[0].at) if q.ode.given else None
    zero = None if end is None else rational_value(end)
    if zero is None or at is None or at == zero:
        return world, ()
    if at > zero:
        return replace(world, positive=True), (Gt(q.x, num(zero)),)
    return world, (Lt(q.x, num(zero)),)


def _solutions(q: Question, kind: Kind) -> Iterator[Solution]:
    world, where = _side(q, kind.world)
    kind = replace(kind, world=world)
    form, numbers = kind.form, Numbers()
    own = form.q
    found = _zeros(kind.c, own, numbers)
    if found is None or not numbers.values:
        return
    zeros, simple = found
    put = numbers.shown(SIGNIFICANT)
    steps = list(form.steps)
    name = own.ode.names[0]
    base = name.partition("_")[0]
    plain = form.g == ZERO
    h, p = (name, name) if plain else (f"{base}_h", f"{base}_p")
    equation = form.equation_for(h, ZERO)
    if not plain:
        steps.append(split(form, equation, h, p))
    r = own.names.copy().new("r s m")
    function = form.named(h).function(h)
    first, goal = characteristic_step(kind, equation, function, r)
    key = "roots-about" if not simple.items else "roots-about-some"
    second = own.fact("roots-about", goal, _said(zeros, r, put), {"r": r}, key=key)
    constants = own.names.constants(form.order)
    y_h = total(*(world.written(w, rising=True) for w in solutions_of(zeros, constants)))
    said = {"y_h": function, "r": r, "t": world.t}
    key = solutions_key(zeros, world, y_h)
    third = own.fact("general-about", equation, Approx(function, put(y_h)), said, key=key)
    steps += [first, second, third]
    y = own.said(own.y)
    whole = y_h
    if not plain:
        one = with_unknown_numbers(replace(kind, form=replace(form, steps=())), simple, p)
        if one is None:
            return
        value, more = one
        whole = total(y_h, value)
        both = [form.named(n).function(n) for n in (h, p)]
        said = {"y_h": both[0], "y_p": both[1]}
        after = Approx(y, put(whole))
        steps += [*more, own.fact("sum-about", Eq(y, total(*both)), after, said, key="sum")]
    if q.ode.given:
        for last in _with_values(q, numbers, whole, constants, tuple(steps)):
            yield replace(last, conditions=where)
        return
    short = Approx(y, numbers.shown(MORE)(whole))
    yield Solution((Approx(y, put(whole)),), tuple(steps), constants, short=short)


def _with_values(
    q: Question, numbers: Numbers, whole: Expr, constants: Sequence[Sym], steps: tuple[Step, ...]
) -> Iterator[Solution]:
    """The one solution with the starting values"""
    found = front_numbers(q.ode, numbers.accurate(whole), constants)
    if found is None:
        return
    y, put = q.said(q.y), numbers.shown(SIGNIFICANT)
    own = Numbers("#c")
    chosen: dict[Expr, Expr] = {}
    for c, v in zip(constants, found, strict=True):
        simple = Fraction(int(mpmath.nint(v * 10**DIGITS)), 10**DIGITS).limit_denominator(SIMPLE)
        exact = abs(v - mpmath.mpf(simple.numerator) / simple.denominator) < NOTHING
        chosen[c] = num(simple) if exact else own.of(v)
    decimals = own.shown(SIGNIFICANT)
    named = [Eq(c, e) if decimals(e) == e else Approx(c, decimals(e)) for c, e in chosen.items()]
    formula = neat(substitute(whole, chosen))
    params: dict[str, Expr | str | int] = {"given": given_list(q)}
    before = Approx(y, put(whole))
    one = q.fact("start-constants-about", before, listed(named), params)
    last = Approx(y, decimals(put(formula)))
    two = q.fact("start-about", listed(named), last, {}, key="start-all")
    short = Approx(y, own.shown(MORE)(numbers.shown(MORE)(formula)))
    yield Solution((last,), (*steps, one, two), short=short)


__all__ = ["decimal_roots"]
