r"""Linear equations of order ``n`` with constant coefficients and Cauchy-Euler equations
(P5.11): the solutions of the equation with 0 on the right side from the characteristic
equation, one solution of the whole equation, and the sum of both."""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import dataclass, replace

from incal.core.steps import Step
from incal.ir.nodes import Apply, Const, ConstKind, Eq, Expr, Int, Pow, Sym
from incal.ir.subst import substitute
from incal.solvers.odes.characteristic import (
    Zeros,
    basis_of,
    polynomial,
    root_steps,
    solutions_of,
    zeros_of,
)
from incal.solvers.odes.common import (
    ONE,
    ZERO,
    Question,
    Solution,
    minus,
    product,
    same,
    total,
)
from incal.solvers.odes.higher_form import Linear, euler_form, linear_form, with_constants
from incal.solvers.odes.undetermined import Task, undetermined
from incal.solvers.odes.variation import variation
from incal.solvers.odes.waves import World, in_front, is_plain, plus, read, times


@dataclass(frozen=True)
class Kind:
    """An equation whose solutions come from a characteristic equation."""

    form: Linear
    world: World
    c: tuple[Expr, ...]
    """The characteristic polynomial."""
    products: Expr | None = None
    """``r(r - 1) + 3r + 1`` for a Cauchy-Euler equation."""


def constant_coefficients(q: Question) -> Iterator[Solution]:
    """``y'' - 3y' + 2y = e^x``"""
    kind = with_exponentials(q)
    if kind is not None:
        yield from _solutions(kind)


def euler(q: Question) -> Iterator[Solution]:
    """``x^2 y'' + 3xy' + y = 0``"""
    kind = with_powers(q)
    if kind is not None:
        yield from _solutions(kind)


def with_exponentials(q: Question) -> Kind | None:
    """An equation with constant coefficients"""
    form = linear_form(q)
    own = None if form is None else with_constants(form)
    return None if own is None else Kind(own, World(q.x), own.a)


def with_powers(q: Question) -> Kind | None:
    """A Cauchy-Euler equation"""
    form = linear_form(q)
    own = None if form is None else euler_form(form)
    if own is None:
        return None
    r = q.names.copy().new("r s m")
    c, products = _in_logarithms(own.c, r)
    world = World(q.x, own.u, q.is_positive(own.u), slope=own.slope)
    return Kind(own.form, world, c, products)


def _in_logarithms(c: Sequence[Expr], r: Sym) -> tuple[tuple[Expr, ...], Expr]:
    """The polynomial of ``\\sum c_k r(r - 1)…(r - k + 1)``, and this sum as it stands."""
    out: list[Expr] = [ZERO] * len(c)
    falling: list[Expr] = [ONE]
    terms: list[Expr] = []
    for k, e in enumerate(c):
        for i, f in enumerate(falling):
            out[i] = plus(out[i], times(e, f))
        if e != ZERO:
            factors = [r if not j else total(r, minus(Int(j))) for j in range(k)]
            terms.append(in_front(e, product(*factors)))
        shifted = [ZERO, *falling]
        falling = [
            plus(s, times(Int(-k), f)) for s, f in zip(shifted, [*falling, ZERO], strict=True)
        ]
    return tuple(out), total(*reversed(terms))


def _solutions(kind: Kind) -> Iterator[Solution]:
    form = kind.form
    q = form.q
    zeros = zeros_of(kind.c, q)
    if zeros is None or zeros.count != form.order:
        return
    steps = list(form.steps)
    own = q.ode.names[0]
    base = own.partition("_")[0]
    right = form.g
    simple = right == ZERO or same(right, ZERO)
    h = own if simple else f"{base}_h"
    equation = form.equation_for(h, ZERO)
    if not simple:
        steps.append(split(form, equation, h, f"{base}_p"))
    r = q.names.copy().new("r s m")
    zeros, more, y_h, constants = _general_part(kind, zeros, equation, h, r)
    steps += more
    if simple:
        yield Solution((Eq(q.said(q.y), y_h),), tuple(steps), constants, zeros.conditions)
        return
    whole = replace(form, steps=())
    for value, found in particular(replace(kind, form=whole), zeros, f"{base}_p"):
        last = Eq(q.said(q.y), total(y_h, value))
        functions = [form.named(n).function(n) for n in (h, f"{base}_p")]
        said = Eq(q.said(q.y), total(*functions))
        done = q.fact("sum", said, last, {"y_h": functions[0], "y_p": functions[1]})
        yield Solution((last,), (*steps, *found, done), constants, zeros.conditions)


def split(form: Linear, equation: Eq, h: str, p: str) -> Step:
    """The solutions are ``y = y_h + y_p``."""
    q = form.q
    y_h, y_p = (form.named(n).function(n) for n in (h, p))
    said = {"y_h": y_h, "y_p": y_p, "equation": equation}
    step = q.fact("split", form.equation, equation, said)
    return replace(step, bindings=(("h", y_h), ("p", y_p)))


def _general_part(
    kind: Kind, zeros: Zeros, equation: Eq, name: str, r: Sym
) -> tuple[Zeros, tuple[Step, ...], Expr, tuple[Sym, ...]]:
    """The characteristic equation, its roots, and the solutions."""
    q, world = kind.form.q, kind.world
    function = kind.form.named(name).function(name)
    first, goal = characteristic_step(kind, equation, function, r)
    zeros, second = root_steps(q, kind.c, goal, zeros, r)
    constants = q.names.constants(kind.form.order)
    y_h = total(*(world.written(w, rising=True) for w in solutions_of(zeros, constants)))
    third = q.fact(
        "general-part",
        equation,
        Eq(function, y_h),
        {"y_h": function, "r": r, "t": world.t},
        key=solutions_key(zeros, world, y_h),
    )
    return zeros, (first, second, third), y_h, constants


def characteristic_step(kind: Kind, equation: Eq, function: Expr, r: Sym) -> tuple[Step, Eq]:
    """``y_h = e^{rx}`` in the equation with 0 on the right side"""
    q, world = kind.form.q, kind.world
    base = Const(ConstKind.E) if world.u is None else world.u
    tried = Pow(base, r if world.u is not None else product(r, q.x))
    goal = Eq(polynomial(kind.c, r), ZERO)
    params: dict[str, Expr | str | int] = {"r": r, "try": tried, "y_h": function}
    key = "characteristic"
    if kind.products is not None:
        key = "characteristic-powers"
        params["products"] = Eq(kind.products, ZERO)
    step = q.fact("characteristic", equation, goal, params, key=key)
    return replace(step, bindings=(("try", Eq(function, tried)),)), goal


def solutions_key(zeros: Zeros, world: World, found: Expr) -> str:
    """The message for the kinds of roots that there are."""
    kinds = {("real" if z.is_real else "complex", z.times > 1) for z in zeros.items}
    front = "general-part" if world.u is None else "general-part-powers"
    if kinds == {("real", False)}:
        bars = any(isinstance(n, Apply) and n.fn == "abs" for _, n in found.walk())
        return front if world.u is None or bars else f"{front}-plain"
    if kinds == {("real", True)}:
        return f"{front}-repeated"
    if kinds == {("complex", False)}:
        return f"{front}-complex"
    return f"{front}-mixed"


def particular(kind: Kind, zeros: Zeros, name: str) -> Iterator[tuple[Expr, tuple[Step, ...]]]:
    """One solution of the whole equation: with unknown numbers when the right side has the
    form for it, else by variation of parameters."""
    form, world = kind.form, kind.world
    found = with_unknown_numbers(kind, zeros, name)
    if found is not None:
        yield found
        return
    eq = form.equation_for(name, form.g)
    other = variation(form, basis_of(zeros, world), eq, name)
    if other is not None:
        yield other[0], (other[1],)


def _is_in(g: Expr, world: World) -> bool:
    """Written with ``u = 2x + 1`` alone"""
    assert world.u is not None
    return substitute(g, {world.u: ONE}).free_of(world.x)


def with_unknown_numbers(
    kind: Kind, zeros: Zeros, name: str
) -> tuple[Expr, tuple[Step, ...]] | None:
    """One solution of the form that the right side asks for"""
    form, world = kind.form, kind.world
    q = form.q
    waves = read(form.g, world)
    eq = form.equation_for(name, form.g)
    if not waves:
        return None
    first: tuple[Step, ...] = ()
    written = total(*(world.written(w) for w in waves))
    whole = eq
    if not is_plain(form.g, q.x) or (world.moved and not _is_in(form.g, world)):
        whole = form.equation_for(name, written)
        first = (q.fact("rewrite", eq, whole),)
    found = undetermined(Task(form, world, kind.c, zeros), waves, whole, name)
    return None if found is None else (found[0], (*first, found[1]))


__all__ = [
    "Kind",
    "characteristic_step",
    "constant_coefficients",
    "euler",
    "particular",
    "solutions_key",
    "split",
    "with_exponentials",
    "with_powers",
    "with_unknown_numbers",
]
