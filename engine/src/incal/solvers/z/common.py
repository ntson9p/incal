r"""Shared parts of the solver for Z transforms: the problem, steps, sequences.

A sequence is written ``x[n]``. The transform is one-sided,

.. math:: X(z) = \sum_{n=0}^\infty x[n]z^{-n},

or, when the problem has values for ``n < 0`` or a region that says so, two-sided. A
two-sided problem is taken apart into a part for ``n \ge 0`` and one for ``n < 0``. The first
one is found with the same rules as a one-sided transform; only its functions are written
with ``u[n]``.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass, field, replace
from typing import Final

from incal.core.steps import Level, Param, Step
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Expr,
    Frac,
    Int,
    Meta,
    Mul,
    Neg,
    Pow,
    Sym,
    Transform,
)
from incal.ir.normal import rational_value
from incal.ir.sequences import CALL
from incal.ir.subst import substitute
from incal.ir.transforms import BRACKETS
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
    power,
    product,
    quotient,
    root,
    split_constant,
    tidy,
    total,
)
from incal.solvers.laplace.common import Work as LaplaceWork
from incal.solvers.odes.common import neat

I: Final = Const(ConstKind.I)  # noqa: E741 - its usual name
TWO: Final[Expr] = Int(2)
FORWARD: Final = "z_transform"
INVERSE: Final = "inverse_z_transform"
MAX_DEPTH: Final = 12


class ZError(LaplaceError):
    """There is no answer, or none that is known: ``key`` is the message."""


@dataclass
class Work(LaplaceWork):
    """One problem: ``t`` is the variable ``n`` of the sequence and ``s`` is ``z``."""

    two_sided: bool = False
    given: Mapping[tuple[str, int], Expr] = field(default_factory=dict)
    """Values that the problem gives: ``y[0] = 1``"""
    circles: tuple[tuple[Expr, str], ...] = ()
    """The circles of a given region: ``(r_1, "low")`` and ``(r_2, "high")``"""
    causal: bool = False
    """A sequence without a formula was taken as 0 for ``n < 0``."""
    earlier: frozenset[str] = frozenset()
    """Sequences with values before 0: ``y[-1]`` stays in the transform of ``y[n-1]``."""
    seen: dict[Expr, Found] = field(default_factory=dict)
    """Inverse transforms that were found before, for the same function with a delay"""
    written: tuple[str, ...] = (CALL, BRACKETS)
    """How the elements of sequences are written: ``x[n]``, ``x(n)`` or ``x_n``"""

    @property
    def n(self) -> Sym:
        return self.t

    @property
    def z(self) -> Sym:
        return self.s

    def goal(self, f: Expr) -> Transform:
        """``\\mathcal{Z}\\{f[n]\\}``; with ``u[n]`` in a two-sided problem"""
        if self.two_sided and not has_ends(f, self.t):
            f = product(f, self.switch(self.t)) if f != ONE else self.switch(self.t)
        return Transform(FORWARD, f, self.t, self.s)

    def back(self, f: Expr) -> Transform:
        return Transform(INVERSE, f, self.s, self.t)

    def switch(self, u: Expr) -> Expr:
        """``u[n - 2]`` in the notation of the problem"""
        return Apply("step", (u,), Meta(hints=(*self.style, BRACKETS)))

    def pulse(self, u: Expr) -> Expr:
        """``\\delta[n - 2]``"""
        return Apply("impulse", (u,), Meta(hints=(BRACKETS,)))

    def call(self, name: str, u: Expr) -> Apply:
        """``x[n - 2]``"""
        return Apply(name, (u,), Meta(hints=self.written))


def has_ends(f: Expr, n: Sym) -> bool:
    """A step or an impulse says where the sequence begins."""
    return any(
        isinstance(x, Apply) and x.fn in ("step", "impulse") and depends(x, n) for _, x in f.walk()
    )


# -- steps ---------------------------------------------------------------------------------
def is_row(x: Found) -> bool:
    """Read from the table in one step"""
    return x.is_one_step and all(s.rule_id.startswith(("z.table", "z.name")) for s in x.steps)


def step(
    rule: str,
    before: Expr,
    after: Expr,
    params: Mapping[str, Param] | None = None,
    children: Iterable[Step] = (),
    *,
    level: Level = Level.MAJOR,
) -> Step:
    """The step ``z.<rule>`` with the message ``z-<rule>``."""
    return fact(
        f"z.{rule}", f"z-{rule}", before, after, params, children=tuple(children), level=level
    )


def one_step(
    w: Work, f: Expr, value: Expr, rule: str, params: Mapping[str, Param] | None = None
) -> Found:
    goal = w.goal(f)
    return Found(goal, value, (step(rule, goal, value, params),))


def rewritten(
    w: Work,
    f: Expr,
    new: Expr,
    key: str,
    params: Mapping[str, Param],
    *,
    solve: Callable[[Expr], Found],
) -> Found:
    """``f`` in another form, and then its transform"""
    inner = solve(new)
    goal = w.goal(f)
    if goal == inner.start:
        return inner
    first = step(key, goal, inner.start, {"f": new, "n": w.t, **params})
    return Found(goal, inner.value, (first, *inner.steps))


# -- factors --------------------------------------------------------------------------------
def factors(e: Expr) -> list[tuple[Expr, bool]]:
    """The factors above and below the line; a minus sign is the factor -1."""
    if isinstance(e, Neg):
        return [(Int(-1), False), *factors(e.arg)]
    if isinstance(e, Mul):
        return [y for x in e.factors for y in factors(x)]
    if isinstance(e, Frac):
        return [*factors(e.num), *((x, not b) for x, b in factors(e.den))]
    return [] if e == ONE else [(e, False)]


def power_in(x: Expr, z: Sym) -> int:
    """``k`` for ``z^k``, 0 for everything else"""
    if x == z:
        return 1
    k = rational_value(x.exp) if isinstance(x, Pow) and x.base == z else None
    return int(k) if k is not None and k.denominator == 1 else 0


def at(e: Expr, x: Sym, value: Expr) -> Expr:
    return tidy(substitute(e, {x: value}))


def at_place(e: Expr, n: Sym, u: Expr) -> Expr:
    """``g[n-2]``"""

    def tidied(x: Expr) -> Expr:
        children = x.children()
        new = tuple(tidied(c) for c in children)
        x = x if new == children else x.rebuild(new)
        return neat(x) if isinstance(x, Add) and _is_line(x) else x

    return tidied(substitute(e, {n: u}))


def _is_line(e: Add) -> bool:
    return all(isinstance(t, (Sym, Int, Neg, Mul, Frac, Add)) for t in e.terms)


__all__ = [
    "FORWARD",
    "INF",
    "INVERSE",
    "MAX_DEPTH",
    "ONE",
    "PI",
    "TWO",
    "ZERO",
    "E",
    "Found",
    "I",
    "Work",
    "ZError",
    "at",
    "at_place",
    "depends",
    "factors",
    "has_ends",
    "is_row",
    "less",
    "minus",
    "one_step",
    "power",
    "power_in",
    "product",
    "quotient",
    "replace",
    "rewritten",
    "root",
    "split_constant",
    "step",
    "tidy",
    "total",
]
