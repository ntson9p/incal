r"""What every check of a step to the solution of a differential equation needs: the
steps one by one, statements about the solutions, and forms of the equation.

An equation of order ``n`` is compared by its highest derivative: two forms say the same
when they give the same ``y^{(n)}`` for all ``x, y, y', …``. A statement with a lower
derivative only, ``y' = x^2 + C_1`` for ``y'' = 2x``, is differentiated until it gives
``y^{(n)}``."""

from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import dataclass, replace
from functools import cached_property
from typing import Final

from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import add, mul, sub
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Const,
    ConstKind,
    Derivative,
    Eq,
    Expr,
    Gt,
    Int,
    Integral,
    Lt,
    Or,
    Pow,
    Sym,
    Tuple,
)
from incal.ir.subst import free_letters, substitute
from incal.verify.check import SymbolicCheck, equivalent, verify_derivation
from incal.verify.intervals import UnsupportedError, derivative
from incal.verify.ode_parametric import points_of, solves_with_slope
from incal.verify.odes import (
    Ode,
    affine_root,
    agreement,
    branches,
    in_letters,
    jet,
    sides,
    solves,
    total_derivative,
    without_real_value,
    worst,
)
from incal.verify.open_integrals import as_letters
from incal.verify.positive import sign_where

FINE: Final = (VStatus.PASSED, VStatus.NUMERIC)
INNER: Final = ("ode.inner", "ode.case", "ode.again")
"""Steps with the solution of another equation inside."""
_OTHER_FORM: Final = (AssertionError, AttributeError, KeyError, StopIteration, ValueError)


@dataclass
class Checker:
    """The checks of the steps about one equation. A rule ``ode.some-rule`` is checked by
    ``_some_rule``, or else by what the step says."""

    ode: Ode
    conditions: tuple[Expr, ...]
    symbolic: SymbolicCheck | None = None

    def steps(self, found: Iterable[Step]) -> tuple[Step, ...]:
        return tuple(self.guarded(s) for s in found)

    def one_after_the_other(self, found: Iterable[Step]) -> tuple[Step, ...]:
        """The steps to a solution inside of a step. A condition on a constant, ``x < -C`` from
        ``\\sqrt{2 - y^2} = -(x + C)``, stays in force for the steps that lead to something with
        ``C`` in it. Where the solution with the starting value holds says nothing about these."""
        known = {self.ode.x, *self.ode.letters}
        out: list[Step] = []
        stay: tuple[Expr, ...] = ()
        for s in found:
            more = tuple(c for c in stay if free_letters(c) - known <= free_letters(s.after))
            own = replace(self, conditions=(*self.ode.conditions, *more)) if more else self
            out.append(own.guarded(s))
            if s.rule_id != "ode.case":  # x > -C is for this case only
                new = conditions_of(s.conditions_added)
                stay += tuple(c for c in new if free_letters(c) - known)
        return tuple(out)

    def guarded(self, step: Step) -> Step:
        try:
            return self.verified(step)
        except UnsupportedError as unknown:
            reason = str(unknown)
        except _OTHER_FORM:
            reason = "a step of another form"
        return step.with_verification(Verification(VStatus.UNKNOWN, reason))

    def verified(self, step: Step) -> Step:
        name = step.rule_id.removeprefix("ode.").replace("-", "_")
        check: Callable[[Step], Verification] = getattr(self, f"_{name}", self._says)
        found = without_real_value(step.after) or check(step)
        inner = self.inside(step)
        return replace(step, children=inner, verification=found)

    def says_same(self, a: Expr, b: Expr) -> Verification:
        a, b, *where = as_letters((a, b, *self.conditions, *self.signs), self.ode.x)
        return equivalent(a, b, self.symbolic, tuple(where))

    @cached_property
    def signs(self) -> tuple[Expr, ...]:
        """``b > 0`` for ``b > a`` and ``a > 0``: a statement may have ``b`` in it alone."""
        found = {s: sign_where(s, self.ode.conditions) for s in self.ode.letters}
        new = (Gt(s, Int(0)) if k > 0 else Lt(s, Int(0)) for s, k in found.items() if k)
        return tuple(c for c in new if c not in self.ode.conditions)

    def inside(self, step: Step) -> tuple[Step, ...]:
        """The steps of an integral, or of an equation for the letter ``y`` or for a constant."""
        if not step.children:
            return ()
        if step.rule_id in INNER:
            return self.within(step).one_after_the_other(step.children)
        unknown = Sym(self.ode.names[0])
        if step.rule_id in {"ode.start-constant", "ode.letter-value"}:
            unknown = symbol(equation(step.after).lhs)
        inner = Derivation(step.children[0].before, step.children[-1].after, step.children, 0.0)
        where = self.on_letters()
        return verify_derivation(inner, self.symbolic, unknown=unknown, given=where).steps

    def on_letters(self) -> tuple[Expr, ...]:
        """The conditions on the letters of the equation, ``k > 0``."""
        known = {*self.ode.letters}
        return tuple(c for c in self.conditions if known and free_letters(c) <= known)

    def within(self, step: Step) -> Checker:
        """The checks of the steps about another equation."""
        raise UnsupportedError(f"no equation inside {step.rule_id}")

    # -- statements --------------------------------------------------------------------
    def _says(self, step: Step) -> Verification:
        """What the step says, and what it shows on its way. A condition of the step that the
        answer does not have is checked as it stands."""
        where = conditions_of(step.conditions_added)
        if any(c not in self.conditions for c in where):
            own = replace(self, conditions=(*self.ode.conditions, *where))
            return own._says(step)
        return worst([self.holds(step.after), *(self.holds(e) for _, e in step.bindings)])

    def holds(self, e: Expr) -> Verification:
        """The statement is true for solutions of the equation."""
        if isinstance(e, And) and points_of(self.ode, e):
            return solves_with_slope(self.ode, e, self.conditions, self.symbolic)[1]
        if isinstance(e, (Or, And, Tuple)):
            return worst([self.holds(item) for item in e.children()])
        assert isinstance(e, Eq)
        if any(isinstance(n, Integral) and n.lower is None for _, n in e.walk()):
            return self.differentiated(e)
        if any(isinstance(n, Derivative) for _, n in e.walk()):
            return self.other_form(in_letters(e.lhs, self.ode), in_letters(e.rhs, self.ode))
        (branch,) = branches(self.ode, self.freed(e))
        return solves(self.ode, branch, self.conditions, self.symbolic)

    def freed(self, e: Eq) -> Expr:
        """``|y| = C e^{x^2}`` for ``|y| = e^C e^{x^2}``: when this holds for every
        ``C``, the other one does too. Not for ``y = Cx + e^C``, with ``C`` elsewhere."""
        known = {self.ode.x, *self.ode.letters}
        put: dict[Expr, Expr] = {
            n: n.exp
            for _, n in e.walk()
            if isinstance(n, Pow)
            and n.base == Const(ConstKind.E)
            and isinstance(n.exp, Sym)
            and n.exp not in known
        }
        mark = Sym("e#power")
        alone = substitute(e, dict.fromkeys(put, mark))
        return substitute(e, {n: c for n, c in put.items() if alone.free_of(c)})

    def flat(self, e: Expr) -> Expr:
        """``e`` with ``y`` and ``y'`` as letters, also where it has the letter ``y``."""
        return substitute(in_letters(e, self.ode), {Sym(self.ode.names[0]): self.y})

    @property
    def y(self) -> Sym:
        return jet(self.ode.names[0], 0)

    @property
    def p(self) -> Sym:
        return jet(self.ode.names[0], 1)

    @property
    def order(self) -> int:
        return self.ode.orders[0]

    def letter(self, k: int) -> Sym:
        """``y^{(k)}``"""
        return jet(self.ode.names[0], k)

    @property
    def gap(self) -> Expr:
        """Left side minus right side of the equation, in letters."""
        ((lhs, rhs),) = sides(self.ode)
        return sub(lhs, rhs)

    @property
    def top(self) -> Expr:
        """``y^{(n)}`` from the equation, in ``x, y, …, y^{(n-1)}``."""
        found = affine_root(self.gap, self.letter(self.order))
        if found is None:
            raise UnsupportedError("an equation that is not linear in the derivative")
        return found

    def other_form(self, lhs: Expr, rhs: Expr) -> Verification:
        """``lhs = rhs``, in letters, gives the highest derivative of the equation. With lower
        derivatives only, the statement implies the equation."""
        gap = sub(lhs, rhs)
        found = [k for k in range(1, self.order + 1) if not gap.free_of(self.letter(k))]
        if not found:
            raise UnsupportedError("a statement without a derivative")
        if found[-1] < self.order:
            return self.implies(gap, found[-1])
        own = affine_root(gap, self.letter(self.order))
        if own is None:
            raise UnsupportedError("a statement that is not linear in the derivative")
        found_same = self.says_same(own, self.top)
        if found_same.status is not VStatus.FAILED:
            return found_same
        # \\sqrt{2/y} = \\sqrt 2/\\sqrt y has the other sign for y < 0, where neither is real
        a, b, *where = as_letters((own, self.top, *self.conditions), self.ode.x)
        return worst(
            [agreement(a, b, self.ode.x, (v,), tuple(where), self.symbolic) for v in (a, b)]
        )

    def implies(self, gap: Expr, m: int) -> Verification:
        """A function with ``gap = 0``, where the highest derivative is ``y^{(m)}``, solves
        the equation."""
        fixed: dict[Expr, Expr] = {}
        own = affine_root(gap, self.letter(m))
        if own is None:  # (y')^2 = C_1 y - 1: with the C_1 that belongs to y and y'
            own, fixed = self.letter(m), self.constant_in(gap)
            lower = total_derivative(gap, self.ode.x)
            following = affine_root(lower, self.letter(m + 1))
            if following is None:
                raise UnsupportedError("a statement without the next derivative")
            put: dict[Expr, Expr] = {self.letter(m + 1): following}
            m, own = m + 1, following
        else:
            put = {self.letter(m): own}
        for k in range(m + 1, self.order + 1):
            own = substitute(total_derivative(own, self.ode.x), put)
            put[self.letter(k)] = own
        ((lhs, rhs),) = sides(self.ode)
        a, b = (substitute(substitute(e, put), fixed) for e in (lhs, rhs))
        found = self.says_same(a, b)
        if found.status is not VStatus.FAILED:
            return found
        # (1 + (y')^2)^{3/2} can have the other sign where y' has no real value
        values = [substitute(v, fixed) for v in put.values()]
        a, b, *rest = as_letters((a, b, *values, *self.conditions), self.ode.x)
        many = len(values)
        return agreement(a, b, self.ode.x, rest[:many], tuple(rest[many:]), self.symbolic)

    def constant_in(self, gap: Expr) -> dict[Expr, Expr]:
        """The constant that belongs to a place, for a statement that is linear in it."""
        known = {self.ode.x, *self.ode.letters, *(self.letter(k) for k in range(self.order + 1))}
        for c in sorted(free_letters(gap) - known, key=lambda s: s.name):
            value = affine_root(gap, c)
            if value is not None:
                return {c: value}
        return {}

    def differentiated(self, e: Eq) -> Verification:
        """An equation of integrals holds up to a constant when the derivatives of its
        sides are the same."""
        return self.other_form(self.rate(e.lhs), self.rate(e.rhs))

    def rate(self, e: Expr) -> Expr:
        """``\\frac{d}{dx}`` of a side with integrals in it."""
        letters: dict[Expr, Expr] = {}
        rates: list[tuple[Sym, Expr]] = []
        for _, n in e.walk():
            if not isinstance(n, Integral) or n in letters or n.lower is not None:
                continue
            j = Sym(f"J#int{len(letters)}")
            letters[n] = j
            y = Sym(self.ode.names[0])
            if n.var == self.ode.x:
                rates.append((j, in_letters(n.expr, self.ode)))
            elif n.var == y:
                inner = substitute(n.expr, {y: jet(self.ode.names[0], 0)})
                rates.append((j, mul(inner, self.p)))
            else:
                raise UnsupportedError("an integral in another variable")
        flat = in_letters(substitute(e, letters), self.ode)
        parts = [total_derivative(flat, self.ode.x)]
        parts += [mul(derivative(flat, j), rate) for j, rate in rates]
        return add(*parts)


# -- reading a step --------------------------------------------------------------------------------
def conditions_of(where: Iterable[Expr]) -> tuple[Expr, ...]:
    """The conditions one by one: ``-1 < x < 1`` is two."""
    return tuple(p for c in where for p in (c.items if isinstance(c, And) else (c,)))


def equation(e: Expr) -> Eq:
    assert isinstance(e, Eq)
    return e


def items(e: Expr) -> tuple[Expr, ...]:
    return e.items if isinstance(e, Or) else (e,)


def equations_of(e: Expr) -> tuple[Eq, ...]:
    """The equations of ``y = \\pm\\sqrt{x + C}`` or ``y = 0``."""
    if isinstance(e, Or):
        return tuple(p for item in e.items for p in equations_of(item))
    return (equation(e),)


def right(e: Expr) -> Expr:
    """What a letter stands for: ``x^2`` for ``\\mu = x^2``."""
    return equation(e).rhs


def symbol(e: Expr) -> Sym:
    assert isinstance(e, Sym)
    return e


def open_part(e: Expr) -> tuple[Expr, Sym]:
    """``g(y)`` in ``x^2 + xy + g(y)``: the last term, and its variable."""
    last = e.terms[-1] if isinstance(e, Add) else e
    assert isinstance(last, Apply)
    ((_, w),) = enumerate(last.args)
    return last, symbol(w)


__all__ = [
    "FINE",
    "INNER",
    "Checker",
    "conditions_of",
    "equation",
    "equations_of",
    "items",
    "open_part",
    "right",
    "symbol",
]
