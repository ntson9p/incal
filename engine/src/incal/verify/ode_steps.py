r"""Checks for the steps to the solution of a differential equation (P5.10).

A step says something about the solutions, and that is what is checked, not the way it
was found:

* another form of the equation (``\frac{1}{y} y' = 2x``) must give the same slope
  ``y'`` at every point;
* an equation of integrals (``\int \frac{dy}{y} = \int 2x\,dx``) is differentiated, with
  ``\frac{d}{dx} \int k(y)\,dy = k(y)\,y'``, and must again give the slope;
* an integrating factor must make the left side a derivative, or the equation exact; the
  function ``F`` of an exact equation is checked by its two derivatives;
* a substitution ``u = \psi(x, y)`` must turn solutions into solutions of the equation
  for ``u``, whose steps are then checked in the same way;
* a relation or a formula (``\ln|y| = x^2 + C``, ``y = Ce^{x^2}``) must solve the equation
  by the certificate of :mod:`incal.verify.odes`;
* the step with starting values must put them into the solution, the constant must solve
  what comes out, and the interval must be the largest one
  (:mod:`incal.verify.ode_intervals`).

The steps inside, of an integral or an equation for ``y``, have their own checks.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import dataclass, replace
from typing import Final

from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import add, mul, num
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Const,
    ConstKind,
    Derivative,
    Eq,
    Expr,
    Integral,
    Or,
    Pow,
    Sym,
    Tuple,
)
from incal.ir.subst import substitute
from incal.verify.check import SymbolicCheck, equivalent, verify_derivation
from incal.verify.intervals import UnsupportedError, derivative
from incal.verify.ode_intervals import (
    from_edge,
    largest_interval,
    needed,
    on_one_interval,
    one_side,
)
from incal.verify.odes import (
    CLOSE,
    Branch,
    Ode,
    affine_root,
    branches,
    fits,
    in_letters,
    jet,
    real_value,
    sides,
    solves,
    total_derivative,
    without_real_value,
    worst,
)
from incal.verify.real_values import undefined_at

_FINE: Final = (VStatus.PASSED, VStatus.NUMERIC)
_OTHER_FORM: Final = (AssertionError, AttributeError, KeyError, StopIteration, ValueError)


def verify_ode_steps(
    d: Derivation,
    ode: Ode,
    conditions: tuple[Expr, ...] = (),
    symbolic: SymbolicCheck | None = None,
) -> Derivation:
    """Every step of a solution verified."""
    checker = _Checker(ode, (*ode.conditions, *conditions), symbolic)
    return replace(d, steps=checker.steps(d.steps))


@dataclass
class _Checker:
    """The checks of the steps about one equation."""

    ode: Ode
    conditions: tuple[Expr, ...]
    symbolic: SymbolicCheck | None = None
    form: tuple[Expr, Expr] | None = None
    """``M`` and ``N`` of an exact equation ``M + N y' = 0``, in letters."""
    part: Expr | None = None
    """``\\int M\\,dx``, the part of ``F`` that is known first."""

    def steps(self, found: Iterable[Step]) -> tuple[Step, ...]:
        return tuple(self.guarded(s) for s in found)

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
        return equivalent(a, b, self.symbolic, self.conditions)

    def inside(self, step: Step) -> tuple[Step, ...]:
        """The steps of an integral, or of an equation for the letter ``y`` or for a constant."""
        if not step.children:
            return ()
        if step.rule_id in {"ode.inner", "ode.case"}:
            return self.within(step).steps(step.children)
        unknown = Sym(self.ode.names[0])
        if step.rule_id in {"ode.start-constant", "ode.letter-value"}:
            unknown = _symbol(_equation(step.after).lhs)
        inner = Derivation(step.children[0].before, step.children[-1].after, step.children, 0.0)
        return verify_derivation(inner, self.symbolic, unknown=unknown).steps

    # -- linear equations --------------------------------------------------------------
    def _factor_of_integration(self, step: Step) -> Verification:
        """``\\mu`` times the left side is the derivative of ``\\mu y``."""
        mu, before = _right(step.after), _equation(step.before)
        left = mul(mu, self.flat(before.lhs))
        if not {self.p, self.y}.isdisjoint(self.flat(before.rhs).free_symbols()):
            raise UnsupportedError("a right side with the function in it")
        return self.says_same(total_derivative(mul(mu, self.y), self.ode.x), left)

    # -- exact equations ---------------------------------------------------------------
    def _exact_factor(self, step: Step) -> Verification:
        """``\\mu M + \\mu N y' = 0`` is exact."""
        mu, before = self.flat(_right(step.after)), _equation(step.before)
        gap = add(self.flat(before.lhs), mul(num(-1), self.flat(before.rhs)))
        n = derivative(gap, self.p)
        m = substitute(gap, {self.p: num(0)})
        return worst(
            [
                self.says_same(gap, add(m, mul(n, self.p))),
                self.says_same(derivative(mul(mu, m), self.y), derivative(mul(mu, n), self.ode.x)),
            ]
        )

    def _exact_test(self, step: Step) -> Verification:
        """``M_y = N_x``, and the equation is ``M + N y' = 0``."""
        test = _equation(step.after)
        assert isinstance(test.lhs, Derivative)
        assert isinstance(test.rhs, Derivative)
        assert (self.flat(test.lhs.var), test.rhs.var) == (self.y, self.ode.x)
        m, n = self.flat(test.lhs.expr), self.flat(test.rhs.expr)
        self.form = (m, n)
        return worst(
            [
                self.says_same(derivative(m, self.y), derivative(n, self.ode.x)),
                self.same_slope(add(m, mul(n, self.p)), num(0)),
            ]
        )

    def _exact_integrate(self, step: Step) -> Verification:
        """``F = \\int M\\,dx + g(y)``"""
        whole = _right(step.after)
        rest, w = _open_part(whole)
        self.part = self.flat(substitute(whole, {rest: num(0)}))
        v = self.y if w == self.ode.x else self.ode.x
        return self.says_same(derivative(self.part, v), self.wanted(v))

    def _exact_compare(self, step: Step) -> Verification:
        """``\\frac{\\partial F}{\\partial y} = N``"""
        eq = _equation(step.after)
        ((prime, w),) = [
            (n, n.var) for _, n in eq.lhs.walk() if isinstance(n, Derivative) and n.order == 1
        ]
        assert self.part is not None
        letter = Sym("g#rest")
        lhs = self.flat(substitute(eq.lhs, {prime: letter}))
        v = _symbol(self.flat(w))
        return worst(
            [
                self.says_same(lhs, add(derivative(self.part, v), letter)),
                self.says_same(self.flat(eq.rhs), self.wanted(v)),
            ]
        )

    def _exact_rest(self, step: Step) -> Verification:
        """``g'(y)``"""
        eq = _equation(step.after)
        assert isinstance(eq.lhs, Derivative)
        assert self.part is not None
        v, rest = _symbol(self.flat(eq.lhs.var)), self.flat(eq.rhs)
        if not rest.free_of(self.ode.x if v == self.y else self.y):
            raise UnsupportedError("a rest with both variables in it")
        return self.says_same(add(derivative(self.part, v), rest), self.wanted(v))

    def _exact_integrate_rest(self, step: Step) -> Verification:
        """``g(y)``"""
        slope, eq = _equation(step.before), _equation(step.after)
        assert isinstance(slope.lhs, Derivative)
        assert slope.lhs.expr == eq.lhs
        v, rest = _symbol(self.flat(slope.lhs.var)), self.flat(eq.rhs)
        if not rest.free_of(self.ode.x if v == self.y else self.y):
            raise UnsupportedError("a rest with both variables in it")
        return self.says_same(derivative(rest, v), self.flat(slope.rhs))

    def _exact_function(self, step: Step) -> Verification:
        """The derivatives of ``F`` are ``M`` and ``N``."""
        f = self.flat(_right(step.after))
        return worst(
            [self.says_same(derivative(f, v), self.wanted(v)) for v in (self.ode.x, self.y)]
        )

    def wanted(self, v: Sym) -> Expr:
        """The derivative that ``F`` has to have for ``v``."""
        assert self.form is not None
        return self.form[0] if v == self.ode.x else self.form[1]

    # -- substitutions -----------------------------------------------------------------
    def _substitute(self, step: Step) -> Verification:
        """``u = \\psi(x, y)`` solves the equation after the step when ``y`` solves the one
        before: ``u' = \\psi_x + \\psi_y y'``."""
        ((_, said),) = step.bindings
        new = _equation(said)
        assert isinstance(new.lhs, Sym)
        psi = self.flat(new.rhs)
        inner = _Checker(self.ode.about(new.lhs.name, _equation(step.after)), ())
        rate = substitute(total_derivative(psi, self.ode.x), {self.p: self.slope})
        return self.says_same(substitute(inner.slope, {inner.y: psi}), rate)

    def _inner(self, step: Step) -> Verification:
        """The equation for ``u`` is solved."""
        inner = self.within(step)
        return inner.holds(step.after)

    def _clairaut_form(self, step: Step) -> Verification:
        """The equation solved for ``y``."""
        found = []
        for e in (step.before, step.after):
            eq = _equation(e)
            gap = add(self.flat(eq.lhs), mul(num(-1), self.flat(eq.rhs)))
            found.append(affine_root(gap, self.y))
        if found[0] is None or found[1] is None:
            raise UnsupportedError("an equation that is not linear in the function")
        return self.says_same(found[0], found[1])

    def _slopes(self, step: Step) -> Verification:
        """The values of ``y'`` solve the equation, and they are all that do."""
        ((lhs, rhs),) = sides(self.ode)
        gap = add(lhs, mul(num(-1), rhs))
        found = [self.flat(_right(item)) for item in _items(step.after)]
        rest = derivative(gap, self.p)
        for _ in found[1:]:
            rest = derivative(rest, self.p)
        if len(found) != 2 or self.says_same(derivative(rest, self.p), num(0)).status not in _FINE:
            raise UnsupportedError("an equation that is not of degree 2 in the derivative")
        return worst([self.says_same(substitute(gap, {self.p: g}), num(0)) for g in found])

    def _case(self, step: Step) -> Verification:
        """The answer for one of the values of ``y'``, with its own conditions."""
        return self.within(step).holds(step.after)

    def within(self, step: Step) -> _Checker:
        eq = _equation(step.before)
        if step.rule_id == "ode.case":
            where = (*self.conditions, *step.conditions_added)
            return _Checker(replace(self.ode, equations=(eq,)), where, self.symbolic)
        (name,) = {
            n.expr.fn
            for _, n in eq.walk()
            if isinstance(n, Derivative) and isinstance(n.expr, Apply)
        }
        ode = self.ode.about(name, eq)
        return _Checker(ode, self.conditions, self.symbolic)

    # -- starting values ---------------------------------------------------------------
    def start(self, step: Step) -> tuple[Expr, Expr]:
        """The place and the value of ``y(0) = 1``, given in the question."""
        said = dict(step.bindings)
        at, value = said["at"], said["value"]
        name = self.ode.names[0]
        if not any((g.name, g.at, g.value) == (name, at, value) for g in self.ode.given):
            raise UnsupportedError("a value that is not given")
        return at, value

    def _start_part(self, step: Step) -> Verification:
        """One of the listed solutions."""
        found = step.after in _items_deep(step.before)
        return Verification(VStatus.PASSED if found else VStatus.FAILED, "one of the solutions")

    _start_sign = _start_part

    def _start_put(self, step: Step) -> Verification:
        """Both sides at the starting place."""
        at, value = self.start(step)
        put: dict[Expr, Expr] = {self.ode.x: at, self.y: value}
        before, after = _equation(step.before), _equation(step.after)
        pairs = zip(before.children(), after.children(), strict=True)
        return worst(
            [equivalent(substitute(self.flat(a), put), b, self.symbolic) for a, b in pairs]
        )

    def _start_constant(self, step: Step) -> Verification:
        """The value of ``C`` solves the statement."""
        before, after = _equation(step.before), _equation(step.after)
        put: dict[Expr, Expr] = {after.lhs: after.rhs}
        a, b = (substitute(e, put) for e in before.children())
        return equivalent(a, b, self.symbolic)

    def _start_solution(self, step: Step) -> Verification:
        """A solution of the equation with the given values."""
        found = []
        for item in _items_deep(step.after):
            (branch,) = branches(self.ode, item)
            found += [self.holds(item), fits(self.ode, branch, self.symbolic)]
        return worst(found)

    _start_any = _start_solution
    _start_several = _start_solution
    _letter_put = _start_put
    _letter_value = _start_constant
    _letter_solution = _start_solution

    def _start_interval(self, step: Step) -> Verification:
        """The largest interval with the starting place in it on which the formula, its
        derivative and the equation have values."""
        branch, at, where = self.located(step)
        inside = largest_interval(needed(self.ode, branch), self.ode.x, at, where)
        return worst([self.solution(branch, (where,)), inside])

    def located(self, step: Step) -> tuple[Branch, Expr, Expr]:
        """The formula, its starting place, and where it holds."""
        at, _ = self.start(step)
        (where,) = step.conditions_added
        (branch,) = branches(self.ode, step.after)
        return branch, at, where

    def solution(self, branch: Branch, where: tuple[Expr, ...]) -> Verification:
        """It solves the equation under these conditions and has the given values."""
        solved = solves(self.ode, branch, _parts(where), self.symbolic)
        return worst([solved, fits(self.ode, branch, self.symbolic)])

    def _start_needs(self, step: Step) -> Verification:
        """The formula solves the equation where the conditions hold."""
        self.start(step)
        (branch,) = branches(self.ode, step.after)
        where = step.conditions_added
        return worst([self.solution(branch, where), on_one_interval(self.ode, branch, where)])

    def _start_bars(self, step: Step) -> Verification:
        """The same formula on the interval."""
        before, after = _equation(step.before), _equation(step.after)
        assert before.lhs == after.lhs
        return self.says_same(before.rhs, after.rhs)

    def _start_edge(self, step: Step) -> Verification:
        """The formula holds next to the starting place, where the equation has no value."""
        branch, at, where = self.located(step)
        edge = from_edge(self.ode, branch, at, where)
        return worst([self.solution(branch, (where,)), edge])

    def _start_side(self, step: Step) -> Verification:
        """The formula holds only on one side of the starting place."""
        branch, at, where = self.located(step)
        side = one_side(self.ode, branch, at, where)
        return worst([self.solution(branch, (where,)), side])

    def _start_contradiction(self, step: Step) -> Verification:
        """The statement for the second value is false."""
        a, b = _equation(step.before).children()
        v = real_value(add(a, mul(num(-1), b)), {})
        wrong = v is not None and abs(v) > CLOSE
        return Verification(VStatus.PASSED if wrong else VStatus.UNKNOWN, "a false statement")

    def _start_none(self, step: Step) -> Verification:
        """The equation is false at the starting place for every ``y'``."""
        at, value = self.start(step)
        put: dict[Expr, Expr] = {self.ode.x: at, self.y: value}
        ((lhs, rhs),) = sides(self.ode)
        a, b = substitute(lhs, put), substitute(rhs, put)
        gap = add(a, mul(num(-1), b))
        if undefined_at(gap, {}) is not None:
            return Verification(VStatus.PASSED, "the equation has no value at the starting place")
        if self.says_same(derivative(gap, self.p), num(0)).status is not VStatus.PASSED:
            raise UnsupportedError("a statement about the derivative")
        v = real_value(substitute(gap, {self.p: num(0)}), {})
        wrong = v is not None and abs(v) > CLOSE
        return Verification(VStatus.PASSED if wrong else VStatus.UNKNOWN, "a false statement")

    # -- statements --------------------------------------------------------------------
    def _says(self, step: Step) -> Verification:
        """What the step says, and what it shows on its way. A condition of the step that the
        answer does not have is checked as it stands."""
        where = _parts(step.conditions_added)
        if any(c not in self.conditions for c in where):
            own = replace(self, conditions=(*self.ode.conditions, *where))
            return own._says(step)
        return worst([self.holds(step.after), *(self.holds(e) for _, e in step.bindings)])

    def holds(self, e: Expr) -> Verification:
        """The statement is true for solutions of the equation."""
        if isinstance(e, (Or, And, Tuple)):
            return worst([self.holds(item) for item in e.children()])
        assert isinstance(e, Eq)
        if any(isinstance(n, Integral) for _, n in e.walk()):
            return self.differentiated(e)
        if any(isinstance(n, Derivative) for _, n in e.walk()):
            return self.same_slope(in_letters(e.lhs, self.ode), in_letters(e.rhs, self.ode))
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
    def slope(self) -> Expr:
        """``y'`` from the equation, in ``x`` and ``y``."""
        (eq,) = self.ode.equations
        gap = add(in_letters(eq.lhs, self.ode), mul(num(-1), in_letters(eq.rhs, self.ode)))
        found = affine_root(gap, self.p)
        if found is None:
            raise UnsupportedError("an equation that is not linear in the derivative")
        return found

    def same_slope(self, lhs: Expr, rhs: Expr) -> Verification:
        """``lhs = rhs``, in letters, gives the slope of the equation."""
        found = affine_root(add(lhs, mul(num(-1), rhs)), self.p)
        if found is None:
            raise UnsupportedError("a statement that is not linear in the derivative")
        return equivalent(found, self.slope, self.symbolic, self.conditions)

    def differentiated(self, e: Eq) -> Verification:
        """An equation of integrals holds up to a constant when the derivatives of its
        sides are the same."""
        return self.same_slope(self.rate(e.lhs), self.rate(e.rhs))

    def rate(self, e: Expr) -> Expr:
        """``\\frac{d}{dx}`` of a side with integrals in it."""
        letters: dict[Expr, Expr] = {}
        rates: list[tuple[Sym, Expr]] = []
        for _, n in e.walk():
            if not isinstance(n, Integral) or n in letters:
                continue
            if n.lower is not None:
                raise UnsupportedError("a definite integral")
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
def _parts(where: Iterable[Expr]) -> tuple[Expr, ...]:
    """The conditions one by one: ``-1 < x < 1`` is two."""
    return tuple(p for c in where for p in (c.items if isinstance(c, And) else (c,)))


def _equation(e: Expr) -> Eq:
    assert isinstance(e, Eq)
    return e


def _items(e: Expr) -> tuple[Expr, ...]:
    return e.items if isinstance(e, Or) else (e,)


def _items_deep(e: Expr) -> tuple[Eq, ...]:
    """The equations of ``y = \\pm\\sqrt{x + C}`` or ``y = 0``."""
    if isinstance(e, Or):
        return tuple(p for item in e.items for p in _items_deep(item))
    return (_equation(e),)


def _right(e: Expr) -> Expr:
    """What a letter stands for: ``x^2`` for ``\\mu = x^2``."""
    return _equation(e).rhs


def _symbol(e: Expr) -> Sym:
    assert isinstance(e, Sym)
    return e


def _open_part(e: Expr) -> tuple[Expr, Sym]:
    """``g(y)`` in ``x^2 + xy + g(y)``: the last term, and its variable."""
    last = e.terms[-1] if isinstance(e, Add) else e
    assert isinstance(last, Apply)
    ((_, w),) = enumerate(last.args)
    return last, _symbol(w)


__all__ = ["verify_ode_steps"]
