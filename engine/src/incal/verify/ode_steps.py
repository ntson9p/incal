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

from collections.abc import Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Final

import mpmath

from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import add, frac, mul, neg, num, power
from incal.ir.nodes import And, Apply, At, Derivative, Eq, Expr, Gt, Lt, Or, Sym
from incal.ir.subst import free_letters, substitute
from incal.verify.check import SymbolicCheck, conditions_hold, equivalent, seed_for
from incal.verify.intervals import UnsupportedError, derivative
from incal.verify.ode_decimal_steps import DecimalChecks
from incal.verify.ode_intervals import (
    from_edge,
    largest_around,
    on_one_interval,
    one_side,
)
from incal.verify.ode_numbers import check_values
from incal.verify.ode_parametric import turned
from incal.verify.ode_search import only_value, polynomial, real_roots, to_mp
from incal.verify.ode_step_base import (
    FINE,
    Checker,
    conditions_of,
    equation,
    equations_of,
    items,
    open_part,
    right,
    symbol,
)
from incal.verify.odes import (
    CLOSE,
    Branch,
    Given,
    Ode,
    affine_root,
    branches,
    draws,
    fits,
    in_letters,
    jet,
    not_zero,
    real_value,
    sides,
    solves,
    total_derivative,
    worst,
)
from incal.verify.positive import never_real
from incal.verify.real_values import undefined_at, undefined_part


def verify_ode_steps(
    d: Derivation,
    ode: Ode,
    conditions: tuple[Expr, ...] = (),
    symbolic: SymbolicCheck | None = None,
) -> Derivation:
    """Every step of a solution verified."""
    checker = EquationChecks(ode, (*ode.conditions, *conditions), symbolic)
    return replace(d, steps=checker.steps(d.steps))


DIGITS: Final = 50
MOST_VALUES: Final = 4
"""The highest power of the derivative."""
NEAR_ROOT: Final = mpmath.mpf("1e-6")
"""Two roots that are the same are known to fewer digits."""
SIGNS: Final = 6
"""Places at which the sign of a factor is looked at."""


def _has_values(inner: Checker, e: Expr, step: Step) -> Verification:
    """A solution found on the way has the starting values that are known for it, and holds
    where the step says: ``v = 2y^{3/2}`` with ``v(1) = 2`` for ``y > 0``."""
    if not inner.ode.given:
        return Verification(VStatus.PASSED, "no values are given")
    found = branches(inner.ode, e)
    checks = [fits(inner.ode, b, inner.symbolic) for b in found]
    where = step.conditions_added
    if where:
        (one,) = found
        checks.append(on_one_interval(inner.ode, one, where))
    return worst(checks)


def _are_all_values(
    gap: Expr, found: Sequence[Expr], p: Sym, conditions: tuple[Expr, ...]
) -> Verification:
    """At random places the real roots ``p`` of ``gap``, a polynomial in ``p``, are the values
    ``found``; or ``gap`` has only one root, as ``\\ln p - x``."""
    only = only_value(gap, p, num(0))
    if only is not None and len(found) == 1:
        return equivalent(only, found[0], None, conditions)
    with mpmath.workdps(DIGITS):
        return _roots_are(gap, found, p, conditions)


def _roots_are(
    gap: Expr, found: Sequence[Expr], p: Sym, conditions: tuple[Expr, ...]
) -> Verification:
    seen = 0
    whole = add(gap, *(mul(num(k + 2), g) for k, g in enumerate(found)))
    for point in draws(whole, num(0), seed_for(gap, p), *conditions):
        env = {s: to_mp(v) for s, v in point.items() if s != p}
        values = [real_value(gap, {**env, p: to_mp(Fraction(k))}) for k in range(MOST_VALUES + 2)]
        known = [v for v in values if v is not None]
        if len(known) < len(values) or not conditions_hold(conditions, point):
            continue
        parts = polynomial(known)
        if parts is None:
            raise UnsupportedError("an equation that is no polynomial in the derivative")
        wanted = real_roots(parts)
        said = [v for g in found if (v := real_value(g, env)) is not None]
        if not all(any(abs(r - v) < NEAR_ROOT * max(1, abs(v)) for v in said) for r in wanted):
            shown = ", ".join(f"{s.name}={v}" for s, v in point.items())
            return Verification(VStatus.FAILED, f"a value is missing at {shown}")
        seen += 1
        if seen == SIGNS:
            return Verification(VStatus.NUMERIC, f"all real values at {seen} places")
    return Verification(VStatus.UNKNOWN, f"values at {seen} places only")


@dataclass
class EquationChecks(DecimalChecks):
    """The checks of the steps about one equation."""

    exact: tuple[Expr, Expr] | None = None
    """``M`` and ``N`` of an exact equation ``M + N y' = 0``, in letters."""
    part: Expr | None = None
    """``\\int M\\,dx``, the part of ``F`` that is known first."""

    def _place(self, step: Step) -> Verification:
        """The choice of an interval is one of the conditions of the answer, and the sign of a
        factor there is as the step says."""
        chosen = conditions_of((step.after,))
        assert conditions_of(step.conditions_added) == chosen
        assert all(c in self.conditions for c in chosen)
        (_, sign), x = step.bindings[0], self.ode.x
        assert isinstance(sign, (Gt, Lt))
        assert x in free_letters(sign)
        seen = 0
        for point in draws(sign, step.after, seed_for(sign.lhs, sign.rhs), *self.conditions):
            if conditions_hold(self.conditions, point):
                if not conditions_hold((sign,), point):
                    return Verification(VStatus.FAILED, "another sign")
                seen += 1
        found = VStatus.PASSED if seen >= SIGNS else VStatus.UNKNOWN
        return Verification(found, f"the sign at {seen} places")

    def _values(self, step: Step) -> Verification:
        """``y(1) \\approx 1.5341`` for the solution with the starting values"""
        said = step.after
        return check_values(self.ode, said.items if isinstance(said, And) else (said,))

    # -- linear equations --------------------------------------------------------------
    def _factor_of_integration(self, step: Step) -> Verification:
        """``\\mu`` times the left side is the derivative of ``\\mu y``."""
        mu, before = right(step.after), equation(step.before)
        left = mul(mu, self.flat(before.lhs))
        if not {self.p, self.y}.isdisjoint(self.flat(before.rhs).free_symbols()):
            raise UnsupportedError("a right side with the function in it")
        return self.says_same(total_derivative(mul(mu, self.y), self.ode.x), left)

    # -- separable equations -----------------------------------------------------------
    def _factor(self, step: Step) -> Verification:
        """``y' = h(x) k(y)``. Where the step says that ``\\sqrt{x + 1}\\sqrt y`` is right, it has
        a value everywhere that ``y'`` has one: not for ``x > -3``."""
        found = self._says(step)
        where = conditions_of(step.conditions_added)
        if not where or found.status not in FINE:
            return found
        own, top = self.flat(right(step.after)), self.top
        said = (*self.ode.conditions, *where)
        with mpmath.workdps(DIGITS):
            for point in draws(own, top, seed_for(own, top), *said):
                env = {s: to_mp(q) for s, q in point.items()}
                if (
                    conditions_hold(said, point)
                    and real_value(top, env) is not None
                    and any(real_value(n, env) is None for _, n in own.walk())
                ):
                    return Verification(VStatus.FAILED, "the product has no value there")
        return found

    def _constant(self, step: Step) -> Verification:
        """``y = a``, a solution without ``x`` in it. One solution of a Riccati equation can be
        any function."""
        one = step.explanation is not None and step.explanation.key == "ode-riccati-one"
        if not one and any(not eq.rhs.free_of(self.ode.x) for eq in equations_of(step.after)):
            return Verification(VStatus.FAILED, "not a constant")
        return self._says(step)

    # -- exact equations ---------------------------------------------------------------
    def _exact_factor(self, step: Step) -> Verification:
        """``\\mu M + \\mu N y' = 0`` is exact."""
        mu, before = self.flat(right(step.after)), equation(step.before)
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
        test = equation(step.after)
        assert isinstance(test.lhs, Derivative)
        assert isinstance(test.rhs, Derivative)
        assert (self.flat(test.lhs.var), test.rhs.var) == (self.y, self.ode.x)
        m, n = self.flat(test.lhs.expr), self.flat(test.rhs.expr)
        self.exact = (m, n)
        return worst(
            [
                self.says_same(derivative(m, self.y), derivative(n, self.ode.x)),
                self.other_form(add(m, mul(n, self.p)), num(0)),
            ]
        )

    def _exact_integrate(self, step: Step) -> Verification:
        """``F = \\int M\\,dx + g(y)``"""
        whole = right(step.after)
        rest, w = open_part(whole)
        self.part = self.flat(substitute(whole, {rest: num(0)}))
        v = self.y if w == self.ode.x else self.ode.x
        return self.says_same(derivative(self.part, v), self.wanted(v))

    def _exact_compare(self, step: Step) -> Verification:
        """``\\frac{\\partial F}{\\partial y} = N``"""
        eq = equation(step.after)
        ((prime, w),) = [
            (n, n.var) for _, n in eq.lhs.walk() if isinstance(n, Derivative) and n.order == 1
        ]
        assert self.part is not None
        letter = Sym("g#rest")
        lhs = self.flat(substitute(eq.lhs, {prime: letter}))
        v = symbol(self.flat(w))
        return worst(
            [
                self.says_same(lhs, add(derivative(self.part, v), letter)),
                self.says_same(self.flat(eq.rhs), self.wanted(v)),
            ]
        )

    def _exact_rest(self, step: Step) -> Verification:
        """``g'(y)``"""
        eq = equation(step.after)
        assert isinstance(eq.lhs, Derivative)
        assert self.part is not None
        v, rest = symbol(self.flat(eq.lhs.var)), self.flat(eq.rhs)
        if not rest.free_of(self.ode.x if v == self.y else self.y):
            raise UnsupportedError("a rest with both variables in it")
        return self.says_same(add(derivative(self.part, v), rest), self.wanted(v))

    def _exact_integrate_rest(self, step: Step) -> Verification:
        """``g(y)``"""
        slope, eq = equation(step.before), equation(step.after)
        assert isinstance(slope.lhs, Derivative)
        assert slope.lhs.expr == eq.lhs
        v, rest = symbol(self.flat(slope.lhs.var)), self.flat(eq.rhs)
        if not rest.free_of(self.ode.x if v == self.y else self.y):
            raise UnsupportedError("a rest with both variables in it")
        return self.says_same(derivative(rest, v), self.flat(slope.rhs))

    def _exact_function(self, step: Step) -> Verification:
        """The derivatives of ``F`` are ``M`` and ``N``."""
        f = self.flat(right(step.after))
        return worst(
            [self.says_same(derivative(f, v), self.wanted(v)) for v in (self.ode.x, self.y)]
        )

    def wanted(self, v: Sym) -> Expr:
        """The derivative that ``F`` has to have for ``v``."""
        assert self.exact is not None
        return self.exact[0] if v == self.ode.x else self.exact[1]

    # -- substitutions -----------------------------------------------------------------
    def _substitute(self, step: Step) -> Verification:
        """``u = \\psi(x, y)`` solves the equation after the step when ``y`` solves the one
        before: ``u' = \\psi_x + \\psi_y y'``, and once more for an equation of order 2."""
        ((_, said),) = step.bindings
        new = equation(said)
        assert isinstance(new.lhs, Sym)
        psi = self.flat(new.rhs)
        inner = EquationChecks(self.ode.about(new.lhs.name, equation(step.after)), ())
        assert inner.order == self.order
        rows = [psi]
        for _ in range(self.order):
            rows.append(total_derivative(rows[-1], self.ode.x))
        rate = substitute(rows.pop(), {self.letter(self.order): self.top})
        put: dict[Expr, Expr] = {inner.letter(k): e for k, e in enumerate(rows)}
        return self.says_same(substitute(inner.top, put), rate)

    def _values_for(self, step: Step) -> Verification:
        """``u(0) = 1`` for ``u = \\ln y`` and ``y(0) = e``"""
        named = equation(dict(step.bindings)["u"])
        found = []
        for e in step.after.items if isinstance(step.after, And) else (step.after,):
            said = equation(e)
            left = said.lhs.expr if isinstance(said.lhs, At) else said.lhs
            order = left.order if isinstance(left, Derivative) else 0
            function = left.expr if isinstance(left, Derivative) else left
            assert isinstance(function, Apply)
            assert Sym(function.fn) == named.lhs
            at = said.lhs.point if isinstance(said.lhs, At) else function.args[0]
            (known,) = [g for g in self._carried(named) if g.order == order and g.at == at]
            found.append(self.says_same(known.value, said.rhs))
        return worst(found)

    def _carried(self, named: Eq) -> tuple[Given, ...]:
        """The given values of ``y`` as values of ``u = \\psi(x, y)``."""
        psi, out = self.flat(named.rhs), []
        for g in self.ode.given:
            there = {h.order: h.value for h in self.ode.given if h.at == g.at}
            rate = psi
            for _ in range(g.order):
                rate = total_derivative(rate, self.ode.x)
            if not all(k in there for k in range(g.order + 1)):
                raise UnsupportedError("a value of the function that is not given")
            put: dict[Expr, Expr] = {self.letter(k): v for k, v in there.items()}
            value = substitute(rate, {**put, self.ode.x: g.at})
            out.append(Given(symbol(named.lhs).name, g.order, g.at, value))
        return tuple(out)

    def _new_function(self, step: Step) -> Verification:
        """``y = m v`` solves the equation when ``v`` solves the one after the step, and the
        other way round."""
        named = equation(dict(step.bindings)["y"])
        v, eq = self._name_in(equation(step.after)), equation(step.after)
        inner = EquationChecks(self.ode.about(v, eq), ())
        (function,) = {n for _, n in named.rhs.walk() if isinstance(n, Apply) and n.fn == v}
        assert self.flat(named.lhs) == self.y
        assert (inner.ode.x, inner.order, self.order) == (self.ode.x, 2, 2)
        rows = [substitute(in_letters(named.rhs, inner.ode), {function: inner.y})]
        for _ in range(2):
            rows.append(total_derivative(rows[-1], self.ode.x))
        return self._same_top(inner, rows, {})

    def _new_variable(self, step: Step) -> Verification:
        """The equation in ``t(x)``: ``y' = t' \\frac{dy}{dt}`` and
        ``y'' = (t')^2 \\frac{d^2y}{dt^2} + t'' \\frac{dy}{dt}``."""
        named, eq = equation(dict(step.bindings)["t"]), equation(step.after)
        assert all(c in self.conditions for c in conditions_of(step.conditions_added))
        inner = EquationChecks(self.ode.about(self._name_in(eq), eq), ())
        t = symbol(named.lhs)
        assert (inner.ode.names, inner.ode.x, inner.order) == (self.ode.names, t, 2)
        assert self.order == 2
        assert named.rhs.free_of(t)
        one = derivative(named.rhs, self.ode.x)
        two = derivative(one, self.ode.x)
        dy, ddy = (Sym(f"rate#{k}") for k in (1, 2))
        rows = [self.y, mul(one, dy), add(mul(power(one, num(2)), ddy), mul(two, dy))]
        letters: dict[Expr, Expr] = {inner.p: dy, inner.letter(2): ddy, t: named.rhs}
        return self._same_top(inner, rows, letters)

    def _name_in(self, eq: Eq) -> str:
        (name,) = {
            n.expr.fn
            for _, n in eq.walk()
            if isinstance(n, Derivative) and isinstance(n.expr, Apply)
        }
        return name

    def _same_top(
        self, inner: Checker, rows: Sequence[Expr], put: dict[Expr, Expr]
    ) -> Verification:
        """The equation with ``rows`` for ``y, y', y''`` and the new one give the same highest
        derivative."""
        gap = substitute(self.gap, {self.letter(k): e for k, e in enumerate(rows)})
        top = put.get(inner.letter(2), inner.letter(2))
        own = affine_root(gap, symbol(top))
        if own is None:
            raise UnsupportedError("an equation that is not linear in the derivative")
        return self.says_same(own, substitute(inner.top, put))

    def _inner(self, step: Step) -> Verification:
        """The equation for ``u`` is solved."""
        inner, x = self.within(step), self.ode.x
        known = x in (inner.ode.x, Sym(inner.ode.names[0]))  # x(p) with the slope as variable
        if not known and not (step.before.free_of(x) and step.after.free_of(x)):
            return Verification(VStatus.FAILED, f"{x.name} in an equation in another variable")
        return worst([inner.holds(step.after), _has_values(inner, step.after, step)])

    def _clairaut_form(self, step: Step) -> Verification:
        """The equation solved for ``y``, which can have two values."""
        if isinstance(step.after, Or):
            ((lhs, rhs),) = sides(self.ode)
            gap = add(lhs, mul(num(-1), rhs))
            values = [self.flat(right(item)) for item in items(step.after)]
            checks = [self.says_same(substitute(gap, {self.y: v}), num(0)) for v in values]
            return worst([*checks, _are_all_values(gap, values, self.y, self.conditions)])
        found = []
        for e in (step.before, step.after):
            eq = equation(e)
            gap = add(self.flat(eq.lhs), mul(num(-1), self.flat(eq.rhs)))
            found.append(affine_root(gap, self.y))
        if found[0] is None or found[1] is None:
            raise UnsupportedError("an equation that is not linear in the function")
        return self.says_same(found[0], found[1])

    def _slopes(self, step: Step) -> Verification:
        """The values of ``y'`` solve the equation, and they are all that do."""
        ((lhs, rhs),) = sides(self.ode)
        gap = add(lhs, mul(num(-1), rhs))
        found = [self.flat(right(item)) for item in items(step.after)]
        checks = [self.says_same(substitute(gap, {self.p: g}), num(0)) for g in found]
        rest = derivative(gap, self.p)
        for _ in found[1:]:
            rest = derivative(rest, self.p)
        if len(found) != 2 or self.says_same(derivative(rest, self.p), num(0)).status not in FINE:
            checks.append(_are_all_values(gap, found, self.p, self.conditions))
        return worst(checks)

    def _case(self, step: Step) -> Verification:
        """The answer for one of the values of ``y'``, with its own conditions."""
        return self.within(step).holds(step.after)

    def _lower(self, step: Step) -> Verification:
        """The equation for ``v = y'``: with ``y'`` in the place of ``v`` it is the one
        before. When the variable of ``v`` is ``y``, ``y'' = v \\frac{dv}{dy}``. For
        ``v = \\frac{y'}{y}`` it is ``v' = \\frac{y''}{y} - v^2``."""
        new, inner = equation(dict(step.bindings)["v"]), self.within(step)
        assert isinstance(new.lhs, Apply)
        wanted, eq = self.flat(new.rhs), equation(step.after)
        if wanted == (ratio := frac(self.p, self.y)):
            assert (self.order, inner.order, inner.ode.x) == (2, 1, self.ode.x)
            rate = add(frac(self.letter(2), self.y), neg(power(ratio, num(2))))
            own: dict[Expr, Expr] = {inner.y: ratio, inner.p: rate}
            return self.other_form(
                *(substitute(in_letters(e, inner.ode), own) for e in (eq.lhs, eq.rhs))
            )
        (m,) = [k for k in range(1, self.order) if self.letter(k) == wanted]
        name = new.lhs.fn
        rest = range(self.order - m + 1)
        put: dict[Expr, Expr] = {inner.letter(k): self.letter(k + m) for k in rest}
        if inner.ode.x != self.ode.x:
            assert (self.order, m) == (2, 1)
            assert inner.ode.x == Sym(self.ode.names[0])
            put[jet(name, 1)] = frac(self.letter(2), self.p)
        lhs, rhs = (self.flat(substitute(in_letters(e, inner.ode), put)) for e in (eq.lhs, eq.rhs))
        found = self.says_same(add(lhs, neg(rhs)), self.gap)
        return found if found.status in FINE else self.other_form(lhs, rhs)

    def _again(self, step: Step) -> Verification:
        """The solutions of an equation of a lower order that was found on the way."""
        inner = self.within(step)
        return worst([inner.holds(step.after), _has_values(inner, step.after, step)])

    def _both_signs(self, step: Step) -> Verification:
        """``k > 0`` for ``y'' = -ke^y`` is said with the answer too, and that is where it holds."""
        assert all(c in self.conditions for c in conditions_of(step.conditions_added))
        return self._says(step)

    def _constant_cases(self, step: Step) -> Verification:
        """``C, 0`` or ``C^2, 0, -C^2`` for ``C``: together these are all numbers."""
        ((name, c),) = [(n, e) for n, e in step.bindings if isinstance(e, Sym)]
        assert name == "c"
        assert all(c in self.conditions for c in conditions_of(step.conditions_added))
        c = symbol(c)
        square = power(c, num(2))
        before = equations_of(step.before)
        after = equations_of(step.after)
        found, nonzero = [], not_zero(self.ode)
        conditions = (*self.ode.conditions, *step.conditions_added)
        for values in ((c, num(0)), (square, num(0), neg(square))):
            wanted = [
                Eq(eq.lhs, e)
                for v in values
                for eq in before
                if not eq.free_of(c)
                and undefined_part(e := substitute(eq.rhs, {c: v})) is None
                and not never_real(self.flat(e), nonzero, conditions)
            ]
            wanted += [eq for eq in before if eq.free_of(c)]
            if len(wanted) != len(after) or any(
                a.lhs != b.lhs for a, b in zip(wanted, after, strict=True)
            ):
                continue
            pairs = zip(wanted, after, strict=True)
            found.append(
                worst([self.says_same(self.flat(a.rhs), self.flat(b.rhs)) for a, b in pairs])
            )
        fine = [v for v in found if v.status in FINE]
        return fine[0] if fine else worst(found)

    # -- the slope as a parameter ------------------------------------------------------
    def _parameter(self, step: Step) -> Verification:
        """``y = g(x, p)`` with ``p`` for ``y'``"""
        return self._is_solved_form(step, equation(step.after))

    def _is_solved_form(self, step: Step, eq: Eq) -> Verification:
        w, g = symbol(self.flat(eq.lhs)), self._with_slope(step, eq.rhs)
        assert g.free_of(w)
        ((lhs, rhs),) = sides(self.ode)
        return self.says_same(substitute(add(lhs, mul(num(-1), rhs)), {w: g}), num(0))

    def _parameter_rate(self, step: Step) -> Verification:
        """``p = g_x + g_p\\frac{dp}{dx}`` from ``y = g(x, p)``, or the same with ``x = g(y, p)``,
        where the derivative of the left side is ``\\frac{1}{p}``"""
        old, eq = equation(step.before), equation(step.after)
        w, g = symbol(self.flat(old.lhs)), self._with_slope(step, old.rhs)
        ((prime, v),) = [(n, n.var) for _, n in eq.rhs.walk() if isinstance(n, Derivative)]
        letter, by = Sym("q#"), symbol(self.flat(v))
        assert {w, by} == {self.ode.x, self.y}
        left, change = (
            self._with_slope(step, substitute(e, {prime: letter})) for e in (eq.lhs, eq.rhs)
        )
        rate = add(derivative(g, by), mul(derivative(g, self.p), letter))
        return worst(
            [
                self._is_solved_form(step, old),
                self.says_same(left, self.p if w == self.y else frac(num(1), self.p)),
                self.says_same(change, rate),
            ]
        )

    def _parameter_turned(self, step: Step) -> Verification:
        """``\\frac{dx}{dp}`` as a function of ``x`` and ``p``"""
        eq = equation(step.after)
        assert isinstance(eq.lhs, Derivative)
        assert isinstance(eq.lhs.expr, Apply)
        name = eq.lhs.expr.fn
        assert name in {self.ode.x.name, self.ode.names[0]}
        inner = self.ode.about(name, eq)
        own = self.y if name == self.ode.names[0] else self.ode.x
        named: dict[Expr, Expr] = {jet(name, 0): own, Sym(name): own, inner.x: self.p}
        rate = substitute(in_letters(eq.rhs, inner), named)
        return self.says_same(rate, turned(self.ode, for_y=name == self.ode.x.name))

    def _with_slope(self, step: Step, e: Expr) -> Expr:
        """``e`` in letters, with ``y'`` for its letter."""
        named = equation(dict(step.bindings)["p"])
        assert self.flat(named.rhs) == self.p
        return substitute(self.flat(e), {symbol(named.lhs): self.p})

    def within(self, step: Step) -> Checker:
        """The checks for the equation that is solved inside a step."""
        eq = equation(step.after if step.rule_id == "ode.lower" else step.before)
        where = (*self.conditions, *conditions_of(step.conditions_added))
        if step.rule_id == "ode.case":
            return EquationChecks(replace(self.ode, equations=(eq,)), where, self.symbolic)
        (name,) = {
            n.expr.fn
            for _, n in eq.walk()
            if isinstance(n, Derivative) and isinstance(n.expr, Apply)
        }
        ode = self.ode.about(name, eq)
        return EquationChecks(replace(ode, given=self.known(ode, step)), where, self.symbolic)

    def known(self, inner: Ode, step: Step) -> tuple[Given, ...]:
        """What the given values say about the function in an equation of a lower order: for
        ``v = y'`` it is ``v(x_0) = y'(x_0)``, or ``v(y_0)`` when ``v`` depends on ``y``."""
        outer = self.ode.given
        if step.rule_id == "ode.again":
            return tuple(g for g in outer if g.order < inner.order)
        said = dict(step.bindings)
        if step.rule_id == "ode.inner" and "u" in said and outer:
            return self._carried(equation(said["u"]))
        new = said.get("v")
        if step.rule_id != "ode.inner" or new is None or not outer:
            return ()
        named = equation(new)
        assert isinstance(named.lhs, Apply)
        assert named.lhs.fn == inner.names[0]
        wanted = self.flat(named.rhs)
        if wanted == frac(self.p, self.y):
            return tuple(
                Given(inner.names[0], 0, g.at, frac(h.value, g.value))
                for g in outer
                for h in outer
                if (g.order, h.order) == (0, 1) and g.at == h.at
            )
        (m,) = [k for k in range(1, self.order) if self.letter(k) == wanted]
        if inner.x == self.ode.x:
            return tuple(
                Given(inner.names[0], g.order - m, g.at, g.value) for g in outer if g.order >= m
            )
        assert inner.x == Sym(self.ode.names[0])
        assert m == 1
        ((y, p),) = [
            (g.value, h.value)
            for g in outer
            for h in outer
            if (g.order, h.order) == (0, 1) and g.at == h.at
        ]
        return (Given(inner.names[0], 0, y, p),)

    # -- starting values ---------------------------------------------------------------
    def start(self, step: Step) -> tuple[Expr, Expr]:
        """The place and the value of ``y(0) = 1``, given in the question."""
        said = dict(step.bindings)
        at, value = said["at"], said["value"]
        name = self.ode.names[0]
        there = [g for g in self.ode.given if (g.name, g.at) == (name, at)]
        lowest = min((g.order for g in there), default=0)
        there = [g for g in there if g.order == lowest]  # y(0), and not y'(0) = 2
        if not any(self.says_same(g.value, value).status in FINE for g in there):
            raise UnsupportedError("a value that is not given")
        return at, value

    def _back(self, step: Step) -> Verification:
        """The statement holds for solutions of the equation. Without a constant in it, it
        also has to hold for the starting values: ``y' = -\\sqrt{2 - y^2}/y`` does not for
        ``y(0) = y'(0) = 1``."""
        right = self.holds(step.after)
        if not isinstance(step.after, Eq) or not self.ode.given:
            return right
        name, at = self.ode.names[0], self.ode.given[0].at
        there = [g for g in self.ode.given if (g.name, g.at) == (name, at)]
        put: dict[Expr, Expr] = {self.ode.x: at}
        put |= {self.letter(g.order): g.value for g in there}
        a, b = (in_letters(e, self.ode) for e in step.after.children())
        if (free_letters(a) | free_letters(b)) - {*put, *self.ode.letters}:
            return right
        said = self.says_same(substitute(a, put), substitute(b, put))
        return said if said.status is VStatus.FAILED else right

    def _start_part(self, step: Step) -> Verification:
        """One of the listed solutions."""
        found = step.after in equations_of(step.before)
        return Verification(VStatus.PASSED if found else VStatus.FAILED, "one of the solutions")

    _start_sign = _start_part

    def _start_put(self, step: Step) -> Verification:
        """Both sides at the starting place."""
        at, value = self.start(step)
        put: dict[Expr, Expr] = {self.ode.x: at, self.y: value}
        before, after = equation(step.before), equation(step.after)
        pairs = zip(before.children(), after.children(), strict=True)
        return worst(
            [equivalent(substitute(self.flat(a), put), b, self.symbolic) for a, b in pairs]
        )

    def _start_constant(self, step: Step) -> Verification:
        """The value of ``C`` solves the statement."""
        before, after = equation(step.before), equation(step.after)
        put: dict[Expr, Expr] = {after.lhs: after.rhs}
        a, b = (substitute(e, put) for e in before.children())
        return equivalent(a, b, self.symbolic)

    def _start_solution(self, step: Step) -> Verification:
        """A solution of the equation with the given values."""
        found = []
        for item in equations_of(step.after):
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
        inside = largest_around(self.ode, branch, at, where)
        return worst([self.solution(branch, (where,)), inside])

    def located(self, step: Step) -> tuple[Branch, Expr, Expr]:
        """The formula, its starting place, and where it holds."""
        at, _ = self.start(step)
        (where,) = step.conditions_added
        (branch,) = branches(self.ode, step.after)
        return branch, at, where

    def solution(self, branch: Branch, where: tuple[Expr, ...]) -> Verification:
        """It solves the equation under these conditions and has the given values."""
        solved = solves(self.ode, branch, conditions_of(where), self.symbolic)
        return worst([solved, fits(self.ode, branch, self.symbolic)])

    def _start_needs(self, step: Step) -> Verification:
        """The formula solves the equation where the conditions hold."""
        self.start(step)
        (branch,) = branches(self.ode, step.after)
        where = step.conditions_added
        return worst([self.solution(branch, where), on_one_interval(self.ode, branch, where)])

    def _start_bars(self, step: Step) -> Verification:
        """The same formula on the interval."""
        before, after = equation(step.before), equation(step.after)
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
        a, b = equation(step.before).children()
        v = real_value(add(a, mul(num(-1), b)), {})
        wrong = v is not None and abs(v) > CLOSE
        return Verification(VStatus.PASSED if wrong else VStatus.UNKNOWN, "a false statement")

    def _start_none(self, step: Step) -> Verification:
        """The equation is false at the starting place for every ``y'``."""
        at, value = self.start(step)
        put: dict[Expr, Expr] = {self.ode.x: at, self.y: value}
        put |= {self.letter(g.order): g.value for g in self.ode.given if g.at == at}
        ((lhs, rhs),) = sides(self.ode)
        a, b = substitute(lhs, put), substitute(rhs, put)
        gap = add(a, mul(num(-1), b))
        if undefined_at(gap, {}) is not None:
            return Verification(VStatus.PASSED, "the equation has no value at the starting place")
        slopes = [self.letter(k) for k in range(1, self.order + 1)]
        for p in slopes:
            if self.says_same(derivative(gap, p), num(0)).status is not VStatus.PASSED:
                raise UnsupportedError("a statement about the derivative")
        v = real_value(substitute(gap, dict.fromkeys(slopes, num(0))), {})
        wrong = v is not None and abs(v) > CLOSE
        return Verification(VStatus.PASSED if wrong else VStatus.UNKNOWN, "a false statement")


__all__ = ["EquationChecks", "verify_ode_steps"]
