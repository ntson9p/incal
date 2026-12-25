r"""Checks for the steps to the solutions of a linear equation of order ``n`` (P5.11).

* The equation with 0 on the right side is the difference of the equation for two
  solutions; so every solution is the sum of one solution and one of this equation.
* The characteristic equation is what is left of the equation with ``y = e^{rx}`` (or
  ``y = |x|^r``) after a division by this function. Its roots are checked with numbers:
  each is a zero of the polynomial and of so many of its derivatives as it counts, and
  together they count ``n`` times.
* The solutions with ``C_1, …, C_n`` pass the check of an answer
  (:func:`incal.verify.ode_solutions.complete`): there are ``n`` independent ones.
* Unknown coefficients: some values of them solve the equation; the equations from the
  comparison have the same solutions as the identity in ``x`` (:mod:`incal.verify.affine_rows`).
* Variation of parameters: ``u_1', …, u_n'`` solve the system
  ``\sum u_i' y_i^{(k)} = 0`` for ``k < n - 1`` and ``\sum u_i' y_i^{(n-1)} = f``.
* Given values: the equations for ``C_1, …, C_n`` are the ones that the values give, and
  have exactly the solutions that the step says."""

from __future__ import annotations

from collections.abc import Iterator, Mapping, Sequence
from dataclasses import dataclass, field, replace
from typing import Final

import mpmath

from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import add, frac, mul, neg, num, sub
from incal.ir.nodes import (
    And,
    Apply,
    Derivative,
    Eq,
    Expr,
    Ge,
    Gt,
    Int,
    Le,
    Lt,
    Ne,
    Or,
    Pow,
    Root,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.verify.affine_rows import DIGITS, Row, is_impossible, row, same_rows, without
from incal.verify.check import conditions_hold, seed_for, verify_derivation
from incal.verify.evaluate import Mpc, mp_value
from incal.verify.intervals import UnsupportedError, derivative
from incal.verify.ode_solutions import complete
from incal.verify.ode_step_base import Checker, conditions_of, equation, items, symbol
from incal.verify.odes import (
    Ode,
    branches,
    draws,
    in_letters,
    jet,
    solves,
    total_derivative,
    worst,
)
from incal.verify.positive import sign_where

SAMPLES: Final = 3
"""Values of the letters of an equation with which the rows are compared."""
PLACES: Final = 6
"""Places ``x`` more than there are unknown numbers."""
CLOSE: Final = mpmath.mpf(10) ** -25
SAME_CHECKER: Final = (
    "ode.particular",
    "ode.particular-sum",
    "ode.part",
    "ode.variation",
    "ode.constants",
)
"""Steps whose steps inside are about the same equation."""


SYSTEMS: Final = ("ode.unknowns", "ode.start-constants")
"""Steps with the solution of a system of equations inside."""


def _verdict(right: bool, method: str) -> Verification:
    return Verification(VStatus.PASSED if right else VStatus.FAILED, method)


def derivatives_of(e: Expr, x: Sym, order: int) -> list[Expr]:
    out = [e]
    for _ in range(order):
        out.append(derivative(out[-1], x))
    return out


@dataclass
class LinearChecks(Checker):
    """The checks of the rules for linear equations."""

    parts: dict[str, Ode] = field(default_factory=dict)
    """The equations of the parts of a solution: ``y_h`` and ``y_p``."""
    form: Expr | None = None
    """The expression with unknown numbers that is tried."""
    basis: tuple[Expr, ...] = ()
    """``y_1, …, y_n`` for the variation of parameters."""
    rates: tuple[Expr, ...] = ()
    """``u_1', …, u_n'``"""
    known_part: Ode | None = None
    """The equation with 0 on the right side of which one solution is known."""

    def inside(self, step: Step) -> tuple[Step, ...]:
        if step.rule_id in SAME_CHECKER:
            return self.steps(step.children)
        if step.children and step.rule_id == "ode.roots":
            inner = Derivation(step.children[0].before, step.children[-1].after, step.children, 0.0)
            r = symbol(items(step.after)[0].children()[0])
            if any(s.rule_id.startswith("ode.") for s in step.children):
                return self.steps(step.children)
            return verify_derivation(inner, self.symbolic, unknown=r, given=self.on_letters()).steps
        if step.children and step.rule_id in SYSTEMS:
            inner = Derivation(step.children[0].before, step.children[-1].after, step.children, 0.0)
            letters, where = self.unknowns(step.before), self.on_letters()
            one = letters[0] if len(letters) == 1 else None
            several = () if one is not None else tuple(letters)
            return verify_derivation(inner, self.symbolic, one, several, where).steps
        return super().inside(step)

    # -- about which function ----------------------------------------------------------
    def of_part(self, e: Expr) -> Checker:
        """The checks for a statement about ``y_h`` or ``y_p``."""
        for _, n in e.walk():
            if isinstance(n, Apply) and n.fn in self.parts:
                return replace(self, ode=self.parts[n.fn], parts={})
        return self

    def holds(self, e: Expr) -> Verification:
        own = self.of_part(e)
        return super().holds(e) if own is self else own.holds(e)

    def named(self, name: str, eq: Eq) -> Ode:
        """The same kind of question about a part of the solution."""
        return replace(self.ode, names=(name,), equations=(eq,), given=())

    def gap_of(self, eq: Eq, name: str) -> Expr:
        """An equation for ``name`` in the letters ``name#k``."""
        ode = self.named(name, eq)
        return sub(in_letters(eq.lhs, ode), in_letters(eq.rhs, ode))

    def put(self, gap: Expr, name: str, by: Sequence[Expr]) -> Expr:
        return substitute(gap, {jet(name, k): e for k, e in enumerate(by)})

    def every(self, e: Expr, ode: Ode) -> Verification:
        """``y = …`` is every solution, with ``n`` constants."""
        found = branches(ode, e)
        checks = [solves(ode, b, self.conditions, self.symbolic) for b in found]
        return worst([*checks, complete(replace(ode, given=()), found, self.conditions)])

    # -- the two parts -----------------------------------------------------------------
    def _split(self, step: Step) -> Verification:
        """The equation for ``y_h`` is the difference of the one for ``y_p + y_h`` and the
        one for ``y_p``."""
        names = [f.fn for f in (dict(step.bindings)[k] for k in ("h", "p")) if isinstance(f, Apply)]
        h, p = names
        own, before, eq = self.ode.names[0], equation(step.before), equation(step.after)
        ks = range(self.order + 1)
        one, two = [jet(p, k) for k in ks], [add(jet(p, k), jet(h, k)) for k in ks]
        gap = self.gap_of(before, own)
        found = self.says_same(
            sub(self.put(gap, own, two), self.put(gap, own, one)), self.gap_of(eq, h)
        )
        function: dict[Expr, Expr] = {self.ode.function(own): self.named(p, eq).function(p)}
        full = equation(substitute(before, function))
        self.parts = {h: self.named(h, eq), p: self.named(p, full)}
        return worst([self.holds(before), found])

    def _sum(self, step: Step) -> Verification:
        return self.every(step.after, self.ode)

    # -- the characteristic equation ---------------------------------------------------
    def homogeneous_in(self, eq: Eq) -> Ode:
        found = self.of_part(eq).ode
        return self.named(found.names[0], eq)

    def _characteristic(self, step: Step) -> Verification:
        """The equation with ``y = e^{rx}``, divided by this function."""
        ode = self.homogeneous_in(equation(step.before))
        tried = equation(dict(step.bindings)["try"])
        assert tried.lhs == ode.functions[0]
        rows = derivatives_of(tried.rhs, ode.x, self.order)
        whole = self.put(self.gap_of(ode.equations[0], ode.names[0]), ode.names[0], rows)
        after = equation(step.after)
        return worst(
            [
                self.holds(step.before)
                if ode.names[0] == self.ode.names[0]
                else _verdict(True, ""),
                self.says_same(whole, mul(tried.rhs, sub(after.lhs, after.rhs))),
            ]
        )

    def _roots(self, step: Step) -> Verification:
        """The roots count together as often as the degree says."""
        return self.counted(step, self.order)

    def _char_formula(self, step: Step) -> Verification:
        """The two roots of a quadratic equation."""
        eq, r = equation(step.before), symbol(items(step.after)[0].children()[0])
        cubic = derivatives_of(sub(eq.lhs, eq.rhs), r, 3)[3]
        return worst([self.says_same(cubic, num(0)), self.counted(step, 2)])

    def _char_factor(self, step: Step) -> Verification:
        """The same polynomial."""
        before, after = equation(step.before), equation(step.after)
        return self.says_same(sub(before.lhs, before.rhs), sub(after.lhs, after.rhs))

    def _char_square(self, step: Step) -> Verification:
        """``r^2 = -\\frac{k}{m}`` for ``mr^2 + k = 0``: one is a multiple of the other."""
        before, after = equation(step.before), equation(step.after)
        assert isinstance(after.lhs, Pow)
        r, s = symbol(after.lhs.base), Sym("r#other")
        assert after.lhs == Pow(r, num(2))
        assert after.rhs.free_of(r)
        a, b = sub(before.lhs, before.rhs), sub(after.lhs, after.rhs)
        put: dict[Expr, Expr] = {r: s}
        same = self.says_same(mul(a, substitute(b, put)), mul(substitute(a, put), b))
        # 0 = 0 would be a multiple too
        return worst([same, self.counted(replace(step, after=self._both(after)), 2)])

    @staticmethod
    def _both(e: Eq) -> Expr:
        r = e.lhs.children()[0]
        root = Root(e.rhs, num(2))
        return Or((Eq(r, root), Eq(r, neg(root))))

    def counted(self, step: Step, degree: int) -> Verification:
        eq = equation(step.before)
        found = [equation(i) for i in items(step.after)]
        r = found[0].lhs
        assert isinstance(r, Sym)
        assert all(i.lhs == r for i in found)
        if not all(self.is_known(c) for c in conditions_of(step.conditions_added)):
            return _verdict(False, "a condition that the answer does not have")
        rows = derivatives_of(sub(eq.lhs, eq.rhs), r, degree)
        with mpmath.workdps(DIGITS):
            for env in self.numbers([rows[0], *(i.rhs for i in found)], {r}, self.conditions):
                values = [mp_value(i.rhs, env) for i in found]
                known = [v for v in values if v is not None]
                if len(known) < len(values):
                    return _verdict(False, "a root without a value")
                times = [self.times(rows, r, v, env) for v in known]
                apart = all(abs(u - v) > CLOSE for i, u in enumerate(known) for v in known[i + 1 :])
                if not apart or 0 in times or sum(times) != degree:
                    return _verdict(False, "not every root of the equation")
        return _verdict(True, f"{degree} roots, each counted as often as it occurs")

    def is_known(self, c: Expr) -> bool:
        """The answer has this condition, or it follows from what the answer has: ``a \\ne 0``
        from ``a > 0``."""
        if c in self.conditions:
            return True
        if not isinstance(c, (Gt, Ge, Lt, Le, Ne)):
            return False
        sign = sign_where(sub(c.lhs, c.rhs), self.conditions)
        if isinstance(c, Ne):
            return sign != 0
        return sign == (1 if isinstance(c, (Gt, Ge)) else -1)

    def times(self, rows: Sequence[Expr], r: Sym, root: Mpc, env: Mapping[Sym, Mpc]) -> int:
        """How often a root counts: so many derivatives are 0 there, the first one is the
        polynomial itself."""
        for k, e in enumerate(rows):
            v = mp_value(e, {**env, r: root})
            size = 1 + abs(root) ** self.order
            if v is None or abs(v) > CLOSE * size:
                return k
        return len(rows)

    def numbers(
        self, about: Sequence[Expr], without_: set[Sym], conditions: tuple[Expr, ...]
    ) -> Iterator[dict[Sym, Mpc]]:
        """Some values of the letters for which the conditions hold."""
        letters = {s for e in about for s in free_letters(e)} - without_
        if not letters:
            yield {}
            return
        own = tuple(c for c in conditions if free_letters(c) <= letters)
        a, b = about[0], about[-1]
        seen = 0
        for point in draws(a, b, seed_for(a, b), *about, *own):
            if own and not conditions_hold(own, point):
                continue
            yield {s: mpmath.mpf(q.numerator) / q.denominator for s, q in point.items()}
            seen += 1
            if seen == SAMPLES:
                return
        raise UnsupportedError("conditions that no numbers were found for")

    def _general_part(self, step: Step) -> Verification:
        return self.every(step.after, self.homogeneous_in(equation(step.before)))

    # -- integrated as it stands -------------------------------------------------------
    def _first_integral(self, step: Step) -> Verification:
        """The derivative of the new equation is the equation before, and there is one new
        letter, a number that is added."""
        before, after = equation(step.before), equation(step.after)
        name, x = self.ode.names[0], self.ode.x
        whole = self.gap_of(after, name)
        (c,) = free_letters(after) - free_letters(before) - {x, *self.ode.letters}
        added = rational_value(derivative(whole, c))
        if not added:
            return _verdict(False, "no constant is added")
        rate = total_derivative(whole, x)
        said = equation(dict(step.bindings)["whole"])
        assert isinstance(said.lhs, Derivative)
        inside = in_letters(said.lhs.expr, self.ode)
        return worst(
            [
                self.says_same(rate, self.gap_of(before, name)),
                self.says_same(
                    total_derivative(inside, x), add(rate, in_letters(said.rhs, self.ode))
                ),
            ]
        )

    # -- one known solution ------------------------------------------------------------
    def _known_solution(self, step: Step) -> Verification:
        """``y_1`` solves the equation with 0 on the right side."""
        eq = equation(step.before)
        self.known_part = self.homogeneous_in(eq)
        return self.solves_part(equation(step.after).rhs)

    def _known_pair(self, step: Step) -> Verification:
        """``y_1`` and ``y_2`` solve the equation with 0 on the right side."""
        self.known_part = self.homogeneous_in(equation(step.before))
        assert isinstance(step.after, And)
        found = [equation(e) for e in step.after.items]
        if len(found) != 2 or found[0].lhs == found[1].lhs:
            return _verdict(False, "not two solutions")
        return worst([self.solves_part(eq.rhs) for eq in found])

    def solves_part(self, e: Expr) -> Verification:
        ode = self.known_part
        assert ode is not None
        rows = derivatives_of(e, ode.x, self.order)
        gap = self.gap_of(ode.equations[0], ode.names[0])
        return self.says_same(self.put(gap, ode.names[0], rows), Int(0))

    def _reduce(self, step: Step) -> Verification:
        """``y = uy_1`` is a solution for this ``u'``, whatever ``u`` is."""
        rate, seen = equation(step.after), equation(dict(step.bindings)["y1"]).rhs
        assert isinstance(rate.lhs, Derivative)
        x, u = self.ode.x, Sym("u#free")
        y, dy, ddy = derivatives_of(seen, x, 2)
        r, dr = derivatives_of(rate.rhs, x, 1)
        assert self.order == 2
        rows = [mul(u, y), add(mul(r, y), mul(u, dy))]
        rows.append(add(mul(dr, y), mul(num(2), r, dy), mul(u, ddy)))
        ode = self.known_part
        assert ode is not None
        self.rates = (rate.rhs, seen)
        gap = self.gap_of(ode.equations[0], ode.names[0])
        return self.says_same(self.put(gap, ode.names[0], rows), Int(0))

    def _second_solution(self, step: Step) -> Verification:
        """``y_2`` solves the equation, and it is ``uy_1`` up to a number: the derivative of
        ``\\frac{y_2}{y_1}`` is a number times ``u'``."""
        other = equation(step.after).rhs
        rate, seen = self.rates
        ratio = frac(derivative(frac(other, seen), self.ode.x), rate)
        return worst(
            [self.solves_part(other), self.says_same(derivative(ratio, self.ode.x), Int(0))]
        )

    # -- unknown coefficients ----------------------------------------------------------
    def unknowns(self, *es: Expr) -> list[Sym]:
        known = {self.ode.x, *self.ode.letters}
        found = {s for e in es for s in free_letters(e)} - known
        return sorted(found, key=lambda s: s.name)

    def with_form(self, eq: Eq, form: Expr) -> tuple[Expr, Expr]:
        """The sides of the equation with an expression for the function."""
        ode = self.about_part(eq)
        name = ode.names[0]
        rows = derivatives_of(form, ode.x, self.order)
        lhs, rhs = (self.put(in_letters(e, ode), name, rows) for e in (eq.lhs, eq.rhs))
        return lhs, rhs

    def about_part(self, eq: Eq) -> Ode:
        """The equation for ``y_p``, also for a part of the right side."""
        (name,) = {
            n.fn
            for _, n in eq.walk()
            if isinstance(n, Apply)
            and n.args == (self.ode.x,)
            and n.fn in {self.ode.names[0], *self.parts, *_functions_in(eq)}
        }
        return self.named(name, eq)

    def rows_of(
        self, gap: Expr, letters: Sequence[Sym], env: Mapping[Sym, Mpc], count: int
    ) -> list[Row]:
        """The rows of an equation for every ``x`` at many places."""
        x = self.ode.x
        if gap.free_of(x):
            found = row(gap, letters, env)
            return [] if found is None else [found]
        out: list[Row] = []
        for point in draws(gap, Int(0), seed_for(gap, Int(0))):
            at = mpmath.mpf(point[x].numerator) / point[x].denominator
            found = row(gap, letters, {**env, x: at})
            if found is not None:
                out.append(found)
            if len(out) == count + PLACES:
                return out
        raise UnsupportedError("too few places at which the equation has values")

    def same_solutions(self, a: Sequence[Expr], b: Sequence[Expr]) -> bool:
        """``a = 0`` for every ``x`` has the same solutions for the unknown numbers as ``b = 0``."""
        letters = self.unknowns(*a, *b)
        with mpmath.workdps(DIGITS):
            for env in self.numbers([*a, *b], {self.ode.x, *letters}, self.conditions):
                one, two = (
                    [r for gap in gaps for r in self.rows_of(gap, letters, env, len(letters))]
                    for gaps in (a, b)
                )
                if not same_rows(one, two):
                    return False
        return True

    def _guess(self, step: Step) -> Verification:
        """Some numbers in the place of the unknown ones solve the equation."""
        form = equation(step.after).rhs
        self.form = form
        gap = sub(*self.with_form(equation(step.before), form))
        letters = self.unknowns(form)
        with mpmath.workdps(DIGITS):
            for env in self.numbers([gap], {self.ode.x, *letters}, self.conditions):
                if is_impossible(self.rows_of(gap, letters, env, len(letters))):
                    return _verdict(False, "no solution has this form")
        return _verdict(True, "a solution of this form exists")

    def _guess_rates(self, step: Step) -> Verification:
        """``y_p', y_p'', …``"""
        assert self.form is not None
        rows = derivatives_of(self.form, self.ode.x, self.order)
        found = [equation(i) for i in _all(step.after)]
        assert 0 < len(found) <= self.order
        checks = []
        for k, eq in enumerate(found, 1):
            name = equation(step.before).lhs
            assert isinstance(name, Apply)
            assert in_letters(eq.lhs, self.named(name.fn, eq)) == jet(name.fn, k)
            checks.append(self.says_same(eq.rhs, rows[k]))
        return worst(checks)

    def _put_in(self, step: Step) -> Verification:
        assert self.form is not None
        after = equation(step.after)
        pairs = zip(
            self.with_form(equation(step.before), self.form), (after.lhs, after.rhs), strict=True
        )
        return worst([self.says_same(a, b) for a, b in pairs])

    def _compare(self, step: Step) -> Verification:
        """The equations for the numbers say that the identity holds for every ``x``."""
        before = equation(step.before)
        right = self.same_solutions(
            [sub(before.lhs, before.rhs)], [_gap(equation(i)) for i in _all(step.after)]
        )
        return _verdict(right, "the same numbers for every place")

    def _unknowns(self, step: Step) -> Verification:
        """The numbers are the only solution of the system."""
        a, b = ([_gap(equation(i)) for i in _all(e)] for e in (step.before, step.after))
        return _verdict(self.same_solutions(a, b), "the solution of the system")

    def _particular(self, step: Step) -> Verification:
        eq = equation(step.after)
        own = self.about_part(equation(step.before))
        ode = self.parts.get(own.names[0], own)
        assert eq.lhs == ode.functions[0]
        (branch,) = branches(ode, eq)
        return solves(ode, branch, self.conditions, self.symbolic)

    _variation = _particular
    _part = _particular

    def _particular_sum(self, step: Step) -> Verification:
        """The parts of the right side make up the whole right side."""
        whole = equation(step.before)
        name = self.about_part(whole).names[0]
        gaps = []
        together: list[list[Expr]] = [[] for _ in range(self.order + 1)]
        for child in step.children:
            eq = equation(child.before)
            own = self.about_part(eq).names[0]
            gaps.append(self.gap_of(eq, own))
            for k in range(self.order + 1):
                together[k].append(jet(own, k))
        both = self.put(self.gap_of(whole, name), name, [add(*t) for t in together])
        return worst([self._particular(step), self.says_same(both, add(*gaps))])

    # -- variation of parameters -------------------------------------------------------
    def _wronskian(self, step: Step) -> Verification:
        """The determinant of ``y_1, …, y_n`` and their derivatives. These are solutions of
        the equation with 0 on the right side."""
        found = [equation(e) for _, e in step.bindings]
        self.basis = tuple(e.rhs for e in found)
        assert len(self.basis) == self.order
        rows = [derivatives_of(e, self.ode.x, self.order) for e in self.basis]
        own = self.ode.names[0]
        gap = self.gap
        zero = without(gap, [self.letter(k) for k in range(self.order + 1)])
        checks = [self.says_same(self.put(gap, own, r), zero) for r in rows]
        square = [[r[k] for r in rows] for k in range(self.order)]
        return worst([*checks, self.says_same(determinant(square), equation(step.after).rhs)])

    def _rates(self, step: Step) -> Verification:
        """``u_1', …, u_n'`` solve their system."""
        found = [equation(i) for i in _all(step.after)]
        assert len(found) == len(self.basis) == self.order
        self.rates = tuple(e.rhs for e in found)
        f = without(self.top, [self.letter(k) for k in range(self.order)])
        checks = []
        for k in range(self.order):
            rows = [derivatives_of(y, self.ode.x, k)[k] for y in self.basis]
            total = add(*(mul(u, v) for u, v in zip(self.rates, rows, strict=True)))
            checks.append(self.says_same(total, f if k == self.order - 1 else Int(0)))
        return worst(checks)

    def _rate_integrals(self, step: Step) -> Verification:
        found = [equation(i) for i in _all(step.after)]
        pairs = zip(found, self.rates, strict=True)
        return worst([self.says_same(derivative(e.rhs, self.ode.x), u) for e, u in pairs])

    # -- given values ------------------------------------------------------------------
    def _general_rates(self, step: Step) -> Verification:
        """The derivatives of the general solution."""
        formula = equation(step.before)
        assert formula.lhs == self.ode.functions[0]
        checks = []
        for i in _all(step.after):
            eq = equation(i)
            ((k, lhs),) = [
                (k, self.letter(k))
                for k in range(1, self.order + 1)
                if in_letters(eq.lhs, self.ode) == self.letter(k)
            ]
            assert lhs
            checks.append(self.says_same(eq.rhs, derivatives_of(formula.rhs, self.ode.x, k)[k]))
        return worst(checks)

    def _start_system(self, step: Step) -> Verification:
        """The equations for the constants say that the solution has the given values."""
        (branch,) = branches(replace(self.ode, given=()), step.before)
        assert branch.formula is not None
        given = []
        for g in self.ode.given:
            e = branch.derivatives(g.order)[g.order]
            given.append(sub(substitute(e, {self.ode.x: g.at}), g.value))
        after = [_gap(equation(i)) for i in _all(step.after)]
        return worst([self.says_same(a, b) for a, b in zip(given, after, strict=True)])

    def _start_constants(self, step: Step) -> Verification:
        """The constants are what the equations say, not more and not less. When they are not
        linear, only that they solve the equations is checked here: that no solution is
        missing is a part of the check of the answer."""
        a, b = ([_gap(equation(i)) for i in _all(e)] for e in (step.before, step.after))
        if not all(e.free_of(self.ode.x) for e in b):
            return Verification(VStatus.FAILED, "a constant with the variable in it")
        try:
            return _verdict(self.same_constants(a, b), "the solution of the system")
        except UnsupportedError:
            values = [equation(i) for i in _all(step.after)]
            assert all(isinstance(v.lhs, Sym) for v in values)
            put = {v.lhs: v.rhs for v in values}
            return worst([self.says_same(substitute(gap, put), Int(0)) for gap in a])

    def same_constants(self, a: Sequence[Expr], b: Sequence[Expr]) -> bool:
        letters = self.unknowns(*a, *b)
        with mpmath.workdps(DIGITS):
            for env in self.numbers([*a, *b], set(letters), self.conditions):
                one, two = ([row(gap, letters, env) for gap in gaps] for gaps in (a, b))
                known = [[r for r in rows if r is not None] for rows in (one, two)]
                if len(known[0]) < len(a) or len(known[1]) < len(b):
                    raise UnsupportedError("a value of the solution that does not exist")
                if not same_rows(*known):
                    return False
        return True

    def _start_impossible(self, step: Step) -> Verification:
        """No constants solve the equations."""
        gaps = [_gap(equation(i)) for i in _all(step.before)]
        letters = self.unknowns(*gaps)
        with mpmath.workdps(DIGITS):
            for env in self.numbers(gaps, set(letters), self.conditions):
                rows = [row(gap, letters, env) for gap in gaps]
                if not is_impossible([r for r in rows if r is not None]):
                    return _verdict(False, "the equations have a solution")
        return _verdict(True, "the equations have no solution")


# -- small things ----------------------------------------------------------------------------------
def _functions_in(eq: Eq) -> set[str]:
    """The names of the functions whose derivatives are in an equation."""
    return {
        n.expr.fn for _, n in eq.walk() if isinstance(n, Derivative) and isinstance(n.expr, Apply)
    }


def _all(e: Expr) -> tuple[Expr, ...]:
    """The equations of a system."""
    return e.children() if isinstance(e, (And, Tuple)) else (e,)


def _gap(eq: Eq) -> Expr:
    return sub(eq.lhs, eq.rhs)


def determinant(rows: Sequence[Sequence[Expr]]) -> Expr:
    if len(rows) == 1:
        return rows[0][0]
    terms = []
    for j, e in enumerate(rows[0]):
        smaller = [[*r[:j], *r[j + 1 :]] for r in rows[1:]]
        term = mul(e, determinant(smaller))
        terms.append(term if j % 2 == 0 else mul(Int(-1), term))
    return add(*terms)


__all__ = ["LinearChecks", "derivatives_of", "determinant"]
