r"""Named numerical methods with their iterations as steps (ADR-0017 §9).

The tasks ``newton``, ``secant``, ``fixed_point`` and ``bisection`` solve
one equation in one unknown by the method named, from the starting values
given (``x_0``, ``x_1``, or an interval ``a \le x \le b``). Without them,
the method starts where ``f`` changes sign between two whole numbers
nearest 0 in ``[-20, 20]``, ``f(x) = 0`` being the equation with every
term on the left (``x - g(x)`` for ``x = g(x)``).

Every iteration is a step that states one value (``x_1 = 2 -
\frac{2^3 - 2 \cdot 2 - 5}{3 \cdot 2^2 - 2}`` becomes ``x_1 = 2.1``): the
previous value, as shown, put into the method's formula. A value is exact
when it is a decimal of at most :data:`PLACES` places, else rounded to
:data:`PLACES` places (``\approx``), and the next iteration starts from
the rounded value, so each step can be checked on its own
(:mod:`incal.verify.iteration`). A table lists the values.

With ``n = 4`` the method takes 4 iterations, and the answer is the last
value. Otherwise it iterates until the last two values agree to
:data:`AGREE` decimal places (for bisection, both ends of the interval),
at most :data:`MAX_ITERATIONS` times, and the answer ``x \approx d`` is
the last value to :data:`AGREE` places, once interval arithmetic shows one
solution of the equation within half a unit of the last digit (fewer
places when it cannot).
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import replace
from fractions import Fraction
from typing import Final

from incal.core.rules import Context
from incal.core.steps import Derivation, Param, Step
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Approx,
    Derivative,
    Eq,
    Expr,
    Frac,
    In,
    Int,
    Interval,
    Mul,
    Neg,
    Sym,
    Table,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.derivative.solver import solve_derivative
from incal.solvers.equation.common import step
from incal.solvers.iteration.values import (
    PLACES,
    MethodError,
    Value,
    decimal,
    exact,
    number,
    side_by_side,
    value_of,
)
from incal.verify.intervals import (
    Scanner,
    TooMuchWorkError,
    UnsupportedError,
    precision,
    rounded,
)
from incal.verify.numeric import numeric_conditions

AGREE: Final = 6
"""Without ``n``, the method stops once two values agree to this many
decimal places, and the root has this many."""
MAX_ITERATIONS: Final = 60
"""The most iterations without ``n``."""
SEARCH: Final = 20
"""Without a start, sign changes are sought between whole numbers in
``[-SEARCH, SEARCH]``."""
BOUND: Final = Fraction(10**6)
"""A value beyond this means the method does not converge."""
MAX_SIGN_PLACES: Final = 30
"""A value of ``f`` is shown with more places, up to this, until its
sign shows."""
F: Final = "f"
"""The name of the function whose root is sought."""


def solve_method(  # noqa: PLR0917 - the problem and the method's inputs
    goal: Eq,
    x: Sym,
    task: str,
    starts: tuple[Fraction, ...],
    bracket: tuple[Fraction, Fraction] | None,
    count: int | None,
    ctx: Context,
) -> Derivation:
    """Steps of the method ``task`` for ``goal``; raises
    :class:`MethodError` when the method cannot be carried out."""
    starts = tuple(exact(q).q for q in starts)  # the values as shown
    if bracket is not None:
        bracket = (exact(bracket[0]).q, exact(bracket[1]).q)
    run = _Run(goal, x, count, ctx)
    try:
        with precision():
            if task == "bisection":
                run.bisection(bracket)
            elif task == "fixed_point":
                run.fixed_point(starts)
            else:
                run.newton_or_secant(task, starts)
            return run.finish()
    except (UnsupportedError, TooMuchWorkError) as err:
        raise MethodError(
            "iteration-unsupported", "the equation cannot be evaluated with interval arithmetic"
        ) from err


class _Run:
    """The steps of one method so far."""

    def __init__(self, goal: Eq, x: Sym, count: int | None, ctx: Context) -> None:
        self.goal, self.x, self.count, self.ctx = goal, x, count, ctx
        self.steps: list[Step] = []
        self.listed: list[Expr] = []
        """The statements of the values, in the table's order."""
        self.rows: list[tuple[Expr, ...]] = []
        self.header: tuple[Expr, ...] = ()
        self.last: Value | None = None
        """The value the root is read from."""
        self.answer: Expr | None = None
        self.f = _difference(goal)
        self.scanner = self._scanner()

    def _scanner(self) -> Scanner:
        conditions = numeric_conditions(self.f, self.x)
        if conditions is None:
            raise MethodError(
                "iteration-unsupported", "the equation cannot be evaluated with interval arithmetic"
            )
        return Scanner(self.f, self.x, conditions)

    def go(self, rule_id: str, key: str, before: Expr, after: Expr, **params: Param) -> None:
        self.steps.append(step(rule_id, key, before, after, params))

    def name(self, k: int, letter: str | None = None) -> Sym:
        return Sym(f"{letter or self.x.name}_{k}")

    def at(self, e: Expr, v: Value) -> Expr:
        return substitute(e, {self.x: v.node})

    # -- f(x) = 0 and the start -------------------------------------------------------------
    def zero_form(self) -> None:
        """``x = \\cos x`` becomes ``x - \\cos x = 0`` (``eq.move_all``)."""
        right = self.goal.rhs
        if right == Int(0):
            return
        key, term = ("eq-add", right.arg) if isinstance(right, Neg) else ("eq-subtract", right)
        self.go("eq.move_all", key, self.goal, Eq(self.f, Int(0)), term=term)

    def sign_change(self) -> tuple[Fraction, Fraction]:
        """Whole numbers ``k, k+1`` nearest 0 in ``[-SEARCH, SEARCH]`` where
        ``f`` is defined in between and changes sign (``num.start``)."""
        for k in _nearest_first():
            a, b = Fraction(k), Fraction(k + 1)
            if self._changes_sign(a, b):
                return a, b
        raise MethodError(
            "iteration-no-start", "no change of sign between whole numbers from -20 to 20"
        )

    def _changes_sign(self, a: Fraction, b: Fraction) -> bool:
        if self.scanner.domain(a, b) != "inside" or self.scanner.value(a, b) is None:
            return False
        sa, sb = self.scanner.sign_at(a), self.scanner.sign_at(b)
        return sa is not None and sb is not None and sa * sb < 0

    def show_signs(
        self, left: Fraction, right: Fraction, rule_id: str, key: str, **params: Param
    ) -> int:
        """A step with the values of ``f`` at ``left`` and ``right``; the
        sign of ``f(left)``."""
        before: list[Expr] = []
        after: list[Expr] = []
        for end in (left, right):
            v = exact(end)
            lhs = Apply(F, (v.node,))
            e = self.at(self.f, v)
            value = _signed(e)
            if value is None:
                raise MethodError("iteration-undefined", "f is not defined at an end")
            before.append(Eq(lhs, e))
            after.append(value.statement(lhs))
        f = Eq(Apply(F, (self.x,)), self.f)
        self.go(rule_id, key, side_by_side(before), side_by_side(after), f=f, **params)
        sign = self.scanner.sign_at(left)
        assert sign is not None
        return sign

    # -- Newton's method and the secant method ----------------------------------------------
    def newton_or_secant(self, task: str, starts: tuple[Fraction, ...]) -> None:
        self.zero_form()
        secant = task == "secant"
        if not starts:
            a, b = self.sign_change()
            fa = abs(number(self.at(self.f, exact(a))))
            fb = abs(number(self.at(self.f, exact(b))))
            starts = (a, b) if secant else ((a,) if fa <= fb else (b,))
            shown = side_by_side([Eq(self.name(k), exact(q).node) for k, q in enumerate(starts)])
            self.show_signs(
                a, b, "num.start", "num-start", a=exact(a).node, b=exact(b).node, start=shown
            )
        values = [exact(q) for q in starts]
        if secant:
            formula: Callable[[list[Value]], Expr] = self._secant
            key = "num-secant-step"
        else:
            fp = self._derivative()
            formula = lambda vs: self._newton(vs[-1], fp)  # noqa: E731
            key = "num-newton-step"
        self.iterate(values, formula, f"num.{task}_step", key, uses=2 if secant else 1)

    def _derivative(self) -> Expr:
        """``f'(x)`` with the steps of the derivative solver (``num.derivative``)."""
        goal = Derivative(self.f, self.x, 1)
        d = solve_derivative(goal, Context(variable=self.x, locale=self.ctx.locale))
        if d is None:
            raise MethodError("iteration-derivative", "the derivative of f is not found")
        f = Eq(Apply(F, (self.x,)), self.f)
        s = step("num.derivative", "num-derivative", goal, d.result, {"f": f})
        self.steps.append(replace(s, children=d.steps if len(d.steps) > 1 else ()))
        return d.result

    def _newton(self, v: Value, fp: Expr) -> Expr:
        slope = self.at(fp, v)
        if number(slope) == 0:
            raise MethodError("iteration-derivative-zero", "f'(x_n) = 0")
        return Add((v.node, Neg(Frac(self.at(self.f, v), slope))))

    def _secant(self, vs: list[Value]) -> Expr:
        prev, cur = vs[-2], vs[-1]
        f_prev, f_cur = self.at(self.f, prev), self.at(self.f, cur)
        if number(f_cur) == number(f_prev):
            raise MethodError("iteration-secant-flat", "f(x_n) = f(x_{n-1})")
        run = Add((cur.node, Neg(prev.node)))
        rise = Add((f_cur, Neg(f_prev)))
        return Add((cur.node, Neg(Frac(Mul((f_cur, run)), rise))))

    # -- fixed-point iteration --------------------------------------------------------------
    def fixed_point(self, starts: tuple[Fraction, ...]) -> None:
        x = self.x
        g = self.goal.rhs if self.goal.lhs == x else self.goal.lhs
        if not starts:
            a, b = self.sign_change()
            fa = abs(number(self.at(self.f, exact(a))))
            fb = abs(number(self.at(self.f, exact(b))))
            start = a if fa <= fb else b
            shown = Eq(self.name(0), exact(start).node)
            self.show_signs(
                a, b, "num.start", "num-start", a=exact(a).node, b=exact(b).node, start=shown
            )
            starts = (start,)
        self.iterate(
            [exact(starts[0])],
            lambda vs: self.at(g, vs[-1]),
            "num.fixed_point_step",
            "num-fixed-point-step",
            g=Eq(Apply("g", (x,)), g),
        )

    # -- iterating ----------------------------------------------------------------------------
    def iterate(
        self,
        values: list[Value],
        formula: Callable[[list[Value]], Expr],
        rule_id: str,
        key: str,
        uses: int = 1,
        **params: Param,
    ) -> None:
        """Values by ``formula`` from the last ``uses`` values."""
        self.header = (Sym("n"), Sym(f"{self.x.name}_n"))
        for k, v in enumerate(values):
            self.listed.append(Eq(self.name(k), v.node))
            self.rows.append((Int(k), v.node))
        limit = self.count if self.count is not None else MAX_ITERATIONS
        for _ in range(limit):
            k = len(values)
            if number(self.at(self.f, values[-1])) == 0 and self.count is None:
                break  # an exact root: the next value is the same
            rhs = formula(values)
            found = value_of(rhs)
            if found is None:
                raise MethodError("iteration-undefined", "a value is not defined")
            v = found
            if abs(v.q) > BOUND:
                raise MethodError("iteration-diverges", "the values grow without bound")
            lhs = self.name(k)
            used: list[Expr] = [Eq(self.name(i), values[i].node) for i in range(k - uses, k)]
            self.go(
                rule_id, key, Eq(lhs, rhs), v.statement(lhs), previous=side_by_side(used), **params
            )
            values.append(v)
            self.listed.append(v.statement(lhs))
            self.rows.append((Int(k), v.node))
            if self.count is None and rounded(values[-2].q, AGREE) == rounded(v.q, AGREE):
                break
        else:
            if self.count is None:
                raise MethodError(
                    "iteration-no-convergence", "the values do not agree after 60 iterations"
                )
        self.last = values[-1]
        self.answer = self.listed[-1]

    # -- bisection ------------------------------------------------------------------------------
    def bisection(self, bracket: tuple[Fraction, Fraction] | None) -> None:
        self.zero_form()
        if bracket is None:
            a, b = self.sign_change()
            interval = Interval(exact(a).node, exact(b).node, False, False)
            sign_a = self.show_signs(a, b, "num.start", "num-start-bracket", interval=interval)
        else:
            a, b = bracket
            interval = Interval(exact(a).node, exact(b).node, False, False)
            if self.scanner.domain(a, b) != "inside" or self.scanner.value(a, b) is None:
                raise MethodError("iteration-bracket-domain", "f is not defined on the interval")
            if not self._changes_sign(a, b):
                raise MethodError("iteration-bracket-sign", "f does not change sign")
            sign_a = self.show_signs(a, b, "num.bracket", "num-bracket", interval=interval)
        self.header = (
            Sym("n"),
            Sym("a_n"),
            Sym("b_n"),
            Sym("m_n"),
            Apply(F, (Sym("m_n"),)),
        )
        lo, hi = exact(a), exact(b)
        limit = self.count if self.count is not None else MAX_ITERATIONS
        m = lo
        for k in range(1, limit + 1):
            middle = Frac(Add((lo.node, hi.node)), Int(2))
            found = value_of(middle)
            assert found is not None
            m = found
            if not lo.q < m.q < hi.q:
                break  # the interval is too small to halve at this precision
            fm_expr = self.at(self.f, m)
            fm = _signed(fm_expr)
            if fm is None:
                raise MethodError("iteration-undefined", "f is not defined at a midpoint")
            name, value = self.name(k, "m"), Apply(F, (self.name(k, "m"),))
            before = side_by_side([Eq(name, middle), Eq(value, fm_expr)])
            after = side_by_side([m.statement(name), fm.statement(value)])
            interval = Interval(lo.node, hi.node, False, False)
            row = (Int(k), lo.node, hi.node, m.node, fm.node)
            self.listed.extend(
                (
                    Eq(self.name(k, "a"), lo.node),
                    Eq(self.name(k, "b"), hi.node),
                    m.statement(name),
                    fm.statement(value),
                )
            )
            self.rows.append(row)
            if fm.q == 0:
                self.go(
                    "num.bisection_step", "num-bisection-root", before, after, interval=interval
                )
                break
            if (fm.q > 0) == (sign_a > 0):
                side, lo = "right", m
                kept = Interval(m.node, hi.node, False, False)
            else:
                side, hi = "left", m
                kept = Interval(lo.node, m.node, False, False)
            self.go(
                "num.bisection_step",
                f"num-bisection-{side}",
                before,
                after,
                interval=interval,
                kept=kept,
                a=self.rows[-1][1],
            )
            if self.count is None and rounded(lo.q, AGREE) == rounded(hi.q, AGREE):
                break
        else:
            if self.count is None:
                raise MethodError(
                    "iteration-no-convergence", "the interval does not shrink to 6 places"
                )
        self.last = m
        self.answer = self.listed[-2]  # the last midpoint

    # -- the table and the root -------------------------------------------------------------
    def finish(self) -> Derivation:
        assert self.answer is not None and self.last is not None
        table = Table(self.header, tuple(self.rows))
        self.go("num.table", "num-table", side_by_side(self.listed), table)
        result = self.answer
        if self.count is None:
            result = self.root(self.last)
        return Derivation(self.goal, result, tuple(self.steps), float(len(self.steps)))

    def root(self, last: Value) -> Expr:
        """``x \\approx d``: one solution within half a unit of the last
        digit of ``d`` (``num.root``), to as many places up to :data:`AGREE`
        as interval arithmetic confirms; ``x = c`` when the last value
        makes ``f`` exactly 0."""
        if last.exact and rational_value(self.at(self.f, last)) == 0:
            h = Fraction(1, 2 * 10**AGREE)
            lo, hi = decimal(last.q - h, AGREE + 1), decimal(last.q + h, AGREE + 1)
            answer: Expr = Eq(self.x, last.node)
            before = And((self.goal, In(self.x, Interval(lo, hi, True, True))))
            self.go("num.root", "num-root-exact", before, answer, value=last.node, answer=answer)
            return answer
        for places in range(AGREE, 0, -1):
            d = rounded(last.q, places)
            h = Fraction(1, 2 * 10**places)
            if self.scanner.classify(d - h, d + h) != "one":
                continue
            lo, hi = decimal(d - h, places + 1), decimal(d + h, places + 1)
            answer = Approx(self.x, decimal(d, places))
            before = And((self.goal, In(self.x, Interval(lo, hi, True, True))))
            key = "num-root" if places == AGREE else "num-root-fewer"
            self.go("num.root", key, before, answer, places=places, lo=lo, hi=hi, answer=answer)
            return answer
        raise MethodError("iteration-no-root", "no root is confirmed near the last value")


# -- numbers ------------------------------------------------------------------------------------
def _difference(goal: Eq) -> Expr:
    """``f`` with ``f(x) = 0`` for the equation: every term on the left."""
    if goal.rhs == Int(0):
        return goal.lhs
    left = list(goal.lhs.terms) if isinstance(goal.lhs, Add) else [goal.lhs]
    right = goal.rhs
    return Add((*left, right.arg if isinstance(right, Neg) else Neg(right)))


def _nearest_first() -> list[int]:
    """``0, -1, 1, -2, 2, …``: the left ends of ``[k, k+1]`` in
    ``[-SEARCH, SEARCH]``, nearest 0 first."""
    out: list[int] = []
    for k in range(SEARCH):
        out.extend((k, -k - 1))
    return out


def _signed(e: Expr) -> Value | None:
    """The value of ``e`` with places enough to show its sign (exact 0 when
    it is 0; 0 to :data:`MAX_SIGN_PLACES` places when that cannot be told)."""
    places = PLACES
    while True:
        v = value_of(e, places)
        if v is None or v.q != 0 or v.exact or places >= MAX_SIGN_PLACES:
            return v
        places += 4


__all__ = ["AGREE", "PLACES", "MethodError", "solve_method"]
