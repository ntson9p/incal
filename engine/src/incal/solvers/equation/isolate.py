r"""Isolating the unknown, or a power of it, by inverse operations
(docs/06 §4): equations ``a x^n + b = c x^n + d`` once each side is
multiplied out. ``n = 1`` is a linear equation; ``n \geq 2`` ends with a
root (``x^2 = 4``, ``x^3 = -8``).

The steps, each only when it changes something:

1. multiply out and collect like terms on each side (``eq.simplify_sides``);
   then subtract the other terms that both sides share (``eq.cancel``,
   as in ``x^2 + x = x^2 + 3``);
2. swap the sides when only the right one has the unknown
   (``eq.swap_sides``);
3. move the terms with the unknown to the left (``eq.move_unknown``);
4. move the numbers to the right (``eq.move_number``);
5. divide by the coefficient, or multiply by its reciprocal
   (``eq.divide``);
6. for ``n \geq 2``, take the root (``eq.root``).

When the unknown cancels (``n = 1``), the statement left is true for every
real number (``eq.identity``) or for none (``eq.contradiction``).
"""

from __future__ import annotations

from fractions import Fraction

import mpmath

from incal.algebra import poly
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Param, Step
from incal.ir.build import add, mul, num
from incal.ir.nodes import EMPTY_SET, REALS, Const, Eq, Expr, Frac, In, Int, Neg, Or, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.solvers.equation.common import (
    coefficient,
    equation,
    is_polynomial,
    plain,
    polynomial,
    sides,
    step,
)
from incal.solvers.equation.values import nth_root
from incal.solvers.integral.common import as_poly
from incal.verify.evaluate import mp_value
from incal.verify.relations import ZERO_TOL

MAX_ROOT_INDEX = 12
"""The highest power ``x^n = k`` solved by a root here."""


def solve_linear(goal: Eq, x: Sym, ctx: Context) -> Derivation | None:
    """Steps for an equation of degree at most 1 in ``x``, else ``None``."""
    return isolate(goal, x, 1)


def solve_power(goal: Eq, x: Sym, ctx: Context) -> Derivation | None:
    """Steps for ``a x^n + b = c x^n + d`` with ``n \\geq 2`` (other terms
    cancelling), else ``None``."""
    found = sides(goal, x)
    if found is None:
        return power_of_number(goal, x)
    n = poly.degree(poly.sub(*found))
    if n < 2 or n > MAX_ROOT_INDEX:
        return None
    return isolate(goal, x, n)


def power_of_number(goal: Eq, x: Sym) -> Derivation | None:
    """``x^n = k`` for a real number ``k`` that is not rational, such as
    ``x^2 = \\frac{5 + \\sqrt{17}}{2}`` (from a quadratic in ``x^2``): the
    root, when the sign of ``k`` is clear at 50 digits."""
    power, k = goal.lhs, goal.rhs
    if not (isinstance(power, Pow) and power.base == x) or k.free_symbols():
        return None
    n = rational_value(power.exp)
    if n is None or n.denominator != 1 or not 2 <= n <= MAX_ROOT_INDEX:
        return None
    sign = _sign(k)
    if sign is None or (sign < 0 and n % 2):
        return None
    params: dict[str, Param] = {"x": x, "power": power, "k": k, "n": int(n)}
    new: Eq | In | Or
    if sign < 0:
        new, key = In(x, EMPTY_SET), "eq-root-negative"
    else:
        r = _root_of(k, int(n))
        params["root"] = r
        if n % 2:
            new, key = Eq(x, r), "eq-cube-root" if n == 3 else "eq-odd-root"
        else:
            new, key = Or((Eq(x, r), Eq(x, Neg(r)))), "eq-square-root" if n == 2 else "eq-even-root"
    root = step("eq.root", key, goal, new, params)
    return Derivation(goal, new, (root,), 1.0)


def _root_of(k: Expr, n: int) -> Expr:
    """``\\sqrt[n]{k}``, written as a power when ``k = a^m`` (``e^2`` gives
    ``e``, ``e^3`` under a square root ``e^{3/2}``)."""
    if isinstance(k, Pow) and isinstance(k.base, Const):
        m = rational_value(k.exp)
        if m is not None:
            q = m / n
            return k.base if q == 1 else Pow(k.base, num(q))
    return Root(k, Int(n))


def solve_constant(goal: Eq, x: Sym, ctx: Context) -> Derivation | None:
    """Steps for ``a x^n + b = K``: rational ``a ≠ 0`` and ``b``, and a real
    constant ``K`` that is not a rational number (``x + 1 = \\ln 5``,
    ``x^2 = e^2``), or ``None``."""
    lhs, rhs = goal.lhs, goal.rhs
    steps: list[Step] = []
    current = goal
    if lhs.free_of(x) and not rhs.free_of(x):
        lhs, rhs = rhs, lhs
        current = Eq(lhs, rhs)
        steps.append(step("eq.swap_sides", "eq-swap-sides", goal, current, level=Level.MINOR))
    if not rhs.free_of(x) or rhs.free_symbols() or rational_value(rhs) is not None:
        return None
    if not is_polynomial(lhs, x):
        return None
    p = as_poly(lhs, x)
    if p is None or poly.degree(p) < 1:
        return None
    n = poly.degree(p)
    if any(c for i, c in enumerate(p) if i not in (0, n)) or n > MAX_ROOT_INDEX:
        return None
    if _sign(rhs) is None:
        return None  # not a real number clearly away from 0

    def go(new: Eq, rule_id: str, message: str, params: dict[str, Param] | None = None) -> None:
        nonlocal current
        level = Level.MINOR if rule_id == "eq.simplify_sides" else Level.MAJOR
        steps.append(step(rule_id, message, current, new, params, level=level))
        current = new

    unknown: Expr = x if n == 1 else Pow(x, Int(n))
    a, b = p[n], p[0]
    if not plain(lhs, x):
        go(Eq(polynomial(p, x), rhs), "eq.simplify_sides", "eq-simplify-sides")
    value = rhs
    if b != 0:
        value = add(rhs, num(-b))
        message = "eq-subtract" if b > 0 else "eq-add"
        go(
            Eq(mul(num(a), unknown) if a != 1 else unknown, value),
            "eq.move_number",
            message,
            {"term": num(abs(b))},
        )
    if a != 1:
        if a == -1:
            value, message, c = Neg(value), "eq-multiply", Fraction(-1)
        elif a.denominator == 1 and a > 0:
            value, message, c = Frac(value, num(a)), "eq-divide", a
        elif a.denominator == 1:
            value, message, c = Neg(Frac(value, num(-a))), "eq-divide", a
        else:
            value, message, c = mul(num(1 / a), value), "eq-multiply", 1 / a
        go(Eq(unknown, value), "eq.divide", message, {"c": num(c)})
    if n > 1:
        found = power_of_number(Eq(unknown, value), x)
        if found is None:
            return None
        steps.extend(found.steps)
        return Derivation(goal, found.result, tuple(steps), float(len(steps)))
    if not steps:
        return Derivation.identity(goal)
    return Derivation(goal, current, tuple(steps), float(len(steps)))


def _sign(k: Expr) -> int | None:
    """The sign of the real number ``k`` at 50 digits, when it is clearly
    not 0."""
    with mpmath.workdps(50):
        value = mp_value(k, {})
        if value is None or abs(mpmath.im(value)) > ZERO_TOL:
            return None
        real = mpmath.re(value)
        if abs(real) <= ZERO_TOL:
            return None
        return 1 if real > 0 else -1


def _monomial(c: Fraction, n: int) -> poly.Poly:
    """``c x^n`` as a polynomial."""
    return poly.trim([Fraction(0)] * n + [c])


def isolate(goal: Eq, x: Sym, n: int) -> Derivation | None:
    """Steps that isolate ``x^n``, or ``None`` when the two sides differ in
    other terms than ``x^n`` and numbers."""
    found = sides(goal, x)
    if found is None:
        return None
    left, right = found
    difference = poly.sub(left, right)
    if any(c for i, c in enumerate(difference) if i not in (0, n)):
        return None
    if n > 1 and coefficient(difference, n) == 0:
        return None
    unknown: Expr = x if n == 1 else Pow(x, Int(n))
    steps: list[Step] = []
    current: Eq = goal

    def go(
        new: Eq | In | Or,
        rule_id: str,
        message: str,
        params: dict[str, Param] | None = None,
        level: Level = Level.MAJOR,
    ) -> None:
        nonlocal current
        steps.append(step(rule_id, message, current, new, params, level=level))
        if isinstance(new, Eq):
            current = new

    def written(b: Fraction, a: Fraction, d: Fraction, c: Fraction) -> Eq:
        """``a x^n + b = c x^n + d``."""
        return equation(
            poly.add(_monomial(a, n), _monomial(b, 0)),
            poly.add(_monomial(c, n), _monomial(d, 0)),
            x,
        )

    if not (plain(goal.lhs, x) and plain(goal.rhs, x)):
        go(equation(left, right, x), "eq.simplify_sides", "eq-simplify-sides", level=Level.MINOR)
    if not difference:
        go(In(x, REALS), "eq.identity", "eq-identity", {"x": x})
        return Derivation(goal, steps[-1].after, tuple(steps), float(len(steps)))
    shared = poly.trim([c if i not in (0, n) else Fraction(0) for i, c in enumerate(left)])
    if shared:
        left, right = poly.sub(left, shared), poly.sub(right, shared)
        go(equation(left, right, x), "eq.cancel", "eq-cancel", {"term": polynomial(shared, x)})
    a, b = coefficient(left, n), coefficient(left, 0)
    c, d = coefficient(right, n), coefficient(right, 0)
    if a == 0 and c != 0:
        a, b, c, d = c, d, a, b
        go(written(b, a, d, Fraction(0)), "eq.swap_sides", "eq-swap-sides", level=Level.MINOR)
    if c != 0:
        term = mul(num(abs(c)), unknown) if abs(c) != 1 else unknown
        message = "eq-subtract" if c > 0 else "eq-add"
        a -= c
        go(written(b, a, d, Fraction(0)), "eq.move_unknown", message, {"term": term})
        c = Fraction(0)
    if a == 0:
        if b == d:
            go(In(x, REALS), "eq.identity", "eq-identity", {"x": x})
        else:
            go(In(x, EMPTY_SET), "eq.contradiction", "eq-contradiction", {"x": x})
        return Derivation(goal, steps[-1].after, tuple(steps), float(len(steps)))
    if b != 0:
        message = "eq-subtract" if b > 0 else "eq-add"
        go(
            written(Fraction(0), a, d - b, Fraction(0)),
            "eq.move_number",
            message,
            {"term": num(abs(b))},
        )
        d -= b
    k = d / a
    if a != 1:
        solved = Eq(unknown, num(k))
        if a == -1:
            go(solved, "eq.divide", "eq-multiply", {"c": num(Fraction(-1))})
        elif a.denominator == 1:
            go(solved, "eq.divide", "eq-divide", {"c": num(a)})
        else:
            go(solved, "eq.divide", "eq-multiply", {"c": num(1 / a)})
    if n > 1:
        root, key, params = _root(x, n, k)
        go(root, "eq.root", key, params)
    if not steps:
        return Derivation.identity(goal)
    return Derivation(goal, steps[-1].after, tuple(steps), float(len(steps)))


def _root(x: Sym, n: int, k: Fraction) -> tuple[Eq | In | Or, str, dict[str, Param]]:
    """The real solutions of ``x^n = k``, with the message that says why."""
    params: dict[str, Param] = {"x": x, "power": Pow(x, Int(n)), "k": num(k), "n": n}
    if k == 0:
        return Eq(x, Int(0)), "eq-root-zero", params
    if n % 2 == 0:
        if k < 0:
            return In(x, EMPTY_SET), "eq-root-negative", params
        r = nth_root(k, n)
        key = "eq-square-root" if n == 2 else "eq-even-root"
        return Or((Eq(x, r), Eq(x, Neg(r)))), key, {**params, "root": r}
    r = nth_root(abs(k), n)
    value = r if k > 0 else Neg(r)
    key = "eq-cube-root" if n == 3 else "eq-odd-root"
    return Eq(x, value), key, {**params, "root": value}
