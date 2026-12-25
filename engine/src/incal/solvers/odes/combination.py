r"""A combination of ``x`` and ``y`` as the new unknown (ADR-0020 §6): ``u = \psi(x, y)`` with
``u' = \psi_x + \psi_y y'``, when the equation leaves only ``x`` and ``u`` on the right side,
and the equation for ``u`` is separable or linear.

The combinations that are tried stand in the equation, or its form shows them:

* a function of ``y``: ``u = e^y`` for ``y' + 1 = 4e^{-y}\sin x``;
* ``u = x^k y`` when ``\frac{xy'}{y}`` depends on this product only, ``u = x^2 y^3`` in the
  same way, and ``u = \frac{y}{x}`` for ``y' = \frac{y}{x} + f(x) G(\frac{y}{x})``;
* a sum with ``y`` or ``y^2``: ``u = x^2 + y^2`` for ``x + yy' = x(x^2 + y^2)^2``."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import dataclass
from fractions import Fraction
from typing import Final

import mpmath

from incal.algebra.terms import expand
from incal.core.steps import Step
from incal.ir.build import num, power
from incal.ir.nodes import Add, Apply, Eq, Expr, Frac, Int, Mul, Neg, Or, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.integral.common import derivative as derived
from incal.solvers.odes.common import (
    ONE,
    PM,
    ZERO,
    E,
    Question,
    Solution,
    either,
    equations,
    linear_in,
    minus,
    neat,
    product,
    quotient,
    size,
    total,
)
from incal.solvers.odes.reading import slope_of
from incal.solvers.odes.separable import finished
from incal.solvers.odes.separate import separate
from incal.solvers.odes.substitution import New, back_in, in_x_and_y, new_question, solve_for
from incal.verify.evaluate import mp_value
from incal.verify.intervals import derivative

INVERSE: Final = {"ln": "exp", "tan": "arctan"}
CANDIDATES: Final = 6
HIGHEST: Final = 6
PLACES: Final = (
    (Fraction(13, 10), Fraction(7, 10)),
    (Fraction(17, 10), Fraction(12, 10)),
    (Fraction(6, 10), Fraction(19, 10)),
)


@dataclass(frozen=True)
class _Way:
    """``u = psi``, how an expression is written with ``u``, and ``y`` from ``u``."""

    psi: Expr
    written: Callable[[Expr, Expr], Expr]
    """The expression with ``u`` in place of ``y``."""
    solved: Callable[[Expr], tuple[Expr, ...]]
    """``y`` for ``u = f``; nothing when no real ``y`` belongs to it."""


def combination(q: Question) -> Iterator[Solution]:
    """``u = \\psi(x, y)`` for the combinations that the equation shows."""
    s = slope_of(q)
    if s is None or s.g.free_of(q.y) or s.g.free_of(q.x):
        return
    seen: list[Expr] = []
    for way in _ways(q, s.g):
        if way.psi in seen or len(seen) >= CANDIDATES:
            continue
        seen.append(way.psi)
        yield from _through(q, s.g, way)


def _through(q: Question, g: Expr, way: _Way) -> Iterator[Solution]:
    by_x, by_y = _slope(way.psi, q.x), _slope(way.psi, q.y)
    if by_x is None or by_y is None:
        return
    u = q.names.copy().new("u v w z")
    value = _without_y(way.written(neat(total(by_x, product(by_y, g))), u), q)
    if value is None or not _is_easy(value, q.x, u):
        return
    s = slope_of(q)
    assert s is not None
    steps = list(s.steps)
    last = steps[-1].after if steps else q.ode.equations[0]

    def equation(new: Question) -> Eq:
        return new.eq(new.slope, substitute(value, {u: new.y}))

    rate = q.said(total(by_x, product(by_y, q.slope)))
    new = new_question(q, way.psi, equation, "combination", last, {"rate": rate})
    for found in solve_for(new):
        done = _returned(q, new, way, found)
        if done is not None:
            parts, own = done
            tidy = in_x_and_y(q, parts, q.x, found.constants)
            if tidy is not None:
                before, (parts, key) = either(parts), tidy
                params = {"c": found.constants[0], "front": q.x}
                own = (*own, q.fact("solve", before, either(parts), params, key=key))
            yield finished(q, (*steps, *own), parts, (), found.conditions, found.constants)


def _slope(e: Expr, v: Sym) -> Expr | None:
    found = derived(e, v)
    return None if found is None else neat(found.result)


def _without_y(e: Expr, q: Question) -> Expr | None:
    for way in (neat(e), neat(expand(e))):
        if way.free_of(q.y):
            return way
    return None


def _is_easy(value: Expr, x: Sym, u: Sym) -> bool:
    """Separable or linear."""
    if value.free_of(x) or separate(value, x, u) is not None:
        return True
    line = linear_in(expand(value), u)
    return line is not None and all(e.free_of(u) for e in line)


def _returned(
    q: Question, new: New, way: _Way, found: Solution
) -> tuple[tuple[Expr, ...], tuple[Step, ...]] | None:
    """The answer for ``y``."""
    back: list[Expr] = []
    solved: list[Expr] = []
    for part in found.parts:
        again = back_in(new, part)
        eqs = equations(part)
        if any(eq.lhs != new.u for eq in eqs):
            back.append(again)
            solved.append(again)
            continue
        values = [v for eq in eqs for v in way.solved(eq.rhs)]
        if not values:  # e^y = 0
            continue
        if values == [ZERO]:  # x^2 y^3 = 0
            again = q.eq(q.y, ZERO)
        back.append(again)
        sides = tuple(q.eq(q.y, neat(v)) for v in values)
        solved.append(sides[0] if len(sides) == 1 else Or(sides, PM))
    if not back:
        return None
    params: dict[str, Expr | str | int] = {"u": new.q.y, "psi": q.said(way.psi)}
    before = found.steps[-1].after
    steps = [*found.steps, q.fact("back", before, either(tuple(back)), params)]
    if back != solved:
        steps.append(q.fact("solve", either(tuple(back)), either(tuple(solved)), key="solve-y"))
    return tuple(solved), tuple(steps)


# -- the combinations ------------------------------------------------------------------------------
def _ways(q: Question, g: Expr) -> Iterator[_Way]:
    yield from _functions_of_y(q, g)
    for k in _powers_of_x(q, g):
        yield _times_power(q, int(k)) if k.denominator == 1 else _two_powers(q, k)
    yield from _sums(q, g)


def _functions_of_y(q: Question, g: Expr) -> Iterator[_Way]:
    rates = [
        a
        for _, n in g.walk()
        if isinstance(n, Pow)
        and n.base == E
        and (line := linear_in(n.exp, q.y)) is not None
        and (a := rational_value(line[0])) is not None
        and a
    ]
    if rates:
        yield _exponential(q, min(abs(a) for a in rates))
    for _, n in g.walk():
        if isinstance(n, Apply) and n.fn in INVERSE and n.args == (q.y,):
            yield _function(q, n)


def _exponential(q: Question, k: Fraction) -> _Way:
    """``u = e^{ky}``"""

    def written(e: Expr, u: Expr) -> Expr:
        kids = e.children()
        if isinstance(e, Pow) and e.base == E:
            line = linear_in(e.exp, q.y)
            a = None if line is None else rational_value(line[0])
            if line is not None and a:
                rest = power(E, line[1]) if line[1] != ZERO else ONE
                return product(_whole_power(u, a / k), rest)
        return e.rebuild(tuple(written(c, u) for c in kids)) if kids else e

    def solved(f: Expr) -> tuple[Expr, ...]:
        known = rational_value(f)
        if known is not None and known <= 0:
            return ()
        return (quotient(Apply("ln", (f,)), num(k)),)

    return _Way(power(E, product(num(k), q.y)), written, solved)


def _whole_power(u: Expr, n: Fraction) -> Expr:
    if n < 0:
        return Frac(ONE, _whole_power(u, -n))
    return u if n == 1 else Pow(u, num(n))


def _function(q: Question, psi: Apply) -> _Way:
    """``u = \\ln y`` or ``u = \\tan y``"""

    def written(e: Expr, u: Expr) -> Expr:
        return substitute(e, {psi: u})

    def solved(f: Expr) -> tuple[Expr, ...]:
        return (power(E, f),) if psi.fn == "ln" else ()

    return _Way(psi, written, solved)


def _x_to(q: Question, k: int) -> Expr:
    return q.x if k == 1 else power(q.x, k)


def _powers_of_x(q: Question, g: Expr) -> Iterator[Fraction]:
    """``k`` for ``u = x^k y``, and ``\\frac{2}{3}`` for ``u = x^2 y^3``"""
    k = _same_everywhere(q, g)
    if k is not None and k != -1:
        yield k
    for _, n in g.walk():
        if isinstance(n, (Mul, Frac)) and (one := _power_beside(n, q)) not in {None, 0, k}:
            assert one is not None
            yield Fraction(one)
    yield Fraction(-1)


def _power_beside(e: Expr, q: Question) -> int | None:
    """``k`` for ``c\\,x^k y``"""
    line = linear_in(e, q.y)
    if line is None or line[1] != ZERO:
        return None
    a = neat(product(line[0], q.x))
    rate = derivative(line[0], q.x)
    k = rational_value(neat(quotient(product(q.x, rate), line[0]))) if a != ZERO else None
    return int(k) if k is not None and k.denominator == 1 and abs(k) <= HIGHEST else None


def _same_everywhere(q: Question, g: Expr) -> Fraction | None:
    """``k`` with ``\\frac{xy'}{y} = G(x^k y)``: then ``xG_x = kyG_y`` at every place."""
    h = quotient(product(q.x, g), q.y)
    by_x, by_y = derivative(h, q.x), derivative(h, q.y)
    letters = {s: Fraction(3 + 2 * i, 7) for i, s in enumerate(q.ode.letters)}
    found: set[Fraction] = set()
    for a, b in PLACES:
        env = {
            **letters,
            q.x: mpmath.mpf(a.numerator) / a.denominator,
            q.y: mpmath.mpf(b.numerator) / b.denominator,
        }
        one, two = mp_value(by_x, env), mp_value(by_y, env)
        if one is None or two is None or two == 0:
            continue
        k = env[q.x] * one / (env[q.y] * two)
        near = Fraction(float(mpmath.re(k))).limit_denominator(HIGHEST)
        if abs(k - mpmath.mpf(near.numerator) / near.denominator) > 1e-9:
            return None
        found.add(near)
    if len(found) != 1:
        return None
    (one_k,) = found
    return one_k if 0 < abs(one_k.numerator) <= HIGHEST else None


def _times_power(q: Question, k: int) -> _Way:
    """``u = x^k y``"""
    front = _x_to(q, k) if k > 0 else quotient(ONE, _x_to(q, -k))
    other = quotient(ONE, _x_to(q, k)) if k > 0 else _x_to(q, -k)

    def written(e: Expr, u: Expr) -> Expr:
        return substitute(e, {q.y: product(other, u)})

    def solved(f: Expr) -> tuple[Expr, ...]:
        return (product(other, f),)

    psi = product(front, q.y) if k > 0 else quotient(q.y, _x_to(q, -k))
    return _Way(psi, written, solved)


def _two_powers(q: Question, k: Fraction) -> _Way:
    """``u = x^m y^n`` for ``k = \\frac{m}{n}``, when only powers of ``y^n`` are left"""
    m, n = k.numerator, k.denominator
    front, other = _x_to(q, abs(m)), quotient(ONE, _x_to(q, abs(m)))
    if m < 0:
        front, other = other, front
    whole = Pow(q.y, num(n))

    def written(e: Expr, u: Expr) -> Expr:
        put: dict[Expr, Expr] = {}
        for _, node in e.walk():
            j = rational_value(node.exp) if isinstance(node, Pow) and node.base == q.y else None
            if j is not None and j % n == 0:
                put[node] = power(product(other, u), int(j / n))
        return substitute(e, put)

    def solved(f: Expr) -> tuple[Expr, ...]:
        inside = neat(product(other, f))
        root = Root(inside, Int(n)) if inside != ZERO else ZERO
        if n % 2 or inside == ZERO:
            return (root,)
        return (root, Neg(root)) if _is_real_somewhere(q, inside, f) else ()

    psi = product(front, whole) if m > 0 else quotient(whole, _x_to(q, -m))
    return _Way(psi, written, solved)


def _sums(q: Question, g: Expr) -> Iterator[_Way]:
    for _, n in (*q.equation.walk(), *g.walk()):
        if not isinstance(n, Add) or n.free_of(q.x) or n.free_of(q.y):
            continue
        if not n.free_of(q.slope):
            continue
        line = linear_in(n, q.y)
        if line is not None:
            if rational_value(line[0]) is not None and line[1].free_of(q.y):
                yield _sum_with_y(q, n, *line)
            continue
        letter = Sym("square#y")
        squares = substitute(n, {Pow(q.y, Int(2)): letter})
        line = linear_in(squares, letter)
        if line is not None and all(e.free_of(q.y) and e.free_of(letter) for e in line):
            a = rational_value(line[0])
            if a:
                yield _sum_with_square(q, n, a, line[1])


def _sum_with_y(q: Question, psi: Expr, a: Expr, rest: Expr) -> _Way:
    """``u = ay + f(x)``"""

    def value(u: Expr) -> Expr:
        return quotient(total(u, minus(rest)), a)

    def written(e: Expr, u: Expr) -> Expr:
        return substitute(substitute(e, {psi: u}), {q.y: value(u)})

    def solved(f: Expr) -> tuple[Expr, ...]:
        out = neat(value(f))
        return (min((out, neat(expand(out))), key=size),)

    return _Way(psi, written, solved)


def _sum_with_square(q: Question, psi: Expr, a: Fraction, rest: Expr) -> _Way:
    """``u = ay^2 + f(x)``"""

    def value(u: Expr) -> Expr:
        return quotient(total(u, minus(rest)), num(a))

    def written(e: Expr, u: Expr) -> Expr:
        e = substitute(e, {psi: u})
        put: dict[Expr, Expr] = {}
        for _, n in e.walk():
            k = rational_value(n.exp) if isinstance(n, Pow) and n.base == q.y else None
            if k is not None and k % 2 == 0:
                put[n] = power(value(u), int(k / 2))
        return substitute(e, put)

    def solved(f: Expr) -> tuple[Expr, ...]:
        square = min((neat(value(f)), neat(expand(value(f)))), key=size)
        root = Root(square)
        return (root, Neg(root)) if _is_real_somewhere(q, square, f) else ()

    return _Way(psi, written, solved)


def _is_real_somewhere(q: Question, square: Expr, f: Expr) -> bool:
    """``y^2 = -x^2`` has no solution. With a constant in it the checks decide."""
    if any(s not in {q.x, *q.ode.letters} for s in free_letters(f)):
        return True
    letters = {s: Fraction(3 + 2 * i, 7) for i, s in enumerate(q.ode.letters)}
    for a, b in PLACES:
        for place in (a, b, -a, -b):
            value = mp_value(
                square, {**letters, q.x: mpmath.mpf(place.numerator) / place.denominator}
            )
            if value is not None and mpmath.im(value) == 0 and mpmath.re(value) > 0:
                return True
    return False


__all__ = ["combination"]
