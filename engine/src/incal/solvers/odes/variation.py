r"""One solution of a linear equation by variation of parameters (P5.11).

With the solutions ``y_1, …, y_n`` of the equation with 0 on the right side, ``y_p = u_1 y_1
+ … + u_n y_n`` is a solution when ``\sum u_i' y_i^{(k)} = 0`` for ``k < n - 1`` and ``\sum
u_i' y_i^{(n-1)} = f``, where ``f`` is the right side after a division by the factor of
``y^{(n)}``. Cramer's rule gives the ``u_i'`` with the Wronskian below, and the ``u_i`` are
their integrals."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import replace

from incal.algebra.simplify import simplified
from incal.algebra.terms import expand
from incal.core.steps import Step
from incal.ir.build import num
from incal.ir.nodes import Apply, Derivative, Eq, Expr, Meta, Sym
from incal.solvers.integral.common import derivative
from incal.solvers.odes.common import (
    ONE,
    ZERO,
    Question,
    evaluated,
    functions,
    minus,
    neat,
    product,
    quotient,
    shortest,
    size,
    terms_of,
    total,
)
from incal.solvers.odes.higher_form import Linear
from incal.solvers.odes.undetermined import listed


def variation(form: Linear, basis: Sequence[Expr], eq: Eq, name: str) -> tuple[Expr, Step] | None:
    """The solution ``y_p``, and the step that finds it."""
    q = form.q
    x, n = q.x, form.order
    rows = _rates_of(basis, x, n - 1)
    if rows is None:
        return None
    f = neat(quotient(form.g, form.a[-1]))
    steps: list[Step] = []
    if form.a[-1] != ONE:
        divided = form.times(neat(quotient(ONE, form.a[-1])), "arrange-over")
        standard = divided.equation_for(name, divided.g)
        lead = {"factor": form.a[-1]}
        steps.append(q.fact("leading", eq, standard, lead))
        f = divided.g
    w = _short(determinant(rows))
    letter = q.names.copy().new("W V Z")
    named = tuple((f"y{i}", Eq(numbered("y", i, q), y)) for i, y in enumerate(basis, 1))
    said = {"W": letter, "first": named[0][1], "last": named[-1][1]}
    key = "wronskian-two" if n == 2 else "wronskian"
    wronskian = q.fact("wronskian", eq, Eq(letter, w), said, key=key)
    steps.append(replace(wronskian, bindings=named))
    slopes = [_slope(rows, i, f, w) for i in range(n)]
    unknown = [numbered("u", i, q) for i in range(1, n + 1)]
    rates = listed([Eq(_rate_of(u, x), s) for u, s in zip(unknown, slopes, strict=True)])
    function = form.named(name).function(name)
    params: dict[str, Expr | str | int] = {"f": f, "W": letter, "y_p": function}
    key = "rates" if n == 2 else "rates-many"
    steps.append(q.fact("rates", steps[-1].after, rates, params, key=key))
    values: list[Expr] = []
    inner: list[Step] = []
    for s in slopes:
        found = q.antiderivative(s, x)
        if found is None:
            return None
        values.append(found[0])
        inner += found[1]
    integrals = listed([Eq(u, v) for u, v in zip(unknown, values, strict=True)])
    steps.append(q.fact("rate-integrals", rates, integrals, {}, tuple(inner)))
    value = _without_solutions(_joined(values, basis), basis, x)
    whole = {"y_p": function, "sum": total(*(product(u, y) for u, y in _named_pairs(q, n)))}
    return value, q.fact("variation", eq, Eq(function, value), whole, tuple(steps))


def _named_pairs(q: Question, n: int) -> list[tuple[Expr, Expr]]:
    return [(numbered("u", i, q), numbered("y", i, q)) for i in range(1, n + 1)]


def numbered(letter: str, i: int, q: Question) -> Apply:
    """``u_1``, a function of ``x``"""
    return Apply(f"{letter}_{i}", (q.x,), Meta(hints=("dependent",)))


def _rate_of(u: Expr, x: Sym) -> Expr:
    return Derivative(u, x, 1, Meta(hints=("prime",)))


def _rates_of(basis: Sequence[Expr], x: Sym, order: int) -> list[list[Expr]] | None:
    """The rows ``y_1, …, y_n``, ``y_1', …, y_n'``, …"""
    rows = [list(basis)]
    for _ in range(order):
        found = [derivative(e, x) for e in rows[-1]]
        if any(d is None for d in found):
            return None
        rows.append([_short(d.result) for d in found if d is not None])
    return rows


def determinant(rows: Sequence[Sequence[Expr]]) -> Expr:
    if not rows:
        return ONE
    if len(rows) == 1:
        return rows[0][0]
    terms = []
    for j, e in enumerate(rows[0]):
        smaller = [[*r[:j], *r[j + 1 :]] for r in rows[1:]]
        term = product(e, determinant(smaller))
        terms.append(term if j % 2 == 0 else minus(term))
    return total(*terms)


def _slope(rows: Sequence[Sequence[Expr]], i: int, f: Expr, w: Expr) -> Expr:
    """``u_i' = \\frac{W_i}{W}``: the column ``i`` replaced by ``0, …, 0, f``."""
    n = len(rows)
    minor = [[*r[:i], *r[i + 1 :]] for r in rows[:-1]]
    sign = num(1 if (n - 1 + i) % 2 == 0 else -1)
    top = _short(determinant(minor))
    return _short(product(sign, quotient(product(top, f), w)))


def _short(e: Expr) -> Expr:
    """The shortest form; ``\\cos^2 x + \\sin^2 x`` is 1."""
    e = evaluated(e)
    ways = [neat(e), neat(expand(e))]
    ways += [w for w in (simplified(ways[0]), simplified(ways[1])) if functions(w) <= functions(e)]
    return shortest(*ways)


def _joined(values: Sequence[Expr], basis: Sequence[Expr]) -> Expr:
    """``u_1 y_1 + u_2 y_2`` in a short form."""
    whole = total(*(product(u, y) for u, y in zip(values, basis, strict=True)))
    parts = total(*(_short(product(u, y)) for u, y in zip(values, basis, strict=True)))
    ways = [parts, _short(whole), _short(parts)]
    ways = [w for w in ways if functions(w) <= functions(whole)]
    return min(ways, key=size)


def _without_solutions(e: Expr, basis: Sequence[Expr], x: Sym) -> Expr:
    """Without the terms that are multiples of a ``y_i``: the constants take them up. For
    ``y_1 = e^x`` this makes ``e^x(\\ln x - 1)`` to ``e^x\\ln x``."""

    def kept(terms: Sequence[Expr]) -> list[Expr]:
        return [t for t in terms if not any(neat(quotient(t, y)).free_of(x) for y in basis)]

    found = []
    for t in kept(terms_of(e)):
        apart = terms_of(expand(t))
        fewer = kept(apart)
        found.append(t if len(fewer) == len(apart) else shortest(t, _short(total(*fewer))))
    return total(*found) if found else ZERO


__all__ = ["determinant", "numbered", "variation"]
