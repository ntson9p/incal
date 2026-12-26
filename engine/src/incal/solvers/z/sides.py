r"""Two-sided Z transforms.

A sequence like ``\left(\frac12\right)^nu[n] - 3^nu[-n-1]`` has numbers for ``n < 0`` too.
It is taken apart: the part for ``n \ge 0`` converges outside of a circle, the part for
``n < 0`` inside of one, and the transform exists between them.
"""

from __future__ import annotations

from dataclasses import dataclass, field

from incal.algebra.terms import expand
from incal.core.steps import Param, Step
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Claim,
    Eq,
    Expr,
    Ge,
    Gt,
    Int,
    Le,
    Lt,
    Piecewise,
    Transform,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.laplace.common import whole
from incal.solvers.laplace.forward import has_unknown
from incal.solvers.laplace.fractions import gone
from incal.solvers.odes.common import neat, terms_of
from incal.solvers.z.common import (
    FORWARD,
    ONE,
    ZERO,
    Found,
    Work,
    ZError,
    depends,
    factors,
    has_ends,
    less,
    minus,
    power,
    product,
    quotient,
    split_constant,
    step,
    tidy,
    total,
)
from incal.solvers.z.forward import _as_child, _later, _without, combined, in_front, transform
from incal.solvers.z.table import line, parts_of


# -- which kind --------------------------------------------------------------------------------
def is_two_sided(w: Work, f: Expr) -> bool:
    """The sequence is written with values for ``n < 0``, and it is 0 or falls to 0 on both
    sides: ``u[-n-1]``, ``a^{|n|}``, ``\\delta[n+1]``"""
    if has_unknown(f):
        return False
    if isinstance(f, Piecewise):
        return any(_reaches_left(w, c) for _, c in f.pieces)
    terms = [_ends_of(w, x) for x in terms_of(_opened(w, f))]
    return any(x is not None and x.left for x in terms) and all(x is not None for x in terms)


def _opened(w: Work, f: Expr) -> Expr:
    """``2^nu[n+1] - 2^nu[n-2]`` for ``2^n(u[n+1] - u[n-2])``"""
    if any(
        isinstance(x, Add) and has_ends(x, w.t)
        for y in terms_of(f)
        for x, _ in factors(y)
        if x is not y
    ):
        return tidy(expand(f))
    return f


def _reaches_left(w: Work, c: Expr) -> bool:
    """``n < 0`` or ``n \\le -1`` or ``n \\ge -2``"""
    if isinstance(c, Claim):
        return False
    for x in c.items if isinstance(c, And) else (c,):
        if not isinstance(x, (Lt, Le, Gt, Ge)):
            continue
        a, b = x.lhs, x.rhs
        if isinstance(a, Apply) and a.fn == "abs" and isinstance(x, (Lt, Le)):
            return b != ONE or isinstance(x, Le)
        less_ = isinstance(x, (Lt, Le))
        if b == w.t:
            a, b, less_ = b, a, not less_
        q = rational_value(b)
        if a != w.t or q is None:
            continue
        if q < 0 or (q == 0 and isinstance(x, (Lt, Gt)) and less_):
            return True
    return False


@dataclass
class Ends:
    """Where one term begins and ends"""

    left: bool = False
    """It has numbers for ``n < 0``."""
    first: Expr | None = None
    last: Expr | None = None


def _ends_of(w: Work, f: Expr) -> Ends | None:
    """``None``: the term has neither an end nor bars, like ``2^n``."""
    x = parts_of(w, f)
    if x.spikes:
        found = line(w, x.spikes[0].args[0])
        if found is None:
            return None
        k = whole(neat(minus(found[1]) if found[0] == ONE else found[1]))
        return Ends(left=k is not None and k < 0)
    out = Ends()
    for s in x.steps:
        found = line(w, s.args[0])
        if found is None:
            return None
        way = rational_value(found[0])
        if way == 1:
            out.first = tidy(minus(found[1]))
            k = whole(out.first)
            out.left = out.left or (k is not None and k < 0)
        elif way == -1:
            out.last = found[1]
            out.left = out.left or out.first is None
        else:
            return None
    if out.first is not None and out.last is not None:
        k = whole(out.first)
        out.left = k is not None and k < 0
    if out.first is None and out.last is None:
        if not _has_bars(w, f):
            return None
        out.left = True
    return out


def _has_bars(w: Work, f: Expr) -> bool:
    return any(isinstance(x, Apply) and x.fn == "abs" and depends(x, w.t) for _, x in f.walk())


# -- the two parts -----------------------------------------------------------------------------
@dataclass
class Sides:
    """The transform and the values of its two parts, for the region"""

    found: Found
    right: Expr | None = None
    left: Expr | None = None
    parts: list[tuple[Expr, Found, bool]] = field(default_factory=list)


def two_sided(w: Work, f: Expr) -> Sides:
    """The two-sided transform of ``f``"""
    goal: Expr = Transform(FORWARD, f, w.t, w.s)
    pieces: list[tuple[Expr, Expr, bool]] = []
    """The constant in front, the sequence and whether it is the part for ``n < 0``"""
    for x in terms_of(_as_steps(w, f) if isinstance(f, Piecewise) else _opened(w, f)):
        for g, is_left in _halves(w, x):
            c, inner = split_constant(g, w.t)
            pieces.append((c, inner, is_left))
    found = [(c, _left(w, g) if is_left else transform(w, g), is_left) for c, g, is_left in pieces]
    apart = total(*(product(c, x.start) for c, x, _ in found))
    values = [product(c, x.value) for c, x, _ in found]
    steps: list[Step] = []
    if apart != goal:
        key = "two-parts" if len({is_left for *_, is_left in found}) == 2 else "linear"
        steps.append(step(key, goal, apart, {"n": w.t}))
    if len(found) == 1:
        c = found[0][0]
        steps += found[0][1].inside(lambda e: product(c, e)).steps
    else:
        children = [_as_child(x) for _, x, _ in found if x.steps]
        steps.append(step("each", apart, total(*values), {}, children))
    out = Found(goal, total(*values), tuple(steps))
    out = out.then(combined(w, out.value), lambda a, b: step("simplify", a, b, {}))
    right = _right(w, pieces, values)
    left = [v for v, (_, _, is_left) in zip(values, found, strict=True) if is_left]
    return Sides(
        out,
        combined(w, total(*right)) if right else None,
        combined(w, total(*left)) if left else None,
        found,
    )


def _right(w: Work, pieces: list[tuple[Expr, Expr, bool]], values: list[Expr]) -> list[Expr]:
    """The values of the parts for ``n \\ge 0`` that have no end"""
    all_ = [
        (product(c, g), v) for (c, g, is_left), v in zip(pieces, values, strict=True) if not is_left
    ]
    if not all_:
        return []
    kept = terms_of(lasting(w, total(*(g for g, _ in all_))))
    out = [v for g, v in all_ if g in kept]
    late = any(depends(v, w.s) for _, v in all_)
    return out or ([quotient(ONE, w.s)] if late else [ONE])  # z \\ne 0


def _halves(w: Work, f: Expr) -> list[tuple[Expr, bool]]:
    """The parts of one term, each of them with a step function at one end"""
    n = w.t
    if _has_bars(w, f):
        out: list[tuple[Expr, bool]] = []
        base = [x for x in parts_of(w, f).steps]
        for sign, jump, is_left in (
            (ONE, w.switch(n), False),
            (Int(-1), w.switch(less(minus(n), ONE)), True),
        ):
            put: dict[Expr, Expr] = {}
            for _, x in f.walk():
                if isinstance(x, Apply) and x.fn == "abs" and depends(x, n):
                    found = line(w, x.args[0])
                    if found is None or found[1] != ZERO or not w.is_positive_now(found[0]):
                        raise ZError("z-unknown")
                    put[x] = tidy(product(sign, x.args[0]))
            if base:
                raise ZError("z-unknown")
            out.append((product(tidy(substitute(f, put)), jump), is_left))
        return out
    ends = _ends_of(w, f)
    if ends is None:
        raise ZError("z-unknown")
    if ends.last is None:
        return [(f, False)]
    if ends.first is None:
        return [(f, True)]
    g = f
    for s in parts_of(w, f).steps:
        g = _without(w, g, s)
    a, b = whole(ends.first), whole(ends.last)
    if a is not None and b is not None and b < a:
        return []
    return [
        (product(g, w.switch(less(n, ends.first))), False),
        (minus(product(g, w.switch(less(n, tidy(total(ends.last, ONE)))))), False),
    ]


def _left(w: Work, f: Expr) -> Found:
    """``\\mathcal{Z}\\{g[n]u[m-n]\\}``: the sum over ``n \\le m``"""
    n, z = w.t, w.s
    x = parts_of(w, f)
    (jump,) = x.steps
    found = line(w, jump.args[0])
    assert found is not None
    g = _without(w, f, jump)
    place = neat(total(found[1], ONE))
    goal = w.goal(f)
    if place != ZERO:
        m = _later(w, g, place)
        if m is None:
            raise ZError("z-unknown")
        inner = _of_shifted(w, m)
        delay = power(z, tidy(minus(place)))
        params: dict[str, Param] = {
            "k": place,
            "n": n,
            "later": Eq(w.call("g", n), m),
            "whole": Eq(g, w.call("g", less(n, place))),
            "delay": delay,
        }
        first = step("delay-left", goal, product(delay, inner.start), params)
        steps = (first, *inner.inside(lambda e: in_front(delay, e)).steps)
        out = Found(goal, product(delay, inner.value), steps)
        return out.then(combined(w, out.value), lambda a, b: step("simplify", a, b, {}))
    plain = parts_of(w, g)
    if plain.is_plain and plain.p == 0 and plain.c == ONE:
        value = minus(transform(w, g).value)
        a = plain.base if isinstance(plain.base, type(n)) else w.new_letter("a b c k")
        rule = Eq(
            w.goal(product(power(a, n), jump)),
            minus(_over(z, a)),
        )
        params = {"rule": rule, "n": n, "a": a, "value": plain.base}
        key = "table-left" if a == plain.base else "table-left-with"
        return Found(goal, value, (step(key, goal, value, params),))
    right = transform(w, g)
    value = minus(right.value)
    params = {"rule": Eq(right.start, right.value), "n": n, "g": g}
    return Found(goal, value, (step("other-side", goal, value, params, right.steps),))


def _over(z: Expr, a: Expr) -> Expr:
    from incal.ir.nodes import Frac  # noqa: PLC0415

    return Frac(z, less(z, a))


def _of_shifted(w: Work, m: Expr) -> Found:
    """The part ``g[n]u[-n-1]`` of a sequence with a constant in front"""
    jump = w.switch(less(minus(w.t), ONE))
    terms = [split_constant(x, w.t) for x in terms_of(m)]
    found = [_left(w, product(g, jump)) for _, g in terms]
    goal = w.goal(product(m, jump))
    apart = total(*(product(c, x.start) for (c, _), x in zip(terms, found, strict=True)))
    values = total(*(product(c, x.value) for (c, _), x in zip(terms, found, strict=True)))
    steps: list[Step] = []
    if apart != goal:
        steps.append(step("linear", goal, apart, {"f": m}))
    if len(found) == 1:
        c = terms[0][0]
        steps += found[0].inside(lambda e: product(c, e)).steps
    else:
        steps.append(step("each", apart, values, {}, [_as_child(x) for x in found]))
    return Found(goal, values, tuple(steps))


# -- sequences that end --------------------------------------------------------------------------
def lasting(w: Work, f: Expr) -> Expr:
    """``f`` without what is 0 from some place on: 0 for ``2^n(u[n] - u[n-5])``. The end does
    not change where the sum converges."""
    if isinstance(f, Piecewise):
        try:
            f = _as_steps(w, f)
        except ZError:
            return f
    groups: dict[Expr, list[tuple[Expr, Expr]]] = {}
    ended = False
    terms = terms_of(_opened(w, f))
    for x in terms:
        ends = [line(w, s.args[0]) for s in parts_of(w, x).steps]
        ways = [None if e is None else rational_value(e[0]) for e in ends]
        if parts_of(w, x).spikes or -1 in ways:
            ended = True
            continue
        if ways not in ([], [1]):
            return f
        g = x if not ways else tidy(quotient(x, parts_of(w, x).steps[0]))
        c, inner = split_constant(g, w.t)
        groups.setdefault(inner, []).append((c, x))
    kept: list[Expr] = []
    for rows in groups.values():
        if len(rows) > 1 and gone(neat(total(*(c for c, _ in rows)))):
            ended = True
        else:
            kept += [x for _, x in rows]
    return total(*kept) if ended else f


# -- pieces --------------------------------------------------------------------------------------
def _as_steps(w: Work, f: Piecewise) -> Expr:
    """``\\begin{cases}2^n & n < 0\\\\ 3^{-n} & n \\ge 0\\end{cases}`` with step functions"""
    n = w.t
    cells = _cells(w, f)
    out: list[Expr] = []
    for low, high, g in cells:
        if g == ZERO:
            continue
        for x in terms_of(g):
            if low is None and high is None:
                raise ZError("z-unknown")
            if low is None:
                assert high is not None
                out.append(product(x, w.switch(less(Int(high), n))))
            elif high is None:
                out.append(product(x, w.switch(less(n, Int(low)))))
            else:
                out.append(product(x, w.switch(less(n, Int(low)))))
                out.append(minus(product(x, w.switch(less(n, Int(high + 1))))))
    return total(*out)


def _cells(w: Work, f: Piecewise) -> list[tuple[int | None, int | None, Expr]]:
    from incal.solvers.z.forward import _bounds  # noqa: PLC0415

    marks: set[int] = set()
    rows: list[tuple[Expr, list[tuple[int | None, int | None]] | None]] = []
    for value, c in f.pieces:
        if isinstance(c, Claim):
            rows.append((value, None))
            continue
        bounds = []
        for x in c.items if isinstance(c, And) else (c,):
            found = _bounds(w, x)
            if found is None:
                raise ZError("z-unknown")
            bounds.append(found)
            low, high = found
            marks |= {m for m in (low, None if high is None else high + 1) if m is not None}
        rows.append((value, bounds))
    order = sorted(marks)
    if not order:
        raise ZError("z-unknown")
    starts: list[int | None] = [None, *order]
    out: list[tuple[int | None, int | None, Expr]] = []
    for i, a in enumerate(starts):
        end = order[i] - 1 if i < len(order) else None
        here = order[0] - 1 if a is None else a
        g: Expr = ZERO
        for value, bounds_ in rows:
            if bounds_ is None or all(
                (lo is None or here >= lo) and (hi is None or here <= hi) for lo, hi in bounds_
            ):
                g = value
                break
        out.append((a, end, g))
    return out


__all__ = ["Sides", "is_two_sided", "two_sided"]
