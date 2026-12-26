r"""Transforms by the integral of the definition.

For a function that is 0 outside of an interval, or falls like ``e^{-a|x|}``, the integral
is worked out part by part:

* bounded parts by the usual rules for integrals, with ``i`` like any other constant;
* an unbounded part by an antiderivative that goes to 0;
* an even function on an interval around 0 needs only ``2\int_0^c f(x)\cos(Wx)\,dx``, an odd
  one ``-2i\int_0^c f(x)\sin(Wx)\,dx``.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import replace
from math import factorial

from incal.core.steps import Derivation, Level, Msg, Param, Step
from incal.ir.nodes import Apply, Expr, Int, Integral, Mul, Pow
from incal.ir.subst import substitute
from incal.solvers.fourier.cells import Cell, Shape, right_half
from incal.solvers.fourier.common import (
    INF,
    MINUS_INF,
    ONE,
    TWO,
    ZERO,
    E,
    Found,
    FourierError,
    Work,
    fold,
    has_i,
    minus,
    product,
    quotient,
    step,
    tidy,
    times_i,
    total,
)
from incal.solvers.fourier.exact import exact_value, written
from incal.verify.transform_terms import Term


def by_definition(w: Work, f: Expr, shape: Shape) -> Found:
    """``A\\int f(x)e^{-iWx}\\,dx`` for a function in parts"""
    goal = w.goal(f)
    value = written(w, exact_value(w, shape), shape.symmetry)
    kept = shape.kept
    areas = [Integral(_times(c.f, w.kernel(w.t)), w.t, c.low, c.high) for c, _ in kept]
    first = _in_front(w.front, areas)
    params: dict[str, Param] = {"f": f, "x": w.t}
    steps = [step(_definition_key(w, shape), goal, first, params)]
    if shape.symmetry and shape.is_bounded:
        areas, front = _halved(w, shape)
        both = _in_front(front, areas)
        steps.append(step(f"by-{shape.symmetry}", first, both, {"x": w.t}))
        parts = [_area(w, i, None, ()) for i in areas]
        first = both
    else:
        front = w.front
        parts = [_area(w, i, c, t) for i, (c, t) in zip(areas, kept, strict=True)]
    worked = tidy_front(front, [p.value for p in parts])
    children = parts[0].steps if len(parts) == 1 else tuple(_as_child(p) for p in parts)
    key = "integral" if len(parts) == 1 else "integrals"
    if not any(has_i(i.expr) for i in areas):
        key += "-real"
    steps.append(step(key, first, worked, {}, children))
    out = Found(goal, worked, tuple(steps))
    return out.then(value, lambda a, b: step(_how(a, value), a, b, {}))


def _how(worked: Expr, value: Expr) -> str:
    """What the last step does"""
    if any(isinstance(n, Pow) and n.base == E and has_i(n.exp) for _, n in worked.walk()):
        return "simplify-powers"
    if has_i(worked) and not has_i(value):
        return "one-denominator"
    return "simplify"


def _definition_key(w: Work, shape: Shape) -> str:
    """Whether a part with the value 0 is left out"""
    way = "-inverse" if w.sign < 0 else ""
    return "definition" + way + ("" if len(shape.kept) == len(shape.cells) else "-zero")


def _as_child(p: Found) -> Step:
    return step("one-integral", p.start, p.value, {"value": p.value}, p.steps, level=Level.MINOR)


def _times(a: Expr, b: Expr) -> Expr:
    return b if a == ONE else product(a, b)


def _in_front(front: Expr, areas: Sequence[Expr]) -> Expr:
    return total(*areas) if front == ONE else product(front, total(*areas))


def tidy_front(front: Expr, values: Sequence[Expr]) -> Expr:
    if front == ONE:
        return total(*values)
    return product(front, total(*values))


def _halved(w: Work, shape: Shape) -> tuple[list[Integral], Expr]:
    """The integrals from 0 to the right, and the number in front of them"""
    fn = "cos" if shape.symmetry == "even" else "sin"
    wave = Apply(fn, (tidy(product(w.speed, w.t)),))
    cells = [c for c in right_half(shape.cells) if c.f != ZERO]
    areas = [Integral(_times(c.f, wave), w.t, c.low, c.high) for c in cells]
    front = tidy(product(TWO, w.front))
    if fn == "sin":
        front = w.with_sign(minus(times_i(front)))
    return areas, front


# -- one integral ------------------------------------------------------------------------------
def _area(w: Work, i: Integral, cell: Cell | None, terms: Sequence[Term]) -> Found:
    if cell is not None and not cell.is_bounded:
        return _falling(w, i, cell, terms)
    s = None if cell is None else w.new_letter("s r q p v")
    asked = i if s is None else replace(i, expr=_with_letter(i, cell, s, w))
    d = w.integrate(asked)
    if d is None:
        raise FourierError("fourier-unknown")
    if s is not None:
        d = _put(d, {s: w.turning})
    if d.start != i:  # the same integral, written in another order
        d = replace(d, steps=(replace(d.steps[0], before=i), *d.steps[1:])) if d.steps else d
    value = fold(tidy(d.result))
    steps = d.steps
    if steps and value != d.result:
        steps = (*steps, step("powers-of-i", d.result, value, {}, level=Level.MINOR))
    return Found(i, value, steps)


def _with_letter(i: Integral, cell: Cell | None, s: Expr, w: Work) -> Expr:
    assert cell is not None
    return _times(cell.f, Pow(E, minus(product(s, i.var))))


def _put(d: Derivation, put: Mapping[Expr, Expr]) -> Derivation:
    """The same steps with ``i\\omega`` in the place of a letter"""

    def there(e: Expr) -> Expr:
        return _flat(substitute(e, put))

    def said(m: Msg) -> Msg:
        return Msg(m.key, tuple((k, there(v) if isinstance(v, Expr) else v) for k, v in m.params))

    def of(x: Step) -> Step:
        return replace(
            x,
            title=said(x.title),
            before=there(x.before),
            after=there(x.after),
            explanation=None if x.explanation is None else said(x.explanation),
            focus_before=(),
            focus_after=(),
            bindings=(),
            conditions_added=(),
            children=tuple(of(c) for c in x.children),
        )

    return Derivation(there(d.start), there(d.result), tuple(of(x) for x in d.steps))


def _flat(e: Expr) -> Expr:
    """``2i\\omega`` for ``2(i\\omega)``"""
    children = e.children()
    if children:
        new = tuple(_flat(c) for c in children)
        e = e if new == children else e.rebuild(new)
    if isinstance(e, Mul) and any(isinstance(x, Mul) for x in e.factors):
        return product(*(y for x in e.factors for y in (x.factors if isinstance(x, Mul) else (x,))))
    return e


def _falling(w: Work, i: Integral, cell: Cell, terms: Sequence[Term]) -> Found:
    """``\\int_a^\\infty x^ne^{-(a+i\\omega)x}\\,dx`` with an antiderivative that goes to 0"""
    if any(t.wave for t in terms) or (cell.low == MINUS_INF and cell.high == INF):
        raise FourierError("fourier-unknown")
    to_right = cell.high == INF
    end = cell.low if to_right else cell.high
    x = w.t
    together: list[Expr] = []
    primitive: list[Expr] = []
    values: list[Expr] = []
    for t in terms:
        assert isinstance(t.p, Int)
        n = t.p.value
        # the exponent is -qx on the right and qx on the left, with Re q > 0
        q = fold(total(minus(t.rate), w.turning) if to_right else total(t.rate, minus(w.turning)))
        q = _real_part_first(q)
        turn = product(q, x)
        power = Pow(E, minus(turn) if to_right else turn)
        one = [] if t.c == ONE else [t.c]
        x_n = [] if n == 0 else [x if n == 1 else Pow(x, Int(n))]
        together.append(product(*one, *x_n, power))
        whole = _sum_of_powers(q, n, x, 1 if to_right else -1)
        first = _over(product(t.c, power) if one else power, whole)
        primitive.append(minus(first) if to_right else first)
        there = fold(tidy(product(q, end)))
        level = [] if there == ZERO else [Pow(E, minus(there) if to_right else there)]
        at = _sum_of_powers(q, n, end, 1 if to_right else -1)
        values.append(_over(tidy(product(t.c, *level)), at))
    joined = Integral(total(*together), x, cell.low, cell.high)
    value = fold(total(*values))
    steps: list[Step] = []
    if joined != i:
        steps.append(step("one-exponent", i, joined, {}, level=Level.MINOR))
    shown = _limit_of(w, terms, to_right=to_right)
    params: dict[str, Param] = {"antiderivative": fold(total(*primitive)), "x": x, "size": shown}
    key = "falling" if to_right else "falling-left"
    steps.append(step(key, joined, value, params, level=Level.MINOR))
    return Found(i, value, tuple(steps))


def _real_part_first(q: Expr) -> Expr:
    return q


def _limit_of(w: Work, terms: Sequence[Term], *, to_right: bool) -> Expr:
    """``e^{-2t}``, the size of ``e^{-(2+i\\omega)t}``"""
    rate = terms[0].rate
    del to_right
    return Pow(E, tidy(product(rate, w.t)))


def _sum_of_powers(q: Expr, n: int, x: Expr, sign: int) -> list[tuple[Expr, Expr]]:
    """``\\frac{x^n}{q} + \\frac{nx^{n-1}}{q^2} + \\dots``, with changing signs on the left"""
    out: list[tuple[Expr, Expr]] = []
    for k in range(n, -1, -1):
        c = factorial(n) // factorial(k) * (sign ** (n - k))
        if x == ZERO and k:
            continue
        top = tidy(product(Int(c), Pow(x, Int(k)) if k else ONE))
        m = n - k + 1
        out.append((top, q if m == 1 else Pow(q, Int(m))))
    return out


def _over(c: Expr, parts: Sequence[tuple[Expr, Expr]]) -> Expr:
    """``c\\left(\\frac{t}{q} + \\frac{1}{q^2}\\right)``"""
    if len(parts) == 1:
        top, below = parts[0]
        return tidy_quotient(c, top, below)
    inner = total(*(quotient(top, below) for top, below in parts))
    return inner if c == ONE else product(c, inner)


def tidy_quotient(c: Expr, top: Expr, below: Expr) -> Expr:
    above = c if top == ONE else top if c == ONE else tidy(product(c, top))
    return quotient(above, below)


__all__ = ["by_definition"]
