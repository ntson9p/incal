r"""Fourier transforms and inverse transforms with steps (ADR-0022 §5).

The rules, in the order in which they are tried:

1. the definition, for the whole function when it has a simple integral;
2. linearity;
3. a row of the table (:mod:`incal.solvers.fourier.table`);
4. functions without a formula, derivatives, integrals (:mod:`~incal.solvers.fourier.unknown`);
5. an impulse picks out a value;
6. ``e^{iax}`` moves the transform; ``\cos ax`` and ``\sin ax`` move it to both sides;
7. a shift ``g(x-a)``; a mirrored function ``g(-x)``;
8. ``x^n g(x)``: derivatives of the transform;
9. rational functions by partial fractions (:mod:`~incal.solvers.fourier.rational`);
10. functions in parts: step functions, or the definition for every part;
11. anything else is written as a sum first.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from functools import partial
from itertools import pairwise
from math import comb
from typing import Final

from incal.algebra.terms import expand
from incal.core.steps import Param, Step
from incal.ir.build import num
from incal.ir.nodes import (
    SWITCHES,
    Add,
    Apply,
    Derivative,
    Eq,
    Expr,
    Frac,
    Int,
    Integral,
    Mul,
    Neg,
    Piecewise,
    Pow,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.ir.transforms import impulse
from incal.ir.transforms import step as unit_step
from incal.solvers.fourier import rules
from incal.solvers.fourier.cells import (
    Shape,
    cells_of,
    has_switches,
    shape_of,
)
from incal.solvers.fourier.common import (
    INF,
    MAX_DEPTH,
    MINUS_INF,
    ONE,
    PI,
    ZERO,
    E,
    Found,
    FourierError,
    Work,
    complex_parts,
    depends,
    fold,
    has_i,
    less,
    minus,
    on_circle,
    one_step,
    product,
    quotient,
    split_constant,
    step,
    tidy,
    times_i,
    total,
)
from incal.solvers.fourier.definition import by_definition
from incal.solvers.fourier.exact import exact_value, written
from incal.solvers.fourier.forms import is_negative, nice, settled
from incal.solvers.fourier.joining import as_window, joined, joined_with_waves, size, spread_out
from incal.solvers.fourier.rational import rewritten
from incal.solvers.fourier.table import from_table, line, line_in, quadratic
from incal.solvers.fourier_series.moments import as_sum
from incal.solvers.fourier_series.places import with_bars
from incal.solvers.integral.common import derivative
from incal.solvers.laplace.forward import has_unknown
from incal.solvers.odes.common import evaluated, factors_of, neat, terms_of

MAX_ORDER: Final = 6
"""The order of the derivative of an impulse"""
MAX_PARTS: Final = 4
"""Parts of a function that the definition is used for at once"""
WAVES: Final = frozenset({"sin", "cos"})

type Rule = Callable[[Work, Expr, int], Found | None]


def transform(w: Work, f: Expr, depth: int = 0) -> Found:
    """``\\mathcal{F}\\{f\\}`` with its steps; :class:`FourierError` when no way is found."""
    if depth > MAX_DEPTH or f in w.seen:
        raise FourierError("fourier-unknown")
    if f == ZERO:
        return one_step(w, f, ZERO, "zero")
    w.seen.append(f)
    try:
        return _transform(w, f, depth)
    finally:
        w.seen.pop()


def _transform(w: Work, f: Expr, depth: int) -> Found:
    shape = _tried(w, lambda: _simple_shape(w, f)) if depth == 0 else None
    if shape is not None:
        found = _tried(w, lambda: by_definition(w, f, shape))
        if found is not None:
            return found
    if isinstance(f, Mul) and ONE in f.factors:
        return _linear(w, f, depth)
    c, g = split_constant(f, w.t)
    if not isinstance(f, Add) and has_i(c):
        with_i: tuple[Rule, ...] = (_by_table, _frequency_shift, _fraction_of_sum)
        for rule in with_i:
            found = _tried(w, partial(rule, w, f, depth))
            if found is not None:
                return found
    if not isinstance(f, Add) and has_i(c) and has_i(g):
        found = _tried(w, lambda: _rational(w, f, depth))
        if found is not None:
            return found
    if isinstance(f, Add) or (c != ONE and g != f):
        return _linear(w, f, depth)
    for rule in _RULES:
        found = _tried(w, partial(rule, w, f, depth))
        if found is not None:
            return found
    raise FourierError("fourier-unknown")


def _tried[T](w: Work, way: Callable[[], T | None]) -> T | None:
    """The result of one way; when it leads nowhere, its conditions are forgotten."""
    needs, spread = list(w.needs), w.spread
    try:
        found = way()
    except FourierError as why:
        if why.key != "fourier-unknown":
            raise
        found = None
    if found is None:
        w.needs[:] = needs
        w.spread = spread
    return found


# -- 1. the definition ---------------------------------------------------------------------------
def _simple_shape(w: Work, f: Expr) -> Shape | None:
    """The parts of ``f`` when the integral over each of them is a short one"""
    if has_unknown(f) or _has_operator(f):
        return None
    shape = shape_of(w, f)
    if shape is None or not 0 < len(shape.kept) <= MAX_PARTS:
        return None
    for c, terms in shape.kept:
        if c.is_bounded:
            continue
        if (c.low == MINUS_INF and c.high == INF) or any(t.wave or t.p != ZERO for t in terms):
            return None
    ends = [e for c, _ in shape.kept for e in (c.low, c.high) if e not in (INF, MINUS_INF)]
    if not shape.is_bounded and any(neat(e) != ZERO for e in ends):
        return None  # a shift is shorter
    return None if _moves_a_pulse(w, f, ends) else shape


def _moves_a_pulse(w: Work, f: Expr, ends: Sequence[Expr]) -> bool:
    """``\\cos(10x)`` times a pulse: the pulse moved to ``\\pm 10`` is short, and the
    integral with ``\\cos 5`` and ``\\sin 5`` at the ends is long. With 0 and ``\\pm 1`` there,
    ``\\cos(\\pi x)``, the integral is the short way."""
    if not isinstance(f, Mul):
        return False
    waves = [x for x in f.factors if _is_wave_power(x)]
    angles = [n.args[0] for x in waves for _, n in x.walk() if isinstance(n, Apply)]
    if not waves or any(line(w, u) is None for u in angles):
        return False
    values = [evaluated(neat(substitute(x, {w.t: e}))) for x in waves for e in ends]
    return any(rational_value(v) is None for v in values)


def _any_shape(w: Work, f: Expr, depth: int) -> Found | None:
    del depth
    shape = shape_of(w, f)
    if shape is None or not shape.kept:
        return None
    ends = [e for c, _ in shape.kept for e in (c.low, c.high) if e not in (INF, MINUS_INF)]
    return None if _moves_a_pulse(w, f, ends) else by_definition(w, f, shape)


def _has_operator(f: Expr) -> bool:
    return any(isinstance(n, (Derivative, Integral)) for _, n in f.walk())


# -- 2. linearity --------------------------------------------------------------------------------
def _linear(w: Work, f: Expr, depth: int) -> Found:
    goal = w.goal(f)
    parts = _gathered([split_constant(x, w.t) for x in terms_of(f)])
    found = [transform(w, g, depth + 1) for _, g in parts]
    split = total(*(product(c, w.goal(g)) if c != ONE else w.goal(g) for c, g in parts))
    values = [_scaled(w, c, x.value) for (c, _), x in zip(parts, found, strict=True)]
    steps: list[Step] = []
    if split != goal:
        steps.append(step("linear", goal, split, {"f": f}))
    if len(parts) == 1:
        c = parts[0][0]
        inner = found[0].inside(lambda e: product(c, e) if c != ONE else e)
        steps += inner.steps
        worked = inner.value
    else:
        worked = total(
            *(
                product(c, x.value) if c != ONE else x.value
                for (c, _), x in zip(parts, found, strict=True)
            )
        )
        plain = all(x.is_one_step for x in found)
        children = [as_child(x) for x in found if x.steps]
        steps.append(step("each-table" if plain else "each", split, worked, {}, children))
    out = Found(goal, worked, tuple(steps))
    short, waves = combined(w, f, values)
    return with_short_form(out, short, waves)


def with_short_form(out: Found, short: Expr, waves: Expr | None) -> Found:
    if waves is None:
        return out.then(short, lambda a, b: step("simplify", a, b, {}))
    if size(short) < size(out.value):
        out = out.then(short, lambda a, b: step("simplify", a, b, {}))
    return out.then(waves, lambda a, b: step("waves-together", a, b, {}))


def _scaled(w: Work, c: Expr, v: Expr) -> Expr:
    if c == ONE:
        return v
    if isinstance(v, Add):
        return total(*(_scaled(w, c, x) for x in v.terms))
    return settled(product(c, v), w.s)


def as_child(x: Found) -> Step:
    """The way to one transform inside a step with several of them"""
    if x.is_one_step:
        return x.steps[0]
    return step("one", x.start, x.value, {"value": x.value}, x.steps)


def _gathered(parts: Sequence[tuple[Expr, Expr]]) -> list[tuple[Expr, Expr]]:
    """Like functions together: ``t + 2t``"""
    out: list[tuple[Expr, Expr]] = []
    for c, g in parts:
        for i, (d, h) in enumerate(out):
            if g == h:
                out[i] = (fold(tidy(neat(total(d, c)))), h)
                break
        else:
            out.append((c, g))
    return [(c, g) for c, g in out if c != ZERO] or [(ONE, ZERO)]


def combined(w: Work, f: Expr, values: Sequence[Expr]) -> tuple[Expr, Expr | None]:
    """The sum of the values in its shortest form, and then with waves for pairs of
    ``e^{iu}``"""
    terms = [x for v in values for x in terms_of(v)]
    plain = joined(w, terms)
    if len(terms) < 2 or has_unknown(plain) or w.spread:
        return as_window(w, plain), joined_with_waves(w, terms)
    shape = _tried(w, lambda: shape_of(w, f)) if not _has_operator(f) else None
    if shape is not None and shape.kept:
        whole = _tried(w, lambda: written(w, exact_value(w, shape), shape.symmetry))
        if (
            whole is not None
            and size(whole) <= 2 * size(plain)
            and (has_fixed_waves(plain, w.s) or not has_fixed_waves(whole, w.s))
        ):
            return whole, None
    return as_window(w, plain), joined_with_waves(w, terms)


def has_fixed_waves(e: Expr, y: Sym) -> bool:
    """``\\cos 1`` as a number in the formula, a sign of a pulse and a wave multiplied out"""
    return any(isinstance(n, Apply) and n.fn in WAVES and n.free_of(y) for _, n in e.walk())


# -- 3. the table --------------------------------------------------------------------------------
def _by_table(w: Work, f: Expr, depth: int) -> Found | None:
    del depth
    return from_table(w, f)


def _unknown(w: Work, f: Expr, depth: int) -> Found | None:
    if not has_unknown(f) and not _has_operator(f):
        return None
    from incal.solvers.fourier.unknown import transform_unknown  # noqa: PLC0415 - cycle

    return transform_unknown(w, f, depth)


# -- 5. impulses ---------------------------------------------------------------------------------
def _impulse(w: Work, f: Expr, depth: int) -> Found | None:
    """``g(x)\\delta^{(n)}(kx - b)``"""
    del depth
    factors = list(factors_of(f))
    spikes = [x for x in factors if isinstance(x, Apply) and x.fn == "impulse"]
    if not spikes:
        return None
    if len(spikes) > 1 or isinstance(f, Frac):
        raise FourierError("fourier-unknown")
    (spike,) = spikes
    g = product(*(x for x in factors if x is not spike))
    if has_switches(g, w.t):
        raise FourierError("fourier-unknown")
    found = line(w, spike.args[0])
    if found is None or found[0] == ZERO:
        return None
    k, b = found
    n = int(rational_value(spike.args[1]) or 0) if len(spike.args) > 1 else 0
    at = tidy(quotient(minus(b), k))
    size = k if w.is_positive(k) else minus(k)
    if size != k and not w.is_positive(tidy(size)):
        raise FourierError("fourier-unknown")
    front = tidy(quotient(ONE, product(Pow(k, Int(n)), size) if n else size))
    params: dict[str, Param] = {"x": w.t, "a": at, "g": g, "n": Int(n)}
    if n == 0:
        value = evaluated(substitute(g, {w.t: at}))
        e = product(w.front, front, value, *_turn(w, at))
        params["value"] = fold(tidy(value))
        key = "impulse" if g != ONE else "impulse-alone" if at != ZERO else "impulse-zero"
        if front != ONE:
            key, params["k"] = "impulse-scaled", k
        return one_step(w, f, settled(e, w.s), key, params)
    if g == ONE:
        e = product(w.front, front, rules.turning_power(w, n), *_turn(w, at))
        return one_step(w, f, settled(e, w.s), "impulse-slope", params)
    inside = product(g, w.kernel(w.t))
    for _ in range(n):
        d = derivative(inside, w.t)
        if d is None:
            raise FourierError("fourier-unknown")
        inside = d.result
    there = evaluated(substitute(inside, {w.t: at}))
    e = product(w.front, front, there)
    value = settled(minus(e) if n % 2 else e, w.s)
    return one_step(w, f, value, "impulse-slope-times", params)


def _turn(w: Work, at: Expr) -> list[Expr]:
    return [] if at == ZERO else [rules.turn(w, at)]


# -- 6. waves and complex exponentials -----------------------------------------------------------
def _frequency_shift(w: Work, f: Expr, depth: int) -> Found | None:
    """``e^{iax}g(x)``"""
    above, below = (f.num, f.den) if isinstance(f, Frac) else (f, ONE)
    for x in factors_of(above):
        if not (isinstance(x, Pow) and x.base == E and has_i(x.exp)):
            continue
        parts = complex_parts(x.exp)
        found = None if parts is None else line(w, parts[1])
        if parts is None or found is None or found[0] == ZERO:
            continue
        a, b = found
        rest = [y for y in factors_of(above) if y is not x]
        real = tidy(total(parts[0], *([times_i(b)] if b != ZERO else [])))
        if real != ZERO:
            rest.append(Pow(E, real))
        g = quotient(product(*rest), below)
        inner = transform(w, g, depth + 1)
        value = nice(moved(w, inner.value, rules.place(w, a)), w.s)
        letter = w.new_letter("a b c k")
        params: dict[str, Param] = {
            "rule": rules.frequency_shift(w, letter),
            "a": letter,
            "value": a,
            "inner": Eq(inner.start, inner.value),
        }
        return Found(
            w.goal(f), value, (step("frequency-shift", w.goal(f), value, params, inner.steps),)
        )
    return None


def moved(w: Work, e: Expr, c: Expr) -> Expr:
    """``G(y - c)``"""
    return tidied_places(w, substitute(e, {w.s: less(w.s, c)}))


def tidied_places(w: Work, e: Expr) -> Expr:
    """``\\omega - 5`` for ``(\\omega - 3) - 2`` inside of functions"""
    children = e.children()
    if not children:
        return e
    if isinstance(e, Apply):
        arg = e.args[0]
        found = line_in(w.s, arg)
        if found is None:
            new = tidied_places(w, arg)
        elif found[0] in (ZERO, ONE) or found[1] == ZERO or e.fn in (*SWITCHES, "abs"):
            new = tidy(total(tidy(product(found[0], w.s)), found[1]))
            if isinstance(new, Add) and is_negative(new.terms[0]):
                new = Add(tuple(sorted(new.terms, key=is_negative)))
        else:
            k, b = found
            new = tidy(product(k, total(w.s, tidy(quotient(b, k)))))
        return e.rebuild((new, *e.args[1:]))
    new_children = tuple(tidied_places(w, c) for c in children)
    e = e if new_children == children else e.rebuild(new_children)
    if isinstance(e, Add) and is_negative(e.terms[0]) and not has_i(e):
        e = Add(tuple(sorted(e.terms, key=is_negative)))
    if isinstance(e, Add) and any(isinstance(x, Add) for x in e.terms):
        return total(*(y for x in e.terms for y in terms_of(x)))
    return e


def _modulation(w: Work, f: Expr, depth: int) -> Found | None:
    """``g(x)\\cos(ax + b)``"""
    above, below = (f.num, f.den) if isinstance(f, Frac) else (f, ONE)
    waves = [x for x in factors_of(above) if isinstance(x, Apply) and x.fn in WAVES]
    if len(waves) != 1:
        return None
    wave = waves[0]
    found = line(w, wave.args[0])
    if found is None or found[0] == ZERO:
        return None
    a, b = found
    rest = product(*(x for x in factors_of(above) if x is not wave))
    g = quotient(rest, below)
    if b != ZERO:
        return _phase_out(w, f, wave, a, b, g=g, depth=depth)
    if g == ONE and not w.is_positive(a):
        return None
    inner = transform(w, g, depth + 1)
    at = tidy(quotient(a, w.rate))
    left, right = (nice(moved(w, inner.value, s), w.s) for s in (at, minus(at)))
    value = rules.both_sides(w, wave.fn, left, right)
    letter = w.new_letter("a b c k")
    params: dict[str, Param] = {
        "rule": rules.modulation(w, wave.fn, letter),
        "a": letter,
        "value": a,
        "inner": Eq(inner.start, inner.value),
    }
    goal = w.goal(f)
    out = Found(goal, value, (step("modulation", goal, value, params, inner.steps),))
    short = as_window(w, _both_together(w, wave.fn, left, right))
    return out.then(short, lambda p, q: step("simplify", p, q, {}))


def _phase_out(w: Work, f: Expr, wave: Apply, a: Expr, b: Expr, *, g: Expr, depth: int) -> Found:
    """``\\cos(ax + b) = \\cos b\\cos ax - \\sin b\\sin ax``"""
    angle = tidy(product(a, w.t))
    c, s = (evaluated(Apply(fn, (b,))) for fn in ("cos", "sin"))
    waves = Apply("cos", (angle,)), Apply("sin", (angle,))
    if wave.fn == "cos":
        parts = (product(c, waves[0]), minus(product(s, waves[1])))
    else:
        parts = (product(c, waves[1]), product(s, waves[0]))
    new = total(*(tidy(product(p, g)) for p in parts))
    formula = Eq(wave, total(*(tidy(p) for p in parts)))
    return rewritten(w, f, new, "phase-out", {"formula": formula}, depth=depth)


def _both_together(w: Work, fn: str, left: Expr, right: Expr) -> Expr:
    """The two halves with their numbers worked out, term by term"""
    spread = _spread_together(w, fn, left, right)
    (c, g), (d, h) = (split_constant(e, w.s) for e in (left, right))
    if isinstance(g, Add) or isinstance(h, Add) or tidy(c) not in (tidy(d), tidy(minus(d))):
        return spread
    pair = rules.both_sides(w, fn, g, h if tidy(c) == tidy(d) else minus(h))
    half, inner = split_constant(pair, w.s)
    number = nice(fold(tidy(product(half, c))), w.s)
    whole = nice(product(*_unless_one(number), inner), w.s)  # each half as one product
    return whole if size(whole) < size(spread) else spread


def _spread_together(w: Work, fn: str, left: Expr, right: Expr) -> Expr:
    a, b = (spread_out(terms_of(x)) for x in (left, right))
    if len(a) != len(b):
        return settled(rules.both_sides(w, fn, left, right), w.s)
    out: list[Expr] = []
    for x, y in zip(a, b, strict=True):
        (c, g), (d, h) = (split_constant(e, w.s) for e in (x, y))
        both = rules.both_sides(w, fn, x, y)
        front, pair = split_constant(both, w.s)
        apart = joined(w, [z for e in terms_of(pair) for z in terms_of(_scaled(w, front, e))])
        options = [apart]
        if tidy(c) in (tidy(d), tidy(minus(d))) and not isinstance(g, Add):
            d_sign = tidy(c) == tidy(d)
            pair = rules.both_sides(w, fn, g, h if d_sign else minus(h))
            half, inner = split_constant(pair, w.s)
            number = nice(fold(tidy(product(half, c))), w.s)
            options.insert(0, nice(product(*_unless_one(number), inner), w.s))
        if not has_unknown(both):
            options.insert(0, _over_one(w, apart))
        out.append(min(options, key=size))
    apart = total(*out)
    whole = joined(w, [y for x in out for y in _apart_terms(x)]) if len(out) > 1 else apart
    return whole if size(whole) < size(apart) else apart


def _apart_terms(e: Expr) -> Sequence[Expr]:
    """``ab, ac`` for ``a(b + c)`` with a number ``a``"""
    if isinstance(e, Mul) and isinstance(e.factors[-1], Add) and len(e.factors) == 2:
        return [product(e.factors[0], x) for x in e.factors[1].terms]  # type: ignore[attr-defined]
    return terms_of(e)


def _unless_one(e: Expr) -> list[Expr]:
    return [] if e == ONE else [e]


def _over_one(w: Work, e: Expr) -> Expr:
    """``\\frac{2(2+\\omega^2)}{4+\\omega^4}`` for two fractions, when that is shorter"""
    if any(isinstance(n, Apply) for _, n in e.walk()):
        return e
    found = settled(_squares(neat(e), w.s), w.s)
    return found if size(found) <= size(e) else e


def _squares(e: Expr, y: Sym) -> Expr:
    """``\\omega^2 - 1`` for ``(\\omega - 1)(\\omega + 1)`` below"""
    if isinstance(e, Neg):
        return minus(_squares(e.arg, y))
    if not isinstance(e, Frac):
        return e
    below = list(factors_of(e.den))
    for a in below:
        for b in below:
            (p, n), (q, m) = ((f.base, f.exp) if isinstance(f, Pow) else (f, ONE) for f in (a, b))
            if not (isinstance(p, Add) and isinstance(q, Add)) or n != m or p == q:
                continue
            both = tidy(expand(product(p, q)))
            if isinstance(both, Add) and len(both.terms) == 2 and tidy(total(p, q)) != ZERO:
                rest = [f for f in below if f is not a and f is not b]
                square = both if n == ONE else Pow(both, n)
                return quotient(e.num, product(*rest, square))
    return e


# -- 7. shifts -----------------------------------------------------------------------------------
def _shift(w: Work, f: Expr, depth: int) -> Found | None:
    """``g(x - a)`` for a function ``g`` that is simpler"""
    a = _centre(w, f)
    if a is None:
        return None
    x = w.t
    g = _recentred(w, f, a)
    if g is None or _centre(w, g) is not None:
        return None
    inner = transform(w, g, depth + 1)
    value = _turned_value(w, a, inner.value)
    letter = w.new_letter("a b c k")
    params: dict[str, Param] = {
        "rule": rules.shift(w, letter),
        "a": letter,
        "value": a,
        "g": Eq(w.inner(), g),
        "x": x,
        "inner": Eq(inner.start, inner.value),
    }
    goal = w.goal(f)
    return Found(goal, value, (step("shift", goal, value, params, inner.steps),))


def _turned_value(w: Work, a: Expr, v: Expr) -> Expr:
    """``e^{-iaW}G(y)``, where an impulse sees only one value of the wave"""
    turn = rules.turn(w, a)
    parts: list[Expr] = []
    for x in terms_of(v):
        spikes = [n for _, n in x.walk() if isinstance(n, Apply) and n.fn == "impulse"]
        if not spikes:
            parts.append(_times_turn(w, turn, x))
            continue
        parts.append(_sifted(w, turn, x))
    return _like_together(w, parts)


def _like_together(w: Work, parts: Sequence[Expr]) -> Expr:
    """``\\delta(y)`` for ``3\\delta(y) - 2\\delta(y)``"""
    pairs = [split_constant(x, w.s) for p in parts for x in terms_of(p)]
    if len({g for _, g in pairs}) == len(pairs):
        return total(*parts)
    return total(*(settled(product(c, g), w.s) for c, g in _gathered(pairs)))


def at_impulses(w: Work, front: Expr, v: Expr) -> Expr:
    """``g(y)G(y)``, where an impulse sees only one value of ``g``"""
    parts: list[Expr] = []
    for x in terms_of(v):
        if any(isinstance(n, Apply) and n.fn == "impulse" for _, n in x.walk()):
            part = _sifted(w, front, x)
            if part != ZERO:
                parts.append(part)
        else:
            parts.append(_front_times(w, front, x))
    return total(*parts) if parts else ZERO


def _front_times(w: Work, front: Expr, x: Expr) -> Expr:
    if isinstance(front, Neg):
        return minus(_front_times(w, front.arg, x))
    if isinstance(x, Neg):
        return minus(_front_times(w, front, x.arg))
    return settled(product(front, x), w.s)


def _times_turn(w: Work, turn: Expr, x: Expr) -> Expr:
    if isinstance(x, Neg):
        return minus(_times_turn(w, turn, x.arg))
    if isinstance(x, Frac):
        above = turn if x.num == ONE else product(x.num, turn)
        return nice(quotient(above, x.den), w.s)
    if x == ONE:
        return turn
    c, g = split_constant(x, w.s)
    fixed = isinstance(g, Pow) or not any(isinstance(n, Apply) for _, n in g.walk())
    inner = (g, turn) if fixed else (turn, g)
    return nice(product(*_unless_one(c), *inner), w.s)


def _sifted(w: Work, turn: Expr, x: Expr) -> Expr:
    """``g(y)\\delta(y - c) = g(c)\\delta(y - c)``; for a derivative of the impulse the
    product rule"""
    c, g = split_constant(x, w.s)
    if isinstance(g, Add):
        return total(*(_sifted(w, turn, tidy(product(c, y))) for y in g.terms))
    if not (isinstance(g, Apply) and g.fn == "impulse"):
        raise FourierError("fourier-unknown")
    found = line_in(w.s, g.args[0])
    if found is None or found[0] != ONE:
        raise FourierError("fourier-unknown")
    at = tidy(minus(found[1]))
    n = int(rational_value(g.args[1]) or 0) if len(g.args) > 1 else 0
    if n > MAX_ORDER:
        raise FourierError("fourier-unknown")
    parts: list[Expr] = []
    h = turn
    for k in range(n + 1):  # h δ'' = h(c)δ'' - 2h'(c)δ' + h''(c)δ
        there = on_circle(evaluated(substitute(h, {w.s: at})))
        part = settled(product(num(comb(n, k)), c, there, impulse(g.args[0], n - k)), w.s)
        if fold(there) != ZERO:
            parts.append(minus(part) if k % 2 else part)
        if k < n:
            d = derivative(h, w.s)
            if d is None:
                raise FourierError("fourier-unknown")
            h = d.result
    return total(*parts) if parts else ZERO


def _centre(w: Work, f: Expr) -> Expr | None:
    """The place that the function is built around, when this is not 0"""
    found: list[Expr] = []
    bad = False

    def look(e: Expr) -> None:
        nonlocal bad
        if not depends(e, w.t) or bad:
            return
        if e == w.t:
            bad = True
            return
        if isinstance(e, (Add, Neg, Mul)):
            p = line(w, e)
            if p is not None and p[0] != ZERO:
                found.append(tidy(quotient(minus(p[1]), p[0])))
                return
            q = quadratic(w, e) if isinstance(e, Add) else None
            if q is not None and not has_i(e):
                found.append(tidy(quotient(minus(q[1]), product(Int(2), q[0]))))
                return
        for c in e.children():
            look(c)

    look(f)
    if bad or not found or found[0] == ZERO:
        return None
    first = found[0]
    return first if all(neat(total(a, minus(first))) == ZERO for a in found) else None


def _recentred(w: Work, f: Expr, a: Expr) -> Expr | None:
    """``g(x) = f(x + a)``"""

    def there(e: Expr) -> Expr:
        if not depends(e, w.t):
            return e
        if isinstance(e, (Add, Neg, Mul)):
            p = line(w, e)
            if p is not None and p[0] != ZERO:
                return tidy(product(p[0], w.t))
            q = quadratic(w, e) if isinstance(e, Add) else None
            if q is not None:
                rest = tidy(
                    neat(total(q[2], minus(quotient(Pow(q[1], Int(2)), product(Int(4), q[0])))))
                )
                square = tidy(product(q[0], Pow(w.t, Int(2))))
                return square if rest == ZERO else total(square, rest)
        return e.rebuild(tuple(there(c) for c in e.children()))

    del a
    return there(f)


def _reverse(w: Work, f: Expr, depth: int) -> Found | None:
    """``g(-x)`` for a function that lives on the left"""
    if not any(
        isinstance(n, Apply) and n.fn == "step" and tidy(n.args[0]) == Neg(w.t) for _, n in f.walk()
    ):
        return None
    g = tidy(substitute(f, {w.t: Neg(w.t)}))
    if g in w.seen:
        return None
    inner = transform(w, g, depth + 1)
    value = settled(_mirrored_value(w, inner.value), w.s)
    params: dict[str, Param] = {
        "rule": rules.reverse(w),
        "g": Eq(w.inner(), g),
        "inner": Eq(inner.start, inner.value),
    }
    return Found(w.goal(f), value, (step("reverse", w.goal(f), value, params, inner.steps),))


def _mirrored_value(w: Work, e: Expr) -> Expr:
    """``G(-y)``: ``\\delta(-y-a) = \\delta(y+a)``, ``|-y| = |y|``"""

    def of(x: Expr) -> Expr:
        if isinstance(x, Apply) and depends(x, w.s):
            u = tidy(expand(substitute(x.args[0], {w.s: Neg(w.s)})))
            if x.fn == "abs":
                return Apply("abs", (tidy(minus(u)),))
            if x.fn == "impulse":
                n = int(rational_value(x.args[1]) or 0) if len(x.args) > 1 else 0
                e = Apply("impulse", (tidy(minus(u)), *x.args[1:]))
                return minus(e) if n % 2 else e
            if x.fn == "sgn":
                return minus(Apply("sgn", (tidy(minus(u)),)))
            return x.rebuild((u, *x.args[1:]))
        if x == w.s:
            return Neg(w.s)
        children = x.children()
        return x.rebuild(tuple(of(c) for c in children)) if children else x

    return of(e)


# -- 8. powers of the variable -------------------------------------------------------------------
def _times_power(w: Work, f: Expr, depth: int) -> Found | None:
    """``x^n g(x)``"""
    above, below = (f.num, f.den) if isinstance(f, Frac) else (f, ONE)
    n, rest = 0, []
    for x in factors_of(above):
        k = rational_value(x.exp) if isinstance(x, Pow) and x.base == w.t else None
        if x == w.t:
            n += 1
        elif k is not None and k.denominator == 1 and k > 0:
            n += int(k)
        else:
            rest.append(x)
    g = quotient(product(*rest), below)
    if not 0 < n <= 6 or g == ONE:
        return None
    inner = transform(w, g, depth + 1)
    out = inner.value
    for _ in range(n):
        out = slope(w, out)
    front = rules.power_front(w, n)
    value = settled(product(front, out), w.s)
    if isinstance(out, Add):
        value = joined(w, [settled(product(front, x), w.s) for x in out.terms])
        if not w.spread:
            value = _over_one(w, value)
    params: dict[str, Param] = {
        "rule": rules.times_power(w, n),
        "inner": Eq(inner.start, inner.value),
        "n": Int(n),
    }
    formal = _formal_slope(w, inner.value, n)
    goal = w.goal(f)
    first = step("times-power", goal, formal, params, inner.steps)
    last = step("work-out-slope" if n == 1 else "work-out-slopes", formal, value, {})
    return Found(goal, value, (first, last))


def _formal_slope(w: Work, v: Expr, n: int) -> Expr:
    front = rules.power_front(w, n)
    slope_ = Derivative(v, w.s, n)
    return slope_ if front == ONE else tidy_front(front, slope_)


def tidy_front(front: Expr, e: Expr) -> Expr:
    if isinstance(front, Neg):
        return minus(tidy_front(front.arg, e))
    return e if front == ONE else product(front, e)


def slope(w: Work, e: Expr) -> Expr:
    """The derivative of a transform, also at its jumps and impulses"""
    y = w.s
    if not depends(e, y):
        return ZERO
    if isinstance(e, Add):
        return total(*(slope(w, x) for x in e.terms))
    if isinstance(e, Derivative) and e.var == y:
        return Derivative(e.expr, y, e.order + 1)
    if isinstance(e, Apply) and not e.is_known and e.args == (y,):
        return Derivative(e, y, 1)
    c, g = split_constant(e, y)
    if c != ONE:
        inner = slope(w, g)
        if isinstance(inner, Add):
            return total(*(settled(product(c, x), y) for x in inner.terms))
        return settled(product(c, inner), y)
    if isinstance(g, Add):
        return slope(w, g)
    if isinstance(g, Apply) and g.fn in ("impulse", "step", "sgn", "abs"):
        found = line_in(y, g.args[0])
        if found is None or found[0] != ONE:
            raise FourierError("fourier-unknown")
        u = g.args[0]
        if g.fn == "impulse":
            n = int(rational_value(g.args[1]) or 0) if len(g.args) > 1 else 0
            return impulse(u, n + 1)
        if g.fn == "abs":
            return Apply("sgn", (u,))
        return impulse(u) if g.fn == "step" else product(Int(2), impulse(u))
    if any(isinstance(n, Apply) and n.fn in (*SWITCHES, "abs") for _, n in g.walk()):
        raise FourierError("fourier-unknown")
    d = derivative(g, y)
    if d is None:
        raise FourierError("fourier-unknown")
    return settled(d.result, y)


# -- 10. functions in parts ----------------------------------------------------------------------
@dataclass(frozen=True)
class _Jump:
    """``h(x)u(x - a)``"""

    at: Expr
    h: Expr


def _switches(w: Work, f: Expr, depth: int) -> Found | None:
    """A function in parts that does not fall to 0, with step functions"""
    if not has_switches(f, w.t):
        return None
    cells = cells_of(w, f)
    if cells is not None and all(c.f == ZERO for c in cells):
        return one_step(w, f, ZERO, "zero")
    if cells is None or len(cells) < 2:
        return None
    jumps = [_Jump(b.low, tidy(expand(total(b.f, minus(a.f))))) for a, b in pairwise(cells)]
    jumps = [j for j in jumps if j.h != ZERO]
    if cells[0].f == ZERO and len(jumps) == 1 and jumps[0].at != ZERO:
        return _late(w, f, jumps[0], depth)
    if cells[-1].f == ZERO and len(jumps) == 1:  # on the left: g(x)u(a - x)
        (j,) = jumps
        new = product(cells[0].f, unit_step(tidy(total(j.at, minus(w.t))), w.style))
        if new in (f, tidy(f)):
            return None
        return rewritten(w, f, new, "with-steps", {}, depth=depth)
    parts = [cells[0].f] if cells[0].f != ZERO else []
    parts += [_with_step(w, j) for j in jumps]
    new = total(*parts)
    return None if new in (f, tidy(f)) else rewritten(w, f, new, "with-steps", {}, depth=depth)


def _with_step(w: Work, j: _Jump) -> Expr:
    jump = unit_step(less(w.t, j.at), w.style)
    return jump if j.h == ONE else product(j.h, jump)


def _late(w: Work, f: Expr, j: _Jump, depth: int) -> Found | None:
    """``g(x)u(x-a) = h(x-a)u(x-a)``: a shift"""
    if j.at == ZERO:
        return None
    x = w.t
    g = tidy(expand(evaluated(substitute(j.h, {x: total(x, j.at)}))))
    jump = unit_step(x, w.style)
    h = jump if g == ONE else product(g, jump)
    inner = transform(w, h, depth + 1)
    value = _turned_value(w, j.at, inner.value)
    letter = w.new_letter("a b c k")
    params: dict[str, Param] = {
        "rule": rules.shift(w, letter),
        "a": letter,
        "value": j.at,
        "g": Eq(w.inner(), h),
        "x": x,
        "inner": Eq(inner.start, inner.value),
    }
    goal = w.goal(f)
    return Found(goal, value, (step("shift", goal, value, params, inner.steps),))


# -- 11. other forms -----------------------------------------------------------------------------
def _normal(w: Work, f: Expr, depth: int) -> Found | None:
    """``u(x - 2)`` for ``u(3x - 6)``, ``|x|`` for ``|-x|``, ``2|x|`` for ``|2x|``"""

    def of(e: Expr) -> Expr:
        children = e.children()
        if children and not isinstance(e, Piecewise):
            new = tuple(of(c) for c in children)
            e = e if new == children else e.rebuild(new)
        if not (isinstance(e, Apply) and e.fn in ("step", "sgn", "abs", "impulse")):
            return e
        found = line(w, e.args[0])
        if found is None or found[0] in (ZERO, ONE):
            return e
        k, b = found
        u = less(w.t, tidy(quotient(minus(b), k)))
        if e.fn == "impulse":
            return e
        if w.is_positive(k):
            side = e.rebuild((u,))
            return product(k, side) if e.fn == "abs" else side
        if not w.is_positive(tidy(minus(k))):
            return e
        if e.fn == "abs":
            return product(tidy(minus(k)), e.rebuild((u,)))
        if e.fn == "sgn":
            return minus(e.rebuild((u,)))
        return e.rebuild((tidy(minus(u)),)) if k != Neg(ONE) else e

    new = tidy(of(f))
    return None if new == f or new == tidy(f) else rewritten(w, f, new, "normal", {}, depth=depth)


def _bell(w: Work, f: Expr, depth: int) -> Found | None:
    """``e^{-ax^2+bx+c}``: complete the square"""
    if not (isinstance(f, Pow) and f.base == E and isinstance(f.exp, Add)):
        return None
    q = quadratic(w, f.exp)
    if q is None or has_i(f.exp):
        return None
    a = tidy(minus(q[0]))
    if not w.is_positive(a):
        return None
    if q[1] == ZERO:
        return _apart(w, f, f.exp, depth)
    at = tidy(quotient(q[1], product(Int(2), a)))
    rest = tidy(neat(total(q[2], product(a, Pow(at, Int(2))))))
    square = minus(tidy(product(a, Pow(less(w.t, at), Int(2)))))
    if rest == ZERO:
        return None
    new = product(Pow(E, rest), Pow(E, square))
    params: dict[str, Param] = {"square": Eq(f.exp, total(square, rest))}
    return rewritten(w, f, new, "square", params, depth=depth)


def _apart(w: Work, f: Expr, u: Expr, depth: int) -> Found | None:
    """``e^{x+c} = e^c e^x``"""
    fixed = [x for x in terms_of(u) if not depends(x, w.t)]
    if not fixed:
        return None
    rest = [x for x in terms_of(u) if depends(x, w.t)]
    new = product(Pow(E, total(*fixed)), Pow(E, total(*rest)))
    return rewritten(w, f, new, "exponent-apart", {}, depth=depth)


def _one_exponential(w: Work, f: Expr, depth: int) -> Found | None:
    """``e^{-4x^2}`` for ``e^{-x^2}e^{-3x^2}``"""
    above, below = (f.num, f.den) if isinstance(f, Frac) else (f, ONE)
    factors = factors_of(above)
    powers = [x for x in factors if isinstance(x, Pow) and x.base == E and not has_i(x)]
    if len(powers) < 2 or any(isinstance(n, Apply) for x in powers for _, n in x.walk()):
        return None
    rest = [x for x in factors if x not in powers]
    u = tidy(expand(total(*(x.exp for x in powers))))
    new = quotient(product(Pow(E, u), *rest) if u != ZERO else product(*rest), below)
    return rewritten(w, f, new, "exponents-together", {}, depth=depth)


def _exponents(w: Work, f: Expr, depth: int) -> Found | None:
    """``e^{-(x+1)}`` with its constant in front; ``e^{-x}e^{-2ix}`` for ``e^{-(1+2i)x}``"""
    changed = False

    def of(e: Expr) -> Expr:
        nonlocal changed
        if isinstance(e, Pow) and e.base == E:
            u = tidy(expand(e.exp))
            terms = terms_of(u)
            if not has_i(u) and line(w, u) is None:
                return e
            fixed = [x for x in terms if not depends(x, w.t)]
            turning = [x for x in terms if depends(x, w.t) and has_i(x)]
            real = [x for x in terms if depends(x, w.t) and not has_i(x)]
            groups = [g for g in (fixed, turning, real) if g]
            if len(groups) > 1:
                changed = True
                return product(*(Pow(E, total(*g)) for g in groups))
        children = e.children()
        return e.rebuild(tuple(of(c) for c in children)) if children else e

    new = of(f)
    if not changed:
        return None
    return rewritten(w, f, _flat(new), "exponent-apart", {}, depth=depth)


def _flat(e: Expr) -> Expr:
    if isinstance(e, Mul):
        return product(*factors_of(e))
    if isinstance(e, Frac):
        return quotient(_flat(e.num), e.den)
    return e


def _wave_sum(w: Work, f: Expr, depth: int) -> Found | None:
    """Powers and products of waves as a sum: ``\\sin^2 x = \\frac{1 - \\cos 2x}{2}``"""
    above, below = (f.num, f.den) if isinstance(f, Frac) else (f, ONE)
    waves = [x for x in factors_of(above) if _is_wave_power(x)]
    if not waves or (len(waves) == 1 and isinstance(waves[0], Apply)):
        return None
    rest = [x for x in factors_of(above) if x not in waves]
    both = product(*waves)
    summed = as_sum(both, w.t)
    if summed is None:
        return None
    terms = [tidy(quotient(product(x, *rest), below)) for x in terms_of(summed)]
    params: dict[str, Param] = {"formula": Eq(both, tidy(summed))}
    return rewritten(w, f, total(*terms), "waves-apart", params, depth=depth)


def _is_wave_power(x: Expr) -> bool:
    base = x.base if isinstance(x, Pow) and isinstance(x.exp, Int) and x.exp.value > 0 else x
    return isinstance(base, Apply) and base.fn in WAVES


def _hyperbolic(w: Work, f: Expr, depth: int) -> Found | None:
    """``\\cosh x = \\frac{e^x + e^{-x}}{2}``, above the line; ``\\operatorname{sech} x`` is
    ``\\frac{1}{\\cosh x}``"""
    plain = _without_sech(f, w.t)
    if plain != f:
        return rewritten(w, f, tidy(plain), "sech-written", {}, depth=depth)
    above, below = (f.num, f.den) if isinstance(f, Frac) else (f, ONE)
    found = [x for x in factors_of(above) if isinstance(x, Apply) and x.fn in ("sinh", "cosh")]
    if not found:
        return None
    x = found[0]
    u = x.args[0]
    up, down = Pow(E, u), Pow(E, minus(u))
    both = total(up, down if x.fn == "cosh" else minus(down))
    rest = [y for y in factors_of(above) if y is not x]
    terms = [tidy(quotient(product(y, *rest), product(Int(2), below))) for y in terms_of(both)]
    params: dict[str, Param] = {"formula": Eq(x, quotient(both, Int(2)))}
    return rewritten(w, f, total(*terms), "hyperbolic", params, depth=depth)


def _without_sech(e: Expr, x: Sym) -> Expr:
    children = e.children()
    if children:
        e = e.rebuild(tuple(_without_sech(c, x) for c in children))
    if isinstance(e, Apply) and e.fn == "sech" and depends(e, x):
        return quotient(ONE, Apply("cosh", e.args))
    if isinstance(e, Pow) and isinstance(e.base, Frac) and e.base.num == ONE:
        return quotient(ONE, Pow(e.base.den, e.exp))
    return e


def _fraction_of_sum(w: Work, f: Expr, depth: int) -> Found | None:
    """``\\frac{1}{i\\omega} - \\frac{e^{-2i\\omega}}{i\\omega}`` for one fraction"""
    if not isinstance(f, Frac) or not isinstance(f.num, Add) or not has_i(f.den):
        return None
    if not any(isinstance(n, Pow) and n.base == E for _, n in f.num.walk()):
        return None
    return _expanded(w, f, depth)


def _signals_written(w: Work, f: Expr, depth: int) -> Found | None:
    """``\\frac{\\sin\\pi x}{\\pi x}`` for ``\\operatorname{sinc} x``"""

    def of(e: Expr) -> Expr:
        children = e.children()
        if children:
            e = e.rebuild(tuple(of(c) for c in children))
        if isinstance(e, Apply) and e.fn == "sinc" and depends(e, w.t):
            u = tidy(product(PI, e.args[0]))
            return quotient(Apply("sin", (u,)), u)
        return e

    new = of(f)
    if new == f:
        return None
    return rewritten(w, f, tidy(new), "sinc-written", {}, depth=depth)


def _chirp(w: Work, f: Expr, depth: int) -> Found | None:
    """``\\cos ax^2 + i\\sin ax^2`` for ``e^{iax^2}``"""
    if not (isinstance(f, Pow) and f.base == E):
        return None
    parts = complex_parts(f.exp)
    if parts is None or parts[0] != ZERO or line(w, parts[1]) is not None:
        return None
    u = parts[1]
    sign = is_negative(u)
    u = tidy(minus(u)) if sign else u
    wave = times_i(Apply("sin", (u,)))
    new = total(Apply("cos", (u,)), minus(wave) if sign else wave)
    return rewritten(w, f, new, "euler", {}, depth=depth)


def _expanded(w: Work, f: Expr, depth: int) -> Found | None:
    """Brackets multiplied out: ``(1 + \\cos x)e^{-x^2}``"""
    above, below = (f.num, f.den) if isinstance(f, Frac) else (f, ONE)
    new = tidy(expand(above))
    if not isinstance(new, Add):
        return None
    terms = [tidy(quotient(x, below)) for x in new.terms]
    whole = total(*terms)
    if whole == f:
        return None
    return rewritten(w, f, whole, "expand", {}, depth=depth)


def _rational(w: Work, f: Expr, depth: int) -> Found | None:
    from incal.solvers.fourier.rational import by_fractions  # noqa: PLC0415 - cycle

    return by_fractions(w, f, depth)


def _bars(w: Work, f: Expr, depth: int) -> Found | None:
    """``|x|`` for ``\\sqrt{x^2}``"""
    new = with_bars(f)
    if new == f:
        return None
    return rewritten(w, f, new, "bars", {}, depth=depth)


_RULES: Final[tuple[Rule, ...]] = (
    _bars,
    _by_table,
    _unknown,
    _impulse,
    _frequency_shift,
    _bell,
    _one_exponential,
    _shift,
    _exponents,
    _wave_sum,
    _rational,
    _normal,
    _any_shape,
    _modulation,
    _times_power,
    _reverse,
    _switches,
    _hyperbolic,
    _signals_written,
    _chirp,
    _expanded,
)


__all__ = ["as_child", "combined", "moved", "slope", "transform"]
