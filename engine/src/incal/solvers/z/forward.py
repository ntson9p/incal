r"""The rules for ``\mathcal{Z}\{f[n]\}``.

The table comes first, then linearity, then the structure of a product: an impulse picks one
number, a step function shifts the sequence, a power ``a^n`` scales ``z``, a power ``n^p``
gives derivatives.
"""

from __future__ import annotations

from collections.abc import Iterable
from typing import Final

from incal.algebra.terms import expand
from incal.core.steps import Param, Step
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Claim,
    Derivative,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Le,
    Lt,
    Mul,
    Neg,
    Piecewise,
    Pow,
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.fourier_series.moments import as_sum
from incal.solvers.integral.common import derivative
from incal.solvers.laplace.common import facing, is_letter_free, moved_to, whole
from incal.solvers.laplace.forward import has_unknown, minus_each, next_slope
from incal.solvers.laplace.fractions import polynomial, written
from incal.solvers.laplace.fractions import times as times_
from incal.solvers.laplace.linear import collected, is_transform_slope, linear
from incal.solvers.odes.common import evaluated, neat, terms_of
from incal.solvers.z.common import (
    MAX_DEPTH,
    ONE,
    PI,
    ZERO,
    Found,
    Work,
    ZError,
    at,
    depends,
    factors,
    is_row,
    less,
    minus,
    one_step,
    power,
    product,
    quotient,
    rewritten,
    split_constant,
    step,
    tidy,
    total,
)
from incal.solvers.z.forms import one_function, settled
from incal.solvers.z.table import Parts, from_table, line, parts_of, wave_image
from incal.verify.transform_terms import Reader

WRITTEN: Final = 8
"""A finite sequence with so many numbers is written out."""
FAR: Final = 200


def transform(w: Work, f: Expr, depth: int = 0) -> Found:
    """``\\mathcal{Z}\\{f[n]\\}`` with its steps; :class:`ZError` when no way is found."""
    if depth > MAX_DEPTH:
        raise ZError("z-unknown")
    row = from_table(w, f)
    if row is not None:
        return row
    if isinstance(f, Piecewise):
        return _pieces(w, f, depth)
    c, g = split_constant(f, w.t)
    if isinstance(f, Add) or c != ONE or g == ONE:
        return _linear(w, f, depth)
    return _product(w, f, depth)


# -- linearity -------------------------------------------------------------------------------
def _linear(w: Work, f: Expr, depth: int) -> Found:
    """``\\mathcal{Z}\\{2n + 3 \\cdot 2^n\\} = 2\\mathcal{Z}\\{n\\} + 3\\mathcal{Z}\\{2^n\\}``"""
    goal = w.goal(f)
    parts = _gathered(split_constant(x, w.t) for x in terms_of(f))
    if not parts:
        return one_step(w, f, ZERO, "zero")
    found = [transform(w, g, depth + 1) for _, g in parts]
    apart = total(*(product(c, x.start) for (c, _), x in zip(parts, found, strict=True)))
    values = [product(c, x.value) for (c, _), x in zip(parts, found, strict=True)]
    steps: list[Step] = []
    if apart != goal:
        steps.append(step("linear", goal, apart, {"f": f}))
    if len(parts) == 1:
        c = parts[0][0]
        steps += found[0].inside(lambda e: product(c, e)).steps
    else:
        plain = all(is_row(x) for x in found)
        children = [_as_child(x) for x in found if x.steps]
        steps.append(step("each-table" if plain else "each", apart, total(*values), {}, children))
    out = Found(goal, total(*values), tuple(steps))
    return out.then(combined(w, out.value), lambda a, b: step("simplify", a, b, {}))


def combined(w: Work, v: Expr) -> Expr:
    """The sum in its shortest form"""
    if has_unknown(v):
        return v  # 3z^{-1}X(z)
    return one_function(v, w.s)


def in_front(front: Expr, e: Expr) -> Expr:
    """``8z^{-3}\\mathcal{Z}\\{2^n\\}``: numbers before the power of ``z``"""
    if isinstance(e, Neg):
        return minus(in_front(front, e.arg))
    if isinstance(e, Mul) and rational_value(e.factors[0]) is not None:
        return product(e.factors[0], front, *e.factors[1:])
    return product(front, e)


def _as_child(x: Found) -> Step:
    if x.is_one_step:
        return x.steps[0]
    return step("one", x.start, x.value, {"value": x.value}, x.steps)


def _gathered(parts: Iterable[tuple[Expr, Expr]]) -> list[tuple[Expr, Expr]]:
    """Like sequences together: ``n + 2n``"""
    out: list[tuple[Expr, Expr]] = []
    for c, g in parts:
        for i, (d, h) in enumerate(out):
            if g == h:
                out[i] = (neat(total(d, c)), h)
                break
        else:
            out.append((c, g))
    return [(c, g) for c, g in out if c != ZERO]


# -- products --------------------------------------------------------------------------------
def _product(w: Work, f: Expr, depth: int) -> Found:
    x = parts_of(w, f)
    if x.c != ONE:
        return _constant_out(w, f, x, depth)
    if x.spikes:
        return _sifted(w, f, x.spikes[0])
    if x.steps:
        found = _switched(w, f, x, depth)
        if found is not None:
            return found
    for way in (_from_zero, _waves, _scaled, _times_n, _unknown, _sums, _below, _spread):
        found = way(w, f, x, depth)
        if found is not None:
            return found
    raise ZError("z-unknown")


def _constant_out(w: Work, f: Expr, x: Parts, depth: int) -> Found:
    """``2^{n+1} = 2 \\cdot 2^n``"""
    rest = product(power(w.t, Int(x.p)), _power_of(x.base, w.t), x.rest())
    new = product(x.c, rest)
    return rewritten(w, f, new, "powers", {}, solve=lambda e: transform(w, e, depth + 1))


def _without(w: Work, f: Expr, one: Expr) -> Expr:
    """``f`` without the factor ``one``"""
    above: list[Expr] = []
    below: list[Expr] = []
    gone = False
    for x, under in factors(f):
        if not gone and not under and x == one:
            gone = True
        else:
            (below if under else above).append(x)
    return tidy(quotient(product(*above), product(*below)))


# an impulse
def _sifted(w: Work, f: Expr, spike: Apply) -> Found:
    """``n^2\\delta[n-3] = 9\\delta[n-3]``"""
    found = line(w, spike.args[0])
    if found is None or rational_value(found[0]) not in (1, -1) or len(spike.args) > 1:
        raise ZError("z-unknown")
    place = neat(minus(quotient(found[1], found[0])))
    here = w.pulse(less(w.t, place))
    g = _without(w, f, spike)
    if g == ONE:
        return rewritten(w, f, here, "turn-impulse", {}, solve=lambda e: _needed(from_table(w, e)))
    k = whole(place)
    if k is not None and k < 0 and not w.two_sided:
        return one_step(w, f, ZERO, "zero")
    value = _number(w, g, place)
    new = product(value, here)
    return rewritten(
        w,
        f,
        new,
        "sift",
        {"k": place, "value": value},
        solve=lambda e: transform(w, e, MAX_DEPTH - 1),
    )


def _needed(found: Found | None) -> Found:
    if found is None:
        raise ZError("z-unknown")
    return found


def _number(w: Work, f: Expr, k: Expr) -> Expr:
    """``f[k]``"""
    n = whole(k)
    if isinstance(f, Piecewise) or any(isinstance(x, Piecewise) for _, x in f.walk()):
        raise ZError("z-unknown")
    e = substitute(f, {w.t: k})
    if n is not None:
        e = _switches_at(e)
    return neat(evaluated(e))


def _switches_at(e: Expr) -> Expr:
    """Steps and impulses at numbers: ``u[0] = 1``"""
    if isinstance(e, Apply) and e.fn in ("step", "impulse") and len(e.args) == 1:
        q = rational_value(neat(e.args[0]))
        if q is not None:
            return ONE if (q >= 0 if e.fn == "step" else q == 0) else ZERO
    children = e.children()
    new = tuple(_switches_at(c) for c in children)
    return e if new == children else tidy(e.rebuild(new))


# a step
def _switched(w: Work, f: Expr, x: Parts, depth: int) -> Found | None:
    """``u[n]``, ``u[n-k]`` or ``u[k-n]``"""
    jump = x.steps[0]
    found = line(w, jump.args[0])
    if found is None or rational_value(found[0]) not in (1, -1):
        raise ZError("z-unknown")
    k, b = found
    g = _without(w, f, jump)
    if k == ONE:
        place = tidy(minus(b))
        return _begins(w, f, g, place, x, depth=depth)
    return _ends(w, f, g, b, jump, depth=depth)


def _begins(w: Work, f: Expr, g: Expr, place: Expr, x: Parts, *, depth: int) -> Found | None:
    """``g[n]u[n-k]``: the sequence begins at ``k``"""
    n = w.t
    k = whole(place)
    if k is None:
        letters = free_letters(place)
        if not letters or not isinstance(place, Sym):
            raise ZError("z-unknown")
        w.need_place(place)
    elif k <= 0 and not w.two_sided:
        return rewritten(w, f, g, "step-is-one", {}, solve=lambda e: transform(w, e, depth + 1))
    elif k == 0:
        return None
    if k is not None and 0 < k <= FAR:
        inner = [_number_or_none(w, g, Int(j)) for j in range(k)]
        if k <= WRITTEN and all(v == ZERO for v in inner):  # n u[n-1] = n
            shown = product(g, w.switch(n)) if w.two_sided else g
            return rewritten(
                w,
                f,
                shown,
                "step-not-needed",
                {"k": place},
                solve=lambda e: transform(w, e, depth + 1),
            )
    m = _later(w, g, place)
    if m is None:
        raise ZError("z-unknown")
    inner_ = transform(w, m, depth + 1)
    delay = power(w.s, tidy(minus(place)))
    goal = w.goal(f)
    middle = product(delay, inner_.start)
    params: dict[str, Param] = {
        "k": place,
        "n": n,
        "later": Eq(w.call("g", n), m),
        "whole": Eq(tidy(g), substitute(w.call("g", n), {n: less(n, place)})),
        "delay": delay,
    }
    key = "delay-one" if m == ONE else "delay"
    steps = [step(key, goal, middle, params), *inner_.inside(lambda e: in_front(delay, e)).steps]
    out = Found(goal, product(delay, inner_.value), tuple(steps))
    del x
    return out.then(combined(w, out.value), lambda a, b: step("simplify", a, b, {}))


def _number_or_none(w: Work, g: Expr, k: Expr) -> Expr | None:
    if any(isinstance(d, Frac) and depends(d.den, w.t) for _, d in g.walk()) or has_unknown(g):
        return None
    try:
        return _number(w, g, k)
    except ZError:
        return None


def _later(w: Work, g: Expr, k: Expr) -> Expr | None:
    """``g[n+k]``, worked out: ``8 \\cdot 2^n`` for ``2^n`` and 3"""
    if has_unknown(g):
        e = substitute(g, {w.t: total(w.t, k)})
        return _inner_tidied(e)
    moved = substitute(g, {w.t: total(w.t, k)})
    moved = _inner_tidied(moved)
    x = parts_of(w, moved)
    shown = product(x.c, power(w.t, Int(x.p)), _power_of(x.base, w.t), x.rest())
    return tidy(expand(shown)) if any(isinstance(y, Add) for y in x.others) else tidy(shown)


def _power_of(a: Expr, n: Sym) -> Expr:
    if a == ONE:
        return ONE
    if isinstance(a, Pow):
        return Pow(a.base, tidy(product(a.exp, n)))
    return Pow(a, n)


def _inner_tidied(e: Expr) -> Expr:
    children = e.children()
    new = tuple(_inner_tidied(c) for c in children)
    e = e if new == children else e.rebuild(new)
    return neat(e) if isinstance(e, Add) else e


def _ends(w: Work, f: Expr, g: Expr, b: Expr, jump: Apply, *, depth: int) -> Found:
    """``g[n]u[k-n]``: the last number is the one at ``k``"""
    k = whole(b)
    if w.two_sided:
        raise ZError("z-unknown")
    if k is not None and k < 0:
        return one_step(w, f, ZERO, "zero")
    if k is not None and k < WRITTEN:
        return written_out(w, f, [(j, _number(w, f, Int(j))) for j in range(k + 1)])
    new = total(g, minus(product(g, w.switch(less(w.t, tidy(total(b, ONE)))))))
    return rewritten(
        w, f, new, "end-as-steps", {"jump": jump}, solve=lambda e: transform(w, e, depth + 1)
    )


def written_out(w: Work, f: Expr, numbers: list[tuple[int, Expr]]) -> Found:
    """``1 + z^{-1} + z^{-2}`` for a sequence with a few numbers"""
    kept = [(j, v) for j, v in numbers if v != ZERO]
    if not kept:
        return one_step(w, f, ZERO, "zero")
    value = total(*(product(v, power(w.s, Int(-j))) for j, v in kept))
    return one_step(w, f, value, "written-out", {"n": w.t})


# numbers that repeat
def _from_zero(w: Work, f: Expr, x: Parts, depth: int) -> Found | None:
    """``|n| = n``, ``\\cos n\\pi = (-1)^n`` and ``\\sin n\\pi = 0``"""
    put: dict[Expr, Expr] = {}
    for _, e in f.walk():
        if isinstance(e, Apply) and e.fn == "abs":
            found = line(w, e.args[0])
            if found is not None and w.is_positive_now(found[0]) and found[1] == ZERO:
                put[e] = e.args[0]
    if put:
        new = tidy(substitute(f, put))
        return rewritten(w, f, new, "bars", {"n": w.t}, solve=lambda e: transform(w, e, depth + 1))
    for g in x.waves:
        found = line(w, g.args[0])
        if found is None or g.fn not in ("sin", "cos"):
            continue
        turns = whole(neat(quotient(found[0], PI)))
        if turns is None:
            continue
        ahead = neat(evaluated(Apply(g.fn, (found[1],))))
        sign = ONE if turns % 2 == 0 else Pow(Int(-1), w.t)
        short = product(ahead, sign) if ahead != ZERO else ZERO
        new = product(_without(w, f, g), short) if short != ZERO else ZERO
        params: dict[str, Param] = {"rule": Eq(g, short)}
        if new == ZERO:
            return one_step(w, f, ZERO, "half-turns", {**params, "f": ZERO, "n": w.t})
        return rewritten(
            w, f, tidy(new), "half-turns", params, solve=lambda e: transform(w, e, depth + 1)
        )
    return None


def _waves(w: Work, f: Expr, x: Parts, depth: int) -> Found | None:
    """Products and powers of waves, and waves that do not begin at 0"""
    waves = product(*x.waves)
    more = [
        y
        for y in x.others
        if isinstance(y, Pow) and isinstance(y.base, Apply) and y.base.fn in ("sin", "cos")
    ]
    if len(x.waves) + len(more) > 1 or more:
        parts = as_sum(product(waves, *more), w.t)
        if parts is None:
            return None
        rest = f
        for g in (*x.waves, *more):
            rest = _without(w, rest, g)
        new = total(*(tidy(product(rest, y)) for y in terms_of(parts)))
        return rewritten(w, f, new, "waves-apart", {}, solve=lambda e: transform(w, e, depth + 1))
    if len(x.waves) != 1:
        return None
    (g,) = x.waves
    found = line(w, g.args[0])
    if found is None:
        return None
    speed, ahead = found
    if ahead == ZERO or g.fn not in ("sin", "cos"):
        return None
    sin_, cos_ = (Apply(fn, (tidy(product(speed, w.t)),)) for fn in ("sin", "cos"))
    s, c = (neat(evaluated(Apply(fn, (ahead,)))) for fn in ("sin", "cos"))
    apart = (
        total(product(c, sin_), product(s, cos_))
        if g.fn == "sin"
        else total(product(c, cos_), minus(product(s, sin_)))
    )
    rest = _without(w, f, g)
    new = total(*(tidy(product(rest, y)) for y in terms_of(tidy(apart))))
    out = rewritten(
        w,
        f,
        new,
        "angle-apart",
        {"wave": Eq(g, tidy(apart))},
        solve=lambda e: transform(w, e, depth + 1),
    )
    if x.p or x.others or x.below or is_letter_free(ahead):
        return out
    return out.then(
        ahead_image(g.fn, x.base, speed, ahead, w.s), lambda a, b: step("simplify", a, b, {})
    )


def ahead_image(fn: str, a: Expr, b: Expr, c: Expr, z: Sym) -> Expr:
    """``\\frac{z(z\\cos c - a\\cos(b-c))}{z^2-2az\\cos b+a^2}`` for ``a^n\\cos(bn+c)``"""
    row = wave_image("cos", a, b, z)
    assert isinstance(row, Frac)
    here = neat(evaluated(Apply(fn, (c,))))
    back = tidy(product(a, neat(evaluated(Apply(fn, (less(b, c),))))))
    first = tidy(product(z, here))
    return quotient(product(z, total(first, minus(back) if fn == "cos" else back)), row.den)


# a power a^n
def _scaled(w: Work, f: Expr, x: Parts, depth: int) -> Found | None:
    """``\\mathcal{Z}\\{a^ng[n]\\} = G(z/a)``"""
    if x.base == ONE or (x.p and x.waves):
        return None
    g = product(power(w.t, Int(x.p)), x.rest())
    if g == ONE or x.c != ONE:
        return None
    if isinstance(g, Add) or any(isinstance(y, Add) for y in x.others):
        return None  # first the bracket
    inner = transform(w, g, depth + 1)
    place = tidy(quotient(w.s, x.base))
    if isinstance(x.base, Pow):
        place = product(w.s, Pow(x.base.base, tidy(minus(x.base.exp))))
    goal = w.goal(f)
    formal = moved_to(inner.value, w.s, place)
    value = (
        _units_last(_inner_tidied(formal))
        if has_unknown(formal)
        else stretched(inner.value, x.base, w.s) or settled(formal, w.s)
    )
    params: dict[str, Param] = {
        "a": x.base,
        "n": w.t,
        "z": w.s,
        "inner": Eq(inner.start, inner.value),
        "place": place,
    }
    first = step("scale", goal, formal, params, inner.steps)
    out = Found(goal, formal, (first,))
    return out.then(value, lambda a, b: step("simplify", a, b, {}))


def _units_last(e: Expr) -> Expr:
    """``\frac{a}{z}X\\left(\frac za\right)`` for ``\frac{aX(z/a)}{z}``"""
    out: list[Expr] = []
    for t in terms_of(e):
        units = [x for x, below in factors(t) if not below and has_unknown(x)]
        if len(units) != 1 or any(has_unknown(x) for x, below in factors(t) if below):
            return e
        above = [x for x, below in factors(t) if not below and x is not units[0]]
        rest = quotient(product(*above), product(*(x for x, below in factors(t) if below)))
        out.append(product(rest, units[0]))
    return total(*out)


def stretched(v: Expr, a: Expr, z: Sym) -> Expr | None:
    """``G(z/a)`` for a quotient of polynomials: ``\\frac{az(z+a)}{(z-a)^3}``"""
    if isinstance(v, Add):
        parts = [stretched(x, a, z) for x in v.terms]
        found = [x for x in parts if x is not None]
        return total(*found) if len(found) == len(parts) else None
    degree = 0
    front: list[Expr] = []
    sides: tuple[list[Expr], list[Expr]] = ([], [])
    for x, below in factors(v):
        base, times = x, 1
        if isinstance(x, Pow):
            k = whole(x.exp)
            if k is None:
                if below and x.base == less(z, ONE):  # (z-1)^{k+1}
                    front.append(Pow(a, x.exp))
                    sides[1].append(Pow(less(z, a), x.exp))
                    continue
                return None
            base, times = x.base, k
        p = polynomial(base, z, Reader(z, ()))
        if p is None:
            return None
        top = len(p) - 1
        new = [times_(c, neat(power(a, Int(top - k)))) for k, c in enumerate(p)]
        degree += (times if below else -times) * top
        sides[below].append(power(facing(written(new, z), z) if top else x, Int(times)))
    if front:
        scale = neat(product(*front, Pow(a, Int(degree))))
        return quotient(product(scale, *sides[0]), product(*sides[1]))
    scale = neat(Pow(a, Int(degree))) if degree else ONE
    return settled(quotient(product(scale, *sides[0]), product(*sides[1])), z)


# a power of n
def _times_n(w: Work, f: Expr, x: Parts, depth: int) -> Found | None:
    """``\\mathcal{Z}\\{ng[n]\\} = -z\\frac{d}{dz}G(z)``"""
    if x.p == 0 or (any(isinstance(y, Add) for y in x.others)):
        return None
    if any(y != Apply("factorial", (w.t,)) for y in x.below):
        return None
    g = _without(w, f, w.t if x.p == 1 else power(w.t, Int(x.p)))
    if g == f:
        return None
    lower = product(power(w.t, Int(x.p - 1)), g)
    inner = transform(w, tidy(lower), depth + 1)
    slope = Derivative(inner.value, w.s, 1)
    formal = minus(product(w.s, slope))
    goal = w.goal(f)
    params: dict[str, Param] = {
        "inner": Eq(inner.start, inner.value),
        "z": w.s,
        "n": w.t,
    }
    first = step("times-n", goal, formal, params, inner.steps)
    if has_unknown(inner.value):
        so_far = Found(goal, _unknown_slope(w, inner.value), (first,))
        return so_far.then(
            _product_rule(w, inner.value), lambda a, b: step("product-rule", a, b, {})
        )
    d = derivative(inner.value, w.s)
    if d is None:
        raise ZError("z-unknown")
    value = settled(minus(product(w.s, d.result)), w.s)
    return Found(goal, value, (first, step("work-out-slope", formal, value, {})))


def _unknown_slope(w: Work, v: Expr) -> Expr:
    return minus(product(w.s, Derivative(v, w.s, 1)))


def _product_rule(w: Work, v: Expr) -> Expr:
    """``z^2X''(z) + zX'(z)`` for ``-z\frac{d}{dz}(-zX'(z))``"""
    is_unit = is_transform_slope(w.names, w.s)
    form = None if isinstance(v, Apply) else linear(v, is_unit)
    if form is None:
        return _unknown_slope(w, v)
    parts: list[Expr] = []
    for unit, c in form.parts:
        dc = derivative(c, w.s)
        if dc is None:
            return _unknown_slope(w, v)
        parts += [
            product(w.s, c, next_slope(unit, w.s)),
            product(w.s, neat(dc.result), unit),
        ]
    if form.rest:
        rest = derivative(total(*form.rest), w.s)
        if rest is None:
            return _unknown_slope(w, v)
        parts.append(product(w.s, neat(rest.result)))
    return minus_each(collected(total(*parts), w.s, is_unit))


# sequences without a formula
def _unknown(w: Work, f: Expr, x: Parts, depth: int) -> Found | None:
    """``x[n]``, ``x[n-k]`` and ``x[n+k]``"""
    del x, depth
    if not isinstance(f, Apply) or f.is_known or len(f.args) != 1:
        return None
    found = line(w, f.args[0])
    if found is None or found[0] != ONE:
        raise ZError("z-unknown")
    n, z = w.t, w.s
    image = w.transform_of(f.fn)
    name = Eq(w.goal(w.call(f.fn, n)), image)
    ahead = whole(found[1])
    if found[1] == ZERO:
        return one_step(w, f, image, "name", {"rule": name})
    if w.two_sided:
        raise ZError("z-unknown")
    if ahead is None:
        return _late_by_letter(w, f, tidy(minus(found[1])), image, name)
    if ahead < 0 and f.fn in w.earlier:
        return _with_earlier(w, f, -ahead, name)
    if ahead < 0:
        w.causal = True
        value = product(power(z, Int(ahead)), image)
        return one_step(
            w,
            f,
            value,
            "late",
            {"delay": power(z, Int(ahead)), "k": Int(-ahead), "rule": name, "x": w.call(f.fn, n)},
        )
    if ahead > 8:
        raise ZError("z-unknown")
    firsts = [
        minus(product(power(z, Int(ahead - j)), w.given.get((f.fn, j), w.call(f.fn, Int(j)))))
        for j in range(ahead)
    ]
    value = total(product(power(z, Int(ahead)), image), *(e for e in firsts if e != ZERO))
    return one_step(
        w, f, value, "early", {"delay": power(z, Int(ahead)), "k": Int(ahead), "rule": name}
    )


def _late_by_letter(w: Work, f: Apply, k: Expr, image: Expr, name: Eq) -> Found:
    """``z^{-k}X(z)`` for ``x[n-k]``"""
    if not isinstance(k, Sym) or f.fn in w.earlier:
        raise ZError("z-unknown")
    w.need_place(k)
    w.causal = True
    delay = power(w.s, minus(k))
    params: dict[str, Param] = {"delay": delay, "k": k, "rule": name, "x": w.call(f.fn, w.t)}
    return one_step(w, f, product(delay, image), "late", params)


def _with_earlier(w: Work, f: Apply, k: int, name: Eq) -> Found:
    """``z^{-2}Y(z) + z^{-1}y[-1] + y[-2]`` for ``y[n-2]``"""
    z = w.z
    firsts = [product(power(z, Int(j - k)), w.call(f.fn, Int(-j))) for j in range(1, k + 1)]
    delay = power(z, Int(-k))
    value = total(product(delay, name.rhs), *firsts)
    return one_step(w, f, value, "late-values", {"delay": delay, "k": Int(k), "rule": name})


# sums
def _sums(w: Work, f: Expr, x: Parts, depth: int) -> Found | None:
    """A running sum, and a convolution"""
    del x
    if not isinstance(f, Sum) or f.upper != w.t or f.lower != ZERO:
        return None
    k = f.var
    g, h = _convolved(w, f)
    goal = w.goal(f)
    if h is None:
        inner = transform(w, g, depth + 1)
        front = quotient(w.s, less(w.s, ONE))
        middle = product(front, inner.start)
        params: dict[str, Param] = {"front": front, "k": k, "f": g}
        steps = [
            step("running-sum", goal, middle, params),
            *inner.inside(lambda e: product(front, e)).steps,
        ]
        out = Found(goal, product(front, inner.value), tuple(steps))
    else:
        one, two = transform(w, g, depth + 1), transform(w, h, depth + 1)
        middle = product(one.start, two.start)
        both = product(one.value, two.value)
        children = [_as_child(y) for y in (one, two) if y.steps]
        params = {"f": g, "g": h}
        steps = [
            step("convolution", goal, middle, params),
            step("each", middle, both, {}, children),
        ]
        out = Found(goal, both, tuple(steps))
    if has_unknown(out.value):
        return out
    return out.then(settled(out.value, w.s), lambda a, b: step("simplify", a, b, {}))


def _convolved(w: Work, f: Sum) -> tuple[Expr, Expr | None]:
    """``g`` and ``h`` for ``\\sum_{k=0}^n g[k]h[n-k]``"""
    k, n = f.var, w.t
    own: list[tuple[Expr, bool]] = []
    other: list[tuple[Expr, bool]] = []
    m = Sym("~m", n.domain)
    for x, below in factors(f.expr):
        if not depends(x, n):
            own.append((x, below))
            continue
        turned = _inner_tidied(substitute(x, {k: less(n, m)}))
        if depends(turned, n):
            split = _split_power(w, x, k)
            if split is None:
                raise ZError("z-unknown")
            own.append((split[0], below))
            turned = split[1]
        other.append((substitute(turned, {m: n}), below))
    g, h = (
        quotient(product(*(e for e, b in side if not b)), product(*(e for e, b in side if b)))
        for side in (own, other)
    )
    g = substitute(g, {k: n})
    return tidy(g), (tidy(h) if other else None)


def _split_power(w: Work, x: Expr, k: Sym) -> tuple[Expr, Expr] | None:
    """``a^{n-2k} = a^{-k}a^{n-k}``"""
    if not isinstance(x, Pow) or depends(x.base, w.t):
        return None
    inner = line(w, x.exp)
    if inner is None or inner[0] != ONE:
        return None
    rest = tidy(total(x.exp, minus(w.t), k))
    return Pow(x.base, rest), Pow(x.base, w.t)


# something below the line
def _below(w: Work, f: Expr, x: Parts, depth: int) -> Found | None:
    """``\\frac{1}{n+1}``, ``\\frac{1}{n(n+1)}``, ``\\frac{1}{(n+1)!}``"""
    if not x.below or x.waves or has_unknown(f):
        return None
    if len(x.below) > 1 or x.p or x.others:
        return _fractions(w, f, x, depth)
    (d,) = x.below
    late = d.args[0] if isinstance(d, Apply) and d.fn == "factorial" else d
    found = line(w, late)
    if found is None or found[0] != ONE:
        return _fractions(w, f, x, depth) if d is late else None
    ahead = whole(found[1])
    if ahead is None or not 0 < ahead <= WRITTEN:
        return None
    return _brought_forward(w, f, ahead, depth)


def _brought_forward(w: Work, f: Expr, ahead: int, depth: int) -> Found:
    """``\\frac{1}{n+1}`` is ``g[n+1]`` for ``g[n] = \\frac{1}{n}``, ``n \\ge 1``:
    ``\\mathcal{Z}\\{g[n+k]\\} = z^k(G(z) - g[0] - \\dots)``"""
    n, z = w.t, w.s
    g = _inner_tidied(substitute(f, {n: less(n, Int(ahead))}))
    first = 1 if not isinstance(_only_below(f, n), Apply) else 0
    if first:
        g = product(g, w.switch(less(n, ONE)))
    inner = transform(w, tidy(g), depth + 1)
    known = [(j, _number(w, g, Int(j))) for j in range(first, ahead)]
    front = power(z, Int(ahead))
    goal = w.goal(f)
    less_ = [minus(product(v, power(z, Int(-j)))) for j, v in known]
    middle = product(front, total(inner.start, *less_))
    params: dict[str, Param] = {"g": Eq(w.call("g", n), g), "k": Int(ahead), "delay": front}

    def around(e: Expr) -> Expr:
        return product(front, total(e, *less_))

    steps = [step("bring-forward", goal, middle, params), *inner.inside(around).steps]
    out = Found(goal, around(inner.value), tuple(steps))
    return out.then(tidy(out.value), lambda a, b: step("simplify", a, b, {}))


def _only_below(f: Expr, n: Sym) -> Expr:
    return next(x for x, below in factors(f) if below and depends(x, n))


def _fractions(w: Work, f: Expr, x: Parts, depth: int) -> Found | None:
    """``\\frac{1}{n(n+1)}u[n-1]`` by partial fractions"""
    from incal.solvers.laplace.common import Work as LaplaceWork  # noqa: PLC0415
    from incal.solvers.laplace.fractions import (  # noqa: PLC0415
        divided,
        read_fraction,
        simple_fractions,
        written,
    )

    jump = product(*x.steps)
    front = _power_of(x.base, w.t)
    core = quotient(product(power(w.t, Int(x.p)), *x.others), product(*x.below))
    h = LaplaceWork(w.s, w.t, w.ctx, w.conditions, needs=w.needs, used=w.used)
    r = read_fraction(h, core)
    if r is None or any(y.degree != 1 for y in r.factors):
        return None
    whole_, top = divided(r.top, r.below)
    r.top = top
    parts = simple_fractions(h, r) if top else []
    if parts is None or len(parts) + bool(whole_) < 2:
        return None
    pieces = [written(whole_, w.t)] if whole_ else []
    pieces += [y.expression(w.t) for y in parts]
    new = total(*(tidy(product(y, front, jump)) for e in pieces for y in terms_of(e)))
    return rewritten(w, f, new, "fractions", {}, solve=lambda e: transform(w, e, depth + 1))


# a product with a bracket
def _spread(w: Work, f: Expr, x: Parts, depth: int) -> Found | None:
    """``(n+1)2^n = n2^n + 2^n``; a binomial coefficient as a polynomial"""
    put: dict[Expr, Expr] = {}
    for _, e in f.walk():
        if isinstance(e, Apply) and e.fn == "binomial":
            top, low = e.args
            k = whole(low)
            if k is None or not 0 <= k <= 6 or not depends(top, w.t):
                raise ZError("z-unknown")
            put[e] = quotient(product(*(tidy(less(top, Int(j))) for j in range(k))), _factorial(k))
    new = substitute(f, put) if put else f
    y = parts_of(w, new) if put else x
    if y.others or put:
        front = [] if y.below else [tidy(expand(product(power(w.t, Int(y.p)), *y.others)))]
        if front and isinstance(front[0], Add):
            rest = product(y.c, _power_of(y.base, w.t), *y.waves, *y.steps)
            new = total(*(tidy(product(rest, t)) for t in front[0].terms))
        elif put:
            new = tidy(new)
    if new == f or isinstance(new, Neg):
        return None
    if isinstance(new, Add) or put:
        return rewritten(w, f, new, "expand", {}, solve=lambda e: transform(w, e, depth + 1))
    return None


def _factorial(k: int) -> Expr:
    out = 1
    for j in range(2, k + 1):
        out *= j
    return Int(out)


# functions in pieces
def _pieces(w: Work, f: Piecewise, depth: int) -> Found:
    """``x[n] = 1`` for ``0 \\le n \\le 3``"""
    cells = ranges(w, f)
    if cells is None:
        raise ZError("z-unknown")
    last = cells[-1]
    ends = [b for _, b, _ in cells if b is not None]
    if last[2] == ZERO and ends and all(b <= WRITTEN for b in ends[-1:]):
        numbers = [(j, _number(w, g, Int(j))) for a, b, g in cells[:-1] for j in range(a, b + 1)]  # type: ignore[operator]
        return written_out(w, f, numbers)
    if last[1] is not None and last[1] <= WRITTEN:
        numbers = [(j, _number(w, g, Int(j))) for a, b, g in cells for j in range(a, b + 1)]  # type: ignore[operator]
        return written_out(w, f, numbers)
    # few numbers at the beginning are changed by impulses
    terms: list[Expr] = []
    before: Expr = ZERO
    for a, _, g in cells:
        gap = neat(less(g, before))
        if gap != ZERO:
            terms += [
                tidy(product(t, w.switch(less(w.t, Int(a))))) if a else t for t in terms_of(gap)
            ]
        before = g
    new = total(*terms)
    return rewritten(w, f, new, "pieces-as-steps", {}, solve=lambda e: transform(w, e, depth + 1))


type Range = tuple[int, int | None, Expr]


def ranges(w: Work, f: Piecewise) -> list[Range] | None:
    """``(first, last, g)`` for every piece from 0 on, in order"""
    marks: set[int] = {0}
    readers: list[tuple[Expr, list[tuple[int | None, int | None]] | None]] = []
    for value, condition in f.pieces:
        if isinstance(condition, Claim):
            readers.append((value, None))
            continue
        chain = condition.items if isinstance(condition, And) else (condition,)
        bounds: list[tuple[int | None, int | None]] = []
        for c in chain:
            found = _bounds(w, c)
            if found is None:
                return None
            bounds.append(found)
            low, high = found
            marks |= {m for m in (low, None if high is None else high + 1) if m is not None}
        readers.append((value, bounds))
    order = sorted(m for m in marks if 0 <= m <= FAR)
    out: list[Range] = []
    for i, a in enumerate(order):
        end = order[i + 1] - 1 if i + 1 < len(order) else None
        g: Expr = ZERO
        for value, bounds_ in readers:
            if bounds_ is None or all(
                (low is None or a >= low) and (high is None or a <= high) for low, high in bounds_
            ):
                g = value
                break
        if out and out[-1][2] == g:
            out[-1] = (out[-1][0], end, g)
        else:
            out.append((a, end, g))
    return out


def _bounds(w: Work, c: Expr) -> tuple[int | None, int | None] | None:
    """The first and the last whole number for ``n \\ge 2``, ``n < 5``, ``n = 3``"""
    if not isinstance(c, (Lt, Le, Gt, Ge, Eq)):
        return None
    a, b = c.lhs, c.rhs
    q = rational_value(b)
    if isinstance(a, Apply) and a.fn == "abs" and a.args == (w.t,) and q is not None:
        if q < 0 or not isinstance(c, (Lt, Le)):  # |n| <= 2
            return None
        last = (-((-q.numerator) // q.denominator)) - 1 if isinstance(c, Lt) else int(q)
        return -last, last
    if b == w.t and isinstance(c, (Lt, Le, Gt, Ge)):
        a, b = b, a
        kind: type[Expr] = {Lt: Gt, Le: Ge, Gt: Lt, Ge: Le}[type(c)]
    else:
        kind = type(c)
        if b == w.t:
            a, b = b, a
    q = rational_value(b)
    if a != w.t or q is None:
        return None
    low, high = -((-q.numerator) // q.denominator), q.numerator // q.denominator
    if kind is Eq:
        return (low, high) if low == high else (1, 0)
    if kind is Ge:
        return low, None
    if kind is Gt:
        return high + 1, None
    if kind is Le:
        return None, high
    return None, low - 1


def at_number(w: Work, f: Expr, k: int) -> Expr:
    """``f[k]`` for the notes"""
    return at(f, w.t, Int(k))


__all__ = ["ahead_image", "combined", "ranges", "stretched", "transform", "written_out"]
