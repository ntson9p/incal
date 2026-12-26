r"""Laplace transforms with steps (ADR-0021 §5).

The rules, in the order in which they are tried:

1. a row of the table (:mod:`incal.solvers.laplace.table`);
2. linearity;
3. an impulse ``g(t)\,\delta(t-a)``: the value ``g(a) e^{-as}``;
4. a step function ``g(t)\,u(t-a)``: ``e^{-as}\mathcal{L}\{g(t+a)\}``;
5. ``e^{at}g(t)``: ``G(s-a)``;
6. ``\frac{g(t)}{t}``: ``\int_s^\infty G(u)\,du``;
7. ``t^n g(t)``: ``(-1)^n G^{(n)}(s)``;
8. functions without a formula, derivatives, integrals from 0 to ``t``;
9. anything else is written as a sum first: powers and products of waves, brackets,
   functions in pieces.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from math import gcd, lcm
from typing import Final

from incal.algebra.terms import expand
from incal.core.steps import Param, Step
from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    Apply,
    At,
    Derivative,
    Eq,
    Expr,
    Frac,
    Gt,
    Int,
    Integral,
    Meta,
    Mul,
    Neg,
    Piecewise,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.ir.transforms import step as unit_step
from incal.ir.transforms import style_of
from incal.solvers.integral.common import derivative
from incal.solvers.laplace.common import (
    INF,
    ONE,
    PI,
    ZERO,
    E,
    Found,
    LaplaceError,
    Work,
    depends,
    exponential,
    facing,
    fraction,
    gamma_value,
    gathered,
    is_before_zero,
    joined,
    less,
    like_joined,
    minus,
    moved_to,
    neat,
    power,
    product,
    quotient,
    root,
    rooted,
    split_constant,
    square,
    step,
    terms_of,
    tidy,
    total,
    whole,
    worked_out,
    written,
)
from incal.solvers.laplace.forms import factors_of
from incal.solvers.laplace.linear import (
    collected,
    is_transform_name,
    is_transform_slope,
    linear,
)
from incal.solvers.laplace.periodic import factor_of, one_period, own_period, shortened
from incal.solvers.laplace.pieces import in_order
from incal.solvers.laplace.special import letters_under_roots, special
from incal.solvers.laplace.table import from_table, single
from incal.verify.constants import UnsupportedError
from incal.verify.transform_terms import NotIntegrableError, Term, image
from incal.verify.transforms import Answer, growth

MAX_DEPTH: Final = 12
WAVES: Final = frozenset({"sin", "cos"})


def transform(w: Work, f: Expr, depth: int = 0) -> Found:
    """``\\mathcal{L}\\{f\\}`` with its steps; :class:`LaplaceError` when no way is found."""
    if depth > MAX_DEPTH:
        raise LaplaceError("laplace-unknown")
    letters_under_roots(w, f)
    found = _transform(w, f, depth).faced(w.s)
    if not has_unknown(f) and not isinstance(f, Integral) and not is_readable(w, f):
        # this value is checked with the integral
        w.known[w.forward(f)] = Answer(found.value, growth(f, w.t), tuple(w.needs))
    return found


def transform_with_period(w: Work, name: Expr, once: Expr, period: Expr) -> Found:
    """The transform of ``f`` with ``f(t + T) = f(t)``; ``once`` is ``f`` on one period."""
    letters_under_roots(w, once)
    if not w.is_positive(period):
        raise LaplaceError("laplace-unknown")
    found = periodic(w, name, (period, one_period(w, once, period)), 0, "period")
    return found.faced(w.s)


def _transform(w: Work, f: Expr, depth: int) -> Found:
    row = from_table(w, f)
    if row is not None:
        return row
    c, g = split_constant(f, w.t)
    if isinstance(f, Add) or c != ONE or g == ONE:
        return _linear(w, f, depth)
    return _long_table(w, f) or _product(w, f, depth)


def _long_table(w: Work, f: Expr) -> Found | None:
    """A function that is not a sum of the basic ones."""
    if has_unknown(f) or is_readable(w, f):
        return None
    x = split(w, f)
    if x.steps or x.spikes or x.rate != ZERO:
        return None
    value = special(w, x.p, x.others())
    if value is None:
        return None
    goal = w.forward(f)
    return Found(goal, value, (step("table-long", goal, value, {}),))


def is_readable(w: Work, f: Expr) -> bool:
    """A sum of powers, exponentials and waves, with steps and impulses."""
    try:
        w.reader().read(f)
    except UnsupportedError:
        return False
    return True


# -- linearity -------------------------------------------------------------------------
def _linear(w: Work, f: Expr, depth: int) -> Found:
    """``\\mathcal{L}\\{2t + 3\\sin t\\} = 2\\mathcal{L}\\{t\\} + 3\\mathcal{L}\\{\\sin t\\}``"""
    goal = w.forward(f)
    f = _with_common_power(w, f)
    if not isinstance(f, Add) and split_constant(f, w.t)[0] == ONE:
        got = transform(w, f, depth + 1)
        first = step("common", goal, got.start, {"f": f})
        return Found(goal, got.value, (first, *got.steps))
    parts = [split_constant(x, w.t) for x in terms_of(f)]
    parts = _gathered(parts)
    found = [transform(w, g, depth + 1) for _, g in parts]
    split = total(*(product(c, w.forward(g)) for c, g in parts))
    values = [product(c, x.value) for (c, _), x in zip(parts, found, strict=True)]
    steps: list[Step] = []
    if split != goal:
        steps.append(step("linear", goal, split, {"f": f}))
    if len(parts) == 1:
        c = parts[0][0]
        inner = found[0].inside(lambda e: product(c, e))
        steps += inner.steps
    else:
        plain = all(x.is_one_step for x in found)
        children = [_as_child(x) for x in found if x.steps]
        key = "each-table" if plain else "each"
        steps.append(step(key, split, total(*values), {}, children))
    out = Found(goal, total(*values), tuple(steps))
    if has_unknown(out.value):
        after = collected(out.value, w.s, is_transform_name(w.names))
        return out.then(after, lambda a, b: step("collect", a, b, {}))
    short = _like_terms(w, [x for v in values for x in terms_of(rooted(_short(w, v)))])
    return out.then(short, lambda a, b: step("simplify", a, b, {}))


def _short(w: Work, v: Expr) -> Expr:
    """One part of the answer. The factor ``e^{-as}`` stays in front of a sum."""
    if isinstance(v, Neg):
        return minus(_short(w, v.arg))
    if isinstance(v, Mul) and any(isinstance(x, Add) for x in v.factors):
        fronts = [x for x in v.factors if _is_delay(x, w.s)]
        if fronts:
            rest = [x for x in v.factors if x not in fronts]
            inner = product(*rest)
            c, g = split_constant(inner, w.s)
            if isinstance(g, Add):
                body = g if c == ONE else total(*(tidy(product(c, x)) for x in g.terms))
                return product(*fronts, body)
    return tidy(v)


def _like_terms(w: Work, terms: Sequence[Expr]) -> Expr:
    """``\\frac{1}{s}`` for ``\\frac{1}{2s} + \\frac{1}{2s}``"""
    parts = [split_constant(x, w.s) for x in terms]
    out: list[tuple[Expr, Expr, Expr | None]] = []
    for x, (c, g) in zip(terms, parts, strict=True):
        for i, (d, h, _) in enumerate(out):
            if g == h:
                out[i] = (like_joined(total(d, c)), h, None)
                break
        else:
            out.append((c, g, x))
    kept = [tidy(product(c, g)) if x is None else x for c, g, x in out if c != ZERO]
    return total(*kept)


def _is_delay(e: Expr, s: Sym) -> bool:
    return isinstance(e, Pow) and e.base == E and depends(e.exp, s)


def _as_child(x: Found) -> Step:
    """The way to one transform inside a step with several of them."""
    if x.is_one_step:
        return x.steps[0]
    return step("one", x.start, x.value, {"value": x.value}, x.steps)


def _gathered(parts: Sequence[tuple[Expr, Expr]]) -> list[tuple[Expr, Expr]]:
    """Like functions together: ``t + 2t``."""
    out: list[tuple[Expr, Expr]] = []
    for c, g in parts:
        for i, (d, h) in enumerate(out):
            if g == h:
                out[i] = (tidy(total(d, c)), h)
                break
        else:
            out.append((c, g))
    return [(c, g) for c, g in out if c != ZERO] or [(ZERO, ONE)]


def _with_common_power(w: Work, f: Expr) -> Expr:
    """``\\frac{1 - \\cos t}{t}`` for ``\\frac{1}{t} - \\frac{\\cos t}{t}``: the parts have no
    transforms, the sum has one."""
    if not isinstance(f, Add):
        return f
    low: list[Expr] = []
    rest: list[Expr] = []
    lowest = Fraction(0)
    for x in f.terms:
        one = single(w, x)
        q = None if one is None else fraction(one.p)
        if q is not None and q <= -1:
            low.append(x)
            lowest = min(lowest, q)
        else:
            rest.append(x)
    if len(low) < 2:
        return f
    n = num(-lowest)
    top = total(*(tidy(product(x, power(w.t, n))) for x in low))
    return total(*rest, quotient(top, power(w.t, n)))


# -- products --------------------------------------------------------------------------
@dataclass
class Split:
    """The factors of a function of ``t``."""

    steps: list[Apply] = field(default_factory=list)
    spikes: list[Apply] = field(default_factory=list)
    rate: Expr = ZERO
    p: Expr = ZERO
    rest: list[Expr] = field(default_factory=list)
    below: list[Expr] = field(default_factory=list)

    def others(self) -> Expr:
        return quotient(product(*self.rest), product(*self.below))

    @property
    def has_others(self) -> bool:
        return bool(self.rest or self.below)


def split(w: Work, f: Expr) -> Split:
    out = Split()
    _collect(w, f, out, below=False)
    return out


def _collect(w: Work, f: Expr, out: Split, *, below: bool) -> None:
    t = w.t
    if isinstance(f, Mul):
        for x in f.factors:
            _collect(w, x, out, below=below)
        return
    if isinstance(f, Frac):
        _collect(w, f.num, out, below=below)
        _collect(w, f.den, out, below=not below)
        return
    if isinstance(f, Apply) and f.fn == "step" and not below:
        out.steps.append(f)
        return
    if isinstance(f, Apply) and f.fn == "impulse" and not below:
        out.spikes.append(f)
        return
    one = single(w, f) if isinstance(f, (Sym, Pow, Root, Apply)) else None
    if one is not None and one.c == ONE and not one.wave and one.start is None:
        p, rate = (minus(one.p), minus(one.rate)) if below else (one.p, one.rate)
        out.p, out.rate = like_joined(total(out.p, p)), like_joined(total(out.rate, rate))
        return
    if f == ONE or not depends(f, t):
        if f != ONE:
            (out.below if below else out.rest).append(f)
        return
    (out.below if below else out.rest).append(f)


def _product(w: Work, f: Expr, depth: int) -> Found:
    x = split(w, f)
    others = x.others()
    if x.spikes:
        return _sifted(w, f, x)
    if len(x.steps) == 1:
        got = _delayed(w, f, x, depth)
        if got is not None:
            return got
    if x.steps:
        return _expanded(w, f, depth)
    if x.rate != ZERO and (x.p != ZERO or x.has_others):
        return _shifted(w, f, x.rate, product(power(w.t, x.p), others), depth)
    q = fraction(x.p)
    if q is not None and q <= -1:
        return _divided(w, f, x, depth)
    if x.p != ZERO and x.has_others:
        n = whole(x.p)
        if n is not None and _keeps_product(w, others):
            return _times_power(w, f, n, others, depth)
        return _wave_with_power(w, f) or _expanded(w, f, depth)
    return _one_function(w, f, depth)


def _keeps_product(w: Work, g: Expr) -> bool:
    """``t^n g(t)`` is found from ``G(s)``: a wave, or a function without a formula. A
    polynomial is multiplied out."""
    if any(isinstance(n, (Derivative, Integral)) for _, n in g.walk()) or has_unknown(g):
        return True
    try:
        terms = joined(w.reader().read(g))
    except UnsupportedError:
        return True
    return any(x.wave for x in terms) or _is_hyperbolic(g)


def _is_hyperbolic(g: Expr) -> bool:
    return isinstance(g, Apply) and g.fn in ("sinh", "cosh")


def has_unknown(e: Expr) -> bool:
    """A function without a formula is in ``e``."""
    return any(isinstance(n, Apply) and not n.is_known for _, n in e.walk())


# 3. an impulse
def _sifted(w: Work, f: Expr, x: Split) -> Found:
    if len(x.spikes) != 1 or (x.steps and len(x.steps) > 1):
        raise LaplaceError("laplace-unknown")
    (spike,) = x.spikes
    goal = w.forward(f)
    k, b = w.reader().line(spike.args[0])
    place = tidy(quotient(minus(b), k))
    order = whole(spike.args[1]) if len(spike.args) > 1 else 0
    assert order is not None
    try:
        own = image(f, w.t, w.s, w.conditions)
    except UnsupportedError:
        raise LaplaceError("laplace-impulse-jump") from None
    w.needs += [c for c in own.needs if c not in w.needs]
    value = worked_out(own.value)
    rest = split_without(w, f, spike)
    params: dict[str, Param] = {"a": place, "g": rest, "t": w.t}
    if is_before_zero(w, place):
        return Found(goal, ZERO, (step("impulse-before", goal, ZERO, params),))
    if order:
        params["n"] = order
        return Found(goal, value, (step("impulse-derivative", goal, value, params),))
    if k != ONE:
        params["k"] = k
        return Found(goal, value, (step("impulse-scaled", goal, value, params),))
    at_place = worked_out(substitute(rest, {w.t: place}))
    params["value"] = at_place
    return Found(goal, value, (step("impulse", goal, value, params),))


def split_without(w: Work, f: Expr, one: Expr) -> Expr:
    """The other factors of a product."""
    if f == one:
        return ONE
    if isinstance(f, Mul):
        return product(*(split_without(w, x, one) if one in _nodes(x) else x for x in f.factors))
    if isinstance(f, Frac):
        return quotient(split_without(w, f.num, one), f.den)
    if isinstance(f, Neg):
        return minus(split_without(w, f.arg, one))
    raise LaplaceError("laplace-unknown")


def _nodes(e: Expr) -> list[Expr]:
    return [n for _, n in e.walk()]


# 4. a step function
def _delayed(w: Work, f: Expr, x: Split, depth: int) -> Found | None:
    """``\\mathcal{L}\\{g(t)u(t-a)\\} = e^{-as}\\mathcal{L}\\{g(t+a)\\}``"""
    (jump,) = x.steps
    k, b = w.reader().line(jump.args[0])
    if k != ONE:
        return None
    a = tidy(minus(b))
    g = split_without(w, f, jump)
    goal = w.forward(f)
    if is_before_zero(w, a) or a == ZERO:
        inner = transform(w, g, depth + 1)
        first = step("step-is-one", goal, inner.start, {"step": jump, "t": w.t})
        return Found(goal, inner.value, (first, *inner.steps))
    w.need_place(a)
    h = moved(w, g, a)
    front = exponential(minus(a), w.s)
    inner = transform(w, h, depth + 1)
    params: dict[str, Param] = {"a": a, "g": g, "h": h, "t": w.t}
    params |= {"later": tidy(total(w.t, a)), "jump": w.rule_jump()}
    key = "shift-t-ready" if tidy(substitute(h, {w.t: less(w.t, a)})) == tidy(g) else "shift-t"
    after = product(front, inner.start)
    steps = [step(key, goal, after, params)]
    whole_way = inner.inside(lambda e: product(front, e))
    out = Found(goal, whole_way.value, (*steps, *whole_way.steps))
    return out.then(_short(w, out.value), lambda p, q: step("simplify", p, q, {}))


def moved(w: Work, g: Expr, a: Expr) -> Expr:
    """``g(t + a)``, worked out: ``t^2 + 2t + 1`` for ``t^2`` and 1, ``-\\sin t`` for
    ``\\sin t`` and ``\\pi``, ``t`` for ``t - 2`` and 2."""
    h = _inner_tidied(substitute(g, {w.t: total(w.t, a)}))
    if not _has_sums_inside(h, w.t):
        return h
    try:
        parts = w.reader().read(h)
    except UnsupportedError:
        return h
    if parts.spikes or any(x.start is not None for x in parts.terms):
        return h
    return written(joined(parts), w.t) or ZERO


def _inner_tidied(e: Expr) -> Expr:
    """``t^2`` for ``((t + 2) - 2)^2``"""
    children = e.children()
    if children:
        e = e.rebuild(tuple(_inner_tidied(c) for c in children))
    if isinstance(e, Add):
        return tidy(expand(e))
    return tidy(e) if isinstance(e, (Mul, Neg, Frac)) else e


def _has_sums_inside(e: Expr, t: Sym) -> bool:
    """A bracket ``(t + 1)`` in a power, a product or a function."""
    return any(
        isinstance(n, Add) and depends(n, t) and path for path, n in e.walk()
    ) and not isinstance(e, Piecewise)


# 5. an exponential factor
def _shifted(w: Work, f: Expr, a: Expr, g: Expr, depth: int) -> Found:
    """``\\mathcal{L}\\{e^{at}g(t)\\} = G(s-a)``"""
    goal = w.forward(f)
    inner = transform(w, g, depth + 1)
    there = less(w.s, a)
    value = tidy(gathered(moved_to(inner.value, w.s, there)))
    params: dict[str, Param] = {
        "a": a,
        "g": g,
        "t": w.t,
        "s": w.s,
        "there": there,
        "inner": Eq(inner.start, inner.value),
    }
    return Found(goal, value, (step("shift-s", goal, value, params, inner.steps),))


# 6. division by t
def _divided(w: Work, f: Expr, x: Split, depth: int) -> Found:
    """``\\mathcal{L}\\{\\frac{g(t)}{t}\\} = \\int_s^\\infty G(u)\\,du``"""
    goal = w.forward(f)
    if has_unknown(f):
        return _divided_unknown(w, goal, x, depth)
    try:
        terms = joined(w.reader().read(f))
        image(f, w.t, w.s, w.conditions)
    except NotIntegrableError:
        raise LaplaceError("laplace-none-zero", {"f": f}) from None
    except UnsupportedError:
        raise LaplaceError("laplace-unknown") from None
    high = [y for y in terms if (fraction(y.p) or Fraction(0)) > -1]
    if high or not terms:
        return _parted(w, f, terms, depth)
    g = product(power(w.t, tidy(total(x.p, ONE))), x.others())
    inner = transform(w, g, depth + 1)
    u = w.new_letter("u v w")
    before = Integral(substitute(inner.value, {w.s: u}), u, w.s, INF)
    params: dict[str, Param] = {"g": g, "t": w.t, "inner": Eq(inner.start, inner.value)}
    first = step("divide-t", goal, before, params, inner.steps)
    value = _low_image(terms, w.s)
    anti = minus(substitute(value, {w.s: u}))
    second = step("integrate", before, value, {"antiderivative": anti, "u": u})
    return Found(goal, value, (first, second))


def _divided_unknown(w: Work, goal: Expr, x: Split, depth: int) -> Found:
    g = product(power(w.t, tidy(total(x.p, ONE))), x.others())
    inner = transform(w, g, depth + 1)
    u = w.new_letter("u v w")
    after = Integral(substitute(inner.value, {w.s: u}), u, w.s, INF)
    params: dict[str, Param] = {"g": g, "t": w.t, "inner": Eq(inner.start, inner.value)}
    return Found(goal, after, (step("divide-t", goal, after, params, inner.steps),))


def _parted(w: Work, f: Expr, terms: list[Term], depth: int) -> Found:
    """``\\frac{t + \\sin t}{t} = 1 + \\frac{\\sin t}{t}``"""
    goal = w.forward(f)
    low = [y for y in terms if (fraction(y.p) or Fraction(0)) <= -1]
    high = [y for y in terms if y not in low]
    if not terms:
        return Found(goal, ZERO, (step("zero", goal, ZERO, {}),))
    lowest = min((fraction(y.p) or Fraction(0) for y in low), default=Fraction(0))
    up = [Term(y.c, num((fraction(y.p) or 0) - lowest), y.rate, y.wave, y.speed) for y in low]
    quotients = [quotient(written(up, w.t), power(w.t, num(-lowest)))] if low else []
    g = total(written(high, w.t), *quotients)
    if g == f:
        raise LaplaceError("laplace-unknown")
    inner = transform(w, g, depth + 1)
    first = step("expand", goal, inner.start, {"f": g})
    return Found(goal, inner.value, (first, *inner.steps))


@dataclass
class _Logs:
    """``\\sum e_i \\ln p_i``"""

    found: list[tuple[Expr, list[Expr]]] = field(default_factory=list)

    def add(self, c: Fraction, front: Expr, inside: Expr) -> None:
        part = tidy(product(num(c), front))
        for p, parts in self.found:
            if p == inside:
                parts.append(part)
                return
        self.found.append((inside, [part]))

    def expression(self, s: Sym) -> list[Expr]:
        """One logarithm for all that have the same factor, but for a number:
        ``(s+1)\\ln\\frac{s+1}{s}``."""
        groups: list[tuple[Expr, list[tuple[Fraction, Expr]]]] = []
        for inside, parts in self.found:
            c, front = _number_apart(tidy(expand(total(*parts))), s)
            for e, found in groups:
                if e == front:
                    found.append((c, inside))
                    break
            else:
                groups.append((front, [(c, inside)]))
        return [y for front, found in groups for y in _one_log(front, found)]


def _number_apart(e: Expr, s: Sym) -> tuple[Fraction, Expr]:
    """``-2`` and ``s + 1`` for ``-2s - 2``"""
    if e == ZERO:
        return Fraction(0), ONE
    terms = terms_of(facing(e, s) if isinstance(e, Add) else e)
    numbers: list[Fraction] = []
    for x in terms:
        y = x.arg if isinstance(x, Neg) else x
        q = Fraction(1)
        top, low = (y.num, y.den) if isinstance(y, Frac) else (y, ONE)
        for z in factors_of(top):
            q *= rational_value(z) or 1
        for z in factors_of(low):
            q /= rational_value(z) or 1
        numbers.append(-q if isinstance(x, Neg) else q)
    below = lcm(*(q.denominator for q in numbers))
    unit = Fraction(gcd(*(int(q * below) for q in numbers)), below)
    unit = -unit if numbers[0] < 0 else unit
    return unit, tidy(total(*(tidy(product(num(1 / unit), x)) for x in terms)))


def _one_log(front: Expr, found: list[tuple[Fraction, Expr]]) -> list[Expr]:
    """``\\frac{1}{2}\\ln\\frac{s^2+1}{s^2}`` for ``\\frac{1}{2}\\ln(s^2+1) - \\ln s``"""
    found = [(c, p) for c, p in found if c]
    if not found:
        return []
    below = lcm(*(c.denominator for c, _ in found))
    unit = Fraction(gcd(*(int(c * below) for c, _ in found)), below)
    if len([c for c, _ in found if c > 0]) == 0:
        unit = -unit
    top = product(*(power(p, num(c / unit)) for c, p in found if c / unit > 0))
    low = product(*(power(p, num(-c / unit)) for c, p in found if c / unit < 0))
    log = Apply("ln", (quotient(top, low),))
    return [tidy(product(num(unit), front, log))]


def _low_image(terms: Sequence[Term], s: Sym) -> Expr:
    """The transform of a sum of terms with ``t^{-1}``, ``t^{-2}`` or ``t^{-3/2}``."""
    logs = _Logs()
    rest: list[Expr] = []
    level: list[Expr] = []
    for x in terms:
        q = fraction(x.p)
        assert q is not None
        line = less(s, x.rate)
        c = fraction(x.c)
        front = ONE if c is not None else x.c
        c = Fraction(1) if c is None else c
        if q.denominator == 2 and not x.wave:
            value, _ = gamma_value(q + 1)
            up = tidy(minus(total(x.p, ONE)))
            rest.append(tidy(product(num(value * c), front, root(PI), Pow(line, up))))
            continue
        if q not in (-1, -2) or (q == -2 and front != ONE):
            raise LaplaceError("laplace-unknown")
        if q == -2:
            level.append(product(num(c), x.speed if x.wave == "sin" else minus(line)))
        if not x.wave:
            sign = -1 if q == -1 else 1
            logs.add(sign * c, front if q == -1 else line, line)
            continue
        quad = tidy(total(Pow(line, Int(2)), square(x.speed)))
        angle = Apply("arctan", (quotient(x.speed, line),))
        if q == -1 and x.wave == "cos":
            logs.add(-c / 2, front, quad)
        elif q == -1:
            rest.append(tidy(product(num(c), front, angle)))
        elif x.wave == "cos":
            logs.add(c / 2, line, quad)
            rest.append(tidy(product(num(-c), x.speed, angle)))
        else:
            logs.add(-c / 2, x.speed, quad)
            rest.append(tidy(product(num(-c), line, angle)))
    constant = tidy(expand(total(*level)))
    parts = [*rest, *logs.expression(s), *([] if constant == ZERO else [constant])]
    first = [p for p in parts if not isinstance(p, Neg)]
    return total(*first, *(p for p in parts if isinstance(p, Neg)))


# 7. multiplication by a power of t
def _times_power(w: Work, f: Expr, n: int, g: Expr, depth: int) -> Found:
    """``\\mathcal{L}\\{t^n g(t)\\} = (-1)^n \\frac{d^n}{ds^n} G(s)``"""
    goal = w.forward(f)
    inner = transform(w, g, depth + 1)
    slope: Expr = Derivative(inner.value, w.s, n)
    if isinstance(inner.value, Apply) and not inner.value.is_known:
        slope = Derivative(inner.value, w.s, n, Meta(hints=("prime",)))
    before = minus(slope) if n % 2 else slope
    params: dict[str, Param] = {
        "g": g,
        "t": w.t,
        "s": w.s,
        "n": n,
        "inner": Eq(inner.start, inner.value),
    }
    key = "times-t" if n == 1 else "times-power"
    first = step(key, goal, before, params, inner.steps)
    if has_unknown(inner.value):
        return _slope_of_unknown(w, Found(goal, before, (first,)), inner.value, n)
    value, children = inner.value, []
    for _ in range(n):
        d = derivative(value, w.s)
        if d is None:
            raise LaplaceError("laplace-unknown")
        short = facing(neat(d.result), w.s)
        children.append(step("slope", Derivative(value, w.s), short, {"value": short}, d.steps))
        value = short
    value = minus(value) if n % 2 else value
    value = neat(value)
    second = step("differentiate", before, value, {"n": n}, children)
    return Found(goal, value, (first, second))


def _slope_of_unknown(w: Work, so_far: Found, g: Expr, n: int) -> Found:
    """``-\\frac{d}{ds}(s^2Y(s) - sy(0) - y'(0)) = -s^2Y'(s) - 2sY(s) + y(0)``"""
    if isinstance(g, Apply):  # F'(s)
        return so_far
    is_unit = is_transform_slope(w.names, w.s)
    value = g
    for _ in range(n):
        form = linear(value, is_unit)
        if form is None:
            return so_far
        parts: list[Expr] = []
        for unit, c in form.parts:
            dc = derivative(c, w.s)
            if dc is None:
                return so_far
            parts += [product(c, next_slope(unit, w.s)), product(neat(dc.result), unit)]
        rest = derivative(total(*form.rest), w.s) if form.rest else None
        if form.rest and rest is None:
            return so_far
        parts += [neat(rest.result)] if rest is not None else []
        value = collected(total(*parts), w.s, is_unit)
    value = minus_each(value) if n % 2 else value
    return so_far.then(value, lambda a, b: step("product-rule", a, b, {}))


def next_slope(unit: Expr, s: Sym) -> Expr:
    if isinstance(unit, Derivative):
        return Derivative(unit.expr, s, unit.order + 1, unit.meta)
    return Derivative(unit, s, 1, Meta(hints=("prime",)))


def minus_each(e: Expr) -> Expr:
    return total(*(minus(x) for x in terms_of(e)))


def _wave_with_power(w: Work, f: Expr) -> Found | None:
    """``\\sqrt{t}\\sin at`` and its like, from the integral for the gamma function."""
    one = single(w, f)
    if one is None or not one.wave or one.rate != ZERO or one.c != ONE:
        return None
    q = fraction(one.p)
    if q is not None and (q <= -1 or q.denominator == 1):
        return None
    if q is None:
        w.needs.append(Gt(one.p, Int(-1)))
    more = tidy(total(one.p, ONE))
    front: Expr = Apply("Gamma", (more,))
    if q is not None and q.denominator == 2:
        value, _ = gamma_value(q + 1)
        front = tidy(product(num(value), root(PI)))
    angle = tidy(product(more, Apply("arctan", (quotient(one.speed, w.s),))))
    below = Pow(tidy(total(Pow(w.s, Int(2)), square(one.speed))), tidy(quotient(more, Int(2))))
    value_there = tidy(quotient(product(front, Apply(one.wave, (angle,))), below))
    goal = w.forward(f)
    params: dict[str, Param] = {"p": one.p, "a": one.speed}
    return Found(goal, value_there, (step("table-power-wave", goal, value_there, params),))


# 8. and 9.
def _one_function(w: Work, f: Expr, depth: int) -> Found:
    if has_unknown(f) or isinstance(f, (Integral, Derivative)):
        return _unknown(w, f, depth)
    own = own_period(w, f)
    if own is not None:
        return periodic(w, f, own, depth, "period-own")
    if isinstance(f, Piecewise) or any(
        isinstance(n, Piecewise) or (isinstance(n, Apply) and n.fn == "abs") for n in _nodes(f)
    ):
        return _as_steps(w, f, depth)
    return _expanded(w, f, depth)


def _expanded(w: Work, f: Expr, depth: int) -> Found:
    """The function written as a sum."""
    goal = w.forward(f)
    try:
        parts = w.reader().read(f)
    except NotIntegrableError:
        raise LaplaceError("laplace-none-zero", {"f": f}) from None
    except UnsupportedError:
        raise LaplaceError("laplace-unknown") from None
    if parts.spikes:
        raise LaplaceError("laplace-unknown")
    g = _with_steps(w, joined(parts), style_of(f))
    if g == f:
        raise LaplaceError("laplace-unknown")
    inner = transform(w, g, depth + 1)
    key, more = _how(w, f)
    first = step(key, goal, inner.start, {"f": g, **more})
    return Found(goal, inner.value, (first, *inner.steps))


def periodic(w: Work, f: Expr, one: tuple[Expr, Expr], depth: int, key: str) -> Found:
    """``\\frac{1}{1-e^{-Ts}}`` times the transform of the first period; ``one`` has the
    period and ``f`` on it."""
    period, first_period = one
    goal = w.forward(f)
    inner = transform(w, first_period, depth + 1)
    front = factor_of(w, period)
    params: dict[str, Param] = {"f": f, "a": period}
    first = step(key, goal, quotient(inner.start, front), params)
    out = inner.inside(lambda e: quotient(e, front))
    out = Found(goal, out.value, (first, *out.steps))
    try:
        short = shortened(w, inner.value, period)
    except UnsupportedError:
        return out
    return out.then(short, lambda a, b: step("simplify", a, b, {}))


def _with_steps(w: Work, terms: Sequence[Term], style: tuple[str, ...]) -> Expr:
    """A sum of terms; those that begin at the same place stand together."""
    groups: list[tuple[Expr | None, list[Term]]] = []
    for x in terms:
        for start, found in groups:
            if start == x.start:
                found.append(x)
                break
        else:
            groups.append((x.start, [x]))
    order = in_order([start for start, _ in groups if start is not None])
    if order is not None:
        groups.sort(key=lambda g: -1 if g[0] is None else order.index(g[0]))
    out: list[Expr] = []
    for start, found in groups:
        body = _readable(written([replace(x, start=None) for x in found], w.t), w.t)
        if start is None:
            out.append(body)
            continue
        jump = unit_step(less(w.t, start), style)
        out.append(jump if body == ONE else product(body, jump))
    return total(*out)


def _readable(body: Expr, t: Sym) -> Expr:
    """``4 - 2t`` for ``(-1-1)t + 4``; ``e^3e^{2t}`` stays, the table has ``e^{at}``."""
    if not any(isinstance(n, Pow) and not n.exp.free_of(t) for _, n in body.walk()):
        body = facing(expand(body), t)
    if isinstance(body, Add) and isinstance(body.terms[0], Neg):
        first = next((x for x in body.terms if not isinstance(x, Neg)), None)
        if first is not None:
            return total(first, *(x for x in body.terms if x is not first))
    return body


def _how(w: Work, f: Expr) -> tuple[str, dict[str, Param]]:
    """Why the function is a sum: the formula for the message."""
    x = Sym("x") if "x" not in w.used else Sym("A")
    y = Sym("y") if "y" not in w.used else Sym("B")

    def fn(name: str, u: Expr) -> Expr:
        return Apply(name, (u,))

    def squared(name: str) -> Expr:
        return Pow(fn(name, x), Int(2))

    two = product(Int(2), x)
    half = Int(2)
    nodes = _nodes(f)
    powers = [
        (n.base.fn, whole(n.exp))
        for n in nodes
        if isinstance(n, Pow) and isinstance(n.base, Apply) and n.base.fn in WAVES
    ]
    names = [n.fn for n in nodes if isinstance(n, Apply)]
    if any(n in ("sinh", "cosh") for n in names):
        name = "cosh" if "cosh" in names else "sinh"
        up, down = exponential(ONE, x), exponential(Int(-1), x)
        other = down if name == "cosh" else minus(down)
        return "expand-hyperbolic", {"formula": Eq(fn(name, x), quotient(total(up, other), half))}
    if powers and powers[0][1] == 2 and len([n for n in names if n in WAVES]) == 1:
        name = powers[0][0]
        sign = fn("cos", two) if name == "cos" else minus(fn("cos", two))
        return "expand-trig", {"formula": Eq(squared(name), quotient(total(ONE, sign), half))}
    waves = [n for n in names if n in WAVES]
    if len(waves) == 2 and not powers:
        a, b = less(x, y), total(x, y)
        if set(waves) == {"sin"}:
            top, left = total(fn("cos", a), minus(fn("cos", b))), ("sin", "sin")
        elif set(waves) == {"cos"}:
            top, left = total(fn("cos", a), fn("cos", b)), ("cos", "cos")
        else:
            top, left = total(fn("sin", b), fn("sin", a)), ("sin", "cos")
        both = product(fn(left[0], x), fn(left[1], y))
        return "expand-trig", {"formula": Eq(both, quotient(top, half))}
    if len(waves) == 1 and not powers:
        first, second = product(fn("sin", x), fn("cos", y)), product(fn("cos", x), fn("sin", y))
        if waves == ["cos"]:
            first = product(fn("cos", x), fn("cos", y))
            second = minus(product(fn("sin", x), fn("sin", y)))
        return "expand-trig", {"formula": Eq(fn(waves[0], total(x, y)), total(first, second))}
    if waves:
        return "expand-trig-more", {}
    if any(isinstance(n, Pow) and isinstance(n.exp, Add) for n in nodes):
        both = product(exponential(ONE, x), exponential(ONE, y))
        return "expand-power", {"formula": Eq(exponential(ONE, total(x, y)), both)}
    return "expand", {}


def _as_steps(w: Work, f: Expr, depth: int) -> Found:
    """A function in pieces, or ``|t - 1|``, written with step functions."""
    goal = w.forward(f)
    reader = w.reader()
    try:
        parts = reader.read(f)
    except UnsupportedError as why:
        gap = "no value" in str(why)
        raise LaplaceError("laplace-gap" if gap else "laplace-unknown") from None
    w.needs += [c for c in reader.needs if c not in (*w.needs, *w.conditions)]
    g = _with_steps(w, joined(parts), style_of(f))
    if g == f:
        raise LaplaceError("laplace-unknown")
    inner = transform(w, g, depth + 1)
    first = step("pieces", goal, inner.start, {"f": g, "t": w.t})
    return Found(goal, inner.value, (first, *inner.steps))


# functions without a formula
def _unknown(w: Work, f: Expr, depth: int) -> Found:
    goal = w.forward(f)
    t, s = w.t, w.s
    if isinstance(f, Derivative) and f.var == t:
        return _slope(w, f, depth)
    if isinstance(f, Integral):
        return _integral(w, f, depth)
    if isinstance(f, Apply) and not f.is_known and len(f.args) == 1:
        value: Expr
        if f.args[0] == t:
            value = w.transform_of(f.fn)
            return Found(goal, value, (step("name", goal, value, {"f": f, "value": value}),))
        k, b = w.reader().line(f.args[0])
        k, b = tidy(k), tidy(b)
        if b == ZERO and (fraction(k) or 0) > 0:
            value = quotient(w.transform_of(f.fn, quotient(s, k)), k)
            return Found(goal, value, (step("scale", goal, value, {"k": k, "f": f}),))
        raise LaplaceError("laplace-unknown-shift", {"f": f})
    if isinstance(f, Mul):
        parts = [x for x in f.factors if has_unknown(x)]
        if len(parts) == 1 and isinstance(parts[0], Add):
            others = [x for x in f.factors if x is not parts[0]]
            g = total(*(product(*others, x) for x in parts[0].terms))
            inner = transform(w, g, depth + 1)
            first = step("expand", goal, inner.start, {"f": g})
            return Found(goal, inner.value, (first, *inner.steps))
    raise LaplaceError("laplace-unknown")


def _slope(w: Work, f: Derivative, depth: int) -> Found:
    """``\\mathcal{L}\\{y''\\} = s^2 Y(s) - s y(0) - y'(0)``"""
    goal = w.forward(f)
    if not has_unknown(f.expr):
        g, steps = f.expr, []
        for _ in range(f.order):
            d = derivative(g, w.t)
            if d is None:
                raise LaplaceError("laplace-unknown")
            g = neat(d.result)
            steps += list(d.steps)
        inner = transform(w, g, depth + 1)
        first = step("inner-slope", goal, inner.start, {"f": g}, steps)
        return Found(goal, inner.value, (first, *inner.steps))
    if not isinstance(f.expr, Apply) or f.expr.args != (w.t,):
        raise LaplaceError("laplace-unknown")
    value = slope_image(w, f.expr, f.order, f.meta)
    params: dict[str, Param] = {"f": f.expr, "value": w.transform_of(f.expr.fn), "n": f.order}
    return Found(goal, value, (step("derivative", goal, value, params),))


def slope_image(w: Work, f: Apply, n: int, meta: Meta | None = None) -> Expr:
    """``s^n Y(s) - s^{n-1} y(0) - \\dots - y^{(n-1)}(0)``"""
    parts = [product(power(w.s, Int(n)), w.transform_of(f.fn))]
    for k in range(n):
        parts.append(minus(product(power(w.s, Int(n - 1 - k)), start_value(w, f, k, meta))))
    return total(*parts)


def start_value(w: Work, f: Apply, k: int, meta: Meta | None = None) -> Expr:
    """``y^{(k)}(0)``"""
    if k == 0:
        return Apply(f.fn, (ZERO,))
    hints = Meta(hints=("prime",)) if meta is None else meta
    return At(Derivative(f, w.t, k, hints), w.t, ZERO)


def _integral(w: Work, f: Integral, depth: int) -> Found:
    """``\\int_0^t`` of a function, or a convolution."""
    goal = w.forward(f)
    if f.lower != ZERO or f.upper != w.t:
        raise LaplaceError("laplace-unknown")
    v = f.var
    if f.expr.free_of(w.t):
        g = substitute(f.expr, {v: w.t})
        inner = transform(w, g, depth + 1)
        value = _over_s(w, inner.value)
        params: dict[str, Param] = {"g": g, "t": w.t, "inner": Eq(inner.start, inner.value)}
        return Found(goal, value, (step("integral", goal, value, params, inner.steps),))
    pair = _convolved(w, f)
    if pair is None:
        raise LaplaceError("laplace-unknown")
    a, b = pair
    left, right = transform(w, a, depth + 1), transform(w, b, depth + 1)
    between = product(left.start, right.start)
    first = step("convolution", goal, between, {"f": a, "g": b, "t": w.t, "v": v})
    value = product(left.value, right.value)
    second = step("each", between, value, {}, [_as_child(left), _as_child(right)])
    out = Found(goal, value, (first, second))
    short = value if has_unknown(value) else tidy(value)
    return out.then(short, lambda p, q: step("simplify", p, q, {}))


def _over_s(w: Work, value: Expr) -> Expr:
    return quotient(value, w.s) if has_unknown(value) else neat(quotient(value, w.s))


def _convolved(w: Work, f: Integral) -> tuple[Expr, Expr] | None:
    """``g(t)`` and ``h(t)`` for ``\\int_0^t g(v)\\,h(t - v)\\,dv``."""
    v, t = f.var, w.t
    c, inner = split_constant(f.expr, v)
    if depends(c, t):
        inner, c = f.expr, ONE
    left: list[Expr] = [c]
    right: list[Expr] = []
    for x in _all_factors(inner):
        if x.free_of(t):
            left.append(substitute(x, {v: t}))
            continue
        at = _inner_tidied(substitute(x, {v: total(t, minus(v))}))  # h(v) for h(t - v)
        if not at.free_of(t):
            return None
        right.append(substitute(at, {v: t}))
    return (product(*left), product(*right)) if right else None


def _all_factors(e: Expr) -> list[Expr]:
    """``y(v)`` and ``\\frac{1}{\\sqrt{t - v}}`` for ``\\frac{y(v)}{\\sqrt{t - v}}``"""
    if isinstance(e, Frac):
        below = [quotient(ONE, x) for x in factors_of(e.den)]
        return [*(x for x in _all_factors(e.num) if x != ONE), *below]
    if isinstance(e, Mul):
        return [y for x in e.factors for y in _all_factors(x)]
    return [e]


def is_free(e: Expr, x: Sym) -> bool:
    return x not in free_letters(e)


__all__ = [
    "has_unknown",
    "moved",
    "slope_image",
    "start_value",
    "transform",
    "transform_with_period",
]
