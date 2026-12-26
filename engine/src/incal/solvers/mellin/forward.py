r"""The rules for ``\mathcal{M}\{f(x)\}``.

A factor ``x^m`` moves ``s``, a factor ``\ln x`` gives a derivative, a function of ``ax^p``
comes from the table. A power alone has no transform, but next to another function it only
moves the strip. The strip is part of every value.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Final

from incal.algebra.terms import expand
from incal.core.steps import Param, Step
from incal.ir.nodes import (
    Add,
    Apply,
    At,
    Derivative,
    Eq,
    Expr,
    Frac,
    Int,
    Integral,
    Meta,
    Mul,
    Neg,
    Pow,
    Sym,
    Transform,
)
from incal.ir.normal import rational_value
from incal.ir.sequences import CALL
from incal.ir.subst import substitute
from incal.solvers.integral.common import derivative
from incal.solvers.laplace.common import with_time
from incal.solvers.laplace.forward import has_unknown
from incal.solvers.mellin.common import (
    HALF,
    INF,
    MAX_DEPTH,
    ONE,
    TWO,
    ZERO,
    E,
    Found,
    Image,
    MellinError,
    Strip,
    Work,
    as_text,
    binomial,
    depends,
    exponent,
    factors,
    is_empty,
    less,
    ln,
    minus,
    monomial,
    neat,
    product,
    quotient,
    replace,
    simplified,
    split_constant,
    step,
    tidy,
    total,
)
from incal.solvers.mellin.pieces import by_definition
from incal.solvers.mellin.rational import apart, quadratic
from incal.solvers.mellin.settled import settled
from incal.solvers.mellin.strips import measured
from incal.solvers.mellin.table import Read, exponent_of_e, read, step_place
from incal.solvers.odes.common import evaluated, terms_of
from incal.verify.mellin import convolved, with_product

MAX_ORDER: Final = 4


def transform(w: Work, f: Expr, depth: int = 0) -> Image:
    """``\\mathcal{M}\\{f(x)\\}`` with its steps; :class:`MellinError` when no way is found."""
    if depth > MAX_DEPTH:
        raise MellinError("mellin-unknown")
    f = tidy(f)
    if f == ZERO:
        goal = w.goal(f)
        return Image(Found(goal, ZERO, (step("zero", goal, ZERO),)), Strip())
    if is_loose(f, w.x):
        raise MellinError("mellin-none-power", {"f": f})
    c, g = split_constant(f, w.x)
    if isinstance(f, Add):
        return _sum(w, f, depth)
    if c != ONE:
        return _constant(w, f, c, g, depth)
    for way in (
        _unknown,
        _areas,
        _impulse,
        _log_quotient,
        _shift,
        _by_pieces,
        _logs,
        _row,
        _damped,
        _log_wave,
        _rational,
        _spread,
    ):
        found = way(w, f, depth)
        if found is not None:
            return found
    raise MellinError("mellin-unknown")


def is_loose(f: Expr, x: Sym) -> bool:
    """``cx^n(\\ln x)^k``: no transform of its own, and nothing but the strip changes when it
    is added to a function"""
    if isinstance(f, Add):
        return all(is_loose(t, x) for t in f.terms)
    for e, under in factors(f):
        if e.free_of(x) or exponent(e, x) is not None:
            continue
        base = e.base if isinstance(e, Pow) and isinstance(e.exp, Int) else e
        if under or base != ln(x):
            return False
    return True


def finished(w: Work, image: Image) -> Image:
    """The value in its shortest form"""
    return Image(simplified(image.found, settled(w, image.value)), image.strip)


# -- linearity -------------------------------------------------------------------------------------
def _constant(w: Work, f: Expr, c: Expr, g: Expr, depth: int) -> Image:
    inner = transform(w, g, depth + 1)
    goal = w.goal(f)
    apart_ = product(c, inner.goal)
    first = step("constant", goal, apart_, {"c": c})
    steps = (first, *inner.found.inside(lambda e: product(c, e)).steps)
    value = product(c, inner.value)
    return finished(w, Image(Found(goal, value, steps), inner.strip))


def _sum(w: Work, f: Add, depth: int) -> Image:
    terms = terms_of(f)
    if any(isinstance(n, Apply) and n.fn in ("tanh", "coth") for _, n in f.walk()):
        new = _hyperbolic(f, w.x)  # the 1 in \coth x - 1 belongs to \coth x
        if new is not None and new != f:
            return _again(w, f, new, "hyperbolic", depth)
    loose = [t for t in terms if is_loose(t, w.x)]
    rest = [t for t in terms if not is_loose(t, w.x)]
    if not rest:
        raise MellinError("mellin-none-power", {"f": f})
    parts = [split_constant(t, w.x) for t in rest]
    images = [transform(w, g, depth + 1) for _, g in parts]
    known = [i.strip for i in images if i.strip is not None]
    strip: Strip | None = Strip()
    for s in known:
        assert strip is not None
        strip = strip.meet(s)
    values = [product(c, i.value) for (c, _), i in zip(parts, images, strict=True)]
    goal = w.goal(f)
    children = [_as_child(i) for i in images]
    if len(known) < len(images):
        if loose:
            raise MellinError("mellin-unknown")
        strip = None
    elif loose or strip is None or is_empty(w, strip):
        ends = [monomial_power(t, w.x) for t in loose]
        found = measured(w, f, [e for s in known for e in (*s.low, *s.high)], ends)
        params: dict[str, Param] = {"strip": _said(w, found)}
        if loose:
            params["powers"] = total(*loose)
        key = "powers-dropped" if loose else "strips-apart"
        whole = Found(goal, total(*values), (step(key, goal, total(*values), params, children),))
        return finished(w, Image(whole, found))
    split = total(*(product(c, i.goal) for (c, _), i in zip(parts, images, strict=True)))
    steps: list[Step] = [step("linear", goal, split)]
    if len(images) == 1:
        c = parts[0][0]
        steps += images[0].found.inside(lambda e: product(c, e)).steps
    else:
        steps.append(step("each", split, total(*values), {}, children))
    return finished(w, Image(Found(goal, total(*values), tuple(steps)), strip))


def _said(w: Work, strip: Strip) -> Expr:
    found = as_text(w, strip)
    if found is None:
        raise MellinError("mellin-unknown")
    return found


def monomial_power(t: Expr, x: Sym) -> Expr:
    """``n`` for ``cx^n(\\ln x)^k``"""
    found = ZERO
    for e, under in factors(t):
        n = None if e.free_of(x) else exponent(e, x)
        if n is not None:
            found = total(found, minus(n) if under else n)
    return neat(found)


def _as_child(x: Image) -> Step:
    if len(x.found.steps) == 1:
        return x.found.steps[0]
    return step("one", x.found.start, x.value, {"value": x.value}, x.found.steps)


# -- factors x^m and ln x --------------------------------------------------------------------------
def power_out(f: Expr, x: Sym) -> tuple[Expr, Expr]:
    """``m`` and ``g`` for ``x^m g(x)``"""
    m = ZERO
    above: list[Expr] = []
    below: list[Expr] = []
    for e, under in factors(f):
        n = None if e.free_of(x) else exponent(e, x)
        if n is None:
            (below if under else above).append(e)
        else:
            m = total(m, minus(n) if under else n)
    return neat(m), quotient(product(*above), product(*below))


def _shift(w: Work, f: Expr, depth: int) -> Image | None:
    """``\\mathcal{M}\\{x^m g(x)\\} = G(s + m)``"""
    m, g = power_out(f, w.x)
    if m == ZERO:
        return None
    inner = transform(w, g, depth + 1)
    value = moved(inner.value, w.s, total(w.s, m))
    goal = w.goal(f)
    params: dict[str, Param] = {
        "m": m,
        "place": tidy(total(w.s, m)),
        "image": Eq(inner.goal, inner.value),
    }
    found = Found(goal, value, (step("shift", goal, value, params, inner.found.steps),))
    strip = None if inner.strip is None else inner.strip.moved(m)
    return finished(w, Image(found, strip))


def moved(e: Expr, s: Sym, place: Expr) -> Expr:
    """``F'(s+1)`` for ``F'(s)``, ``\\Gamma(s+1)`` for ``\\Gamma(s)``"""
    slopes = {x for _, x in e.walk() if isinstance(x, Derivative) and x.var == s}
    put: dict[Expr, Expr] = {x: At(x, s, tidy(place)) for x in slopes}  # looked up only
    return tidied(substitute(e, {**put, s: tidy(place)}))


def tidied(e: Expr) -> Expr:
    """The arguments of functions worked out, the products as they are"""
    children = e.children()
    if not children:
        return e
    new = tuple(tidied(c) for c in children)
    e = e if new == children else e.rebuild(new)
    if isinstance(e, Apply) and len(e.args) == 1:
        return e.rebuild((neat(e.args[0]),)) if e.fn not in ("sin", "cos") else e
    if isinstance(e, Pow):
        return Pow(e.base, neat(e.exp), e.meta)
    return neat(e) if isinstance(e, Add) and _is_line(e) else e


def _is_line(e: Add) -> bool:
    return all(isinstance(t, (Sym, Int, Neg, Mul, Frac, Add)) for t in e.terms) and not any(
        isinstance(n, Apply) for _, n in e.walk()
    )


def _logs(w: Work, f: Expr, depth: int) -> Image | None:
    """``\\mathcal{M}\\{\\ln x\\,g(x)\\} = G'(s)``"""
    k = 0
    above: list[Expr] = []
    below: list[Expr] = []
    for e, under in factors(f):
        base, n = (e.base, e.exp) if isinstance(e, Pow) else (e, ONE)
        times = rational_value(n)
        if base == ln(w.x) and not under and times is not None and times.denominator == 1:
            k += int(times)
        else:
            (below if under else above).append(e)
    if not 0 < k <= MAX_ORDER:
        return None
    inner = transform(w, quotient(product(*above), product(*below)), depth + 1)
    goal = w.goal(f)
    middle = Derivative(inner.value, w.s, k)
    params: dict[str, Param] = {"k": Int(k), "image": Eq(inner.goal, inner.value)}
    steps: list[Step] = [step("log-factor", goal, middle, params, inner.found.steps)]
    value: Expr = middle
    if not has_unknown(inner.value):
        value = inner.value
        for _ in range(k):
            d = derivative(value, w.s)
            if d is None:
                raise MellinError("mellin-unknown")
            value = settled(w, d.result) if k > 1 else d.result
        shown = settled(w, value)
        children: tuple[Step, ...] = ()
        if k == 1:
            first = derivative(inner.value, w.s)
            children = () if first is None else tuple(first.steps)
        steps.append(step("derivative", middle, shown, {}, children))
        value = shown
    return finished(w, Image(Found(goal, value, tuple(steps)), inner.strip))


def _log_quotient(w: Work, f: Expr, depth: int) -> Image | None:
    """``\\frac{x^m\\ln x}{x^p-1}``: no pole at 1"""
    del depth
    m, g = power_out(f, w.x)
    if m != ZERO:
        return None
    found = read(w, g)
    if found is None or found.row.key != "log-quotient":
        return None
    return _of_row(w, g, found)


# -- the table -------------------------------------------------------------------------------------
def _row(w: Work, f: Expr, depth: int) -> Image | None:
    del depth
    found = read(w, f)
    return None if found is None else _of_row(w, f, found)


def _of_row(w: Work, f: Expr, r: Read) -> Image:
    """``\\mathcal{M}\\{h(ax^p)\\} = \\frac{1}{|p|}a^{-s/p}H(\\frac sp)``"""
    goal = w.goal(f)
    x, s = w.x, w.s
    base = tidy(r.row.h(x))
    image = r.row.image(s)
    strip = r.row.strip
    row = step(f"table-{r.row.key}", w.goal(base), image, {"strip": _strip_text(w, strip)})
    if r.a == ONE and r.p == ONE and r.c == ONE:
        return finished(w, Image(Found(goal, image, (replace_before(row, goal),)), strip))
    up = w.side(r.p) > 0
    size = r.p if up else neat(minus(r.p))
    u = neat(quotient(s, r.p))
    inner = moved(image, s, u)
    scale = ONE if r.a == ONE else Pow(r.a, u)
    value = quotient(product(r.c, inner), product(size, scale))
    params: dict[str, Param] = {
        "a": r.a,
        "p": r.p,
        "image": Eq(w.goal(base), image),
    }
    key = "scale" if r.p == ONE else ("power" if r.a == ONE else "scale-power")
    if key == "scale" and r.a == ONE:
        key = "front"
        params["c"] = r.c
    steps = (step(key, goal, value, params, (row,)),)
    return finished(w, Image(Found(goal, value, steps), strip.spread(r.p, up=up)))


def replace_before(x: Step, before: Expr) -> Step:
    return replace(x, before=before)


def _strip_text(w: Work, strip: Strip) -> Param:
    found = as_text(w, strip)
    return found if found is not None else "all"


def _damped(w: Work, f: Expr, depth: int) -> Image | None:
    """``e^{-ax}\\sin bx``"""
    del depth
    parts = [e for e, under in factors(f) if not under]
    if len(parts) != len(factors(f)) or len(parts) != 2:
        return None
    waves = [e for e in parts if isinstance(e, Apply) and e.fn in ("sin", "cos")]
    if len(waves) != 1:
        return None
    other = next(e for e in parts if e is not waves[0])
    u = exponent_of_e(other)
    if u is None:
        return None
    a_, b_ = monomial(minus(u), w.x), monomial(waves[0].args[0], w.x)
    if a_ is None or b_ is None or a_[1] != b_[1] or a_[1] == ZERO:
        return None
    a, b, p = a_[0], b_[0], a_[1]
    if p != ONE or not w.is_positive(a):
        return None
    front = ONE
    if w.side(b) < 0:
        b, front = neat(minus(b)), minus(ONE) if waves[0].fn == "sin" else ONE
    s = w.s
    size = neat(total(Pow(a, TWO), Pow(b, TWO)))
    turn = neat(Apply("arctan", (neat(quotient(b, a)),)))
    wave = Apply(waves[0].fn, (tidy(product(evaluated(turn), s)),))
    size_ = Pow(size, tidy(quotient(s, TWO)))
    value = quotient(product(front, Apply("Gamma", (s,)), wave), size_)
    goal = w.goal(f)
    sine_ = waves[0].fn == "sin"
    params: dict[str, Param] = {"a": a, "b": b}
    key = "table-damped-sine" if sine_ else "table-damped-cosine"
    low = minus(ONE) if sine_ else ZERO
    return finished(
        w, Image(Found(goal, value, (step(key, goal, value, params),)), Strip((low,), ()))
    )


def _log_wave(w: Work, f: Expr, depth: int) -> Image | None:
    """``\\cos(b\\ln x)u(1-x)``"""
    del depth
    parts = [e for e, _ in factors(f)]
    waves = [e for e in parts if isinstance(e, Apply) and e.fn in ("sin", "cos")]
    jumps = [e for e in parts if isinstance(e, Apply) and e.fn == "step"]
    if len(parts) != 2 or len(waves) != 1 or len(jumps) != 1:
        return None
    b = neat(quotient(waves[0].args[0], ln(w.x)))
    place = step_place(w, jumps[0])
    if depends(b, w.x) or place is None or place[0] != ONE:
        return None
    s = w.s
    below = total(Pow(s, TWO), neat(Pow(b, TWO)))
    above = s if waves[0].fn == "cos" else minus(b)
    before = place[1]
    value = quotient(above if before else minus(above), below)
    goal = w.goal(f)
    key = "table-log-cosine" if waves[0].fn == "cos" else "table-log-sine"
    strip = Strip((ZERO,), ()) if before else Strip((), (ZERO,))
    given: dict[str, Param] = {"b": b, "strip": _strip_text(w, strip)}
    return Image(Found(goal, value, (step(key, goal, value, given),)), strip)


# -- impulses and pieces ---------------------------------------------------------------------------
def _impulse(w: Work, f: Expr, depth: int) -> Image | None:
    """``g(x)\\delta(x-a) \\to g(a)a^{s-1}``"""
    del depth
    spikes = [
        e for e, under in factors(f) if not under and isinstance(e, Apply) and e.fn == "impulse"
    ]
    if not spikes:
        return None
    spike = spikes[0]
    line = binomial(spike.args[0], w.x)
    if len(spikes) > 1 or len(spike.args) > 1 or line is None or line[2] != ONE:
        raise MellinError("mellin-unknown")
    place = neat(minus(quotient(line[0], line[1])))
    if w.side(place) < 0:
        goal = w.goal(f)
        first = step("impulse-place", goal, ZERO, {"a": place})
        return Image(Found(goal, ZERO, (first,)), Strip())
    if not w.is_positive(place):
        raise MellinError("mellin-unknown")
    g = quotient(
        product(*(e for e, under in factors(f) if not under and e is not spike)),
        product(*(e for e, under in factors(f) if under)),
    )
    height = neat(evaluated(substitute(g, {w.x: place})))
    slope = line[1] if w.side(line[1]) > 0 else neat(minus(line[1]))
    value = quotient(product(height, Pow(place, less(w.s, ONE))), slope)
    goal = w.goal(f)
    params: dict[str, Param] = {"a": place}
    found = Found(goal, value, (step("impulse", goal, value, params),))
    return finished(w, Image(found, Strip()))


def _by_pieces(w: Work, f: Expr, depth: int) -> Image | None:
    del depth
    found = by_definition(w, f)
    return None if found is None else finished(w, found)


# -- rational functions and other forms ------------------------------------------------------------
def _rational(w: Work, f: Expr, depth: int) -> Image | None:
    found = quadratic(w, f)
    if found is not None:
        return finished(w, found)
    new = apart(w, f)
    if new is None or new == f:
        return None
    return _again(w, f, new, "partial-fractions", depth)


def _again(w: Work, f: Expr, new: Expr, key: str, depth: int) -> Image:
    inner = transform(w, new, depth + 1)
    goal = w.goal(f)
    first = step(key, goal, inner.goal, {"f": new})
    return Image(Found(goal, inner.value, (first, *inner.found.steps)), inner.strip)


def _spread(w: Work, f: Expr, depth: int) -> Image | None:
    """``\\sin^2 x = \\frac12 - \\frac12\\cos 2x``, ``\\sinh``, products multiplied out"""
    new = _products_of_waves(w, f)
    if new is not None and new != f:
        return _again(w, f, new, "waves-apart", depth)
    new = _hyperbolic(f, w.x)
    if new is not None and new != f:
        return _again(w, f, new, "hyperbolic", depth)
    if any(_is_sum(e) for e, under in factors(f) if not under) or isinstance(f, Pow):
        new = expand(f)
        if new != f and isinstance(new, Add):
            return _again(w, f, new, "expand", depth)
    u = _joined_exponent(f, w.x)
    if u is not None and u != f:
        return _again(w, f, u, "exponents", depth)
    return None


def _is_sum(e: Expr) -> bool:
    """``1 + x`` or ``(1+x)^2``"""
    return isinstance(e, Add) or (isinstance(e, Pow) and isinstance(e.base, Add))


def _joined_exponent(f: Expr, x: Sym) -> Expr | None:
    """``e^{-3x}`` for ``e^{-x}e^{-2x}``"""
    rates: list[Expr] = []
    above: list[Expr] = []
    below: list[Expr] = []
    for e, under in factors(f):
        u = exponent_of_e(e)
        if u is None:
            (below if under else above).append(e)
        else:
            rates.append(minus(u) if under else u)
    if len(rates) < 2:
        return None
    rate = neat(total(*rates))
    found = monomial(rate, x)
    if found is not None:  # e^{-(a+b)x}
        c, p = found
        rate = tidy(product(c, x if p == ONE else Pow(x, p)))
    return quotient(product(*above, Pow(E, rate)), product(*below))


def _products_of_waves(w: Work, f: Expr) -> Expr | None:
    waves: list[Apply] = []
    others: list[Expr] = []
    below: list[Expr] = []
    for e, under in factors(f):
        n = rational_value(e.exp) if isinstance(e, Pow) else Fraction(1)
        base = e.base if isinstance(e, Pow) else e
        good = isinstance(base, Apply) and base.fn in ("sin", "cos") and depends(base, w.x)
        if good and not under and n is not None and n.denominator == 1 and 0 < n <= 6:
            assert isinstance(base, Apply)
            waves += [base] * int(n)
        else:
            (below if under else others).append(e)
    if len(waves) < 2:
        return None
    a, b = waves[0], waves[1]
    u, v = a.args[0], b.args[0]
    down, up = neat(less(u, v)), neat(total(u, v))
    if a.fn == b.fn == "sin":
        pair = total(_cos(down), minus(_cos(up)))
    elif a.fn == b.fn == "cos":
        pair = total(_cos(down), _cos(up))
    else:
        if a.fn == "cos":
            down = neat(minus(down))
        pair = total(_sin(up), _sin(down))
    rest = product(*others, *waves[2:])
    new = tidy(expand(product(HALF, pair, rest)))
    return quotient(new, product(*below)) if below else new


def _cos(u: Expr) -> Expr:
    if u == ZERO:
        return ONE
    return Apply("cos", (u.arg if isinstance(u, Neg) else u,))


def _sin(u: Expr) -> Expr:
    if u == ZERO:
        return ZERO
    return minus(Apply("sin", (u.arg,))) if isinstance(u, Neg) else Apply("sin", (u,))


def _hyperbolic(f: Expr, x: Sym) -> Expr | None:
    """``\\sinh bx = \\frac{e^{bx} - e^{-bx}}{2}``, ``\\tanh x = 1 - \\frac{2}{e^{2x}+1}``"""
    put: dict[Expr, Expr] = {}
    for _, n in f.walk():
        if not isinstance(n, Apply) or n.free_of(x):
            continue
        u = n.args[0]
        up, down = Pow(E, u), Pow(E, minus(u))
        twice = Pow(E, tidy(product(TWO, u)))
        if n.fn == "sinh":
            put[n] = Frac(Add((up, Neg(down))), TWO)
        elif n.fn == "cosh":
            put[n] = Frac(Add((up, down)), TWO)
        elif n.fn == "tanh":
            put[n] = Add((ONE, Neg(Frac(TWO, Add((twice, ONE))))))
        elif n.fn == "coth":
            put[n] = Add((ONE, Frac(TWO, Add((twice, Int(-1))))))
    if not put:
        return None
    new = expand(substitute(f, put))
    return tidy(new)


# -- functions without a formula -------------------------------------------------------------------
def _unknown(w: Work, f: Expr, depth: int) -> Image | None:
    if not has_unknown(f):
        return None
    f = with_time(f, w.x)
    m, g = power_out(f, w.x)
    if m != ZERO or isinstance(g, (Integral, Transform)):
        return None
    goal = w.goal(f)
    if isinstance(g, Apply) and not g.is_known:
        return _of_name(w, g, goal)
    if isinstance(g, Derivative) and isinstance(g.expr, Apply) and g.expr.args == (w.x,):
        k = g.order
        name = w.transform_of(g.expr.fn, less(w.s, Int(k)))
        front = product(*(less(w.s, Int(j)) for j in range(1, k + 1)))
        value = product(front, name)
        value = minus(value) if k % 2 else value
        params: dict[str, Param] = {"k": Int(k)}
        return Image(Found(goal, value, (step("derivatives", goal, value, params),)), None)
    del depth
    return None


def _of_name(w: Work, g: Apply, goal: Transform) -> Image:
    """``f(ax^p)``"""
    (u,) = g.args
    found = monomial(u, w.x)
    if found is None or found[1] == ZERO:
        raise MellinError("mellin-unknown")
    a, p = found
    if u == w.x:
        value: Expr = w.transform_of(g.fn)
        return Image(Found(goal, value, (step("name", goal, value, {"name": value}),)), None)
    if not w.is_positive(a) or (w.side(p) == 0 and not w.is_positive(p)):
        raise MellinError("mellin-unknown")
    size = p if w.side(p) > 0 else neat(minus(p))
    place = neat(quotient(w.s, p))
    scale = ONE if a == ONE else Pow(a, place)
    value = quotient(w.transform_of(g.fn, place), product(size, scale))
    image = Eq(w.goal(Apply(g.fn, (w.x,), Meta(hints=(CALL,)))), w.transform_of(g.fn))
    params: dict[str, Param] = {"a": a, "p": p, "image": image}
    key = "scale" if p == ONE else ("power" if a == ONE else "scale-power")
    return Image(Found(goal, value, (step(key, goal, value, params),)), None)


def _areas(w: Work, f: Expr, depth: int) -> Image | None:
    """``\\int_0^x g(v)\\,dv``, ``\\int_x^\\infty g(v)\\,dv`` and
    ``\\int_0^\\infty a(\\frac xv)b(v)\\frac{dv}{v}``"""
    if not isinstance(f, Integral):
        return None
    goal = w.goal(f)
    crossed = with_product(f, w.x)
    if crossed is not None:
        return _crossed(w, goal, crossed, depth)
    pair = convolved(f, w.x)
    if pair is not None:
        images = [transform(w, tidy(g), depth + 1) for g in pair]
        middle = product(*(i.goal for i in images))
        value = product(*(i.value for i in images))
        steps = [step("convolution", goal, middle)]
        steps.append(step("each", middle, value, {}, [_as_child(i) for i in images]))
        known = [i.strip for i in images]
        strip: Strip | None = Strip()
        for k in known:
            strip = None if k is None or strip is None else strip.meet(k)
        if strip is not None and is_empty(w, strip):
            raise MellinError("mellin-none-strip")
        return finished(w, Image(Found(goal, value, tuple(steps)), strip))
    return _running_area(w, f, goal, depth)


def _crossed(w: Work, goal: Transform, pair: tuple[Expr, Expr], depth: int) -> Image:
    """``\\int_0^\\infty a(xv)b(v)\\,dv \\to A(s)B(1-s)``"""
    one, two = (transform(w, tidy(g), depth + 1) for g in pair)
    place = less(ONE, w.s)
    middle = product(one.goal, Transform("mellin", tidy(pair[1]), w.x, place))
    value = product(one.value, moved(two.value, w.s, place))
    steps = [step("convolution-product", goal, middle)]
    steps.append(step("each", middle, value, {}, [_as_child(i) for i in (one, two)]))
    strip: Strip | None = None
    if one.strip is not None and two.strip is not None:
        strip = one.strip.meet(two.strip.spread(Int(-1), up=False).moved(Int(-1)))
        if is_empty(w, strip):
            raise MellinError("mellin-none-strip")
    return finished(w, Image(Found(goal, value, tuple(steps)), strip))


def _running_area(w: Work, f: Integral, goal: Transform, depth: int) -> Image | None:
    from_zero = f.lower == ZERO and f.upper == w.x
    to_end = f.lower == w.x and f.upper == INF
    if not (from_zero or to_end) or not f.expr.free_of(w.x):
        return None
    inner = transform(w, substitute(f.expr, {f.var: w.x}), depth + 1)
    value = quotient(moved(inner.value, w.s, total(w.s, ONE)), w.s)
    value = minus(value) if from_zero else value
    params: dict[str, Param] = {"image": Eq(inner.goal, inner.value)}
    key = "integral-from-zero" if from_zero else "integral-to-end"
    strip = None
    if inner.strip is not None:
        strip = inner.strip.moved(ONE)
        strip = strip.meet(Strip((), (ZERO,)) if from_zero else Strip((ZERO,), ()))
    found = Found(goal, value, (step(key, goal, value, params, inner.found.steps),))
    return finished(w, Image(found, strip))


__all__ = ["finished", "is_loose", "moved", "power_out", "tidied", "transform"]
