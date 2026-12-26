r"""The rules for ``\mathcal{M}^{-1}\{F(s)\}``.

A function of the table is recognized by :mod:`incal.solvers.mellin.matching`; rational
functions are split into simple fractions; a strip that is not the one of the table is reached
over the poles between the two. The other rules are linearity, a line ``s - r`` as a factor
(a derivative) and the convolution.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction
from typing import Final

from incal.algebra.terms import expand
from incal.core.steps import Level, Param, Step
from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    Apply,
    Derivative,
    Eq,
    Expr,
    Frac,
    Int,
    Integral,
    Meta,
    Mul,
    Pow,
)
from incal.ir.normal import rational_value
from incal.ir.sequences import CALL
from incal.ir.subst import free_letters, substitute
from incal.solvers.integral.common import derivative
from incal.solvers.mellin.common import (
    INF,
    ONE,
    ZERO,
    E,
    Found,
    MellinError,
    Strip,
    Work,
    as_text,
    factors,
    is_empty,
    less,
    ln,
    minus,
    neat,
    product,
    quotient,
    shortened,
    split_constant,
    step,
    tidy,
    total,
)
from incal.solvers.mellin.forms import Form, Name, read_form
from incal.solvers.mellin.fractions import from_fractions, is_rational
from incal.solvers.mellin.functions import fronted, gathered, slope
from incal.solvers.mellin.matching import Match, fits, function_of, matches, scaled
from incal.solvers.mellin.poles import REACH, number_ends, poles, residue
from incal.solvers.mellin.settled import line, ordered, settled
from incal.solvers.odes.common import evaluated, terms_of

type Back = tuple[Found, Strip]
DEEP: Final = 6


def invert(w: Work, f: Expr, strip: Strip | None, depth: int = 0) -> Back:
    """``\\mathcal{M}^{-1}\\{F(s)\\}`` with its steps and the strip to which it belongs"""
    if depth > DEEP:
        raise MellinError("mellin-unknown-inverse")
    f = tidy(f)
    if f == ZERO:
        goal = w.back(f)
        return Found(goal, ZERO, (step("inverse-zero", goal, ZERO),)), Strip()
    if w.s not in free_letters(f):
        return _impulse(w, f)
    form = read_form(w, f)
    if form is not None and strip is not None:
        _refuse_poles(w, form, strip)
    if form is not None:
        found = _of_table(w, f, form, strip)
        if found is not None:
            return found
        found = _of_names(w, f, form, strip)
        if found is not None:
            return found
    if is_rational(w, f):
        return from_fractions(w, f, strip)
    if isinstance(f, Add):
        return _sum(w, f, strip, depth)
    c, g = split_constant(f, w.s)
    if c != ONE:
        inner, own = invert(w, g, strip, depth + 1)
        goal = w.back(f)
        first = step("constant", goal, product(c, w.back(g)), {"c": c})
        rest = inner.inside(lambda e: product(c, e))
        value = fronted(c, inner.value)
        return Found(goal, value, (first, *_ended(rest.steps, value))), own
    for way in (_logarithm, _cancelled, _expanded, _line_above, _line_below, _convolution):
        out = way(w, f, strip, depth)
        if out is not None:
            return out
    raise MellinError("mellin-unknown-inverse")


def _logarithm(w: Work, f: Expr, strip: Strip | None, depth: int) -> Back | None:
    """``\\Gamma(s)\\psi(s) = \\Gamma'(s)`` belongs to ``\\ln x\\,e^{-x}``"""
    items = factors(f)
    psi = [x for x, under in items if not under and isinstance(x, Apply) and x.fn == "digamma"]
    slope = line(psi[0].args[0], w.s) if len(psi) == 1 and len(psi[0].args) == 1 else None
    if slope is None or slope[0] == ZERO:
        return None
    above = product(*(x for x, under in items if not under and x is not psi[0]))
    g = tidy(quotient(quotient(above, slope[0]), product(*(x for x, under in items if under))))
    found = derivative(g, w.s)
    if found is None or not w.same(settled(w, found.result), f):
        return None
    inner, own = invert(w, g, strip, depth + 1)
    goal = w.back(f)
    value = tidy(product(ln(w.x), inner.value))
    params: dict[str, Param] = {"image": Eq(inner.start, inner.value)}
    return Found(goal, value, (step("inverse-log", goal, value, params, inner.steps),)), own


def _cancelled(w: Work, f: Expr, strip: Strip | None, depth: int) -> Back | None:
    """``\frac{(s+3)\\Gamma(s)}{\\Gamma(s+4)} = \frac{1}{s(s+1)(s+2)}``"""
    core: list[Expr] = []
    rest: list[Expr] = []
    size = (0, 0)
    for x, under in factors(f):
        e = quotient(ONE, x) if under else x
        own = read_form(w, e)
        if own is None or own.others or own.square != ZERO:
            rest.append(e)
            continue
        core.append(e)
        size = (size[0] + own.shown(e)[0], size[1] + own.shown(e)[1])
    form = read_form(w, product(*core)) if core else None
    if form is None or size == (0, 0):
        return None
    short, left = form.shortest(w.s)
    if left >= size:
        return None
    new = tidy(product(short, *rest))
    inner, own_strip = invert(w, new, strip, depth + 1)
    goal = w.back(f)
    first = step("inverse-gamma", goal, inner.start, {"claim": Eq(f, new)})
    return Found(goal, inner.value, (first, *inner.steps)), own_strip


def _ended(steps: Sequence[Step], value: Expr) -> tuple[Step, ...]:
    from incal.solvers.mellin.common import replace  # noqa: PLC0415 - only here

    return (*steps[:-1], replace(steps[-1], after=value)) if steps else ()


def _impulse(w: Work, c: Expr) -> Back:
    """``\\mathcal{M}\\{\\delta(x-1)\\} = 1``"""
    if c == ZERO:
        raise MellinError("mellin-unknown-inverse")
    goal = w.back(c)
    value = tidy(product(c, Apply("impulse", (less(w.x, ONE),))))
    return Found(goal, value, (step("inverse-impulse", goal, value, {}),)), Strip()


def _refuse_poles(w: Work, form: Form, strip: Strip) -> None:
    """A strip has no poles inside."""
    ends = number_ends(w, strip)
    if ends is None:
        return
    low, high = ends
    if low is None and high is None:
        low, high = Fraction(-REACH), Fraction(REACH)
    elif low is None:
        assert high is not None
        low = high - REACH
    elif high is None:
        high = low + REACH
    for p in poles(w, form, low, high):
        q = rational_value(p.at)
        assert q is not None
        if low < q < high:
            raise MellinError("mellin-strip-pole", {"a": p.at})


# -- the table -------------------------------------------------------------------------------------
def _of_table(w: Work, f: Expr, form: Form, strip: Strip | None) -> Back | None:
    found = matches(w, f, form)
    if not found:
        return None
    if strip is None:
        return _read(w, f, found[0]), found[0].strip
    for x in found:
        if fits(w, x.strip, strip):
            return _read(w, f, x), strip
    return _over_poles(w, f, form, found, strip)


def _read(w: Work, f: Expr, x: Match) -> Found:
    goal = w.back(f)
    if not all(w.is_positive(e) for e in (*x.row.needs, x.b)):
        raise MellinError("mellin-unknown-inverse")
    value = function_of(w, x)
    if x.row.key == "pole":
        w.principal = tidy(x.b)
    row = tidy(x.row.h(w.x))
    image = x.row.image(w.s)
    params: dict[str, Param] = {"image": Eq(w.goal(row), image)}
    text = as_text(w, x.row.strip)
    params["strip"] = text if text is not None else "all"
    if x.k == 1 and x.m == ZERO and x.b == ONE:
        return Found(goal, value, (step("inverse-row", goal, value, params),))
    rules = _rules(w, x, f, value)
    return Found(goal, value, (step("inverse-rules", goal, value, params, rules),))


def _rules(w: Work, x: Match, f: Expr, whole: Expr) -> list[Step]:
    """The row, and one rule after the other: ``x^{1/k}``, ``x^m``, ``\\frac xB``"""
    t, s = w.x, w.s
    row, image = tidy(x.row.h(t)), x.row.image(s)
    out = [step("inverse-known", w.goal(row), image, {})]
    k, n = num(x.k), neat(quotient(x.m, num(x.k)))
    p = neat(quotient(ONE, k))
    now = x.row.h(scaled(t, ONE, 1 / x.k))
    at: Expr = neat(product(k, s))
    front: Expr = num(abs(x.k))
    if x.k != 1:
        value = product(front, substitute(image, {s: at}))
        out.append(step("inverse-power", w.goal(tidy(now)), tidy(value), {"p": p}))
    if n != ZERO:
        now = product(Pow(t, n), now)
        at = neat(total(at, x.m))
        value = product(front, substitute(image, {s: at}))
        out.append(step("inverse-shift", w.goal(tidy(now)), tidy(value), {"m": n}))
    if x.b != ONE:
        value = product(front, Pow(x.b, s), substitute(image, {s: at}))
        put = tidy(quotient(t, x.b))
        later = tidy(substitute(now, {t: put}))
        out.append(step("inverse-scale", w.goal(later), tidy(value), {"b": x.b, "u": put}))
    c = neat(quotient(x.c, num(abs(x.k))))
    goal = w.goal(whole)
    if c != ONE:
        told = tidy(product(c, out[-1].after))
        out.append(step("inverse-front", goal, f, {"c": c, "claim": Eq(f, told)}))
    elif goal != out[-1].before or f != out[-1].after:
        out.append(step("inverse-same", goal, f, {}))
    return out


def _over_poles(w: Work, f: Expr, form: Form, found: list[Match], strip: Strip) -> Back | None:
    """The function of a strip next to the one of the table"""
    ends = number_ends(w, strip)
    best: tuple[int, Match, list[Expr], bool] | None = None
    for x in found[:6]:
        own = number_ends(w, x.strip)
        if ends is None or own is None:
            continue
        if ends[1] is not None and own[0] is not None and ends[1] <= own[0]:
            between, left = poles(w, form, ends[1], own[0]), True
        elif ends[0] is not None and own[1] is not None and ends[0] >= own[1]:
            between, left = poles(w, form, own[1], ends[0]), False
        else:
            continue
        try:
            terms = [residue(w, form, p) for p in between]
        except MellinError:
            continue
        if best is None or len(terms) < best[0]:
            best = (len(terms), x, terms, left)
    if best is None:
        return None
    _, x, terms, left = best
    first = _read(w, f, x)
    lost = tidy(total(*(terms[::-1] if left else terms)))
    value = tidy(less(first.value, lost) if left else total(first.value, lost))
    goal = w.back(f)
    text, own_text = as_text(w, strip), as_text(w, x.strip)
    if text is None or own_text is None:
        return None
    params: dict[str, Param] = {
        "f": first.value,
        "usual": own_text,
        "strip": text,
        "terms": lost,
        "many": Int(len(terms)),
    }
    key = "inverse-poles-left" if left else "inverse-poles-right"
    return Found(
        goal, value, (step(key, goal, value, params, _rules(w, x, f, first.value)),)
    ), strip


# -- sums and products -----------------------------------------------------------------------------
def _sum(w: Work, f: Expr, strip: Strip | None, depth: int) -> Back:
    parts = [split_constant(t, w.s) for t in terms_of(f)]
    done = [invert(w, g, strip, depth + 1) for _, g in parts]
    if strip is None:
        own = Strip()
        for _, one in done:
            own = own.meet(one)
        if is_empty(w, own):
            own = done[0][1]
            done = [invert(w, g, own, depth + 1) for _, g in parts]
        own = shortened(w, own)
    else:
        own = strip
    goal = w.back(f)
    split = total(*(product(c, w.back(g)) for c, g in parts))
    images = [x.value for x, _ in done]
    value = tidy(total(*(product(c, g) for (c, _), g in zip(parts, images, strict=True))))
    children = [
        x.steps[0]
        if len(x.steps) == 1
        else step("one", x.start, x.value, {"value": x.value}, x.steps)
        for x, _ in done
    ]
    steps = (step("inverse-linear", goal, split), step("inverse-each", split, value, {}, children))
    found = Found(goal, value, steps)
    short = gathered(tidy(expand(value)), w.x)
    if len(terms_of(short)) >= len(terms_of(value)):
        short = value
    if short != value:
        found = found.then(short, lambda a, b: step("simplify", a, b, {}, level=Level.MINOR))
    return found, own


def _expanded(w: Work, f: Expr, strip: Strip | None, depth: int) -> Back | None:
    """``(1 - 2^{-s})\\Gamma(s) = \\Gamma(s) - 2^{-s}\\Gamma(s)``"""
    above = [e for e, under in factors(f) if not under]
    if not any(isinstance(e, Add) or (isinstance(e, Pow) and _is_square(e)) for e in above):
        return None
    new = tidy(expand(f))
    if not isinstance(new, Add) or new == f:
        return None
    inner, own = invert(w, new, strip, depth + 1)
    goal = w.back(f)
    first = step("inverse-expand", goal, inner.start)
    return Found(goal, inner.value, (first, *inner.steps)), own


def _is_square(e: Pow) -> bool:
    n = rational_value(e.exp)
    return isinstance(e.base, Add) and n is not None and n.denominator == 1 and 1 < n <= 4


def _lines(w: Work, f: Expr, *, under: bool) -> tuple[Expr, Expr] | None:
    """``r`` and the rest for a factor ``s - r``, with the constant in the rest"""
    from incal.solvers.mellin.settled import line  # noqa: PLC0415 - only here

    items = factors(f)
    for i, (e, below) in enumerate(items):
        base, n = (e.base, rational_value(e.exp)) if isinstance(e, Pow) else (e, Fraction(1))
        found = line(base, w.s) if n is not None and n >= 1 else None
        if below != under or found is None or found[0] == ZERO or n is None:
            continue
        k, m = found
        rest = [(x, b) for j, (x, b) in enumerate(items) if j != i]
        if n > 1:
            rest.append((Pow(base, num(n - 1)), below))
        rest.append((k, under))
        whole = quotient(
            product(*(x for x, b in rest if not b)), product(*(x for x, b in rest if b))
        )
        if w.s in free_letters(whole):
            return neat(minus(quotient(m, k))), tidy(whole)
    return None


def _line_above(w: Work, f: Expr, strip: Strip | None, depth: int) -> Back | None:
    """``(s-r)H(s) \\to -xh'(x) - rh(x)``"""
    found = _lines(w, f, under=False)
    if found is None:
        return None
    r, rest = found
    inner, own = invert(w, rest, strip, depth + 1)
    h = inner.value
    if any(isinstance(n, Apply) and n.fn in ("step", "impulse") for _, n in h.walk()):
        return None
    d = derivative(h, w.x)
    after = slope(h, w.x) if d is None else d.result
    if after is None:
        return None
    value = tidy(expand(total(minus(product(w.x, after)), minus(product(r, h)))))
    value = gathered(value, w.x)
    goal = w.back(f)
    middle = total(minus(product(w.x, Derivative(h, w.x))), minus(product(r, h)))
    params: dict[str, Param] = {"r": r, "image": Eq(inner.start, h)}
    key = "inverse-times-s" if r == ZERO else "inverse-times-line"
    first = step(key, goal, tidy(middle), params, inner.steps)
    last = step("derivative", tidy(middle), value, {}, () if d is None else d.steps)
    return Found(goal, value, (first, last)), own


def _line_below(w: Work, f: Expr, strip: Strip | None, depth: int) -> Back | None:
    """``\\frac{H(s)}{s-r} \\to x^{-r}\\int_x^\\infty v^{r-1}h(v)\\,dv`` for ``s > r``"""
    found = _lines(w, f, under=True)
    if found is None:
        return None
    r, rest = found
    inner, own = invert(w, rest, None if strip is None else strip, depth + 1)
    return _integral(w, f, (r, inner), own)


def _integral(w: Work, f: Expr, parts: tuple[Expr, Found], own: Strip) -> Back | None:
    r, inner = parts
    after = own.meet(Strip((r,), ()))
    before = own.meet(Strip((), (r,)))
    is_after = not is_empty(w, after)
    if not is_after and is_empty(w, before):
        return None
    v = w.new_letter("v t u w")
    body = tidy(product(Pow(v, neat(less(r, ONE))), substitute(inner.value, {w.x: v})))
    front = ONE if r == ZERO else Pow(w.x, neat(minus(r)))
    area = Integral(body, v, w.x, INF) if is_after else Integral(body, v, ZERO, w.x)
    value = product(front, area)
    value = tidy(value if is_after else minus(value))
    goal = w.back(f)
    key = "inverse-over-line" if is_after else "inverse-over-line-left"
    params: dict[str, Param] = {"r": r, "image": Eq(inner.start, inner.value)}
    return (
        Found(goal, value, (step(key, goal, value, params, inner.steps),)),
        shortened(w, after if is_after else before),
    )


def _convolution(w: Work, f: Expr, strip: Strip | None, depth: int) -> Back | None:
    """``F(s)G(s) \\to \\int_0^\\infty f(\\frac xv)g(v)\\frac{dv}{v}``"""
    items = [(e, under) for e, under in factors(f)]
    singles: list[tuple[Expr, bool]] = []
    for e, under in items:
        n = rational_value(e.exp) if isinstance(e, Pow) else None
        if isinstance(e, Pow) and n in (2, 3) and w.s in free_letters(e.base):
            singles += [(e.base, under)] * int(n)
        else:
            singles.append((e, under))
    moving = [i for i, (e, _) in enumerate(singles) if w.s in free_letters(e)]
    if not 2 <= len(moving) <= 5:
        return None
    for mask in range(1, 2 ** (len(moving) - 1)):
        chosen = {moving[j] for j in range(len(moving)) if mask >> j & 1}
        a = _taken(singles, chosen)
        b = _taken(singles, set(range(len(singles))) - chosen)
        try:
            one, own_a = _single(w, a, strip)
            two, own_b = _single(w, b, strip)
        except MellinError:
            continue
        own = own_a.meet(own_b) if strip is None else strip
        if is_empty(w, own):
            continue
        return _merged(w, f, one, two), shortened(w, own)
    del depth
    return None


def _taken(items: Sequence[tuple[Expr, bool]], chosen: set[int]) -> Expr:
    above = [e for i, (e, under) in enumerate(items) if i in chosen and not under]
    below = [e for i, (e, under) in enumerate(items) if i in chosen and under]
    return tidy(quotient(product(*above), product(*below)))


def _single(w: Work, f: Expr, strip: Strip | None) -> Back:
    form = read_form(w, f)
    found = None
    if form is not None:
        found = _of_table(w, f, form, strip) or _of_names(w, f, form, strip)
    if found is None:
        raise MellinError("mellin-unknown-inverse")
    if any(isinstance(n, Integral) for _, n in found[0].value.walk()):
        raise MellinError("mellin-unknown-inverse")
    return found


def _merged(w: Work, f: Expr, one: Found, two: Found) -> Found:
    v = w.new_letter("v t u w")
    crossed = _crossed(w, two.value)
    if crossed is None:
        a = substitute(one.value, {w.x: Frac(w.x, v)})
        b = substitute(two.value, {w.x: v})
        body = quotient(_one_exponent(tidy(product(a, b))), v)
    else:
        a = substitute(one.value, {w.x: Mul((w.x, v))})
        body = _one_exponent(tidy(product(a, substitute(crossed, {w.x: v}))))
    value = Integral(body, v, ZERO, INF)
    goal = w.back(f)
    children = [*one.steps, *two.steps]
    params: dict[str, Param] = {
        "one": Eq(one.start, one.value),
        "two": Eq(two.start, two.value),
    }
    key = "inverse-convolution" if crossed is None else "inverse-convolution-product"
    return Found(goal, value, (step(key, goal, value, params, children),))


def _crossed(w: Work, b: Expr) -> Expr | None:
    """``g(x)`` when ``b(x) = \\frac1xg(\\frac1x)``, the function of ``G(1-s)``: then
    ``\\int_0^\\infty f(xv)g(v)\\,dv`` is the shorter form"""
    if not any(isinstance(n, Frac) and n.den == w.x for _, n in b.walk()):
        return None
    new = tidy(quotient(substitute(b, {w.x: Frac(ONE, w.x)}), w.x))
    return new if _length(new) < _length(b) else None


def _length(e: Expr) -> int:
    return sum(1 for _ in e.walk())


def _one_exponent(e: Expr) -> Expr:
    """``e^{-v - x/v}`` for ``e^{-x/v}e^{-v}``"""
    rates = [x.exp for x, under in factors(e) if not under and isinstance(x, Pow) and x.base == E]
    if len(rates) < 2:
        return e
    rest = [(x, b) for x, b in factors(e) if b or not (isinstance(x, Pow) and x.base == E)]
    above = [x for x, under in rest if not under]
    below = [x for x, under in rest if under]
    return quotient(product(*above, Pow(E, ordered(tidy(total(*rates))))), product(*below))


# -- functions without a formula -------------------------------------------------------------------
def _of_names(w: Work, f: Expr, form: Form, strip: Strip | None) -> Back | None:
    """``c\\,B^sF(ks+m)`` is ``\\frac{c}{|k|}(\\frac xB)^{m/k}f((\\frac xB)^{1/k})``."""
    names = [(k, n) for k, n in form.others.items() if isinstance(k, Name)]
    if len(names) != 1 or names[0][1] != 1 or len(form.others) != 1:
        return None
    ((key, _),) = names
    if form.gammas or form.lines or form.square != ZERO or not w.is_positive(form.base()):
        return None
    small = _small(w, key.name)
    b, t = form.base(), w.x
    u = scaled(t, b, 1 / key.k)
    n = neat(quotient(key.m, num(key.k)))
    front = neat(evaluated(quotient(form.constant(), num(abs(key.k)))))
    at = tidy(quotient(t, b))
    power_ = ONE if n == ZERO else Pow(at, n)
    call = Apply(small, (u,), Meta(hints=(CALL,)))
    logs = ONE if key.order == 0 else Pow(Apply("ln", (u,)), Int(key.order))
    value = tidy(product(front, power_, logs, call))
    goal = w.back(f)
    params: dict[str, Param] = {"b": b, "k": num(key.k), "m": key.m}
    kinds = [
        name
        for name, here in (
            ("scale", b != ONE),
            ("power", key.k != 1),
            ("shift", key.m != ZERO),
            ("log", key.order > 0),
        )
        if here
    ]
    rule = f"inverse-name-{kinds[0]}" if len(kinds) == 1 else "inverse-name-rules"
    if not kinds:
        rule = "inverse-name"
    return (
        Found(goal, value, (step(rule, goal, value, params),)),
        strip if strip is not None else Strip(),
    )


def _small(w: Work, name: str) -> str:
    """``f`` for ``F``"""
    if name not in w.names:
        w.names[name] = name.lower()
    return w.names[name]


__all__ = ["invert"]
