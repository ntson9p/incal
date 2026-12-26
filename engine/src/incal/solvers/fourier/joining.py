r"""The parts of a transform put together: like terms, ``e^{iu} + e^{-iu} = 2\cos u``, a common
factor in front, ``\frac12 + \frac12\operatorname{sgn} t = u(t)``, windows."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, replace

from incal.algebra.terms import expand
from incal.ir.nodes import Add, Apply, Expr, Frac, Int, Neg, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.ir.transforms import step as unit_step
from incal.present.latex import to_latex
from incal.solvers.fourier.cells import cells_of, right_half, symmetry_of
from incal.solvers.fourier.common import (
    ONE,
    TWO,
    ZERO,
    E,
    Work,
    complex_parts,
    depends,
    fold,
    has_i,
    minus,
    product,
    quotient,
    split_constant,
    tidy,
    times_i,
    total,
)
from incal.solvers.fourier.forms import is_negative, nice, settled
from incal.solvers.odes.common import factors_of, neat, terms_of


def size(e: Expr) -> int:
    return sum(1 for _ in e.walk())


@dataclass(frozen=True)
class Part:
    """``c\\,g`` with a number ``c``"""

    c: Expr
    g: Expr
    shown: Expr | None = None
    """How the term was written, when nothing was added to it"""

    def expression(self, y: Sym) -> Expr:
        if self.shown is not None:
            return settled(self.shown, y)
        return settled(product(self.c, self.g), y)


def like_terms(w: Work, terms: Sequence[Expr]) -> list[Part]:
    """``\\frac{1}{i\\omega}`` for ``\\frac{1}{2i\\omega} + \\frac{1}{2i\\omega}``"""
    out: list[Part] = []
    for x in terms:
        c, g = split_constant(settled(x, w.s), w.s)
        g = _in_one_order(g)
        for i, p in enumerate(out):
            if g == p.g:
                out[i] = Part(fold(neat(total(p.c, c))), g)
                break
        else:
            out.append(Part(c, g, x))
    return [p for p in out if p.c != ZERO]


def _in_one_order(e: Expr) -> Expr:
    """Factors in a fixed order, so that like terms are seen"""
    if isinstance(e, Frac):
        return quotient(_in_one_order(e.num), e.den)
    parts = factors_of(e)
    return product(*sorted(parts, key=repr)) if len(parts) > 1 else e


def joined(w: Work, terms: Sequence[Expr]) -> Expr:
    """The sum in a short form"""
    parts = with_steps(w, like_terms(w, terms))
    options = [written_sum(w, parts)]
    by_step = _by_step(w, parts)
    if by_step is not None:
        options.append(by_step)
    apart = spread_out(terms)
    if len(apart) > len(terms) and len(like_terms(w, apart)) < len(apart):
        options.append(written_sum(w, with_steps(w, like_terms(w, apart))))
    return min(options, key=size)


def joined_with_waves(w: Work, terms: Sequence[Expr]) -> Expr | None:
    """The same with ``2\\cos u`` for ``e^{iu} + e^{-iu}``; ``None`` when there is no pair"""
    parts = with_steps(w, like_terms(w, spread_out(terms)))
    new = waves_of(w, parts)
    return None if new is None else written_sum(w, new)


def spread_out(terms: Sequence[Expr]) -> list[Expr]:
    """``ab + ac`` for ``a(b + c)``"""
    out: list[Expr] = []
    for x in terms:
        above, below = (x.num, x.den) if isinstance(x, Frac) else (x, ONE)
        sign = isinstance(above, Neg)
        above = above.arg if isinstance(above, Neg) else above
        sums = [f for f in factors_of(above) if isinstance(f, Add)]
        if len(sums) != 1:
            out.append(x)
            continue
        rest = [f for f in factors_of(above) if f is not sums[0]]
        for t in sums[0].terms:
            y = quotient(product(*rest, t), below)
            out.append(minus(y) if sign else y)
    return out


def _by_step(w: Work, parts: list[Part]) -> Expr | None:
    """``(1 - e^{-2t})u(t) - e^{-t}u(t-3)``: the terms with the same step function together"""
    groups: dict[Expr, list[Part]] = {}
    for p in parts:
        jumps = [f for f in factors_of(p.g) if isinstance(f, Apply) and f.fn == "step"]
        if len(jumps) != 1 or isinstance(p.g, Frac):
            return None
        groups.setdefault(jumps[0], []).append(p)
    if len(groups) < 2 or len(groups) == len(parts):
        return None
    values = [written_sum(w, g) for g in groups.values()]
    whole = written_sum(w, like_terms(w, values))
    plain = _positive_first(values)
    return min((plain, whole), key=size)


def with_steps(w: Work, parts: list[Part]) -> list[Part]:
    """``u(t)`` for ``\\frac12 + \\frac12\\operatorname{sgn} t``, and ``u(t+3) - u(t-3)`` for
    ``\\frac12(\\operatorname{sgn}(t+3) - \\operatorname{sgn}(t-3))``"""
    signs = [i for i, p in enumerate(parts) if isinstance(p.g, Apply) and p.g.fn == "sgn"]
    if len(signs) == 2 and neat(total(parts[signs[0]].c, parts[signs[1]].c)) == ZERO:
        style = w.style or ("step-u",)
        out = list(parts)
        for i in signs:
            sign = parts[i].g
            assert isinstance(sign, Apply)
            out[i] = Part(tidy(product(TWO, parts[i].c)), unit_step(sign.args[0], style))
        return out
    level = [i for i, p in enumerate(parts) if p.g == ONE]
    if len(signs) != 1 or len(level) != 1:
        return parts
    i, k = signs[0], level[0]
    c, d = tidy(parts[i].c), tidy(parts[k].c)
    if c not in (d, tidy(minus(d))):
        return parts
    sign = parts[i].g
    assert isinstance(sign, Apply)
    u = sign.args[0] if c == d else tidy(minus(sign.args[0]))
    new = Part(tidy(product(TWO, d)), unit_step(u, w.style or ("step-u",)))
    return [new if n == min(i, k) else p for n, p in enumerate(parts) if n != max(i, k)]


# -- e^{iu} + e^{-iu} ----------------------------------------------------------------------------
@dataclass(frozen=True)
class _Turning:
    """``c\\,h\\,e^{iu}``"""

    c: Expr
    h: Expr
    angle: Expr


def waves_of(w: Work, parts: list[Part]) -> list[Part] | None:
    left: list[Part | _Turning] = [_turning(p, w.s) or p for p in parts]
    changed = False
    out: list[Part] = []
    while left:
        p = left.pop(0)
        if isinstance(p, Part):
            out.append(p)
            continue
        i = next(
            (i for i, q in enumerate(left) if isinstance(q, _Turning) and _is_pair(p, q)), None
        )
        if i is None:
            out.append(Part(p.c, product(p.h, Pow(E, times_i(p.angle)))))
            continue
        q = left.pop(i)
        assert isinstance(q, _Turning)
        changed = True
        out += _pair(w, p, q)
    return out if changed else None


def _turning(p: Part, y: Sym) -> _Turning | None:
    top, below = (p.g.num, p.g.den) if isinstance(p.g, Frac) else (p.g, ONE)
    for x in factors_of(top):
        if not (isinstance(x, Pow) and x.base == E and has_i(x.exp) and depends(x.exp, y)):
            continue
        parts = complex_parts(x.exp)
        if parts is None or parts[1] == ZERO:
            continue
        rest = [f for f in factors_of(top) if f is not x]
        if parts[0] != ZERO:
            rest.append(Pow(E, parts[0]))
        rest.sort(key=repr)
        return _Turning(p.c, quotient(product(*rest), below), parts[1])
    return None


def _is_pair(p: _Turning, q: _Turning) -> bool:
    if p.h != q.h or neat(total(p.angle, q.angle)) != ZERO:
        return False
    return tidy(p.c) in (tidy(q.c), tidy(minus(q.c)))


def _pair(w: Work, p: _Turning, q: _Turning) -> list[Part]:
    up, down = (q, p) if is_negative(p.angle) else (p, q)
    if tidy(up.c) == tidy(down.c):
        c, wave = tidy(product(TWO, up.c)), Apply("cos", (up.angle,))
        return [Part(c, _times(p.h, wave))]
    c = fold(tidy(product(TWO, times_i(up.c))))
    sign = Apply("sgn", (w.s,))
    wave = Apply("sin", (up.angle,))
    top, below = (p.h.num, p.h.den) if isinstance(p.h, Frac) else (p.h, ONE)
    _, y = split_constant(up.angle, w.s)
    if sign in factors_of(top) and y == w.s:  # sgn(y) sin(ky) = sin(k|y|)
        rest = product(*(f for f in factors_of(top) if f != sign))
        inner = tidy(substitute(up.angle, {w.s: Apply("abs", (w.s,))}))
        return [Part(c, _times(quotient(rest, below), Apply("sin", (inner,))))]
    return [Part(c, _times(p.h, wave))]


def _times(h: Expr, wave: Expr) -> Expr:
    if isinstance(h, Frac):
        return quotient(wave if h.num == ONE else product(h.num, wave), h.den)
    return wave if h == ONE else product(h, wave)


# -- a common factor -----------------------------------------------------------------------------
def written_sum(w: Work, parts: list[Part]) -> Expr:
    """``(e^{-t} - e^{-2t})u(t)`` for ``e^{-t}u(t) - e^{-2t}u(t)``"""
    y = w.s
    plain = _positive_first([p.expression(y) for p in parts])
    if len(parts) < 2 or (any(_has_impulse(p.g) for p in parts) and len(parts) > 2):
        return plain
    shared = _shared([p.g for p in parts])
    inner = [_without(p.g, shared) for p in parts]
    numbers = [tidy(p.c) for p in parts]
    c = numbers[0]
    numbers = [_like(x, c) for x in numbers]
    if not all(x in (c, minus(c)) for x in numbers):
        c = ONE
    c = tidy(minus(c)) if is_negative(c) else c
    if not shared and c == ONE:
        return plain
    new = [
        settled(
            g if n == c else minus(g) if n == minus(c) else product(fold(tidy(quotient(n, c))), g),
            y,
        )
        for n, g in zip(numbers, inner, strict=True)
    ]
    whole = _positive_first(new)
    if isinstance(whole, Add) and all(is_negative(x) for x in whole.terms):
        c, whole = minus(c), Add(tuple(minus(x) for x in whole.terms))
    first = [f for f in shared if isinstance(f, Pow) and f.base == E]
    last = [f for f in shared if f not in first]
    out = product(*([] if c == ONE else [c]), *first, whole, *last)
    if c == Neg(ONE):
        out = minus(product(*first, whole, *last))
    out = nice(out, y)
    return out if size(out) <= size(plain) else plain


def _like(x: Expr, c: Expr) -> Expr:
    """``x`` written like ``c`` when it is ``c`` or ``-c``: ``-\\frac{1}{b-a}`` for
    ``\\frac{1}{a-b}``"""
    if x == c or rational_value(x) is not None:
        return x
    a, b = _roots_up(x), _roots_up(c)
    if neat(total(a, minus(b))) == ZERO:
        return c
    return minus(c) if neat(total(a, b)) == ZERO else x


def _roots_up(c: Expr) -> Expr:
    """``\\frac{\\pi\\sqrt 2}{4}`` for ``\\frac{\\pi}{2\\sqrt 2}``, to compare constants"""
    if isinstance(c, Neg):
        return minus(_roots_up(c.arg))
    if not isinstance(c, Frac):
        return tidy(c)
    up = list(factors_of(c.num))
    low: list[Expr] = []
    for f in factors_of(c.den):
        if isinstance(f, Root) and isinstance(f.radicand, Int) and f.index == TWO:
            up.append(f)
            low.append(f.radicand)
        else:
            low.append(f)
    return tidy(quotient(product(*sorted(up, key=to_latex)), product(*low)))


def _positive_first(terms: Sequence[Expr]) -> Expr:
    if terms and is_negative(terms[0]):
        terms = sorted(terms, key=is_negative)
    return total(*terms)


def _has_impulse(e: Expr) -> bool:
    return any(isinstance(n, Apply) and n.fn == "impulse" for _, n in e.walk())


def _shared(items: Sequence[Expr]) -> list[Expr]:
    """The factors that every term has above the line"""
    tops = [list(factors_of(g.num if isinstance(g, Frac) else g)) for g in items]
    return [f for f in tops[0] if f != ONE and all(f in t for t in tops[1:])]


def _without(e: Expr, shared: Sequence[Expr]) -> Expr:
    if isinstance(e, Frac):
        return quotient(_without(e.num, shared), e.den)
    rest = list(factors_of(e))
    for f in shared:
        rest.remove(f)
    return product(*rest)


# -- a value that is 0 far out -------------------------------------------------------------------
def as_window(w: Work, e: Expr) -> Expr:
    """``\\pi(1 - |\\omega|)(u(\\omega+1) - u(\\omega-1))`` for ``-\\pi|\\omega| +
    \\frac{\\pi}{2}(|\\omega-1| + |\\omega+1|)``: a value that is 0 far out"""
    y = w.s
    found = [n for _, n in e.walk() if isinstance(n, Apply) and n.fn in ("abs", "sgn", "step")]
    if len(set(found)) < 2 or any(isinstance(n, Apply) and n not in found for _, n in e.walk()):
        return e
    there = replace(w, t=y, s=w.t)
    cells = cells_of(there, e)
    if cells is None or not cells[0].f == cells[-1].f == ZERO:
        return e
    way = symmetry_of(there, cells)
    half = [c for c in right_half(cells) if c.f != ZERO] if way else []
    if len(half) != 1 or half[0].low != ZERO:
        return e
    body = tidy(expand(half[0].f))
    if way == "even":
        body = _with_bars(body, y)
    elif tidy(expand(total(substitute(body, {y: Neg(y)}), body))) != ZERO:
        return e
    front, inner = _number_out(body, y)
    high = half[0].high
    jumps = [unit_step(tidy(total(y, x)), w.style) for x in (high, minus(high))]
    parts = [x for x in (front, inner) if x != ONE]
    whole = product(*parts, total(jumps[0], minus(jumps[1])))
    return whole if 2 * size(whole) <= 3 * size(e) else e


def _with_bars(e: Expr, y: Sym) -> Expr:
    """``1 - |\\omega|`` for ``1 - \\omega``, and ``1 - \\omega^2`` as it is"""

    def of(x: Expr) -> Expr:
        if isinstance(x, Pow) and x.base == y:
            n = rational_value(x.exp)
            return x if n is not None and n % 2 == 0 else x.rebuild((of(y), x.exp))
        if x == y:
            return Apply("abs", (y,))
        children = x.children()
        return x.rebuild(tuple(of(c) for c in children)) if children else x

    return of(e)


def _number_out(e: Expr, y: Sym) -> tuple[Expr, Expr]:
    """``\\pi`` and ``1 - |\\omega|`` for ``\\pi - \\pi|\\omega|``"""
    if not isinstance(e, Add):
        return split_constant(e, y)
    parts = [split_constant(x, y) for x in e.terms]
    c = min((c.arg if isinstance(c, Neg) else c for c, _ in parts), key=size)
    inner = [tidy(product(tidy(quotient(d, c)), g)) for d, g in parts]
    return c, _positive_first(inner)


__all__ = [
    "as_window",
    "joined",
    "joined_with_waves",
    "like_terms",
    "size",
    "spread_out",
    "terms_of",
    "waves_of",
]
