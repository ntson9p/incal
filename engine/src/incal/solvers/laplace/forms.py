r"""How a function that comes from the inverse transform is written: like terms together, one
bracket for each step function, one line for fractions with the same denominator, and no sum
that begins with a minus when another order avoids it."""

from __future__ import annotations

from collections.abc import Callable, Sequence
from math import gcd, lcm

from incal.algebra.terms import expand
from incal.ir.build import num
from incal.ir.nodes import SWITCHES, Add, Apply, Const, Expr, Frac, Int, Mul, Neg, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.solvers.laplace.common import (
    ONE,
    minus,
    product,
    quotient,
    root,
    rooted,
    split_constant,
    terms_of,
    tidy,
    total,
)
from incal.solvers.laplace.lowest_terms import has_pi, one_fraction
from incal.solvers.odes.common import shortest


def factors_of(e: Expr) -> tuple[Expr, ...]:
    if not isinstance(e, Mul):
        return (e,)
    return tuple(y for x in e.factors for y in factors_of(x))


def is_jump(e: Expr) -> bool:
    return isinstance(e, Apply) and e.fn in SWITCHES


def short_part(v: Expr, t: Sym) -> Expr:
    """One part of the answer; the step function stays next to the bracket."""
    if isinstance(v, Neg):
        return minus(short_part(v.arg, t))
    jumps = [x for x in factors_of(v) if is_jump(x)]
    if jumps:
        rest = product(*(x for x in factors_of(v) if x not in jumps))
        waves = any(isinstance(n, (Apply, Pow)) for _, n in rest.walk())
        return product(short_sum(rest, t) if waves else tidy(rest), *jumps)
    return short_sum(v, t)


def short_sum(v: Expr, t: Sym) -> Expr:
    """``\\frac{t}{2} - \\frac{1}{4}`` for ``\\frac{1}{4}(2t - 1)``"""
    if isinstance(v, Neg):
        return minus(short_sum(v.arg, t))
    top, below = (v.num, v.den) if isinstance(v, Frac) else (v, ONE)
    parts = factors_of(top)
    sums = [x for x in parts if isinstance(x, Add)]
    if len(sums) == 1 and (len(parts) > 1 or _has_inner(sums[0])):
        c = quotient(product(*(x for x in parts if x is not sums[0])), below)
        powers = any(isinstance(n, Pow) and not n.exp.free_of(t) for _, n in sums[0].walk())
        if not powers and any(_is_wave(n, t) for _, n in c.walk()):
            return _around_sum([x for x in parts if x is not sums[0]], sums[0], below, t)
        return total(*(rooted(tidy(product(c, x))) for x in sums[0].terms))
    return rooted(tidy(v))


def _is_wave(e: Expr, t: Sym) -> bool:
    """``\\sin 3t``, ``e^{2t}``, but not ``t^2``"""
    return not e.free_of(t) and (isinstance(e, Apply) or (isinstance(e, Pow) and e.exp != Int(2)))


def _around_sum(front: Sequence[Expr], inner: Add, below: Expr, t: Sym) -> Expr:
    """``\\frac{e^{-t}(4\\cos t + \\sin t)}{4}`` for ``e^{-t}(\\cos t + \\frac{\\sin t}{4})``"""
    front, inner_terms = _without_inner_fractions(list(front), inner.terms)
    parts = [y for x in inner_terms for y in terms_of(short_sum(x, t))]
    short = one_line(_like_terms(rooted(tidy(total(*parts))), t), t)
    sign = isinstance(short, Neg)
    short = short.arg if isinstance(short, Neg) else short
    short = _with_fronts(short, False)
    top, under = (short.num, short.den) if isinstance(short, Frac) else (short, ONE)
    out = rooted(tidy(quotient(product(*front), product(below, under))))
    front_top, under = (out.num, out.den) if isinstance(out, Frac) else (out, ONE)
    out = quotient(product(front_top, top), under)
    return minus(out) if sign else out


def _without_inner_fractions(
    front: list[Expr], terms: tuple[Expr, ...]
) -> tuple[list[Expr], tuple[Expr, ...]]:
    """``3(a\\sin at + b\\cos at)`` for ``3b(\\frac{a}{b}\\sin at + \\cos at)``"""
    for x in [*front]:
        if isinstance(x, (Sym, Const)) and any(x in factors_of(_apart(y)[2]) for y in terms):
            front.remove(x)
            terms = tuple(tidy(product(x, y)) for y in terms)
    return front, terms


def _has_inner(e: Add) -> bool:
    return any(isinstance(n, Frac) for x in e.terms for _, n in x.walk())


def _is_delayed(jumps: tuple[Expr, ...]) -> bool:
    return any(isinstance(x, Apply) and x.fn == "step" for x in jumps)


def whole_answer(v: Expr, t: Sym) -> Expr:
    """The whole answer, with one bracket for each step function."""
    groups: list[tuple[tuple[Expr, ...], list[Expr]]] = []
    for x in terms_of(total(*(short_part(y, t) for y in terms_of(v)))):
        sign = isinstance(x, Neg)
        y = x.arg if isinstance(x, Neg) else x
        jumps = tuple(z for z in factors_of(y) if is_jump(z))
        rest = product(*(z for z in factors_of(y) if z not in jumps))
        rest = minus(rest) if sign else rest
        for key, parts in groups:
            if key == jumps:
                parts.append(rest)
                break
        else:
            groups.append((jumps, [rest]))
    out: list[Expr] = []
    for jumps, parts in sorted(groups, key=lambda group: _is_delayed(group[0])):
        body = _over_time(_like_terms(_collected(total(*parts)), t), t)
        body = _with_fronts(one_line(body, t), bool(jumps))
        if not jumps:
            out.append(minus(body.arg) if isinstance(body, Neg) else body)
        elif body == ONE:
            out.append(product(*jumps))
        else:
            sign = isinstance(body, Neg)
            body = body.arg if isinstance(body, Neg) else body
            whole = product(*jumps) if body == ONE else product(body, *jumps)
            out.append(minus(whole) if sign else whole)
    return total(*out)


def _over_time(v: Expr, t: Sym) -> Expr:
    """``1 + \\frac{e^{-2t} - e^{-t}}{t}`` for ``1 + \\frac{e^{-2t}}{t} - \\frac{e^{-t}}{t}``"""
    groups: list[tuple[Expr, list[Expr]]] = []
    for x in terms_of(v):
        below = _apart(x)[2]
        for key, parts in groups:
            if key == below and not below.free_of(t):
                parts.append(x)
                break
        else:
            groups.append((below, [x]))
    if len(groups) == 1:
        return v
    return total(*(one_line(total(*xs), t) if len(xs) > 1 else xs[0] for _, xs in groups))


def time_last(e: Expr, t: Sym) -> Expr:
    """``\\omega\\zeta t`` for ``\\omega t\\zeta``"""
    children = e.children()
    if children:
        e = e.rebuild(tuple(time_last(c, t) for c in children))
    if isinstance(e, Mul):
        sums = [x for x in e.factors if isinstance(x, Add) and x.free_of(t)]
        first = next((i for i, x in enumerate(e.factors) if not x.free_of(t)), None)
        if first is not None and any(e.factors.index(x) > first for x in sums):
            numbers_first = [x for x in e.factors[:first] if x not in sums]
            return Mul((*numbers_first, *sums, *(x for x in e.factors[first:] if x not in sums)))
    if isinstance(e, Mul) and t in e.factors:
        at = e.factors.index(t)
        numbers = (i for i, x in enumerate(e.factors) if isinstance(x, (Sym, Root)))
        last = max((i for i in numbers if i == at or e.factors[i].free_of(t)), default=at)
        if last > at:
            rest = [x for i, x in enumerate(e.factors) if i != at]
            return Mul((*rest[:last], t, *rest[last:]))
    return e


def into_roots(e: Expr, is_positive: Callable[[Expr], bool]) -> Expr:
    """``\\frac{1}{\\sqrt{km}}`` for ``\\frac{1}{m}\\sqrt{\\frac{m}{k}}`` and ``m > 0``"""
    children = e.children()
    if children:
        e = e.rebuild(tuple(into_roots(c, is_positive) for c in children))
    if not isinstance(e, Frac):
        return e
    top, below = list(factors_of(e.num)), list(factors_of(e.den))
    for side, other in ((top, below), (below, top)):
        for i, r in enumerate(side):
            if not (isinstance(r, Root) and r.index == Int(2) and isinstance(r.radicand, Frac)):
                continue
            q = r.radicand
            # \\sqrt{a/m} \\cdot m = \\sqrt{am}, and \\sqrt{m/k}/m = 1/\\sqrt{km}
            for x in factors_of(q.den):
                if x in side and is_positive(x):
                    side.remove(x)
                    side[side.index(r)] = tidy(root(product(q, x, x)))
                    return quotient(product(*top), product(*below))
            for x in factors_of(q.num):
                if x in other and is_positive(x):
                    other.remove(x)
                    del side[i]
                    other.append(tidy(root(quotient(product(x, x), q))))
                    return quotient(product(*top), product(*below))
    return e


def _like_terms(v: Expr, t: Sym) -> Expr:
    """``(C_1 + C_2)e^{3t}`` for ``C_1e^{3t} + C_2e^{3t}``"""
    if not isinstance(v, Add):
        return v
    groups: list[tuple[Expr, list[Expr]]] = []
    for x in v.terms:
        c, g = split_constant(x, t)
        for known, parts in groups:
            if known == g:
                parts.append(c)
                break
        else:
            groups.append((g, [c]))
    if len(groups) == len(v.terms):
        return v
    out: list[Expr] = []
    for g, cs in groups:
        if len(cs) == 1:
            out += [x for x in v.terms if split_constant(x, t)[1] == g]
        else:
            short = one_fraction(total(*cs)) if any(map(has_pi, cs)) else None
            if short is None:
                out.append(product(one_line(tidy(total(*cs)), t), g))
            else:
                out.append(_in_fraction(short, g))
    return total(*out)


def _in_fraction(c: Expr, g: Expr) -> Expr:
    """``\\frac{2\\sin \\pi t}{\\pi^2+4}`` for ``\\frac{2}{\\pi^2+4}\\sin \\pi t``"""
    if isinstance(c, Neg):
        return minus(_in_fraction(c.arg, g))
    if isinstance(c, Frac):
        return quotient(g if c.num == ONE else product(c.num, g), c.den)
    return product(c, g)


def _with_fronts(v: Expr, inside: bool) -> Expr:
    """``E(1 - e^{-t})`` for ``E - Ee^{-t}``: a letter that all terms have stands in front, next
    to a step function (``inside``) a number, too."""
    if isinstance(v, Neg):
        return Neg(_with_fronts(v.arg, inside))
    if isinstance(v, Frac):
        return quotient(_with_fronts(v.num, inside), v.den)
    if not isinstance(v, Add):
        return v
    rows = [list(factors_of(x.arg if isinstance(x, Neg) else x)) for x in v.terms]
    front = [
        x
        for x in rows[0]
        if isinstance(x, (Sym, Int, Root)) and (inside or not isinstance(x, Int)) and x != ONE
        if all(x in row for row in rows[1:])
    ]
    if not front or any(isinstance(x, Frac) for x in v.terms):
        return v
    rest: list[Expr] = []
    for x, row in zip(v.terms, rows, strict=True):
        for y in front:
            row.remove(y)
        rest.append(minus(product(*row)) if isinstance(x, Neg) else product(*row))
    return product(*front, total(*rest))


def _collected(v: Expr) -> Expr:
    """Like terms together, when this is shorter."""
    if not isinstance(v, Add):
        return v
    try:
        other = tidy(expand(v))
    except ValueError:
        return v
    return shortest(v, other)


# -- fractions and signs ---------------------------------------------------------------
def _apart(x: Expr) -> tuple[Expr, int, Expr]:
    """``(top, n, rest)`` for ``\\frac{top}{n \\cdot rest}``"""
    if isinstance(x, Neg):
        top, n, rest = _apart(x.arg)
        return minus(top), n, rest
    if not isinstance(x, Frac):
        return x, 1, ONE
    n = 1
    others: list[Expr] = []
    for y in factors_of(x.den):
        if isinstance(y, Int) and y.value > 0:
            n *= y.value
        else:
            others.append(y)
    return x.num, n, product(*others)


def one_line(v: Expr, t: Sym) -> Expr:
    """``\\frac{1 - \\cos 2t}{4}`` for ``\\frac{1}{4} - \\frac{\\cos 2t}{4}``: only when the
    denominators are the same, but for numbers."""
    terms = terms_of(v)
    if len(terms) < 2:
        return _signed(v, t)
    parts = [_apart(x) for x in terms]
    first = parts[0][2]
    same: list[tuple[Expr, int]] = []
    for top, n, rest in parts:
        if rest == first:
            same.append((top, n))
        elif rest != ONE and tidy(expand(total(rest, first))) == Int(0):
            same.append((minus(top), n))
        else:
            return _signed(v, t)
    size = lcm(*(n for _, n in same))
    if (size == 1 and first == ONE) or size != max(n for _, n in same):
        return _signed(v, t)
    if first == ONE and any(n == 1 for _, n in same):
        return _signed(v, t)
    tops = [_times(size // n, top) for top, n in same]
    whole = _signed(total(*tops), t)
    sign = isinstance(whole, Neg)
    whole = whole.arg if isinstance(whole, Neg) else whole
    below = first if size == 1 else product(Int(size), first)
    front, turned = first_positive(first)
    if turned:
        sign, below = not sign, front if size == 1 else product(Int(size), front)
    out = quotient(whole, below)
    return minus(out) if sign else out


def _times(n: int, e: Expr) -> Expr:
    if n == 1:
        return e
    if isinstance(e, Add) and any(isinstance(x, (Apply, Pow)) for _, x in e.walk()):
        return total(*(_times(n, x) for x in e.terms))
    if isinstance(e, Add):
        front, turned = first_positive(e)
        return minus(product(Int(n), front)) if turned else product(Int(n), e)
    return tidy(product(Int(n), e))


def _signed(v: Expr, t: Sym) -> Expr:
    """No minus in front that can be avoided."""
    sign = isinstance(v, Neg)
    v = v.arg if isinstance(v, Neg) else v
    if isinstance(v, Frac) and isinstance(v.num, Add):
        top = _forward(_turned(v.num) if sign else v.num, t)
        if isinstance(top, Neg):
            return Neg(quotient(top.arg, v.den))
        return quotient(top, v.den)
    if isinstance(v, Add):
        v = _turned(v) if sign else v
        return _forward(v, t)
    return minus(v) if sign else v


def _turned(v: Add) -> Add:
    return Add(tuple(minus(x) for x in v.terms))


def _forward(v: Add, t: Sym) -> Expr:
    """``-(t - 2)`` for ``-t + 2``, ``2 - 2\\cos t`` for ``-2\\cos t + 2``"""
    if not isinstance(v.terms[0], Neg):
        return v
    if all(isinstance(x, Neg) for x in v.terms) or _is_polynomial(v, t):
        return Neg(_turned(v))
    at = next(i for i, x in enumerate(v.terms) if not isinstance(x, Neg))
    return Add((v.terms[at], *v.terms[:at], *v.terms[at + 1 :]))


def first_positive(e: Expr) -> tuple[Expr, bool]:
    """``a - b`` and a sign for ``-a + b``"""
    if isinstance(e, Neg):
        return e.arg, True
    if isinstance(e, Add) and isinstance(e.terms[0], Neg):
        return _turned(e), True
    return e, False


def _is_polynomial(v: Expr, t: Sym) -> bool:
    return not v.free_of(t) and not any(
        isinstance(n, Apply) or (isinstance(n, Pow) and not n.exp.free_of(t)) for _, n in v.walk()
    )


def short_surds(e: Expr) -> Expr:
    """``\\frac{\\sqrt 3}{5}`` for ``\\frac{3}{5\\sqrt 3}``"""
    children = e.children()
    if children:
        e = e.rebuild(tuple(short_surds(c) for c in children))
    if not isinstance(e, Frac):
        return e
    top, below = list(factors_of(e.num)), list(factors_of(e.den))
    for r in below:
        m = rational_value(r.radicand) if isinstance(r, Root) and r.index == Int(2) else None
        for i, k in enumerate(top):
            if m is not None and isinstance(k, Int) and m.denominator == 1 and k.value % m == 0:
                below.remove(r)
                top[i : i + 1] = [Int(k.value // int(m)), r]
                return tidy_front(quotient(product(*top), product(*below)))
    return e


def tidy_front(e: Expr) -> Expr:
    """Without a factor 1, and with numbers in lowest terms."""
    if not isinstance(e, Frac):
        return e
    top, below = list(factors_of(e.num)), list(factors_of(e.den))
    a = next((x for x in top if isinstance(x, Int)), None)
    b = next((x for x in below if isinstance(x, Int)), None)
    if a is not None and b is not None and gcd(a.value, b.value) > 1:
        n = gcd(a.value, b.value)
        top[top.index(a)], below[below.index(b)] = Int(a.value // n), Int(b.value // n)
    return quotient(product(*top), product(*below))


def surd_below(e: Expr) -> Expr:
    """``\\frac{1}{\\sqrt 2}`` for ``\\frac{\\sqrt 2}{2}``"""
    if isinstance(e, Neg):
        return minus(surd_below(e.arg))
    if isinstance(e, Frac) and isinstance(e.num, Root) and e.num.index == Int(2):
        m = rational_value(e.num.radicand)
        if m is not None and m == rational_value(e.den):
            return quotient(ONE, root(num(m)))
    return e


__all__ = [
    "factors_of",
    "first_positive",
    "into_roots",
    "is_jump",
    "one_line",
    "short_part",
    "short_sum",
    "short_surds",
    "surd_below",
    "time_last",
    "whole_answer",
]
