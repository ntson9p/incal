r"""How sequences are written: ``3 \cdot 2^{n-1} - n``, ``\frac{a^n - b^n}{a - b}``."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from math import gcd, lcm
from typing import Final

from incal.algebra.terms import expand
from incal.ir.build import num
from incal.ir.nodes import Add, Apply, Expr, Frac, Int, Neg, Pow, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.laplace.common import whole
from incal.solvers.laplace.forward import has_unknown
from incal.solvers.laplace.fractions import Coefficients, gone, plus, polynomial, times, written
from incal.solvers.odes.common import evaluated, factors_of, neat, terms_of
from incal.solvers.z.common import (
    ONE,
    PI,
    ZERO,
    E,
    Work,
    depends,
    minus,
    product,
    quotient,
    root,
    split_constant,
    tidy,
    total,
)
from incal.solvers.z.table import line, parts_of
from incal.verify.transform_terms import Reader

MAX_POWERS: Final = 6


def power_of(a: Expr, n: Expr) -> Expr:
    """``a^n``: ``e^{-2n}`` for ``a = e^{-2}``, ``5^{n/2}`` for ``\\sqrt 5``"""
    if a == ONE or n == ZERO:
        return ONE
    if n == ONE:
        return a
    if isinstance(a, Pow) and a.base == E:
        return Pow(E, tidy(product(a.exp, n)))
    square = tidy(Pow(a, Int(2)))
    if rational_value(square) is not None and rational_value(a) is None and a == root(square):
        return Pow(square, quotient(n, Int(2)))
    return Pow(a, n)


def angle_at(b: Expr, n: Expr) -> Expr:
    """``\\frac{n\\pi}{3}`` for ``\\frac{\\pi}{3}``, ``bn``"""
    turns = rational_value(neat(quotient(b, PI)))
    if turns is None:
        return tidy(product(b, n)) if not isinstance(b, (Apply, Add)) else product(n, b)
    top = product(num(Fraction(turns.numerator)), n, PI)
    return quotient(top, Int(turns.denominator))


def angles(w: Work, e: Expr) -> Expr:
    """``\\sin\\frac{(n-1)\\pi}{2}`` in every wave"""
    children = e.children()
    new = tuple(angles(w, c) for c in children)
    e = e if new == children else e.rebuild(new)
    if not (isinstance(e, Apply) and e.fn in ("sin", "cos") and depends(e, w.t)):
        return e
    found = line(w, e.args[0])
    if found is None or found[0] == ZERO:
        return e
    speed, ahead = found
    if ahead != ZERO:
        k = whole(neat(quotient(ahead, speed)))
        if k is None:
            return e
        return Apply(e.fn, (angle_at(speed, total(w.t, Int(k))),))
    return Apply(e.fn, (angle_at(speed, w.t),))


def is_step(e: Expr) -> bool:
    return isinstance(e, Apply) and e.fn == "step"


# -- groups ------------------------------------------------------------------------------------
@dataclass
class Group:
    """``(p_0 + p_1n + \\dots)\\,a^n\\,g[n]``"""

    base: Expr
    rest: Expr
    p: Coefficients
    shown: list[Expr] = field(default_factory=list)
    """The polynomials as they were written"""


def short(w: Work, e: Expr) -> Expr:
    """The sequence in its shortest form: one step function for all parts that begin at the
    same place"""
    if has_unknown(e):
        return angles(w, tidy(e))
    n = w.t
    groups: list[tuple[Expr | None, list[Expr]]] = []
    for x in terms_of(tidy(e)):
        for y in _spread(x, n):
            jump = next((g for g in factors_of(_above(y)) if is_step(g)), None)
            rest = y if jump is None else _without(y, jump)
            for j, inner in groups:
                if j == jump:
                    inner.append(rest)
                    break
            else:
                groups.append((jump, [rest]))
    out: list[Expr] = []
    for jump, inner in _without_steps(w, groups):
        body = sequence(w, inner)
        if body == ZERO:
            continue
        if jump is None:
            out.append(body)
        elif isinstance(body, Neg):
            out.append(minus(product(body.arg, jump)))
        else:
            out.append(product(body, jump))
    return angles(w, total(*_turned(out)))


def same_elements(w: Work, e: Expr) -> Expr:
    """``n^2x[n]`` for ``n(n+1)x[n] - nx[n]``"""
    order: list[Expr] = []
    groups: dict[Expr, list[Expr]] = {}
    for i, t in enumerate(terms_of(e)):
        plain = t.arg if isinstance(t, Neg) else t
        own = [x for x in factors_of(plain) if isinstance(x, Apply) and not x.is_known]
        key: Expr = own[0] if len(own) == 1 and not isinstance(plain, Frac) else Int(i)
        if key not in groups:
            order.append(key)
            groups[key] = []
        groups[key].append(t)
    if all(len(ts) == 1 for ts in groups.values()):
        return e
    out: list[Expr] = []
    for key in order:
        ts = groups[key]
        if len(ts) == 1:
            out += ts
            continue
        fronts = [tidy(quotient(t, key)) for t in ts]
        out.append(product(neat(total(*(expand(x) for x in fronts))), key))
    return total(*out)


def _without_steps(
    w: Work, groups: list[tuple[Expr | None, list[Expr]]]
) -> list[tuple[Expr | None, list[Expr]]]:
    """``2^n - 1`` for ``(2^n - 1)u[n-1]``: the step only removes values that are 0. The
    one-sided transform has no places ``n < 0``."""
    if w.two_sided:
        return groups
    plain: list[Expr] = []
    kept: list[tuple[Expr | None, list[Expr]]] = []
    first = len(groups)
    for i, (jump, inner) in enumerate(groups):
        if jump is None:
            plain, first = [*inner, *plain], min(first, i)
        elif _begins_with_zeros(w, jump, inner):
            plain, first = [*plain, *inner], min(first, i)
        else:
            kept.append((jump, inner))
    if plain:
        kept.insert(min(first, len(kept)), (None, plain))
    return kept


def _begins_with_zeros(w: Work, jump: Expr, inner: Sequence[Expr]) -> bool:
    assert isinstance(jump, Apply)
    late = neat(total(w.t, minus(jump.args[0])))
    if not isinstance(late, Int) or not 0 < late.value <= MAX_POWERS:
        return False
    if any(isinstance(x, Apply) and x.fn == "impulse" for e in inner for _, x in e.walk()):
        return False
    body = total(*inner)
    # \frac{3^n - 2^n}{n} has no value at 0
    if any(isinstance(x, Frac) and depends(x.den, w.t) for _, x in body.walk()):
        return False
    values = (substitute(body, {w.t: Int(k)}) for k in range(late.value))
    return all(neat(evaluated(v)) == ZERO for v in values)


def _above(e: Expr) -> Expr:
    if isinstance(e, Neg):
        return _above(e.arg)
    return e.num if isinstance(e, Frac) else e


def _without(e: Expr, jump: Expr) -> Expr:
    if isinstance(e, Neg):
        return minus(_without(e.arg, jump))
    if isinstance(e, Frac):
        return quotient(_without(e.num, jump), e.den)
    rest = list(factors_of(e))
    rest.remove(jump)
    return product(*rest)


def _spread(e: Expr, n: Sym) -> list[Expr]:
    """``3(2^n - 1)u[n-1]`` as two terms"""
    if any(isinstance(x, Add) and depends(x, n) for x in factors_of(_above(e))):
        c, g = split_constant(e, n)
        brackets = [x for x in factors_of(_above(g)) if isinstance(x, Add)]
        if len(brackets) == 1 and not isinstance(g, Frac):
            rest = [x for x in factors_of(g) if x is not brackets[0]]
            if all(is_step(x) for x in rest):
                return [tidy(product(c, x, *rest)) for x in brackets[0].terms]
    return [e]


def sequence(w: Work, terms: Sequence[Expr]) -> Expr:
    """The sum of these terms"""
    n = w.t
    groups: list[Group] = []
    for x in terms:
        g = _read(w, x)
        for h in groups:
            if h.base == g.base and h.rest == g.rest:
                size = max(len(h.p), len(g.p))
                h.p = [
                    plus(h.p[k] if k < len(h.p) else ZERO, g.p[k] if k < len(g.p) else ZERO)
                    for k in range(size)
                ]
                h.shown += g.shown
                break
        else:
            groups.append(g)
    groups = [g for g in groups if any(not gone(c) for c in g.p)]
    out = [_written(g, n) for g in _in_order(w, groups)]
    return _over_one(_turned([x for x in out if x != ZERO]), n)


def _read(w: Work, e: Expr) -> Group:
    n = w.t
    if isinstance(e, Neg):
        g = _read(w, e.arg)
        return Group(g.base, g.rest, [neat(minus(c)) for c in g.p], [minus(x) for x in g.shown])
    x = parts_of(w, e)
    lines = [y for y in x.others if polynomial(y, n, Reader(n, ())) is not None]
    others = [y for y in x.others if y not in lines]
    p: Coefficients = [ZERO] * x.p + [x.c]
    for y in lines:
        q = polynomial(y, n, Reader(n, ())) or []
        new: Coefficients = [ZERO] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                new[i + j] = plus(new[i + j], times(a, b))
        p = new
    shown = product(*[n] * min(x.p, 1), *lines) if x.p <= 1 else product(Pow(n, Int(x.p)), *lines)
    rest = quotient(product(*others, *x.waves, *x.spikes), product(*x.below))
    return Group(x.base, rest, p, [product(x.c, shown)])


def _in_order(w: Work, groups: list[Group]) -> list[Group]:
    """The part that grows fastest first, impulses last"""
    late = [g for g in groups if _has_impulse(g.rest)]
    rest = [g for g in groups if g not in late]
    bases = [rational_value(g.base) for g in rest]
    if all(b is not None for b in bases):
        order = sorted(range(len(rest)), key=lambda i: -abs(Fraction(bases[i] or 0)))
        rest = [rest[i] for i in order]
    del w
    return [*rest, *late]


def _has_impulse(e: Expr) -> bool:
    return any(isinstance(x, Apply) and x.fn == "impulse" for _, x in e.walk())


def _turned(terms: list[Expr]) -> list[Expr]:
    """``2^n - 1`` for ``-1 + 2^n``"""
    if len(terms) > 1 and _is_negative(terms[0]):
        first = next((x for x in terms if not _is_negative(x)), None)
        if first is not None:
            return [first, *(x for x in terms if x is not first)]
    return terms


def _is_negative(e: Expr) -> bool:
    if isinstance(e, Neg):
        return True
    return isinstance(e, Int) and e.value < 0


def _written(g: Group, n: Sym) -> Expr:
    values = [rational_value(c) for c in g.p]
    numbers = [v for v in values if v is not None]
    terms = [k for k, c in enumerate(g.p) if not gone(c)]
    if len(numbers) < len(values):
        body = written(g.p, n) if len(terms) > 1 else product(*[n] * terms[0]) or ONE
        if len(terms) == 1:
            body = ONE if terms[0] == 0 else n if terms[0] == 1 else Pow(n, Int(terms[0]))
            front, k = _own_powers(g.p[terms[0]], g.base)
            high = power_of(g.base, tidy(total(n, Int(k))))
            return _with_front(front, product(body, high, g.rest))
        return product(body, power_of(g.base, n), g.rest)
    unit = Fraction(
        gcd(*(abs(v.numerator) for v in numbers if v)), lcm(*(v.denominator for v in numbers))
    )
    sign = numbers[-1] < 0
    body = written([num(v / unit * (-1 if sign else 1)) for v in numbers], n)
    if len(g.shown) == 1 and len(terms) > 1:  # n(n-1) stays
        c, inner = split_constant(g.shown[0], n)
        q = rational_value(c)
        if q is not None and not isinstance(inner, Add):
            unit, sign, body = abs(q), q < 0, inner
    out = _with_power(unit, body, g.base, g.rest, n)
    return minus(out) if sign else out


def _own_powers(c: Expr, a: Expr) -> tuple[Expr, int]:
    """``\\frac{1}{1-a}`` and 1 for ``\\frac{a}{1-a}``: the rest belongs to ``a^{n+1}``"""
    if a == ONE or not isinstance(a, (Sym, Pow, Frac, Add)):
        return c, 0
    k = 0
    for up in (True, False):
        while abs(k) < MAX_POWERS:
            other = neat(quotient(c, a) if up else product(c, a))
            if _size(other) >= _size(c):
                break
            c, k = other, k + (1 if up else -1)
    return c, k


def _size(e: Expr) -> int:
    return sum(x != ONE for _, x in e.walk())


def _with_power(c: Fraction, body: Expr, a: Expr, rest: Expr, n: Sym) -> Expr:
    """``c\\,p(n)a^ng[n]``; ``2^{n-1}`` for ``\\frac12 2^n``"""
    if isinstance(rest, Frac) and rest.num == ONE:
        top = _with_power(c, body, a, ONE, n)
        if not isinstance(top, Frac):
            return quotient(top, rest.den)
    base = rational_value(a)
    if base is None or abs(base) == 1:
        inner = product(body, power_of(a, n), rest)
        if c == 1:
            return inner
        if inner == ONE:
            return num(c)
        if a == ONE and rest == ONE:
            return quotient(product(Int(c.numerator), body), Int(c.denominator))
        return product(num(c), inner)
    q, k = _apart(c, base)
    front = num(q)
    return product(front, body, Pow(a, tidy(total(n, Int(k)))), rest)


def _apart(c: Fraction, a: Fraction) -> tuple[Fraction, int]:
    """``q`` and ``k`` with ``c = \\pm q a^k``; the sign belongs to ``(-2)^{n-1}``"""
    if a < 0:
        # (-2)^{n-1} would hide a sign: only the factor itself is shown
        return c, 0
    best = (c, 0) if c.denominator == 1 else None
    for k in sorted(range(-12, 13), key=abs):
        q = c / a**k
        if q == 1:
            return q, k
        if best is None and q.denominator == 1:
            best = (q, k)
    return best or (c, 0)


def _with_front(c: Expr, g: Expr) -> Expr:
    if g == ONE:
        return c
    if isinstance(c, Neg):
        return minus(_with_front(c.arg, g))
    if isinstance(c, Frac) and c.num == ONE:
        return quotient(g, c.den)
    return product(c, g)


def _over_one(terms: list[Expr], n: Sym) -> Expr:
    """``\\frac{a^n - b^n}{a-b}`` for ``\\frac{1}{a-b}a^n + \\frac{1}{b-a}b^n``, and
    ``\\frac{3^n - 2^n}{n}``"""
    if len(terms) < 2:
        return total(*terms)
    apart = [_fraction(x) for x in terms]
    first = apart[0][1]
    if first == ONE or not free_letters(first):
        return total(*terms)
    tops: list[Expr] = []
    for top, below in apart:
        if below == first:
            tops.append(top)
        elif neat(total(below, first)) == ZERO:
            tops.append(minus(top))
        else:
            return total(*terms)
    del n
    above = total(*_turned(tops))
    return quotient(above, first)


def _fraction(e: Expr) -> tuple[Expr, Expr]:
    """The numerator and the denominator, with the sign above"""
    if isinstance(e, Neg):
        a, b = _fraction(e.arg)
        return minus(a), b
    if isinstance(e, Frac):
        return e.num, e.den
    above: list[Expr] = []
    below: list[Expr] = []
    for x in factors_of(e):
        if isinstance(x, Frac):
            above.append(x.num)
            below.append(x.den)
        else:
            above.append(x)
    return product(*above), product(*below)


__all__ = ["angle_at", "angles", "is_step", "power_of", "same_elements", "sequence", "short"]
