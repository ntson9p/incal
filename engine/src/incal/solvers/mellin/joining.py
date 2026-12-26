r"""Shorter sums and products: ``\frac{\pi(1-2^{s-1})}{\sin\pi s}`` for
``\frac{\pi}{\sin\pi s} - \frac{2^s\pi}{2\sin\pi s}`` and ``\frac{2(2^s-1)}{s(s+1)}`` for
``\frac{2(2^s-1)}{s} - \frac{2^{s+1}-2}{s+1}``.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Sequence
from fractions import Fraction
from math import gcd, lcm

from incal.ir.build import num
from incal.ir.nodes import Expr, Int, Neg, Pow, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters
from incal.present.text import to_text
from incal.solvers.laplace.fractions import multiplied, plus, times
from incal.solvers.mellin.common import (
    ONE,
    ZERO,
    E,
    Work,
    factors,
    less,
    minus,
    neat,
    product,
    quotient,
    tidy,
    total,
)
from incal.solvers.mellin.forms import Form, read_form
from incal.solvers.mellin.settled import line, ordered, shorter_gammas
from incal.solvers.odes.common import terms_of

type Powers = tuple[tuple[Expr, Expr], ...]
"""``b^{ks}``: ``b`` and ``k``"""


def joined(w: Work, v: Expr) -> Expr:
    terms = [shorter_gammas(powers_joined(w, t)) for t in terms_of(v)]
    if len(terms) == 1:
        return terms[0]
    whole = total(*terms)
    for way in (_common, _over_one):
        new = way(w, terms)
        if new is not None and _length(new) <= _length(whole):
            return new
    return whole


def _length(e: Expr) -> int:
    return len(to_text(ordered(tidy(e))))


# -- one product ----------------------------------------------------------------------------------
def powers_joined(w: Work, t: Expr) -> Expr:
    """``2^{s-1}`` for ``\\frac{(1/2)^{-s}}{2}``; a power with ``-s`` goes below the line."""
    out = Form()
    above: list[Expr] = []
    below: list[Expr] = []
    found = False
    for e, under in factors(t):
        n = -1 if under else 1
        if w.s not in free_letters(e):
            out.number(e, Fraction(n))
            continue
        rate = line(e.exp, w.s) if isinstance(e, Pow) and w.s not in free_letters(e.base) else None
        if rate is None or not isinstance(e, Pow) or e.base == E:
            (below if under else above).append(e)
            continue
        found = True
        out.raised(e.base, rate[0], n)
        q = rational_value(rate[1])
        if q is not None:
            out.number(e.base, q * n)
        elif rate[1] != ZERO:
            out.number(Pow(e.base, rate[1]), Fraction(n))
    if not found:
        return t
    powers = [_power(w.s, b, k, m) for b, k, m in _bases(out)]
    front = quotient(out.constant(), ONE)
    tops, unders = _sides(front)
    return quotient(
        product(*tops, *(p for p, under in powers if not under), *above),
        product(*unders, *(p for p, under in powers if under), *below),
    )


def _sides(c: Expr) -> tuple[list[Expr], list[Expr]]:
    items = factors(c)
    return [e for e, under in items if not under], [e for e, under in items if under]


def _bases(form: Form) -> list[tuple[Expr, Expr, Fraction]]:
    """``b``, ``k`` and ``m`` for ``b^{ks+m}``, with ``b^m`` taken out of the constant"""
    groups: dict[Expr, list[Expr]] = {}
    for b, k in form.scale.items():
        groups.setdefault(k, []).append(b)
    out: list[tuple[Expr, Expr, Fraction]] = []
    for k, bases in groups.items():
        rates = {form.numbers.get(b, Fraction(0)) for b in bases}
        m = rates.pop() if len(rates) == 1 else Fraction(0)
        n = rational_value(k)
        if m.denominator != 1 and (n is None or n.denominator != m.denominator):
            m = Fraction(0)
        for b in bases:
            if m:
                form.number(b, -m)
        out.append((neat(product(*bases)), k, m))
    return out


def _power(s: Sym, b: Expr, k: Expr, m: Fraction) -> tuple[Expr, bool]:
    q = rational_value(k)
    under = isinstance(k, Neg) if q is None else q < 0
    k = neat(minus(k)) if under else k
    m = -m if under else m
    n = rational_value(k)
    if m == 0 and n is not None and n.denominator == 1 and n > 1:
        b, k = neat(Pow(b, k)), ONE
    n = rational_value(k)
    if n is not None and m and n.denominator == m.denominator != 1:  # 2^{\frac{s-1}{2}}
        inside = total(product(num(n.numerator), s), num(m * n.denominator))
        return Pow(b, quotient(tidy(inside), Int(n.denominator))), under
    return Pow(b, tidy(total(product(k, s), num(m)))), under


# -- sums ------------------------------------------------------------------------------------------
def _common(w: Work, terms: Sequence[Expr]) -> Expr | None:
    """The factors that all terms have, in front"""
    split = [factors(t) for t in terms]
    shared = Counter(x for x in split[0] if w.s in free_letters(x[0]))
    for items in split[1:]:
        shared &= Counter(items)
    if not shared:
        return None
    rest: list[Expr] = []
    for items in split:
        left = Counter(shared)
        kept = []
        for x in items:
            if left[x] > 0:
                left[x] -= 1
            else:
                kept.append(x)
        rest.append(
            quotient(product(*(e for e, b in kept if not b)), product(*(e for e, b in kept if b)))
        )
    # \pi - 2^{s-1}\pi = \pi(1 - 2^{s-1})
    numbers = [Counter(x for x in factors(r) if w.s not in free_letters(x[0])) for r in rest]
    same = numbers[0]
    for n in numbers[1:]:
        same &= n
    order = [x for x in split[0] if x in shared or x in same]
    if same:
        out = []
        for r in rest:
            left = Counter(same)
            kept = []
            for x in factors(r):
                if left[x] > 0:
                    left[x] -= 1
                else:
                    kept.append(x)
            out.append(
                quotient(
                    product(*(e for e, b in kept if not b)), product(*(e for e, b in kept if b))
                )
            )
        rest = out
    inside = tidy(total(*rest))
    if inside == ZERO:
        return ZERO
    front = [e for e, under in order if not under and w.s not in free_letters(e)]
    waves = [e for e, under in order if not under and w.s in free_letters(e)]
    return quotient(product(*front, inside, *waves), product(*(e for e, under in order if under)))


def _over_one(w: Work, terms: Sequence[Expr]) -> Expr | None:
    """Terms with lines ``s - r`` below, over their common denominator"""
    forms = [read_form(w, t) for t in terms]
    ready = [f for f in forms if f is not None]
    if len(ready) < len(terms) or any(
        f.gammas or f.others or f.square != ZERO or f.constant() == ZERO for f in ready
    ):
        return None
    below: dict[Expr, int] = {}
    for f in ready:
        for r, n in f.lines.items():
            below[r] = max(below.get(r, 0), -n)
    top: dict[Powers, list[Expr]] = {}
    for f in ready:
        p: list[Expr] = [f.constant()]
        for r in dict.fromkeys([*below, *f.lines]):
            for _ in range(below.get(r, 0) + f.lines.get(r, 0)):
                p = multiplied(p, [neat(minus(r)), ONE])
        key = tuple(sorted(f.scale.items(), key=lambda x: to_text(x[0])))
        top[key] = _added(top.get(key, []), p)
    top = {k: p for k, p in top.items() if any(c != ZERO for c in p)}
    if not top:
        return ZERO
    for r in list(below):
        while below[r] and all(_value(p, r) == ZERO for p in top.values()):
            top = {k: _divided(p, r) for k, p in top.items()}
            below[r] -= 1
    return _written(w, top, below)


def _added(a: list[Expr], b: list[Expr]) -> list[Expr]:
    n = max(len(a), len(b))
    a, b = [*a, *[ZERO] * (n - len(a))], [*b, *[ZERO] * (n - len(b))]
    return [plus(x, y) for x, y in zip(a, b, strict=True)]


def _value(p: Sequence[Expr], r: Expr) -> Expr:
    out: Expr = ZERO
    for c in reversed(p):
        out = plus(times(out, r), c)
    return out


def _divided(p: Sequence[Expr], r: Expr) -> list[Expr]:
    """``p`` over ``s - r``"""
    out: list[Expr] = []
    carry: Expr = ZERO
    for c in reversed(p):
        carry = plus(times(carry, r), c)
        out.append(carry)
    return out[:-1][::-1]


def _written(w: Work, top: dict[Powers, list[Expr]], below: dict[Expr, int]) -> Expr:
    numbers = [q for p in top.values() for c in p if (q := rational_value(c)) is not None and q]
    front = Fraction(1)
    if len(numbers) == sum(c != ZERO for p in top.values() for c in p):
        front = Fraction(
            gcd(*(q.numerator for q in numbers)), lcm(*(q.denominator for q in numbers))
        )
    rows: list[Expr] = []
    for key, p in top.items():
        parts = [
            product(times(c, num(1 / front)), ONE if i == 0 else Pow(w.s, Int(i)))
            for i, c in enumerate(p)
            if c != ZERO
        ]
        parts = [tidy(x) for x in reversed(parts)]
        powers = product(*(Pow(b, tidy(product(k, w.s))) for b, k in key))
        rows.append(tidy(product(total(*parts), powers)))
    rows.sort(key=lambda e: isinstance(e, Neg))
    roots = [(r, n) for r, n in below.items() if n]
    if all(rational_value(r) is not None for r, _ in roots):
        roots.sort(key=lambda x: -(rational_value(x[0]) or Fraction(0)))
    lines = [Pow(less(w.s, r), Int(n)) if n > 1 else less(w.s, r) for r, n in roots]
    lines.sort(key=lambda e: e != w.s)
    if all(isinstance(r, Neg) for r in rows):
        rows, front = [minus(r) for r in rows], -front
    return quotient(product(num(front), total(*rows)), product(*(tidy(x) for x in lines)))


__all__ = ["joined", "powers_joined"]
