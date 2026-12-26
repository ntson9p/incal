r"""How a value is written: ``\frac{2a}{a^2+\omega^2}``, ``\frac{1}{2+i\omega}``,
``\frac{2\cos\frac{\pi\omega}{2}}{1-\omega^2}`` and not ``-\frac{\dots}{\omega^2-1}``."""

from __future__ import annotations

from fractions import Fraction
from math import gcd
from typing import Final

from incal.ir.build import num
from incal.ir.nodes import SWITCHES, Add, Apply, Expr, Frac, Int, Mul, Neg, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.solvers.fourier.common import (
    ONE,
    PI,
    TWO,
    E,
    I,
    depends,
    fold,
    has_i,
    minus,
    product,
    quotient,
    root,
    split_constant,
    tidy,
    total,
)
from incal.solvers.odes.common import factors_of, terms_of


def nice(e: Expr, y: Sym) -> Expr:
    """The value as an answer shows it: the same number, with its terms in order"""
    if isinstance(e, Pow) and e.base == E:
        return _power_apart(Pow(E, _exponent(e.exp, y)), y)
    if isinstance(e, Pow) and isinstance(e.base, Int) and isinstance(e.exp, Int):
        return tidy(num(Fraction(e.base.value) ** e.exp.value)) if abs(e.exp.value) < 10 else e
    children = e.children()
    if children and not (isinstance(e, Apply) and e.fn in SWITCHES):
        new = tuple(nice(c, y) for c in children)
        e = e if new == children else e.rebuild(new)
        if isinstance(e, Mul):
            e = product(*factors_of(e))
    if isinstance(e, Mul):
        e = one_power(e, y)
    if isinstance(e, Frac) and isinstance(e.num, Mul):
        e = Frac(one_power(e.num, y), e.den)
    if isinstance(e, Add):
        return in_order(e, y)
    if isinstance(e, (Frac, Mul)):
        e = lowest(e) if isinstance(e, Frac) else e
        e = _without_pi(e) if isinstance(e, Frac) else e
        e = number_before_signals(one_root(e), y)
    if isinstance(e, (Neg, Frac, Mul)):
        return signs(e)
    return e


# -- numbers in front --------------------------------------------------------------------------
def one_root(e: Expr) -> Expr:
    """``\\sqrt{2\\pi}`` for ``\\sqrt2\\sqrt\\pi``, ``\\sqrt{\\frac{2}{\\pi}}`` for
    ``\\frac{\\sqrt2}{\\sqrt\\pi}`` and ``\\frac{1}{2\\sqrt{3\\pi}}``"""
    above, below = (e.num, e.den) if isinstance(e, Frac) else (e, ONE)
    up, low = [*factors_of(above)], [*factors_of(below)]
    up, low = _roots_apart(up, low)
    if root(PI) not in (*up, *low):
        return e
    q, r = Fraction(1), Fraction(1)
    rest: tuple[list[Expr], list[Expr]] = ([], [])
    for side, sign, others in ((up, 1, rest[0]), (low, -1, rest[1])):
        for f in side:
            n = rational_value(f)
            inside = rational_value(f.radicand) if isinstance(f, Root) else None
            if n is not None:
                q *= n**sign
            elif inside is not None and isinstance(f, Root) and f.index == TWO and inside > 0:
                r *= inside**sign
            elif f != root(PI):
                others.append(f)
    if r == 1:
        return e
    for k in range(9, 1, -1):  # \\sqrt{\\frac{8}{\\pi}} = 2\\sqrt{\\frac{2}{\\pi}}
        while not r.numerator % k**2:
            q, r = q * k, r / k**2
        while not r.denominator % k**2:
            q, r = q / k, r * k**2
    return _with_root(q, r, root(PI) in up, rest)


def _roots_apart(up: list[Expr], low: list[Expr]) -> tuple[list[Expr], list[Expr]]:
    """``\\sqrt{8}`` above and ``\\sqrt\\pi`` below for ``\\sqrt{\\frac{8}{\\pi}}``"""
    out: tuple[list[Expr], list[Expr]] = ([], [])
    for side, i in ((up, 0), (low, 1)):
        for f in side:
            inside = f.radicand if isinstance(f, Root) and f.index == TWO else ONE
            top, below = (inside.num, inside.den) if isinstance(inside, Frac) else (inside, ONE)
            parts = [*((x, i) for x in factors_of(top)), *((x, 1 - i) for x in factors_of(below))]
            plain = all(x == PI or isinstance(x, Int) for x, _ in parts)
            if [x for x, _ in parts].count(PI) != 1 or len(parts) < 2 or not plain:
                out[i].append(f)
                continue
            for x, at in parts:
                if x != ONE:
                    out[at].append(root(x))
    return out


def _with_root(
    q: Fraction, r: Fraction, is_above: bool, rest: tuple[list[Expr], list[Expr]]
) -> Expr:
    """``q\\sqrt{r\\pi}`` or ``q\\sqrt{\\frac{r}{\\pi}}``, times the other factors"""
    up, low = rest
    if r == 2 and (2 * q).denominator < q.denominator:
        q, r = 2 * q, Fraction(1, 2)
    elif r == Fraction(1, 2) and (q / 2).denominator == q.denominator:
        q, r = q / 2, Fraction(2)
    top, below = Int(r.numerator), Int(r.denominator)
    if not is_above and r.numerator == 1:
        inner = root(product(*_unless_one(below), PI))
        return quotient(product(num(q.numerator), *up), product(num(q.denominator), *low, inner))
    whole = root(
        quotient(product(*_unless_one(top), PI), below)
        if is_above
        else quotient(top, product(*_unless_one(below), PI))
    )
    turn = [I] if I in up else []
    up = [f for f in up if f != I]
    if not low:
        front = quotient(product(num(q.numerator), *turn), num(q.denominator))
        return product(*_unless_one(front), whole, *up)
    others = quotient(product(*up), product(num(q.denominator), *low))
    return product(num(q.numerator), *turn, whole, others)


def _unless_one(e: Expr) -> list[Expr]:
    return [] if e == ONE else [e]


_SIGNALS: Final = ("impulse", "step", "sgn", "rect", "tri", "abs")


def number_before_signals(e: Expr, y: Sym) -> Expr:
    """``\\frac{i}{2}(\\delta(\\xi+1) - \\delta(\\xi-1))``: the fraction is a number"""
    if not isinstance(e, Frac) or depends(e.den, y):
        return e
    parts = factors_of(e.num)
    if not any(
        (isinstance(n, Apply) and n.fn in _SIGNALS)
        or (isinstance(n, Pow) and n.base == E and depends(n.exp, y))
        for _, n in e.num.walk()
    ):
        return e
    late = [f for f in parts if depends(f, y)]
    front = quotient(product(*(f for f in parts if f not in late)), e.den)
    return product(front, *late)


def lowest(e: Frac) -> Expr:
    """``\\frac{1}{1 + \\pi^2\\xi^2}`` for ``\\frac{4}{4 + 4\\pi^2\\xi^2}``"""
    up, low = [*factors_of(e.num)], [*factors_of(e.den)]
    i = next((i for i, f in enumerate(up) if isinstance(f, Int) and abs(f.value) > 1), None)
    if i is None:
        return e
    n = up[i]
    assert isinstance(n, Int)
    for j, f in enumerate(low):
        if not isinstance(f, Add):
            continue
        g = gcd(n.value, *(_whole(x) for x in f.terms))
        if g > 1:
            up[i] = Int(n.value // g)
            low[j] = Add(tuple(tidy(quotient(x, Int(g))) for x in f.terms), f.meta)
            return quotient(product(*up), product(*low))
    return e


def _without_pi(e: Frac) -> Expr:
    """``\\frac{1}{\\pi(1 + \\xi^2)}`` for ``\\frac{\\pi}{\\pi^2 + \\pi^2\\xi^2}``"""
    low = [*factors_of(e.den)]
    for j, f in enumerate(low):
        if not isinstance(f, Add):
            continue
        k = min(_times_pi(x) for x in f.terms)
        if k and PI in factors_of(e.num):
            taken = Pow(PI, Int(k)) if k > 1 else PI
            low[j] = Add(tuple(tidy(quotient(x, taken)) for x in f.terms), f.meta)
            return tidy(quotient(e.num, product(taken, *low)))
    return e


def _times_pi(e: Expr) -> int:
    """2 for ``\\pi^2\\xi^2``"""
    e = e.arg if isinstance(e, Neg) else e
    if isinstance(e, Frac):
        return 0
    powers = [f.exp for f in factors_of(e) if isinstance(f, Pow) and f.base == PI]
    whole = sum(p.value for p in powers if isinstance(p, Int) and p.value > 0)
    return whole + factors_of(e).count(PI)


def _whole(e: Expr) -> int:
    """The whole number in front of a term; 1 for ``\\frac{\\omega}{2}``"""
    e = e.arg if isinstance(e, Neg) else e
    if isinstance(e, Frac):
        return 1
    out = 1
    for f in factors_of(e):
        out *= abs(f.value) if isinstance(f, Int) else 1
    return out


# -- the order of terms --------------------------------------------------------------------
def in_order(e: Add, y: Sym) -> Expr:
    """``4 + \\omega^2``, ``5 - \\omega^2 + 2i\\omega``, ``1 - 2e^{-i\\omega} + e^{-2i\\omega}``"""
    terms = list(e.terms)
    degrees = [_degree(x, y) for x in terms]
    if None not in degrees and (has_i(e) or max(d or 0 for d in degrees) > 1):
        ranked = sorted(range(len(terms)), key=lambda i: (has_i(terms[i]), degrees[i] or 0, i))
        terms = [terms[i] for i in ranked]
    if is_negative(terms[0]) and not all(is_negative(x) for x in terms):
        real = [x for x in terms if not has_i(x) or None in degrees]
        others = [x for x in terms if x not in real]
        terms = [*sorted(real, key=is_negative), *others]
        if is_negative(terms[0]) and not is_negative(terms[-1]) and None in degrees:
            terms = sorted(terms, key=is_negative)
    return Add(tuple(terms), e.meta)


def _degree(e: Expr, y: Sym) -> int | None:
    """The power of ``y`` in a term; ``None`` for a term that is not a power"""
    out = 0
    for f in factors_of(e.arg if isinstance(e, Neg) else e):
        if not depends(f, y):
            continue
        base, exp = (f.base, rational_value(f.exp)) if isinstance(f, Pow) else (f, None)
        if base != y or (isinstance(f, Pow) and (exp is None or exp.denominator != 1)):
            return None
        out += int(exp) if exp is not None else 1
    return out


def is_negative(e: Expr) -> bool:
    q = rational_value(e)
    if q is not None:
        return q < 0
    if isinstance(e, Mul):
        return is_negative(e.factors[0])
    if isinstance(e, Frac):
        return is_negative(e.num)
    return isinstance(e, Neg)


def _exponent(u: Expr, y: Sym) -> Expr:
    r"""``-(1 + i\omega)`` for ``-1 - i\omega``, ``\omega - 2`` for ``-(2 - \omega)``,
    ``(2 + i)\omega`` for ``2\omega + i\omega``"""
    if not isinstance(u, (Add, Neg)):
        return u
    terms = [tidy(x) for x in _spread(u)]
    if len(terms) == 2 and has_i(u):
        real, turning = sorted(terms, key=has_i)
        (a, f), (b, g) = split_constant(real, y), split_constant(turning, y)
        if f == g == y and has_i(b):
            sign = -1 if is_negative(a) and is_negative(b) else 1
            a, b = (tidy(minus(x)) if sign < 0 else x for x in (a, b))
            out = product(total(a, b), y)
            return Neg(out) if sign < 0 else out
    if len(terms) < 2:
        return u
    negative = [is_negative(x) for x in terms]
    if all(negative):
        if has_i(u) or isinstance(u, Neg):
            return Neg(in_order(Add(tuple(minus(x) for x in terms)), y))
        return u
    if isinstance(u, Neg):
        return in_order(Add(tuple(sorted(terms, key=is_negative))), y)
    return u


def one_power(e: Mul, y: Sym) -> Expr:
    """``e^{-(1+i\\omega)}`` for ``e^{-1}e^{-i\\omega}``; ``e^{-2i\\omega}e^{-\\omega^2}`` stays."""
    powers = [f for f in e.factors if (isinstance(f, Pow) and f.base == E) or f == E]
    if len(powers) < 2 or not any(has_i(p) for p in powers):
        return e
    if any(depends(p, y) and not has_i(p) for p in powers):
        return e
    exponents = [p.exp if isinstance(p, Pow) else ONE for p in powers]
    flat = [y for x in exponents for y in _spread(x)]
    both = Pow(E, total(*flat))
    at = e.factors.index(powers[0])
    rest = [f for f in e.factors if f not in powers]
    return product(*rest[:at], both, *rest[at:])


def _spread(e: Expr) -> list[Expr]:
    if isinstance(e, Neg) and isinstance(e.arg, Add):
        return [minus(x) for x in e.arg.terms]
    return list(terms_of(e))


def _power_apart(e: Pow, y: Sym) -> Expr:
    """``e^{-2|\\omega|}e^{i\\omega}`` for ``e^{i\\omega - 2|\\omega|}``"""
    terms = _spread(e.exp)
    turning = [x for x in terms if has_i(x)]
    real = [x for x in terms if not has_i(x)]
    if not turning or not any(depends(x, y) for x in real):
        return e
    if not any(isinstance(n, (Apply, Pow)) for x in real for _, n in x.walk()):
        return e
    return product(Pow(E, total(*real)), Pow(E, total(*turning)))


# -- signs ---------------------------------------------------------------------------------------
def signs(e: Expr) -> Expr:
    """No minus in front when a difference can be turned round"""
    sign = 1
    while isinstance(e, Neg):
        sign, e = -sign, e.arg
    above, below = (e.num, e.den) if isinstance(e, Frac) else (e, ONE)
    up, low = [*factors_of(above)], [*factors_of(below)]
    for side in (up, low):
        for i, f in enumerate(side):
            turned, s = _upright(f)
            if s < 0:
                side[i], sign = turned, -sign
    if sign < 0:
        for side in (low, up):
            place = next((i for i, f in enumerate(side) if _can_turn(f)), None)
            if place is not None:
                side[place], sign = _turned(side[place]), 1
                break
    out = quotient(product(*up), product(*low))
    return minus(out) if sign < 0 else out


def _base(f: Expr) -> tuple[Add, int] | None:
    """The sum in ``f`` and its power, when that is odd"""
    if isinstance(f, Add):
        return f, 1
    if isinstance(f, Pow) and isinstance(f.base, Add) and isinstance(f.exp, Int):
        return (f.base, f.exp.value) if f.exp.value % 2 else None
    return None


def _upright(f: Expr) -> tuple[Expr, int]:
    """``1 + i\\omega`` and -1 for ``-1 - i\\omega``"""
    if isinstance(f, Int) and f.value < 0:
        return Int(-f.value), -1
    if isinstance(f, Neg):
        inner, s = _upright(f.arg)
        return inner, -s
    if isinstance(f, Pow) and isinstance(f.base, Add) and isinstance(f.exp, Int):
        turned, s = _upright(f.base)
        return (Pow(turned, f.exp), 1 if f.exp.value % 2 == 0 else -1) if s < 0 else (f, 1)
    if isinstance(f, Add):
        real = [x for x in f.terms if not has_i(x)]
        if has_i(f) and not any(isinstance(x, Pow) and x.base == E for _, x in f.walk()):
            down = bool(real) and all(is_negative(x) for x in real)
        else:
            down = all(is_negative(x) for x in f.terms)
        if down:
            return _negated(f), -1
    return f, 1


def _can_turn(f: Expr) -> bool:
    found = _base(f)
    if found is None:
        return False
    terms = found[0].terms
    if any(isinstance(x, Apply) and x.fn in SWITCHES for _, x in found[0].walk()):
        return False
    real = [x for x in terms if not has_i(x)]
    if len(real) < len(terms) and None in (_plain(x) for x in terms):
        return any(is_negative(x) for x in terms)
    return any(is_negative(x) for x in real) and len(real) == len(terms)


def _plain(x: Expr) -> bool | None:
    """``None`` for a term with ``e^{-i\\omega}``"""
    return None if any(isinstance(n, Pow) and n.base == E for _, n in x.walk()) else True


def _turned(f: Expr) -> Expr:
    if isinstance(f, Pow):
        assert isinstance(f.base, Add)
        return Pow(_negated(f.base), f.exp)
    assert isinstance(f, Add)
    return _negated(f)


def _negated(f: Add) -> Expr:
    terms = [minus(x) for x in f.terms]
    if (is_negative(terms[0]) and not has_i(f)) or is_negative(terms[0]):
        terms = sorted(terms, key=is_negative)
    return Add(tuple(terms), f.meta)


# -- the number in front -----------------------------------------------------------------------
def with_front(front: Expr, e: Expr) -> Expr:
    """``\\sqrt{\\frac{2}{\\pi}}\\,\\frac{1}{1+\\omega^2}`` for ``\\frac{1}{\\sqrt{2\\pi}}`` and
    ``\\frac{2}{1+\\omega^2}``"""
    if front == ONE:
        return e
    if isinstance(e, Neg):
        return minus(with_front(front, e.arg))
    if isinstance(e, Add):
        return total(*(with_front(front, x) for x in e.terms))
    half_turn = root(product(TWO, PI))
    if not (isinstance(front, Frac) and front.den == half_turn):
        return tidy(product(front, e))
    above, below = (e.num, e.den) if isinstance(e, Frac) else (e, ONE)
    top, low = [*factors_of(above)], [*factors_of(below)]
    number, unit = _taken(top)
    rest = quotient(product(*(x for x in top if x != ONE)), product(*low))
    parts = [unit] if rest == ONE else [unit, rest]
    if isinstance(unit, Frac) and rest != ONE:
        parts = [quotient(product(*(x for x in top if x != ONE)), product(unit.den, *low))]
    return product(*([number] if number != ONE else []), *parts)


def _taken(top: list[Expr]) -> tuple[Expr, Expr]:
    """The number and the root for ``\\frac{2\\pi\\cdot\\dots}{\\sqrt{2\\pi}}``; what is used is
    taken out of ``top``"""
    whole = root(product(TWO, PI))
    even = next((f for f in top if isinstance(f, Int) and f.value % 2 == 0), None)
    if whole in top:
        top.remove(whole)
        return ONE, ONE
    if PI in top:
        top.remove(PI)
        if even is None:
            return ONE, root(quotient(PI, TWO))
        top.remove(even)
        return num(even.value // 2), whole
    if even is None:
        return ONE, quotient(ONE, whole)
    top.remove(even)
    return num(even.value // 2), root(quotient(TWO, PI))


def settled(e: Expr, y: Sym) -> Expr:
    """A value that was put together from parts: tidied, and then in the usual order"""
    return nice(fold(tidy(fold(tidy(e)))), y)


__all__ = ["in_order", "is_negative", "nice", "settled", "signs", "with_front"]
