"""Exponentials with several bases (docs/06 §2.1).

``int.exp_combine`` reads an integrand built from exponentials ``a^{px+q}``
(numeric ``a > 0``, rational ``p`` and whole ``q``) and numbers, with only
products of exponentials under a fraction bar, as a sum ``Σ c·b^x``: each
product of exponentials becomes one, by ``a^x b^x = (ab)^x`` and
``\\frac{a^x}{b^x} = (\\frac{a}{b})^x``, and like terms are collected
(``\\frac{2^x + 3^x}{6^x} = 3^{-x} + 2^{-x}``).

``int.exp_cancel`` takes a quotient with a sum below when every exponential
is a whole power of one of them, ``t = b^x``, reads it as a rational function
of ``t`` and cancels the common factor
(``\\frac{4^x - 1}{2^x - 1} = \\frac{t^2 - 1}{t - 1} = 2^x + 1``).

``int.exp_clear`` multiplies a quotient with a sum of exponentials below by
the power of ``t`` that clears the negative powers
(``\\frac{1}{e^x + e^{-x}} = \\frac{e^x}{e^{2x} + 1}``), so that ``u = e^x``
finishes. All are identities wherever the integrand is defined.
"""

from __future__ import annotations

import math
from collections.abc import Iterator
from fractions import Fraction

from incal.algebra import poly
from incal.algebra.poly import Poly
from incal.algebra.values import prime_exponents
from incal.core.steps import Derivation
from incal.ir.build import E, add, mul, num
from incal.ir.nodes import Add, Apply, Expr, Frac, Integral, Mul, Neg, Pow, Sym
from incal.ir.normal import canonical_key
from incal.solvers.integral.common import depends, linear_parts, rational, tidy
from incal.solvers.integral.rewrite import rewritten
from incal.solvers.integral.search import Method, Search

COST = 0.5
MAX_TERMS = 8
MAX_DEGREE = 12

Vector = tuple[tuple[int, Fraction], ...]
"""``b^x`` as the exponents of ``b``: ``((p, e_p), …)`` over the primes, in
increasing order, with ``0`` standing for ``e``."""
Terms = dict[Vector, Fraction]
"""``Σ c·b^x`` as ``{b: c}``."""


def _vector(base: Expr, slope: Fraction) -> Vector | None:
    """The exponents of ``base^{slope}``."""
    if base == E:
        return ((0, slope),)
    v = rational(base)
    if v is None or v <= 0:
        return None
    primes = prime_exponents(v)
    if primes is None:
        return None
    return tuple((p, slope * e) for p, e in primes.items())


def _vadd(a: Vector, b: Vector, k: Fraction = Fraction(1)) -> Vector:
    out = dict(a)
    for p, e in b:
        out[p] = out.get(p, Fraction(0)) + k * e
    return tuple((p, out[p]) for p in sorted(out) if out[p])


def _atom(e: Expr, x: Sym) -> tuple[Fraction, Vector] | None:
    """``a^{px+q}`` as ``(a^q, exponents of a^p)``."""
    if isinstance(e, Apply) and e.fn == "exp" and len(e.args) == 1:
        e = Pow(E, e.args[0])
    if not (isinstance(e, Pow) and depends(e.exp, x) and not depends(e.base, x)):
        return None
    parts = linear_parts(e.exp, x)
    if parts is None:
        return None
    p, q = rational(parts[0]), rational(parts[1])
    if p is None or q is None or q.denominator != 1:
        return None
    if e.base == E:
        return (Fraction(1), ((0, p),)) if q == 0 else None
    a = rational(e.base)
    v = _vector(e.base, p)
    if a is None or v is None:
        return None
    return a ** int(q), v


# -- products of exponentials ----------------------------------------------------------------
def _put(out: Terms, key: Vector, v: Fraction) -> None:
    if v:
        out[key] = out.get(key, Fraction(0)) + v
        if not out[key]:
            del out[key]


def _times(a: Terms, b: Terms) -> Terms:
    out: Terms = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            _put(out, _vadd(ka, kb), va * vb)
    return out


def _read(e: Expr, x: Sym) -> Terms | None:
    """``e`` as ``Σ c·b^x``, or ``None``."""
    if not depends(e, x):
        v = rational(e)
        return None if v is None else ({(): v} if v else {})
    atom = _atom(e, x)
    if atom is not None:
        return {atom[1]: atom[0]}
    out: Terms | None
    if isinstance(e, Add):
        out = {}
        for t in e.terms:
            r = _read(t, x)
            if r is None:
                return None
            for k, v in r.items():
                _put(out, k, v)
    elif isinstance(e, Neg):
        r = _read(e.arg, x)
        out = None if r is None else {k: -v for k, v in r.items()}
    elif isinstance(e, Mul):
        out = {(): Fraction(1)}
        for f in e.factors:
            r = _read(f, x)
            if r is None:
                return None
            out = _times(out, r)
    elif isinstance(e, Frac):
        top, bottom = _read(e.num, x), _read(e.den, x)
        if top is None or bottom is None or len(bottom) != 1:
            return None
        ((k, v),) = bottom.items()
        out = _times(top, {_vadd((), k, Fraction(-1)): 1 / v})
    elif isinstance(e, Pow):
        n, base = rational(e.exp), _read(e.base, x)
        if n is None or n.denominator != 1 or base is None:
            return None
        if n < 0 and len(base) != 1:
            return None
        if n < 0:
            ((k, v),) = base.items()
            base, n = {_vadd((), k, Fraction(-1)): 1 / v}, -n
        out = {(): Fraction(1)}
        for _ in range(int(n)):
            out = _times(out, base)
    else:
        return None
    return None if out is None or len(out) > MAX_TERMS else out


def _exponential(v: Vector, x: Sym) -> Expr | None:
    """``b^x`` with a whole base where possible: ``6^x``, ``3^{-x}`` (not
    ``(\\frac{1}{3})^x``), ``e^{2x}``, ``\\left(\\frac{2}{3}\\right)^x``,
    ``2^{\\frac{x}{2}}``."""
    if not v:
        return None
    if v[0][0] == 0:
        if len(v) != 1:
            return None
        k = v[0][1]
        return Pow(E, x if k == 1 else tidy(mul(num(k), x)))
    d = math.lcm(*(e.denominator for _, e in v))
    value = Fraction(1)
    for p, e in v:
        value *= Fraction(p) ** int(e * d)
    slope = Fraction(1, d)
    if value < 1 and value.numerator == 1:
        value, slope = 1 / value, -slope
    exponent: Expr = x if slope == 1 else tidy(mul(num(slope), x))
    return Pow(num(value), exponent)


def _render(terms: Terms, x: Sym) -> Expr | None:
    parts: list[Expr] = []
    for key in sorted(terms, key=lambda k: (-len(k), k)):
        c = terms[key]
        if not key:
            parts.append(num(c))
            continue
        b = _exponential(key, x)
        if b is None:
            return None
        size = abs(c)
        t: Expr = b
        if size.denominator != 1:
            top = b if size.numerator == 1 else mul(num(Fraction(size.numerator)), b)
            t = Frac(top, num(Fraction(size.denominator)))
        elif size != 1:
            t = mul(num(size), b)
        parts.append(Neg(t) if c < 0 else t)
    if not parts:
        return None
    return add(*parts)


def _count(e: Expr, x: Sym) -> int:
    return sum(1 for _, n in e.walk() if _atom(n, x) is not None)


def combined(f: Expr, x: Sym) -> Expr | None:
    """``f`` as ``Σ c·b^x`` with one exponential per term, when that has
    fewer exponentials than ``f``."""
    terms = _read(f, x)
    if terms is None or not any(terms):
        return None
    if len([k for k in terms if k]) >= _count(f, x):
        return None
    return _render(terms, x)


# -- quotients in one exponential --------------------------------------------------------------
def _generator(f: Expr, x: Sym) -> tuple[Vector, dict[str, tuple[Fraction, int]]] | None:
    """``t = b^x`` with every exponential of ``f`` a whole power ``c·t^n``:
    ``t`` and, for each exponential, ``(c, n)``."""
    atoms: dict[str, tuple[Fraction, Vector]] = {}
    for _, n in f.walk():
        a = _atom(n, x)
        if a is not None:
            atoms.setdefault(canonical_key(n), a)
    if not atoms:
        return None
    ref = next(iter(atoms.values()))[1]
    p0, e0 = ref[0]
    ratios: dict[str, Fraction] = {}
    for key, (_c, v) in atoms.items():
        d = dict(v)
        r = d.get(p0, Fraction(0)) / e0
        if set(d) != {p for p, _ in ref} or any(d[p] != r * e for p, e in ref):
            return None
        ratios[key] = r
    den = math.lcm(*(r.denominator for r in ratios.values()))
    top = math.gcd(*(int(r * den) for r in ratios.values()))
    unit = Fraction(top, den)
    t = tuple((p, e * unit) for p, e in ref)
    powers = {k: (atoms[k][0], int(r / unit)) for k, r in ratios.items()}
    if any(abs(n) > MAX_DEGREE for _c, n in powers.values()):
        return None  # e^{1000x} and e^x: a polynomial of degree 1000 in t
    return t, powers


Rat = tuple[Poly, Poly, int]
"""``\\frac{N(t)}{D(t)} t^k``."""


def _rat(e: Expr, x: Sym, powers: dict[str, tuple[Fraction, int]]) -> Rat | None:
    one: Poly = (Fraction(1),)
    if not depends(e, x):
        v = rational(e)
        return None if v is None else (poly.trim([v]), one, 0)
    found = powers.get(canonical_key(e))
    if found is not None:
        c, n = found
        return (c,), one, n
    if isinstance(e, Add):
        acc: Rat = ((), one, 0)
        for t in e.terms:
            r = _rat(t, x, powers)
            if r is None:
                return None
            acc = _radd(acc, r)
        return acc
    if isinstance(e, Neg):
        r = _rat(e.arg, x, powers)
        return None if r is None else (poly.scale(r[0], Fraction(-1)), r[1], r[2])
    if isinstance(e, Mul):
        acc = (one, one, 0)
        for t in e.factors:
            r = _rat(t, x, powers)
            if r is None:
                return None
            acc = (poly.mul(acc[0], r[0]), poly.mul(acc[1], r[1]), acc[2] + r[2])
        return acc
    if isinstance(e, Frac):
        a, b = _rat(e.num, x, powers), _rat(e.den, x, powers)
        if a is None or b is None or not b[0]:
            return None
        return poly.mul(a[0], b[1]), poly.mul(a[1], b[0]), a[2] - b[2]
    if isinstance(e, Pow):
        m, base = rational(e.exp), _rat(e.base, x, powers)
        if m is None or m.denominator != 1 or base is None or abs(m) > MAX_DEGREE:
            return None
        top, bottom, k = base
        if m < 0:
            if not top:
                return None
            top, bottom, k, m = bottom, top, -k, -m
        return poly.power(top, int(m)), poly.power(bottom, int(m)), k * int(m)
    return None


def _radd(a: Rat, b: Rat) -> Rat:
    (n1, d1, k1), (n2, d2, k2) = a, b
    k = min(k1, k2)
    s1, s2 = _shift(n1, k1 - k), _shift(n2, k2 - k)
    return poly.add(poly.mul(s1, d2), poly.mul(s2, d1)), poly.mul(d1, d2), k


def _shift(p: Poly, k: int) -> Poly:
    return poly.trim([Fraction(0)] * k + list(p)) if p else p


def cancelled(f: Expr, x: Sym) -> Expr | None:
    """``f`` as ``Σ c·t^n`` when it is a quotient with a sum below whose
    common factor cancels."""
    if not any(isinstance(n, Frac) and isinstance(n.den, Add) for _, n in f.walk()):
        return None
    gen = _generator(f, x)
    if gen is None:
        return None
    t, powers = gen
    r = _rat(f, x, powers)
    if r is None:
        return None
    top, bottom, k = r
    if not top or any(poly.degree(p) > MAX_DEGREE for p in (top, bottom)):
        return None
    g = poly.gcd(top, bottom)
    top, bottom = poly.divide(top, g)[0], poly.divide(bottom, g)[0]
    shift = next(i for i, v in enumerate(bottom) if v)
    if poly.degree(bottom) != shift:
        return None  # a sum is left below
    terms: Terms = {}
    lead = bottom[shift]
    for i, c in enumerate(top):
        power = i - shift + k
        _put(terms, tuple((p, e * power) for p, e in t) if power else (), c / lead)
    return _render(terms, x) if terms else None


# -- clearing negative powers ---------------------------------------------------------------
def cleared(f: Expr, x: Sym) -> tuple[Expr, Expr] | None:
    """``\\frac{N}{D}`` with ``D`` a sum of exponentials, some of them
    negative powers of ``t = b^x``, multiplied above and below by the power
    ``t^s`` that leaves only whole powers in ``D``
    (``\\frac{1}{e^x + e^{-x}} = \\frac{e^x}{e^{2x} + 1}``): the new
    integrand and ``t^s``."""
    if not isinstance(f, Frac) or not isinstance(f.den, Add):
        return None
    gen = _generator(f, x)
    top, bottom = _read(f.num, x), _read(f.den, x)
    if gen is None or top is None or bottom is None or len(bottom) < 2:
        return None
    t = gen[0]
    p0, e0 = t[0]

    def power(v: Vector) -> Fraction | None:
        r = dict(v).get(p0, Fraction(0)) / e0
        return r if _vadd(v, t, -r) == () else None

    powers = [power(v) for v in bottom]
    if any(r is None for r in powers):
        return None
    low = min(r for r in powers if r is not None)
    if low >= 0 or low.denominator != 1:
        return None
    shift = tuple((p, -low * e) for p, e in t)
    above = _render({_vadd(k, shift): c for k, c in top.items()}, x)
    below = _render({_vadd(k, shift): c for k, c in bottom.items()}, x)
    factor = _exponential(shift, x)
    if above is None or below is None or factor is None:
        return None
    return Frac(above, below), factor


def _clear(node: Integral, search: Search) -> Iterator[Derivation]:
    found = cleared(node.expr, node.var)
    if found is None:
        return
    g, factor = found
    d = rewritten(node, g, "int.exp_clear", "int-exp-clear", {"factor": factor}, search, COST)
    if d is not None:
        yield d


# -- the methods -----------------------------------------------------------------------------
def _offer(node: Integral, g: Expr | None, rule: str, search: Search) -> Iterator[Derivation]:
    if g is None or canonical_key(tidy(g)) == canonical_key(tidy(node.expr)):
        return
    d = rewritten(node, g, rule, rule.replace("int.", "int-").replace("_", "-"), {}, search, COST)
    if d is not None:
        yield d


def _exponentials(node: Integral, search: Search) -> Iterator[Derivation]:
    x, f = node.var, node.expr
    yield from _offer(node, combined(f, x), "int.exp_combine", search)
    yield from _offer(node, cancelled(f, x), "int.exp_cancel", search)


METHODS = [
    Method("int.exp_combine", COST, _exponentials),
    Method("int.exp_clear", COST, _clear),
]
