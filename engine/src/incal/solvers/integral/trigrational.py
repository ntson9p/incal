"""Rational functions of the sine and cosine (docs/06 §2.6).

``int.trig_rational`` reads an integrand built from the six trigonometric
functions of whole multiples of one angle ``u`` as a rational function of
``s = \\sin u`` and ``c = \\cos u``, and simplifies it with ``c^2 = 1 - s^2``:

1. multiple angles become functions of ``u``: ``\\sin 2u = 2\\sin u\\cos u``,
   ``\\cos 2u = \\cos^2 u - \\sin^2 u``, and so on;
2. a denominator ``C + cE`` is multiplied by its conjugate ``C - cE``, which
   leaves a polynomial in ``s``; factors ``1 ± s`` are completed to
   ``1 - s^2 = c^2`` the same way (``(1 + \\sin u)(1 - \\sin u) = \\cos^2 u``);
3. common factors cancel, and the quotient splits into terms
   ``a\\sin^i u\\cos^j u`` (``i``, ``j`` whole numbers, maybe negative) by
   partial fractions over ``s`` and ``1 - s^2 = c^2``.

Every step is an identity of rational functions, so the result equals the
integrand wherever both are defined (the verifier checks it at sample
points). The method applies only when the integrand needs it — a multiple
angle, a sum in a denominator, a sum over a trigonometric denominator, or a
product of powers that the other trigonometric methods do not take — and
only when the result is a short sum of such terms.
"""

from __future__ import annotations

import math
from collections.abc import Iterator
from fractions import Fraction

from incal.algebra import poly
from incal.algebra.poly import Poly
from incal.algebra.terms import read_sum
from incal.core.steps import Derivation, Param
from incal.ir.build import add, mul, num
from incal.ir.nodes import Add, Apply, Eq, Expr, Frac, Int, Integral, Mul, Neg, Pow, Sym
from incal.ir.normal import canonical_key
from incal.solvers.integral.common import (
    TIDY,
    bracketed,
    depends,
    linear_parts,
    power,
    rational,
    tidy,
)
from incal.solvers.integral.rewrite import rewritten
from incal.solvers.integral.search import Method, Search

TRIG = ("sin", "cos", "tan", "cot", "sec", "csc")
MAX_MULTIPLE = 6
"""The largest multiple ``k`` of the angle in ``\\sin ku``, ``\\cos ku``."""
MAX_DEGREE = 24
"""Polynomials of higher degree in ``\\sin u`` are not attempted."""
MAX_TERMS = 6
"""Results with more terms are not offered."""
COST = 0.8
TAN_SEC_COST = 0.5
DOUBLE_ANGLE_COST = 0.8

Elem = tuple[Poly, Poly]
"""``A(s) + c·B(s)``, the remainder of a polynomial in ``s`` and ``c`` on
division by ``s^2 + c^2 - 1``."""
Rat = tuple[Elem, Elem]
"""A quotient of two elements."""

_ONE: Poly = (Fraction(1),)
_S: Poly = (Fraction(0), Fraction(1))
_Q: Poly = (Fraction(1), Fraction(0), Fraction(-1))
"""``1 - s^2``, that is ``c^2``."""
_MINUS_S: Poly = (Fraction(1), Fraction(-1))
"""``1 - s``."""
_PLUS_S: Poly = (Fraction(1), Fraction(1))
"""``1 + s``."""


# -- the ring Q(s)[c] / (s^2 + c^2 - 1) ----------------------------------------------------
def _emul(a: Elem, b: Elem) -> Elem:
    (a1, b1), (a2, b2) = a, b
    return (
        poly.add(poly.mul(a1, a2), poly.mul(_Q, poly.mul(b1, b2))),
        poly.add(poly.mul(a1, b2), poly.mul(a2, b1)),
    )


def _eadd(a: Elem, b: Elem) -> Elem:
    return poly.add(a[0], b[0]), poly.add(a[1], b[1])


def _escale(a: Elem, k: Fraction) -> Elem:
    return poly.scale(a[0], k), poly.scale(a[1], k)


def _const(v: Fraction) -> Rat:
    return (poly.trim([v]), ()), (_ONE, ())


def _radd(a: Rat, b: Rat) -> Rat:
    (n1, d1), (n2, d2) = a, b
    return _eadd(_emul(n1, d2), _emul(n2, d1)), _emul(d1, d2)


def _rmul(a: Rat, b: Rat) -> Rat:
    return _emul(a[0], b[0]), _emul(a[1], b[1])


def _rinv(a: Rat) -> Rat | None:
    n, d = a
    if not n[0] and not n[1]:
        return None
    return d, n


def _rpow(a: Rat, n: int) -> Rat | None:
    if n < 0:
        inv = _rinv(a)
        if inv is None:
            return None
        a, n = inv, -n
    out = _const(Fraction(1))
    for _ in range(n):
        out = _rmul(out, a)
    return out


def _too_big(a: Rat) -> bool:
    return any(poly.degree(p) > MAX_DEGREE for e in a for p in e)


def _angle(k: int) -> tuple[Elem, Elem]:
    """``\\cos ku`` and ``\\sin ku`` as elements."""
    c: Elem = ((), _ONE)
    s: Elem = (_S, ())
    cos_k, sin_k = c, s
    for _ in range(abs(k) - 1):
        cos_k, sin_k = (
            _eadd(_emul(cos_k, c), _escale(_emul(sin_k, s), Fraction(-1))),
            _eadd(_emul(sin_k, c), _emul(cos_k, s)),
        )
    if k < 0:
        sin_k = _escale(sin_k, Fraction(-1))
    return cos_k, sin_k


# -- reading the integrand -------------------------------------------------------------------
class _Reader:
    def __init__(self, x: Sym, multiples: dict[str, int]) -> None:
        self.x = x
        self.multiples = multiples

    def read(self, e: Expr) -> Rat | None:
        x = self.x
        if not depends(e, x):
            v = rational(e)
            return None if v is None else _const(v)
        out: Rat | None
        if isinstance(e, Apply):
            out = self._function(e)
        elif isinstance(e, Add):
            out = self._fold(e.terms, add=True)
        elif isinstance(e, Mul):
            out = self._fold(e.factors, add=False)
        elif isinstance(e, Neg):
            inner = self.read(e.arg)
            out = None if inner is None else _rmul(_const(Fraction(-1)), inner)
        elif isinstance(e, Frac):
            top, bottom = self.read(e.num), self.read(e.den)
            inv = None if bottom is None else _rinv(bottom)
            out = None if top is None or inv is None else _rmul(top, inv)
        elif isinstance(e, Pow):
            n = rational(e.exp)
            base = self.read(e.base) if n is not None and n.denominator == 1 else None
            out = None if base is None or n is None else _rpow(base, int(n))
        else:
            return None
        return None if out is None or _too_big(out) else out

    def _fold(self, parts: tuple[Expr, ...], *, add: bool) -> Rat | None:
        acc = _const(Fraction(0 if add else 1))
        for p in parts:
            r = self.read(p)
            if r is None:
                return None
            acc = _radd(acc, r) if add else _rmul(acc, r)
        return acc

    def _function(self, e: Apply) -> Rat | None:
        if e.fn not in TRIG or len(e.args) != 1:
            return None
        k = self.multiples.get(canonical_key(e.args[0]))
        if k is None:
            return None
        cos_k, sin_k = _angle(k)
        one: Elem = (_ONE, ())
        return {
            "sin": (sin_k, one),
            "cos": (cos_k, one),
            "tan": (sin_k, cos_k),
            "cot": (cos_k, sin_k),
            "sec": (one, cos_k),
            "csc": (one, sin_k),
        }[e.fn]


def _arguments(e: Expr, x: Sym, out: dict[str, Expr]) -> bool:
    """Collect the arguments of the trigonometric functions in ``e``; false if
    ``x`` appears anywhere else."""
    if isinstance(e, Apply) and e.fn in TRIG and len(e.args) == 1 and depends(e, x):
        out.setdefault(canonical_key(e.args[0]), e.args[0])
        return True
    if e == x:
        return False
    if isinstance(e, Apply) and depends(e, x):
        return False
    return all(_arguments(k, x, out) for k in e.children())


def base_angle(f: Expr, x: Sym) -> tuple[Expr, dict[str, int]] | None:
    """The angle ``u`` and each argument's multiple ``k`` (argument ``ku``)."""
    args: dict[str, Expr] = {}
    if not _arguments(f, x, args) or not args:
        return None
    if len(args) == 1:
        ((key, arg),) = args.items()
        return (arg, {key: 1}) if linear_parts(arg, x) is not None else None
    slopes: dict[str, Fraction] = {}
    for key, arg in args.items():
        parts = linear_parts(arg, x)
        if parts is None:
            return None
        a, b = rational(parts[0]), rational(parts[1])
        if a is None or a == 0 or b != 0:
            return None
        slopes[key] = a
    top = math.gcd(*(abs(a.numerator) for a in slopes.values()))
    bottom = math.lcm(*(a.denominator for a in slopes.values()))
    g = Fraction(top, bottom)
    multiples = {key: int(a / g) for key, a in slopes.items()}
    if any(abs(k) > MAX_MULTIPLE for k in multiples.values()):
        return None
    u = x if g == 1 else tidy(mul(num(g), x))
    return u, multiples


# -- partial fractions over s and 1 - s^2 ----------------------------------------------------
Terms = dict[tuple[int, int], Fraction]
"""``Σ a·s^i c^j`` as ``{(i, j): a}``."""


def _series_inverse(d: Poly, k: int) -> Poly:
    """``v`` with ``d·v ≡ 1`` modulo ``s^k`` (``d(0) ≠ 0``)."""
    v: list[Fraction] = []
    for n in range(k):
        acc = Fraction(1) if n == 0 else Fraction(0)
        for j in range(1, n + 1):
            if j < len(d):
                acc -= d[j] * v[n - j]
        v.append(acc / d[0])
    return poly.trim(v)


def _strip(r: Poly, f: Poly) -> tuple[Poly, int]:
    """``r = f^n·rest``: the rest and ``n``."""
    n = 0
    while poly.degree(r) > 0:
        quo, rem = poly.divide(r, f)
        if rem:
            break
        r, n = quo, n + 1
    return r, n


def _put(out: Terms, key: tuple[int, int], v: Fraction) -> None:
    if v:
        out[key] = out.get(key, Fraction(0)) + v
        if not out[key]:
            del out[key]


def _laurent(p: Poly, r: Poly) -> Terms | None:
    """``p / r`` as terms ``a s^i c^{2j}``, or ``None`` when ``r`` has a factor
    other than ``s``, ``1 - s`` and ``1 + s``."""
    out: Terms = {}
    if not p:
        return out
    g = poly.gcd(p, r)
    p, r = poly.divide(p, g)[0], poly.divide(r, g)[0]
    k = next(i for i, v in enumerate(r) if v)
    r = poly.trim(r[k:])
    r, minus = _strip(r, _MINUS_S)
    r, plus = _strip(r, _PLUS_S)
    if poly.degree(r) != 0:
        return None
    m = max(minus, plus)
    complete = poly.mul(poly.power(_MINUS_S, m - minus), poly.power(_PLUS_S, m - plus))
    p = poly.scale(poly.mul(p, complete), 1 / r[0])
    qm = poly.power(_Q, m)
    b = p
    if k:
        a = poly.trim(list(poly.mul(p, _series_inverse(qm, k))[:k]))
        rest = poly.sub(p, poly.mul(a, qm))
        b = poly.trim(list(rest[k:]))
        for i, v in enumerate(a):
            _put(out, (i - k, 0), v)
    high, low = poly.divide(b, qm)
    for i, v in enumerate(high):
        _put(out, (i, 0), v)
    j = 0
    while low:
        low, part = poly.divide(low, _Q)
        for i, v in enumerate(part):
            _put(out, (i, 2 * (j - m)), v)
        j += 1
    return out


def _decompose(f: Rat) -> Terms | None:
    (n, (c, e)) = f
    r = poly.sub(poly.mul(c, c), poly.mul(_Q, poly.mul(e, e)))
    if not r:
        return None
    p, q = _emul(n, (c, poly.scale(e, Fraction(-1))))
    even, odd = _laurent(p, r), _laurent(q, r)
    if even is None or odd is None:
        return None
    for (i, j), v in odd.items():
        _put(even, (i, j + 1), v)
    return even


# -- writing the result ----------------------------------------------------------------------
def _factor(name: str, u: Expr, n: int) -> Expr:
    f = Apply(name, (u,))
    return f if n == 1 else power(f, Int(n))


def _monomial(i: int, j: int, u: Expr) -> Expr:
    top = [_factor(name, u, n) for name, n in (("sin", i), ("cos", j)) if n > 0]
    bottom = [_factor(name, u, -n) for name, n in (("sin", i), ("cos", j)) if n < 0]
    t: Expr = mul(*top) if top else Int(1)
    return Frac(t, mul(*bottom)) if bottom else t


def _term(v: Fraction, i: int, j: int, u: Expr) -> Expr:
    """``v \\sin^i u \\cos^j u`` as a fraction: ``\\frac{2\\cos u}{3\\sin^2 u}``."""
    top = [_factor(name, u, n) for name, n in (("sin", i), ("cos", j)) if n > 0]
    bottom = [_factor(name, u, -n) for name, n in (("sin", i), ("cos", j)) if n < 0]
    size = abs(v)
    if size.numerator != 1:
        top.insert(0, num(Fraction(size.numerator)))
    if size.denominator != 1:
        bottom.insert(0, num(Fraction(size.denominator)))
    t: Expr = mul(*top) if top else Int(1)
    m = Frac(t, mul(*bottom)) if bottom else t
    return Neg(m) if v < 0 else m


def render(terms: Terms, u: Expr) -> Expr:
    """``Σ a \\sin^i u \\cos^j u`` in the order of ``(i, j)``."""
    if not terms:
        return Int(0)
    return add(*(_term(v, i, j, u) for (i, j), v in sorted(terms.items())))


# -- when the method is wanted ---------------------------------------------------------------
_EXPONENTS = {
    "sin": (1, 0),
    "cos": (0, 1),
    "tan": (1, -1),
    "cot": (-1, 1),
    "sec": (0, -1),
    "csc": (-1, 0),
}


def _sum_below(e: Expr, x: Sym) -> bool:
    """A sum in a denominator, or a sum over a trigonometric denominator."""
    for _, n in e.walk():
        if isinstance(n, Frac) and depends(n.den, x):
            if any(isinstance(m, Add) and depends(m, x) for _, m in n.den.walk()):
                return True
            if isinstance(n.num, Add) and depends(n.num, x):
                return True
        if isinstance(n, Pow) and isinstance(n.base, Add) and depends(n.base, x):
            k = rational(n.exp)
            if k is not None and k < 0:
                return True
    return False


def _awkward_product(f: Expr) -> bool:
    """``\\sin^i u\\cos^j u`` with negative powers of both, or a negative
    power of one and a power of at least 2 of the other."""
    terms = read_sum(f, TIDY)
    if len(terms) != 1:
        return False
    i = j = 0
    for base, exp in terms[0].factors:
        if not (isinstance(base, Apply) and base.fn in _EXPONENTS):
            return False
        if not (isinstance(exp, Fraction) and exp.denominator == 1):
            return False
        di, dj = _EXPONENTS[base.fn]
        i, j = i + di * int(exp), j + dj * int(exp)
    return (i < 0 and j < 0) or (i < 0 and j >= 2) or (j < 0 and i >= 2)


def _wanted(f: Expr, x: Sym, multiples: dict[str, int]) -> bool:
    if any(k != 1 for k in multiples.values()):
        return True
    return _sum_below(f, x) or _awkward_product(f)


# -- the method ------------------------------------------------------------------------------
Angles = dict[str, int]


def _angles(f: Expr, x: Sym) -> list[tuple[Expr, Angles]]:
    """The angles to try: the natural one, and for a single argument ``2ax``
    also ``ax`` (so that ``1 + \\cos 2x = 2\\cos^2 x``)."""
    angle = base_angle(f, x)
    if angle is None:
        return []
    out = [angle]
    u, multiples = angle
    if len(multiples) == 1:
        parts = linear_parts(u, x)
        a = None if parts is None else rational(parts[0])
        if parts is not None and a is not None and rational(parts[1]) == 0 and a.numerator == 2:
            half = x if a == 2 else tidy(mul(num(a / 2), x))
            out.append((half, {key: 2 for key in multiples}))
    return out


def trig_rational(f: Expr, x: Sym) -> list[tuple[Expr, Expr, Angles]]:
    """``f`` as short sums ``Σ a \\sin^i u \\cos^j u``, one for each angle ``u``
    that works: the sum, ``u`` and the multiples."""
    out: list[tuple[Expr, Expr, Angles]] = []
    for u, multiples in _angles(f, x):
        if not _wanted(f, x, multiples):
            continue
        read = _Reader(x, multiples).read(f)
        terms = None if read is None else _decompose(read)
        if terms is not None and len(terms) <= MAX_TERMS:
            out.append((render(terms, u), u, multiples))
    return out


def _double(fn: str, u: Expr, form: str) -> Expr:
    """``\\sin 2u`` or ``\\cos 2u`` in terms of ``u``."""
    s, c = Apply("sin", (u,)), Apply("cos", (u,))
    if fn == "sin":
        return mul(Int(2), s, c)
    if form == "cos":
        return add(mul(Int(2), power(c, Int(2))), Neg(Int(1)))
    if form == "sin":
        return add(Int(1), Neg(mul(Int(2), power(s, Int(2)))))
    return add(power(c, Int(2)), Neg(power(s, Int(2))))


def _doubled(e: Expr, multiples: Angles) -> bool:
    """``e`` is ``\\sin 2u`` or ``\\cos 2u``."""
    return (
        isinstance(e, Apply)
        and e.fn in ("sin", "cos")
        and len(e.args) == 1
        and multiples.get(canonical_key(e.args[0])) == 2
    )


def _identity(f: Expr, u: Expr, multiples: Angles) -> Eq:
    """The identity to quote: a double angle when there is one, else the
    Pythagorean identity."""
    for _, n in f.walk():
        if _doubled(n, multiples):
            assert isinstance(n, Apply)
            return Eq(n, _double(n.fn, u, _cos_form(f, multiples)))
    s, c = Apply("sin", (u,)), Apply("cos", (u,))
    return Eq(add(power(s, Int(2)), power(c, Int(2))), Int(1))


def _cos_form(f: Expr, multiples: Angles) -> str:
    """Which form of ``\\cos 2u`` suits ``f``: ``cos`` when the other factors
    hold only cosines (``2\\cos^2 u - 1``), ``sin`` when only sines, else
    ``both``."""
    names = {
        n.fn
        for _, n in f.walk()
        if isinstance(n, Apply) and n.args and multiples.get(canonical_key(n.args[0])) == 1
    }
    if names and names <= {"cos", "sec"}:
        return "cos"
    if names and names <= {"sin", "csc"}:
        return "sin"
    return "both"


def expand_double_angles(f: Expr, x: Sym) -> tuple[Expr, Eq] | None:
    """``f`` with ``\\sin 2u`` and ``\\cos 2u`` written in terms of ``u`` when
    ``f`` also holds functions of ``u``; the result and one identity used."""
    angles = base_angle(f, x)
    if angles is None:
        return None
    u, multiples = angles
    if 1 not in multiples.values() or 2 not in multiples.values():
        return None
    form = _cos_form(f, multiples)
    first: list[Eq] = []

    def walk(e: Expr) -> Expr:
        if _doubled(e, multiples):
            assert isinstance(e, Apply)
            new = _double(e.fn, u, form)
            first.append(Eq(e, new))
            return bracketed(new)
        kids = e.children()
        if not kids:
            return e
        out = tuple(walk(k) for k in kids)
        return e if out == kids else e.rebuild(out)

    g = walk(f)
    return (g, first[0]) if first else None


def _tan_sec(f: Expr, x: Sym) -> Expr | None:
    """``\\frac{\\sin^i u}{\\cos^{i+k} u} = \\tan^i u\\sec^k u`` (and the cotangent
    and cosecant twin), ready for ``t = \\tan u`` or the secant methods."""
    terms = read_sum(f, TIDY)
    if len(terms) != 1:
        return None
    t = terms[0]
    powers: dict[str, int] = {}
    u: Expr | None = None
    for base, exp in t.factors:
        if not (isinstance(base, Apply) and base.fn in ("sin", "cos") and len(base.args) == 1):
            return None
        if not (isinstance(exp, Fraction) and exp.denominator == 1):
            return None
        if u is not None and canonical_key(base.args[0]) != canonical_key(u):
            return None
        u = base.args[0]
        powers[base.fn] = int(exp)
    if u is None or linear_parts(u, x) is None:
        return None
    i, j = powers.get("sin", 0), powers.get("cos", 0)
    if i >= 2 and j < 0 and i + j <= 0:
        pair = (("tan", i), ("sec", -(i + j)))
    elif j >= 2 and i < 0 and i + j <= 0:
        pair = (("cot", j), ("csc", -(i + j)))
    else:
        return None
    factors = [_factor(name, u, n) for name, n in pair if n > 0]
    return tidy(mul(num(t.coef), *factors)) if t.coef != 1 else mul(*factors)


def _trig_rational(node: Integral, search: Search) -> Iterator[Derivation]:
    x, f = node.var, node.expr
    same = canonical_key(tidy(f))
    for g, u, multiples in trig_rational(f, x):
        if canonical_key(tidy(g)) == same:
            continue
        params: dict[str, Param] = {"identity": _identity(f, u, multiples)}
        d = rewritten(node, g, "int.trig_rational", "int-trig-rational", params, search, COST)
        if d is not None:
            yield d
    g2 = _tan_sec(f, x)
    if g2 is not None:
        d = rewritten(node, g2, "int.trig_tan_sec", "int-trig-tan-sec", {}, search, TAN_SEC_COST)
        if d is not None:
            yield d
    expanded = expand_double_angles(f, x)
    if expanded is not None:
        g3, identity = expanded
        d = rewritten(
            node,
            g3,
            "int.double_angle",
            "int-double-angle-expand",
            {"identity": identity},
            search,
            DOUBLE_ANGLE_COST,
        )
        if d is not None:
            yield d


METHODS = [Method("int.trig_rational", min(COST, TAN_SEC_COST, DOUBLE_ANGLE_COST), _trig_rational)]
