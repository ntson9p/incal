"""Rational functions of the sine and cosine, or of the hyperbolic sine and
cosine (docs/06 §2.6).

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

The hyperbolic functions work the same way with ``c^2 = 1 + s^2``
(``\\cosh^2 u - \\sinh^2 u = 1``); ``1 + s^2`` has no linear factors, so only
powers of ``s`` and of ``1 + s^2 = c^2`` are left in the denominator.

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
from dataclasses import dataclass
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
division by ``c^2 - Q(s)``."""
Rat = tuple[Elem, Elem]
"""A quotient of two elements."""

_ONE: Poly = (Fraction(1),)
_S: Poly = (Fraction(0), Fraction(1))


@dataclass(frozen=True)
class Family:
    """The circular or the hyperbolic functions."""

    names: tuple[str, str, str, str, str, str]
    """The sine, cosine, tangent, cotangent, secant and cosecant."""
    q: Poly
    """``c^2`` as a polynomial in ``s``."""
    sign: int
    """``\\cos(a + b) = \\cos a\\cos b + sign·\\sin a\\sin b``."""
    factors: tuple[Poly, ...]
    """The irreducible factors of ``q``."""

    @property
    def sin(self) -> str:
        return self.names[0]

    @property
    def cos(self) -> str:
        return self.names[1]


CIRCULAR = Family(
    ("sin", "cos", "tan", "cot", "sec", "csc"),
    (Fraction(1), Fraction(0), Fraction(-1)),
    -1,
    ((Fraction(1), Fraction(-1)), (Fraction(1), Fraction(1))),
)
"""``c^2 = 1 - s^2 = (1 - s)(1 + s)``."""
HYPERBOLIC = Family(
    ("sinh", "cosh", "tanh", "coth", "sech", "csch"),
    (Fraction(1), Fraction(0), Fraction(1)),
    1,
    ((Fraction(1), Fraction(0), Fraction(1)),),
)
"""``c^2 = 1 + s^2``."""
FAMILIES = (CIRCULAR, HYPERBOLIC)


# -- the ring Q(s)[c] / (c^2 - Q(s)) --------------------------------------------------------
def _emul(a: Elem, b: Elem, q: Poly) -> Elem:
    (a1, b1), (a2, b2) = a, b
    return (
        poly.add(poly.mul(a1, a2), poly.mul(q, poly.mul(b1, b2))),
        poly.add(poly.mul(a1, b2), poly.mul(a2, b1)),
    )


def _eadd(a: Elem, b: Elem) -> Elem:
    return poly.add(a[0], b[0]), poly.add(a[1], b[1])


def _escale(a: Elem, k: Fraction) -> Elem:
    return poly.scale(a[0], k), poly.scale(a[1], k)


def _const(v: Fraction) -> Rat:
    return (poly.trim([v]), ()), (_ONE, ())


def _radd(a: Rat, b: Rat, q: Poly) -> Rat:
    (n1, d1), (n2, d2) = a, b
    return _eadd(_emul(n1, d2, q), _emul(n2, d1, q)), _emul(d1, d2, q)


def _rmul(a: Rat, b: Rat, q: Poly) -> Rat:
    return _emul(a[0], b[0], q), _emul(a[1], b[1], q)


def _rinv(a: Rat) -> Rat | None:
    n, d = a
    if not n[0] and not n[1]:
        return None
    return d, n


def _rpow(a: Rat, n: int, q: Poly) -> Rat | None:
    if n < 0:
        inv = _rinv(a)
        if inv is None:
            return None
        a, n = inv, -n
    out = _const(Fraction(1))
    for _ in range(n):
        out = _rmul(out, a, q)
    return out


def _too_big(a: Rat) -> bool:
    return any(poly.degree(p) > MAX_DEGREE for e in a for p in e)


def _angle(k: int, family: Family) -> tuple[Elem, Elem]:
    """``\\cos ku`` and ``\\sin ku`` as elements."""
    c: Elem = ((), _ONE)
    s: Elem = (_S, ())
    q = family.q
    cos_k, sin_k = c, s
    for _ in range(abs(k) - 1):
        cos_k, sin_k = (
            _eadd(_emul(cos_k, c, q), _escale(_emul(sin_k, s, q), Fraction(family.sign))),
            _eadd(_emul(sin_k, c, q), _emul(cos_k, s, q)),
        )
    if k < 0:
        sin_k = _escale(sin_k, Fraction(-1))
    return cos_k, sin_k


# -- reading the integrand -------------------------------------------------------------------
class _Reader:
    def __init__(self, x: Sym, multiples: dict[str, int], family: Family) -> None:
        self.x = x
        self.multiples = multiples
        self.family = family
        self.q = family.q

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
            out = None if inner is None else _rmul(_const(Fraction(-1)), inner, self.q)
        elif isinstance(e, Frac):
            top, bottom = self.read(e.num), self.read(e.den)
            inv = None if bottom is None else _rinv(bottom)
            out = None if top is None or inv is None else _rmul(top, inv, self.q)
        elif isinstance(e, Pow):
            n = rational(e.exp)
            base = self.read(e.base) if n is not None and n.denominator == 1 else None
            out = None if base is None or n is None else _rpow(base, int(n), self.q)
        else:
            return None
        return None if out is None or _too_big(out) else out

    def _fold(self, parts: tuple[Expr, ...], *, add: bool) -> Rat | None:
        acc = _const(Fraction(0 if add else 1))
        for p in parts:
            r = self.read(p)
            if r is None:
                return None
            acc = _radd(acc, r, self.q) if add else _rmul(acc, r, self.q)
        return acc

    def _function(self, e: Apply) -> Rat | None:
        names = self.family.names
        if e.fn not in names or len(e.args) != 1:
            return None
        k = self.multiples.get(canonical_key(e.args[0]))
        if k is None:
            return None
        cos_k, sin_k = _angle(k, self.family)
        one: Elem = (_ONE, ())
        quotients = (
            (sin_k, one),
            (cos_k, one),
            (sin_k, cos_k),
            (cos_k, sin_k),
            (one, cos_k),
            (one, sin_k),
        )
        return quotients[names.index(e.fn)]


def _arguments(e: Expr, x: Sym, out: dict[str, Expr], names: tuple[str, ...]) -> bool:
    """Collect the arguments of the functions ``names`` in ``e``; false if
    ``x`` appears anywhere else."""
    if isinstance(e, Apply) and e.fn in names and len(e.args) == 1 and depends(e, x):
        out.setdefault(canonical_key(e.args[0]), e.args[0])
        return True
    if e == x:
        return False
    if isinstance(e, Apply) and depends(e, x):
        return False
    return all(_arguments(k, x, out, names) for k in e.children())


def base_angle(f: Expr, x: Sym, family: Family) -> tuple[Expr, dict[str, int]] | None:
    """The angle ``u`` and each argument's multiple ``k`` (argument ``ku``)."""
    args: dict[str, Expr] = {}
    if not _arguments(f, x, args, family.names) or not args:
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


def _laurent(p: Poly, r: Poly, family: Family) -> Terms | None:
    """``p / r`` as terms ``a s^i c^{2j}``, or ``None`` when ``r`` has a factor
    other than ``s`` and the factors of ``c^2`` (``1 - s`` and ``1 + s``, or
    ``1 + s^2``)."""
    out: Terms = {}
    if not p:
        return out
    q = family.q
    g = poly.gcd(p, r)
    p, r = poly.divide(p, g)[0], poly.divide(r, g)[0]
    k = next(i for i, v in enumerate(r) if v)
    r = poly.trim(r[k:])
    counts: list[int] = []
    for factor in family.factors:
        r, n = _strip(r, factor)
        counts.append(n)
    if poly.degree(r) != 0:
        return None
    m = max(counts)
    complete = _ONE
    for factor, n in zip(family.factors, counts, strict=True):
        complete = poly.mul(complete, poly.power(factor, m - n))
    p = poly.scale(poly.mul(p, complete), 1 / r[0])
    qm = poly.power(q, m)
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
        low, part = poly.divide(low, q)
        for i, v in enumerate(part):
            _put(out, (i, 2 * (j - m)), v)
        j += 1
    return out


def _decompose(f: Rat, family: Family) -> Terms | None:
    (n, (c, e)) = f
    r = poly.sub(poly.mul(c, c), poly.mul(family.q, poly.mul(e, e)))
    if not r:
        return None
    p, q = _emul(n, (c, poly.scale(e, Fraction(-1))), family.q)
    even, odd = _laurent(p, r, family), _laurent(q, r, family)
    if even is None or odd is None:
        return None
    for (i, j), v in odd.items():
        _put(even, (i, j + 1), v)
    return even


# -- writing the result ----------------------------------------------------------------------
def _factor(name: str, u: Expr, n: int) -> Expr:
    f = Apply(name, (u,))
    return f if n == 1 else power(f, Int(n))


def _term(v: Fraction, i: int, j: int, u: Expr, family: Family) -> Expr:
    """``v \\sin^i u \\cos^j u`` as a fraction: ``\\frac{2\\cos u}{3\\sin^2 u}``."""
    pairs = ((family.sin, i), (family.cos, j))
    top = [_factor(name, u, n) for name, n in pairs if n > 0]
    bottom = [_factor(name, u, -n) for name, n in pairs if n < 0]
    size = abs(v)
    if size.numerator != 1:
        top.insert(0, num(Fraction(size.numerator)))
    if size.denominator != 1:
        bottom.insert(0, num(Fraction(size.denominator)))
    t: Expr = mul(*top) if top else Int(1)
    m = Frac(t, mul(*bottom)) if bottom else t
    return Neg(m) if v < 0 else m


def render(terms: Terms, u: Expr, family: Family) -> Expr:
    """``Σ a \\sin^i u \\cos^j u`` in the order of ``(i, j)``."""
    if not terms:
        return Int(0)
    return add(*(_term(v, i, j, u, family) for (i, j), v in sorted(terms.items())))


# -- when the method is wanted ---------------------------------------------------------------
_EXPONENTS = ((1, 0), (0, 1), (1, -1), (-1, 1), (0, -1), (-1, 0))
"""The powers of ``s`` and ``c`` in each of the six functions."""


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


def _awkward_product(f: Expr, family: Family) -> bool:
    """``\\sin^i u\\cos^j u`` with negative powers of both, or a negative
    power of one and a power of at least 2 of the other."""
    terms = read_sum(f, TIDY)
    if len(terms) != 1:
        return False
    i = j = 0
    for base, exp in terms[0].factors:
        if not (isinstance(base, Apply) and base.fn in family.names):
            return False
        if not (isinstance(exp, Fraction) and exp.denominator == 1):
            return False
        di, dj = _EXPONENTS[family.names.index(base.fn)]
        i, j = i + di * int(exp), j + dj * int(exp)
    return (i < 0 and j < 0) or (i < 0 and j >= 2) or (j < 0 and i >= 2)


def _wanted(f: Expr, x: Sym, multiples: dict[str, int], family: Family) -> bool:
    if any(k != 1 for k in multiples.values()):
        return True
    return _sum_below(f, x) or _awkward_product(f, family)


# -- the method ------------------------------------------------------------------------------
Angles = dict[str, int]


def _angles(f: Expr, x: Sym, family: Family) -> list[tuple[Expr, Angles, bool]]:
    """The angles to try, each with whether only a single term is welcome:
    the natural one; for a single argument ``2ax`` also ``ax`` (so that
    ``1 + \\cos 2x = 2\\cos^2 x``); for any other single argument ``ax``
    also ``\\frac{a}{2}x`` when the result is one term
    (``\\frac{1}{1 + \\cos x} = \\frac{1}{2\\cos^2 \\frac{x}{2}}``)."""
    angle = base_angle(f, x, family)
    if angle is None:
        return []
    u, multiples = angle
    out = [(u, multiples, False)]
    if len(multiples) == 1:
        parts = linear_parts(u, x)
        a = None if parts is None else rational(parts[0])
        if parts is not None and a is not None and rational(parts[1]) == 0:
            half = x if a == 2 else tidy(mul(num(a / 2), x))
            out.append((half, {key: 2 for key in multiples}, a.numerator != 2))
    return out


def trig_rational(f: Expr, x: Sym) -> list[tuple[Expr, Expr, Angles, Family]]:
    """``f`` as short sums ``Σ a \\sin^i u \\cos^j u``, one for each angle ``u``
    that works: the sum, ``u``, the multiples and the family."""
    out: list[tuple[Expr, Expr, Angles, Family]] = []
    for family in FAMILIES:
        for u, multiples, single in _angles(f, x, family):
            if not single and not _wanted(f, x, multiples, family):
                continue
            read = _Reader(x, multiples, family).read(f)
            terms = None if read is None else _decompose(read, family)
            if terms is not None and len(terms) <= (1 if single else MAX_TERMS):
                out.append((render(terms, u, family), u, multiples, family))
    return out


def _double(fn: str, u: Expr, form: str, family: Family) -> Expr:
    """``\\sin 2u`` or ``\\cos 2u`` in terms of ``u`` (or the hyperbolic twins)."""
    s, c = Apply(family.sin, (u,)), Apply(family.cos, (u,))
    if fn == family.sin:
        return mul(Int(2), s, c)
    s2, c2 = power(s, Int(2)), power(c, Int(2))
    if family is HYPERBOLIC:
        if form == "cos":
            return add(mul(Int(2), c2), Neg(Int(1)))
        if form == "sin":
            return add(Int(1), mul(Int(2), s2))
        return add(c2, s2)
    if form == "cos":
        return add(mul(Int(2), c2), Neg(Int(1)))
    if form == "sin":
        return add(Int(1), Neg(mul(Int(2), s2)))
    return add(c2, Neg(s2))


def _doubled(e: Expr, multiples: Angles, family: Family) -> bool:
    """``e`` is ``\\sin 2u`` or ``\\cos 2u`` (or a hyperbolic twin)."""
    return (
        isinstance(e, Apply)
        and e.fn in (family.sin, family.cos)
        and len(e.args) == 1
        and multiples.get(canonical_key(e.args[0])) == 2
    )


def _identity(f: Expr, u: Expr, multiples: Angles, family: Family) -> Eq:
    """The identity to quote: a double angle when there is one, else the
    Pythagorean identity."""
    for _, n in f.walk():
        if _doubled(n, multiples, family):
            assert isinstance(n, Apply)
            return Eq(n, _double(n.fn, u, _cos_form(f, multiples, family), family))
    s2 = power(Apply(family.sin, (u,)), Int(2))
    c2 = power(Apply(family.cos, (u,)), Int(2))
    if family is HYPERBOLIC:
        return Eq(add(c2, Neg(s2)), Int(1))
    return Eq(add(s2, c2), Int(1))


def _cos_form(f: Expr, multiples: Angles, family: Family) -> str:
    """Which form of ``\\cos 2u`` suits ``f``: ``cos`` when the other factors
    hold only cosines (``2\\cos^2 u - 1``), ``sin`` when only sines, else
    ``both``."""
    names = {
        n.fn
        for _, n in f.walk()
        if isinstance(n, Apply) and n.args and multiples.get(canonical_key(n.args[0])) == 1
    }
    sin, cos, _tan, _cot, sec, csc = family.names
    if names and names <= {cos, sec}:
        return "cos"
    if names and names <= {sin, csc}:
        return "sin"
    return "both"


def _expand(  # noqa: PLR0917 - the walk's fixed context
    e: Expr, u: Expr, multiples: Angles, family: Family, form: str, used: list[Eq]
) -> Expr:
    """``e`` with each double angle in terms of ``u``; the identities go to ``used``."""
    if _doubled(e, multiples, family):
        assert isinstance(e, Apply)
        new = _double(e.fn, u, form, family)
        used.append(Eq(e, new))
        return bracketed(new)
    kids = e.children()
    if not kids:
        return e
    out = tuple(_expand(k, u, multiples, family, form, used) for k in kids)
    return e if out == kids else e.rebuild(out)


def expand_double_angles(f: Expr, x: Sym) -> tuple[Expr, Eq] | None:
    """``f`` with ``\\sin 2u`` and ``\\cos 2u`` written in terms of ``u`` when
    ``f`` also holds functions of ``u``; the result and one identity used."""
    for family in FAMILIES:
        angles = base_angle(f, x, family)
        if angles is None:
            continue
        u, multiples = angles
        if 1 not in multiples.values() or 2 not in multiples.values():
            continue
        used: list[Eq] = []
        g = _expand(f, u, multiples, family, _cos_form(f, multiples, family), used)
        if used:
            return g, used[0]
    return None


def _tan_sec(f: Expr, x: Sym) -> tuple[Expr, Family] | None:
    """``\\frac{\\sin^i u}{\\cos^{i+k} u} = \\tan^i u\\sec^k u`` (and the cotangent
    and cosecant twin, and the hyperbolic ones), ready for ``t = \\tan u`` or
    the secant methods."""
    terms = read_sum(f, TIDY)
    if len(terms) != 1:
        return None
    t = terms[0]
    powers: dict[str, int] = {}
    u: Expr | None = None
    for base, exp in t.factors:
        if not (isinstance(base, Apply) and len(base.args) == 1):
            return None
        if base.fn not in ("sin", "cos", "sinh", "cosh"):
            return None
        if not (isinstance(exp, Fraction) and exp.denominator == 1):
            return None
        if u is not None and canonical_key(base.args[0]) != canonical_key(u):
            return None
        u = base.args[0]
        powers[base.fn] = int(exp)
    if u is None or linear_parts(u, x) is None:
        return None
    family = HYPERBOLIC if set(powers) <= {"sinh", "cosh"} else CIRCULAR
    if not set(powers) <= {family.sin, family.cos}:
        return None
    sin, cos, tan, cot, sec, csc = family.names
    i, j = powers.get(sin, 0), powers.get(cos, 0)
    if i >= 2 and j < 0 and i + j <= 0:
        pair = ((tan, i), (sec, -(i + j)))
    elif j >= 2 and i < 0 and i + j <= 0:
        pair = ((cot, j), (csc, -(i + j)))
    else:
        return None
    factors = [_factor(name, u, n) for name, n in pair if n > 0]
    return (tidy(mul(num(t.coef), *factors)) if t.coef != 1 else mul(*factors)), family


def _trig_rational(node: Integral, search: Search) -> Iterator[Derivation]:
    x, f = node.var, node.expr
    same = canonical_key(tidy(f))
    for g, u, multiples, family in trig_rational(f, x):
        if canonical_key(tidy(g)) == same:
            continue
        params: dict[str, Param] = {"identity": _identity(f, u, multiples, family)}
        rule = "int.trig_rational" if family is CIRCULAR else "int.hyperbolic_rational"
        message = "int-trig-rational" if family is CIRCULAR else "int-hyperbolic-rational"
        d = rewritten(node, g, rule, message, params, search, COST)
        if d is not None:
            yield d
    quotient = _tan_sec(f, x)
    if quotient is not None:
        g2, family = quotient
        circular = family is CIRCULAR
        rule = "int.trig_tan_sec" if circular else "int.hyperbolic_tan_sec"
        message = "int-trig-tan-sec" if circular else "int-hyperbolic-tan-sec"
        d = rewritten(node, g2, rule, message, {}, search, TAN_SEC_COST)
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
