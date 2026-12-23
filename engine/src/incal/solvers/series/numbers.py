r"""How the value of a series is written: roots out of the denominator,
``\frac{\sqrt{3}\pi}{9}`` for ``\frac{\pi}{3\sqrt{3}}``, one logarithm for a
difference of two, and ``\frac{1}{e}`` for ``\cosh 1 - \sinh 1``.
"""

from __future__ import annotations

from collections.abc import Callable
from fractions import Fraction
from math import isqrt
from typing import Final

from incal.algebra.terms import Term, expand, read_sum, write_sum
from incal.ir.build import add, mul, num
from incal.ir.nodes import Add, Apply, Const, ConstKind, Expr, Frac, Int, Mul, Neg, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.solvers.series.terms import PI
from incal.solvers.sums.forms import COMBINED, positive_first
from incal.verify.tendency import sign_at

MAX_RADICAND: Final = 10**8
E: Final = Const(ConstKind.E)
_N: Final = Sym("n")

Surd = tuple[Fraction, Fraction, int]
"""``a + b\\sqrt{n}`` with a square-free ``n`` (1 when ``b`` is 0)."""


# -- numbers with one square root ----------------------------------------------------------------
def square_free(q: Fraction) -> tuple[Fraction, int] | None:
    """``(c, n)`` with ``\\sqrt{q} = c\\sqrt{n}`` for ``q > 0``."""
    n = q.numerator * q.denominator
    if n > MAX_RADICAND:
        return None
    c, k = 1, 2
    while k * k <= n:
        while n % (k * k) == 0:
            n //= k * k
            c *= k
        k += 1
        if k > isqrt(n):
            break
    return Fraction(c, q.denominator), n


def surd(e: Expr) -> Surd | None:
    """``e`` as ``a + b\\sqrt{n}``, when it has no other root."""
    v = rational_value(e)
    if v is not None:
        return v, Fraction(0), 1
    if isinstance(e, Neg):
        inner = surd(e.arg)
        return None if inner is None else (-inner[0], -inner[1], inner[2])
    if isinstance(e, Root) and rational_value(e.index) == 2:
        return _root(e.radicand)
    if isinstance(e, Pow):
        return _power(e)
    if isinstance(e, (Add, Mul)):
        parts = [surd(c) for c in e.children()]
        total: Surd | None = parts[0]
        for p in parts[1:]:
            if total is None or p is None:
                return None
            total = _sum(total, p) if isinstance(e, Add) else _product(total, p)
        return total
    if isinstance(e, Frac):
        top, below = surd(e.num), surd(e.den)
        if top is None or below is None:
            return None
        turned = _inverse(below)
        return None if turned is None else _product(top, turned)
    return None


def _root(e: Expr) -> Surd | None:
    v = rational_value(e)
    if v is None or v < 0:
        return None
    if v == 0:
        return Fraction(0), Fraction(0), 1
    found = square_free(v)
    if found is None:
        return None
    c, n = found
    return (c, Fraction(0), 1) if n == 1 else (Fraction(0), c, n)


def _power(e: Pow) -> Surd | None:
    k = rational_value(e.exp)
    if k is None or k.denominator > 2 or abs(k) > 12:
        return None
    base = surd(e.base)
    if base is None:
        return None
    if k.denominator == 2:
        root = _root(e.base)
        if root is None:
            return None
        base, k = root, 2 * k
    out: Surd = (Fraction(1), Fraction(0), 1)
    for _ in range(abs(int(k))):
        step = _product(out, base)
        if step is None:
            return None
        out = step
    return out if k > 0 else _inverse(out)


def _common(u: Surd, v: Surd) -> int | None:
    if u[1] and v[1] and u[2] != v[2]:
        return None
    return u[2] if u[1] else v[2]


def _made(a: Fraction, b: Fraction, n: int) -> Surd:
    return (a, b, n) if b else (a, Fraction(0), 1)


def _sum(u: Surd, v: Surd) -> Surd | None:
    n = _common(u, v)
    return None if n is None else _made(u[0] + v[0], u[1] + v[1], n)


def _product(u: Surd, v: Surd) -> Surd | None:
    n = _common(u, v)
    if n is None:
        if not u[0] and not v[0]:  # \\sqrt{2} \\sqrt{3}
            found = square_free(Fraction(u[2] * v[2]))
            if found is not None:
                return _made(Fraction(0), u[1] * v[1] * found[0], found[1])
        return None
    return _made(u[0] * v[0] + u[1] * v[1] * n, u[0] * v[1] + u[1] * v[0], n)


def _inverse(u: Surd) -> Surd | None:
    size = u[0] ** 2 - u[1] ** 2 * u[2]
    return None if size == 0 else _made(u[0] / size, -u[1] / size, u[2])


def surd_expr(s: Surd) -> Expr:
    """``a + b\\sqrt{n}`` over one denominator."""
    a, b, n = s
    if not a or not b:
        return write_sum(_terms(s), COMBINED) if b else num(a)
    d = (a.denominator * b.denominator) // _gcd(a.denominator, b.denominator)
    root = Root(Int(n), Int(2))
    top_b = abs(b) * d
    part: Expr = root if top_b == 1 else mul(num(top_b), root)
    top = add(*positive_first([num(a * d), Neg(part) if b < 0 else part]))
    return top if d == 1 else Frac(top, Int(d))


def _gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a


def _terms(s: Surd) -> list[Term]:
    a, b, n = s
    out = [Term(a, ())] if a else []
    if b:
        out.append(Term(b, ((Int(n), Fraction(1, 2)),)))
    return out


# -- the parts of a value ------------------------------------------------------------------------
def closing(e: Expr) -> list[tuple[str, Expr]]:
    """``e`` as a textbook writes it, one step at a time: the message of
    each step, and what it reaches. The value stays the same."""
    whole = surd(e)
    if whole is not None:
        written = surd_expr(whole) if whole[1] else e
        return [] if written == e else [("value-roots", written)]
    out: list[tuple[str, Expr]] = []
    for message, change in _CHANGES:
        after = change(e)
        if after == e:
            continue
        if out and out[-1][0] == message:
            out.pop()
        out.append((message, after))
        e = after
    return out


def _nested(e: Expr) -> Expr:
    """``\\frac{1}{4} + \\frac{2\\pi - 1}{8}`` and ``\\frac{\\frac{\\pi}{2} -
    1}{2}`` term by term."""
    terms = e.terms if isinstance(e, Add) else (e,)
    bodies = [t.arg if isinstance(t, Neg) else t for t in terms]
    split = [b for b in bodies if isinstance(b, Frac) and isinstance(b.num, Add)]
    if not split or any(rational_value(b.den) is None for b in split):
        return e
    inside = any(
        isinstance(t.arg if isinstance(t, Neg) else t, Frac)
        for b in split
        for t in b.num.children()
    )
    if len(terms) == 1 and not inside:
        return e
    return _joined(read_sum(expand(e), COMBINED))


def _joined(terms: list[Term]) -> Expr:
    return add(*positive_first([write_sum([t]) for t in terms]))


def _rational_below(e: Expr) -> Expr:
    """``\\frac{\\pi}{3\\sqrt{3}}`` as ``\\frac{\\sqrt{3}\\pi}{9}``."""
    changed = False
    out: list[Expr] = []
    for t in e.terms if isinstance(e, Add) else (e,):
        found = _one_rational(t)
        changed = changed or found is not None
        out.append(t if found is None else found)
    return add(*out) if changed else e


def _one_rational(e: Expr) -> Expr | None:
    terms = read_sum(e, COMBINED)
    if len(terms) != 1:
        return None
    known: Surd = (Fraction(1), Fraction(0), 1)
    rest: list[tuple[Expr, Fraction | Expr]] = []
    below = False
    for base, x in terms[0].factors:
        value = surd(Pow(base, num(x))) if isinstance(x, Fraction) else None
        made = None if value is None else _product(known, value)
        if made is None:
            rest.append((base, x))
            continue
        known = made
        below = below or (isinstance(x, Fraction) and x < 0) or _has_fraction(base)
    if not below or (known[0] and known[1]):
        return None
    parts = _terms(known)
    if len(parts) != 1:
        return None
    return write_sum([parts[0].times(Term(terms[0].coef, tuple(rest)))])


def _has_fraction(e: Expr) -> bool:
    return any(isinstance(n, Frac) for _, n in e.walk())


# -- functions that belong together ---------------------------------------------------------------
def _pairs(e: Expr, fn: str, join: Callable[[Expr, Expr, int], Expr | None]) -> Expr:
    """Two terms ``c f(u)`` and ``\\pm c f(v)`` put together."""
    if not isinstance(e, Add):
        return e
    terms = read_sum(e, COMBINED)
    for i, s in enumerate(terms):
        u = _argument(s, fn)
        if u is None:
            continue
        for j in range(i + 1, len(terms)):
            v = _argument(terms[j], fn)
            if v is None or u[1] != v[1] or abs(s.coef) != abs(terms[j].coef):
                continue
            joined = join(u[0], v[0], 1 if s.coef == terms[j].coef else -1)
            if joined is None:
                continue
            front = Term(s.coef, u[1])
            rest = [t for k, t in enumerate(terms) if k not in (i, j)]
            inner = read_sum(joined, COMBINED)
            return _pairs(_joined([front.times(t) for t in inner] + rest), fn, join)
    return e


Factors = tuple[tuple[Expr, Fraction | Expr], ...]


def _argument(t: Term, fn: str) -> tuple[Expr, Factors] | None:
    """``u`` and the other factors of ``c f(u)``."""
    found = [f for f in t.factors if isinstance(f[0], Apply) and f[0].fn == fn and f[1] == 1]
    if len(found) != 1:
        return None
    others = tuple(f for f in t.factors if f != found[0])
    return found[0][0].children()[0], others


def _logarithms(e: Expr) -> Expr:
    """``\\ln(2+\\sqrt{2}) - \\ln(2-\\sqrt{2}) = \\ln(3+2\\sqrt{2})``."""

    def join(u: Expr, v: Expr, way: int) -> Expr | None:
        one, two = surd(u), surd(v)
        if one is None or two is None or not (one[1] or two[1]):
            return None
        other = two if way == 1 else _inverse(two)
        whole = None if other is None else _product(one, other)
        return None if whole is None else Apply("ln", (surd_expr(whole),))

    return _pairs(e, "ln", join)


def _arctangents(e: Expr) -> Expr:
    """``\\arctan u + \\arctan\\frac{1}{u} = \\frac{\\pi}{2}`` for ``u > 0``, and
    the addition formula where the angle stays below ``\\frac{\\pi}{2}``."""

    def join(u: Expr, v: Expr, way: int) -> Expr | None:
        one, two = surd(u), surd(v)
        if one is None or two is None or not (one[1] or two[1]):
            return None
        two = two if way == 1 else (-two[0], -two[1], two[2])
        both, product = _sum(one, two), _product(one, two)
        if both is None or product is None:
            return None
        below = _sum((Fraction(1), Fraction(0), 1), (-product[0], -product[1], product[2]))
        assert below is not None
        if not below[0] and not below[1]:
            sign = sign_at(surd_expr(one), _N, 1)
            return Frac(PI, Int(2)) if sign == 1 else Neg(Frac(PI, Int(2)))
        if sign_at(surd_expr(below), _N, 1) != 1:
            return None
        turned = _inverse(below)
        whole = None if turned is None else _product(both, turned)
        if whole is None:
            return None
        return _known_angle(whole)

    return _pairs(e, "arctan", join)


def _known_angle(s: Surd) -> Expr | None:
    """``\\arctan`` of 0, 1, ``\\sqrt{3}`` and ``\\frac{\\sqrt{3}}{3}``."""
    size = (abs(s[0]), abs(s[1]), s[2])
    known = {
        (Fraction(0), Fraction(0), 1): 0,
        (Fraction(1), Fraction(0), 1): 4,
        (Fraction(0), Fraction(1), 3): 3,
        (Fraction(0), Fraction(1, 3), 3): 6,
    }
    d = known.get(size)
    if d is None:
        return None
    angle: Expr = Frac(PI, Int(d)) if d else Int(0)
    return Neg(angle) if s[0] < 0 or s[1] < 0 else angle


def _hyperbolic(e: Expr) -> Expr:
    """``\\cosh x \\pm \\sinh x = e^{\\pm x}``."""
    if not isinstance(e, Add):
        return e
    terms = read_sum(e, COMBINED)
    for i, s in enumerate(terms):
        u = _argument(s, "cosh")
        for j, t in enumerate(terms):
            v = _argument(t, "sinh")
            if u is None or v is None or u != v or abs(s.coef) != abs(t.coef):
                continue
            x = u[0] if s.coef == t.coef else Neg(u[0])
            whole = Term(s.coef, (*u[1], (E, rational_value(x) or x)))
            rest = [r for k, r in enumerate(terms) if k not in (i, j)]
            return _hyperbolic(_joined([whole, *rest]))
    return e


def _surds(e: Expr) -> Expr:
    """Roots inside functions and products: ``\\ln\\frac{2}{1 +
    \\sqrt{1/2}}`` as ``\\ln(4 - 2\\sqrt{2})``."""
    if isinstance(e, (Int, Const)) or not _has_root(e):
        return e
    if _has_quotient(e):
        value = surd(e)
        if value is not None:
            return surd_expr(value)
    kids = e.children()
    new = tuple(_surds(c) for c in kids)
    return e if new == kids else e.rebuild(new)


def _has_root(e: Expr) -> bool:
    return any(
        isinstance(n, Root) or (isinstance(n, Pow) and (rational_value(n.exp) or 1) in _HALVES)
        for _, n in e.walk()
    )


_HALVES: Final = (Fraction(1, 2), Fraction(-1, 2))


def _has_quotient(e: Expr) -> bool:
    """A root in a denominator, or of a fraction."""
    return any(
        (isinstance(n, Frac) and _has_root(n.den)) or (isinstance(n, Root) and _has_fraction(n))
        for _, n in e.walk()
    )


def _signs(e: Expr) -> Expr:
    """``-\\frac{\\pi^2 - 9}{12}`` as ``\\frac{9 - \\pi^2}{12}``."""
    if isinstance(e, Neg) and isinstance(e.arg, Frac) and isinstance(e.arg.num, Add):
        turned = [t.arg if isinstance(t, Neg) else Neg(t) for t in e.arg.num.terms]
        return Frac(add(*positive_first(turned)), e.arg.den)
    return e


def _over_same(e: Expr) -> Expr:
    """``\\frac{2}{5 - 4\\cos 2} - \\frac{\\cos 2}{5 - 4\\cos 2}`` over the one
    denominator."""
    if not isinstance(e, Add):
        return e
    groups: dict[Expr, list[Expr]] = {}
    signs: list[tuple[Expr, Expr]] = []
    for t in e.terms:
        inner = t.arg if isinstance(t, Neg) else t
        if not isinstance(inner, Frac) or not isinstance(inner.den, Add):
            continue
        groups.setdefault(inner.den, []).append(Neg(inner.num) if t is not inner else inner.num)
        signs.append((t, inner.den))
    shared = next((d for d, tops in groups.items() if len(tops) > 1), None)
    if shared is None:
        return e
    rest = [t for t in e.terms if t not in [s for s, d in signs if d == shared]]
    top = _joined(read_sum(expand(add(*groups[shared])), COMBINED))
    return _over_same(add(*positive_first([Frac(top, shared), *rest])))


def _root_first(e: Expr) -> Expr:
    """``\\sqrt{3}\\pi`` for ``\\pi\\sqrt{3}``."""
    kids = e.children()
    new = tuple(_root_first(c) for c in kids)
    out = e if new == kids else e.rebuild(new)
    if not isinstance(out, Mul):
        return out

    def place(f: Expr) -> int:
        if rational_value(f) is not None:
            return 0
        return 1 if isinstance(f, Root) and rational_value(f.radicand) is not None else 2

    ordered = tuple(sorted(out.factors, key=place))
    return out if ordered == out.factors else Mul(ordered)


_CHANGES: Final = (
    ("value-roots", _surds),
    ("sum-collect", _nested),
    ("sum-collect", _over_same),
    ("value-one-logarithm", _logarithms),
    ("value-one-angle", _arctangents),
    ("value-one-exponential", _hyperbolic),
    ("value-roots", _rational_below),
    ("sum-collect", _signs),
    ("sum-collect", _root_first),
)

__all__ = ["closing", "square_free", "surd", "surd_expr"]
