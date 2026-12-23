r"""Terms of a sum in a form that a method can use (P5.1):

* an absolute value of a polynomial whose sign does not change
  (``|k| = k``);
* the root of a square: ``\sqrt{1 + \frac{1}{k^2} + \frac{1}{(k+1)^2}} =
  \frac{k^2+k+1}{k(k+1)}``;
* a fraction with a difference above a product:
  ``\frac{\sqrt{k+1} - \sqrt{k}}{\sqrt{k^2+k}} = \frac{1}{\sqrt{k}} -
  \frac{1}{\sqrt{k+1}}``;
* partial fractions in ``2^k``: ``\frac{2^k}{(2^k-1)(2^{k+1}-1)}``;
* exponents that double: ``\frac{2^k}{1+x^{2^k}}``.
"""

from __future__ import annotations

from collections.abc import Iterator
from fractions import Fraction
from math import isqrt
from typing import Final

from incal.algebra import poly
from incal.algebra.closed_form import closed_form
from incal.algebra.simplify import tidy
from incal.algebra.terms import Options, expand, read_sum
from incal.core.steps import Param
from incal.ir.build import add, mul, num
from incal.ir.nodes import Add, Apply, Eq, Expr, Frac, Int, Mul, Ne, Neg, Pow, Root, Sum, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.integral.common import as_poly, linear_parts, poly_expr
from incal.solvers.integral.rational import decompose, factor
from incal.solvers.sums.forms import combined, positive_first, tidied, whole_number
from incal.solvers.sums.geometric import ratio_of
from incal.solvers.sums.telescope import Rewriting, normal, split_logarithm

_ONE: Final = Int(1)


# -- the same term, simpler -------------------------------------------------------------------
def simpler_terms(op: Sum) -> Iterator[tuple[Expr, str, str, dict[str, Param]]]:
    """The term without an absolute value or the root of a square, with the
    rule and the message of the step."""
    lower = whole_number(op.lower)
    if lower is None:
        return
    k = op.var
    bases: dict[Expr, Expr] = {
        n: Frac(Apply("ln", n.args[1:]), Apply("ln", n.args[:1]))
        for _, n in op.expr.walk()
        if isinstance(n, Apply)
        and n.fn == "log"
        and len(n.args) == 2
        and not n.args[0].free_of(k)
        and n.args[1].free_of(k)
    }
    if bases:
        first = next(iter(bases))
        after = tidied(substitute(op.expr, bases))
        yield (
            after,
            "sum.change_of_base",
            "sum-change-of-base",
            {"identity": Eq(first, bases[first])},
        )
    signs: dict[Expr, Expr] = {
        n: value
        for _, n in op.expr.walk()
        if isinstance(n, Apply)
        and n.fn == "abs"
        and not n.free_of(k)
        and (value := _with_its_sign(n.args[0], k, lower)) is not None
    }
    if signs:
        first = next(iter(signs))
        after = tidied(substitute(op.expr, signs))
        params: dict[str, Param] = {
            "identity": Eq(first, signs[first]),
            "index": k,
            "first": op.lower,
        }
        yield after, "sum.absolute_value", "sum-absolute-value", params
    roots: dict[Expr, Expr] = {
        n: value
        for _, n in op.expr.walk()
        if isinstance(n, Root)
        and n.index == Int(2)
        and not n.free_of(k)
        and (value := _root_of_square(n, k, lower)) is not None
    }
    if roots:
        first = next(iter(roots))
        after = tidied(substitute(op.expr, roots))
        yield (
            after,
            "sum.root_of_square",
            "sum-root-of-square",
            {"identity": Eq(first, roots[first])},
        )


def _with_its_sign(u: Expr, k: Sym, lower: int) -> Expr | None:
    """``u`` or ``-u``, whichever is not negative from ``lower`` on."""
    p = as_poly(u, k)
    if not p:
        return None
    start = Fraction(lower)
    if poly.value(p, start) == 0:
        # k in \sum_{k=0}^{n} |k|: 0 at the first index, then of one sign
        if poly.count_real_roots(p, start, None) > 1:
            return None
        start += Fraction(1, 2)
        if poly.count_real_roots(p, start, None):
            return None
    elif poly.count_real_roots(p, start, None):
        return None
    return tidy(u) if poly.value(p, start) > 0 else tidy(expand(Neg(u)))


def last_change(u: Expr, k: Sym, lower: int, most: int) -> int | None:
    """The last whole number from ``lower`` on after which ``u`` keeps one
    sign (``lower - 1`` when it never changes); at most ``most`` further."""
    p = as_poly(u, k)
    if not p:
        return None
    if _with_its_sign(u, k, lower) is not None:
        return lower - 1
    after = (i for i in range(lower, lower + most + 1) if not poly.count_real_roots(p, Fraction(i)))
    return next(after, None)


def _root_of_square(root: Root, k: Sym, lower: int) -> Expr | None:
    whole = closed_form(root.radicand)
    top, below = (whole.num, whole.den) if isinstance(whole, Frac) else (whole, _ONE)
    parts: list[Expr] = []
    for part in (top, below):
        p = as_poly(part, k)
        q = None if not p else _polynomial_root(p)
        value = None if q is None else _with_its_sign(poly_expr(q, k), k, lower)
        if value is None:
            return None
        parts.append(closed_form(value))
    return parts[0] if parts[1] == _ONE else Frac(parts[0], parts[1])


def _polynomial_root(p: poly.Poly) -> poly.Poly | None:
    """``q`` with ``q^2 = p``."""
    degree = poly.degree(p)
    lead = _square_root(p[-1])
    if degree % 2 or lead is None:
        return None
    m = degree // 2
    q = [Fraction(0)] * m + [lead]
    for i in range(1, m + 1):  # the coefficient of k^{2m-i} gives q_{m-i}
        known = sum((q[j] * q[2 * m - i - j] for j in range(m - i + 1, m)), Fraction(0))
        q[m - i] = (p[2 * m - i] - known) / (2 * lead)
    out = poly.trim(q)
    return out if poly.mul(out, out) == p else None


def _square_root(v: Fraction) -> Fraction | None:
    if v < 0:
        return None
    top, low = isqrt(v.numerator), isqrt(v.denominator)
    return Fraction(top, low) if Fraction(top * top, low * low) == v else None


# -- fractions that split ---------------------------------------------------------------------
def fractions_apart(op: Sum) -> Iterator[Rewriting]:
    """The ways of this module to write the term as a difference."""
    yield from _over_a_product(op)
    yield from _in_powers(op)
    yield from _doubling_exponents(op)


def _split(after: Expr, op: Sum, message: str, conditions: tuple[Expr, ...] = ()) -> Rewriting:
    if isinstance(after, Add):
        after = add(*positive_first(after.terms))
    return Rewriting(
        after,
        "sum." + message[4:].replace("-", "_"),
        message,
        {"identity": Eq(op.expr, after)},
        conditions=conditions,
    )


def _over_a_product(op: Sum) -> Iterator[Rewriting]:
    r"""``\frac{A - B}{AB} = \frac{1}{B} - \frac{1}{A}``, where ``A`` and
    ``B`` are roots or logarithms."""
    k, lower = op.var, whole_number(op.lower)
    whole = op.expr if isinstance(op.expr, Frac) else tidy(op.expr)
    if not isinstance(whole, Frac) or lower is None:
        return
    below = _roots_apart(whole.den, k, lower)
    top = whole.num
    if isinstance(top, Apply) and top.fn in ("ln", "log"):
        parts = split_logarithm(top, k, lower)
        top = top if parts is None else add(*parts)
    if not isinstance(top, Add) or len(top.terms) != 2 or not isinstance(below, Mul):
        return
    after = add(*(tidy(Frac(t, below)) for t in top.terms))
    if _is_simpler(after, whole):
        yield _split(after, op, "sum-fraction-apart")


def _is_simpler(after: Expr, before: Expr) -> bool:
    """The numerator went: each part has a number above."""
    parts = after.terms if isinstance(after, Add) else (after,)
    inner = [p.arg if isinstance(p, Neg) else p for p in parts]
    return before != after and all(
        isinstance(p, Frac) and rational_value(p.num) is not None for p in inner
    )


def _roots_apart(e: Expr, k: Sym, lower: int) -> Expr:
    r"""``\sqrt{k^2+k} = \sqrt{k} \cdot \sqrt{k+1}`` for positive factors."""
    factors = e.factors if isinstance(e, Mul) else (e,)
    out: list[Expr] = []
    for f in factors:
        parts = _root_parts(f, k, lower) if isinstance(f, Root) else None
        out += parts or [f]
    return mul(*out)


def _root_parts(root: Root, k: Sym, lower: int) -> list[Expr] | None:
    p = as_poly(root.radicand, k)
    if not p or root.index != Int(2) or poly.degree(p) < 2:
        return None
    found = factor(p)
    if found is None or found[0] != 1:
        return None
    out: list[Expr] = []
    for f in found[1]:
        if f.multiplicity != 1 or poly.degree(f.p) != 1 or poly.value(f.p, Fraction(lower)) <= 0:
            return None
        out.append(Root(poly_expr(f.p, k), root.index))
    return out


# -- partial fractions in q^k -------------------------------------------------------------------
_U: Final = Sym("u")


def _in_powers(op: Sum) -> Iterator[Rewriting]:
    r"""``\frac{2^k}{(2^k-1)(2^{k+1}-1)} = \frac{1}{2^k-1} -
    \frac{1}{2^{k+1}-1}``: partial fractions in ``u = 2^k``. With two bases
    (``6^k``, ``3^k``, ``2^k``) everything is divided by a power of the
    smaller one first."""
    k = op.var
    whole = op.expr if isinstance(op.expr, Frac) else tidy(op.expr)
    if not isinstance(whole, Frac):
        return
    bases = _bases(whole, k)
    if bases is None or not 1 <= len(bases) <= 2 or (len(bases) == 2 and 1 in bases):
        return
    high, low = (max(bases), min(bases)) if len(bases) == 2 else (bases.copy().pop(), 1)
    sides = [_homogeneous(part, k, high, low) for part in (whole.num, whole.den)]
    if any(s is None for s in sides):
        return
    (n, dn), (d, dd) = sides  # type: ignore[misc]
    if low != 1 and dn != dd:
        return
    if poly.degree(d) < 2 or poly.degree(n) >= poly.degree(d):
        return
    parts = decompose(n, d, _U)
    if parts is None:
        return
    terms = parts.terms if isinstance(parts, Add) else (parts,)
    written = [_back(t, k, high, low) for t in terms]
    if any(w is None for w in written):
        return
    yield _split(add(*(w for w in written if w is not None)), op, "sum-powers-apart")


def _bases(e: Expr, k: Sym) -> set[int] | None:
    """The prime-like bases: the whole numbers that the powers in ``e`` are
    products of (``6^k`` next to ``3^k`` and ``2^k`` adds none)."""
    found: set[int] = set()
    for _, n in e.walk():
        if isinstance(n, Pow) and not n.exp.free_of(k):
            b = whole_number(n.base)
            linear = linear_parts(expand(n.exp), k)
            if b is None or b < 2 or linear is None or whole_number(linear[0]) != 1:
                return None
            found.add(b)
    if len(found) == 3:
        big = max(found)
        rest = found - {big}
        one, two = sorted(rest)
        if one * two == big:
            return rest
    return found or None


def _homogeneous(e: Expr, k: Sym, high: int, low: int) -> tuple[poly.Poly, int] | None:
    """``e`` as a polynomial in ``u = high^k`` (``low = 1``), or as ``low^{dk}``
    times a polynomial in ``(high/low)^k``, with the degree ``d``."""
    out: dict[int, Fraction] = {}
    degree: int | None = None
    for t in read_sum(expand(e), Options(expand=True, combine=True)):
        i = total = 0
        c = t.coef
        for base, exp in t.factors:
            if not isinstance(exp, Expr):
                return None
            b, linear = whole_number(base), linear_parts(expand(exp), k)
            shift = None if linear is None else whole_number(linear[1])
            slope = None if linear is None else whole_number(linear[0])
            if b is None or shift is None or slope is None or slope < 1:
                return None
            c *= Fraction(b) ** shift
            if b == high:
                i, total = i + slope, total + slope
            elif b == low and low != 1:
                total += slope
            elif low != 1 and b == high * low:
                i, total = i + slope, total + 2 * slope
            else:
                return None
        if low != 1 and degree not in (None, total):
            return None
        degree = total
        out[i] = out.get(i, Fraction(0)) + c
    if not out:
        return None
    return poly.trim([out.get(i, Fraction(0)) for i in range(max(out) + 1)]), degree or 0


def _back(t: Expr, k: Sym, high: int, low: int) -> Expr | None:
    r"""``\frac{c}{\alpha u + \beta}`` with ``u = (high/low)^k``, written with
    ``\alpha u = high^{k+s}`` where it is one."""
    sign = isinstance(t, Neg)
    body = t.arg if isinstance(t, Neg) else t
    if not isinstance(body, Frac):
        return None
    c, p = rational_value(body.num), as_poly(body.den, _U)
    if c is None or not p or poly.degree(p) != 1:
        return None
    b, a = p
    top: Expr = num(c) if low == 1 else tidy(mul(num(c), Pow(Int(low), k)))
    if low != 1:
        top = _joined(c, low, k)
    below = add(_joined(a, high, k), num(b) if low == 1 else _joined(b, low, k))
    out = Frac(top, below)
    return Neg(out) if sign else out


def _joined(c: Fraction, b: int, k: Sym) -> Expr:
    """``c \\cdot b^k``, as ``b^{k+s}`` when ``c = b^s``."""
    size, s = abs(c), 0
    while size != 1 and size.denominator == 1 and size % b == 0:
        size, s = size / b, s + 1
    if size != 1:
        return tidy(mul(num(c), Pow(Int(b), k)))
    power = Pow(Int(b), add(k, Int(s)) if s else k)
    return power if c > 0 else Neg(power)


# -- exponents that double -----------------------------------------------------------------------
def _doubling_exponents(op: Sum) -> Iterator[Rewriting]:
    r"""``\frac{2^k}{1 + x^{2^k}} = \frac{2^k}{x^{2^k} - 1} -
    \frac{2^{k+1}}{x^{2^{k+1}} - 1}``."""
    k = op.var
    whole = op.expr if isinstance(op.expr, Frac) else tidy(op.expr)
    if not isinstance(whole, Frac) or not isinstance(whole.den, Add) or len(whole.den.terms) != 2:
        return
    q = ratio_of(whole.num, k)
    if q is None or rational_value(q) != 2:
        return
    one, y = sorted(whole.den.terms, key=lambda e: e != _ONE)
    if one != _ONE or not isinstance(y, Pow) or not y.base.free_of(k):
        return
    r = ratio_of(y.exp, k)
    if r is None or rational_value(r) != 2:
        return
    square = Pow(y.base, tidy(normal(substitute(y.exp, {k: add(k, _ONE)}))))
    doubled = tidy(normal(substitute(whole.num, {k: add(k, _ONE)})))
    after = add(Frac(whole.num, add(y, Neg(_ONE))), Neg(Frac(doubled, add(square, Neg(_ONE)))))
    first = tidy(normal(substitute(y, {k: op.lower})))
    base = y.base
    needed = (Ne(combined(first), _ONE),) if base.free_symbols() else ()
    yield _split(after, op, "sum-doubling-exponents", needed)


__all__ = ["fractions_apart", "last_change", "simpler_terms"]
