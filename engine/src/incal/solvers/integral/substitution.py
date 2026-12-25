"""Integration by substitution (docs/06 §2.2): ``u = g(x)``.

For a candidate ``g`` (an inner function, a base, an exponent, a radicand or
a denominator of the integrand) we look for ``h`` with
``f(x) = h(g(x)) g'(x)``, so that ``\\int f\\,dx = \\int h(u)\\,du``:

* **directly**: ``f / g'`` written in terms of ``g`` alone (every ``x``
  inside an occurrence of ``g``, or of a power ``g^k`` such as
  ``e^{2x} = (e^x)^2``);
* **by inverting** ``g`` when it is linear, a root of a linear
  expression or the logarithm of one: ``u = \\sqrt{x + 1}`` gives
  ``x = u^2 - 1`` and ``dx = 2u\\,du``; ``u = \\ln x`` gives ``x = e^u`` and
  ``dx = e^u\\,du`` (``\\int \\frac{x}{\\ln x}\\,dx = \\int \\frac{e^{2u}}{u}\\,du``).
  Roots of one linear radicand with different indices are cleared together
  by ``u = \\sqrt[k]{\\cdot}`` with ``k`` the least common multiple of the
  indices (``\\sqrt{x}`` and ``\\sqrt[4]{x}``: ``u = \\sqrt[4]{x}``), and a
  root of a quotient ``\\sqrt[k]{\\frac{ax + b}{cx + d}}`` (``ad ≠ bc``) is
  inverted to ``x = \\frac{b - du^k}{cu^k - a}``.

The steps are kept inside one goal step, because the steps of the new
integral are about ``u`` (each is verified on its own): the substitution
(with the binding ``u = g``), the steps of ``\\int h(u)\\,du``, and the
substitution back.
"""

from __future__ import annotations

import math
from collections.abc import Iterator
from fractions import Fraction

from incal.algebra.terms import Options, Term, normalize, read_sum, write_sum
from incal.algebra.values import log_ratio
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Step
from incal.ir.build import E, mul, num, sub
from incal.ir.nodes import Add, Apply, Expr, Frac, Int, Integral, Neg, Pow, Root, Sym
from incal.ir.normal import canonical_key
from incal.ir.subst import substitute
from incal.solvers.integral.common import (
    EXPANDED,
    TIDY,
    as_poly,
    bracketed,
    depends,
    derivative,
    fresh_symbol,
    goal_step,
    linear_parts,
    rational,
    rewrite_step,
    tidy,
)
from incal.solvers.integral.search import Method, Search, tidied

QUOTIENT = Options(combine=True, cancel=True)
COMBINE = Options(combine=True)
"""How ``f / g'`` is simplified before ``g`` is looked for in it."""

MAX_CANDIDATES = 10
SUBSTITUTION_COST = 2.0


def candidates(f: Expr, x: Sym) -> list[Expr]:
    """Expressions ``g`` worth trying as ``u``, outermost first, without
    repeats."""
    found: dict[str, Expr] = {}

    def offer(g: Expr) -> None:
        if g == x or not depends(g, x) or isinstance(g, Int):
            return
        key = canonical_key(g)
        if key not in found:
            found[key] = g

    for _, n in f.walk():
        if isinstance(n, Apply) and n.args and n.fn != "abs":
            offer(n.args[0])
            offer(n)
        elif isinstance(n, Pow):
            if n.base == E or (not depends(n.base, x) and depends(n.exp, x)):
                offer(n)
                offer(n.exp)
            elif depends(n.base, x):
                offer(n.base)
                if n.base == x:
                    offer(n)
                    k = rational(n.exp)
                    if k is not None and k.denominator == 1 and k >= 4 and k % 2 == 0:
                        offer(Pow(x, num(k / 2)))  # x^4 = (x^2)^2
                    if k is not None and k.denominator > 1:
                        offer(Root(x, num(k.denominator)))  # x^{3/2} = (\sqrt x)^3
        elif isinstance(n, Root):
            offer(n)
            offer(n.radicand)
        elif isinstance(n, Frac):
            offer(n.den)
    common = _common_root(f, x)
    if common is not None:
        offer(common)
    return list(found.values())[:MAX_CANDIDATES]


def _common_root(f: Expr, x: Sym) -> Expr | None:
    """``\\sqrt[n]{ax + b}`` with ``n`` the least common multiple of the
    indices when ``f`` has roots of one linear ``ax + b`` with different
    indices (``\\sqrt{x}`` and ``\\sqrt[3]{x}``: ``u = \\sqrt[6]{x}``), so
    that every root is a power of ``u``; also ``\\sqrt{x}`` when there is only
    a power like ``x^{\\frac{3}{2}}``."""
    radicand: Expr | None = None
    indices: set[int] = set()
    for _, n in f.walk():
        found = _root_of(n)
        if found is None:
            continue
        inner, k = found
        if linear_parts(inner, x) is None:
            return None
        if radicand is None:
            radicand = inner
        elif canonical_key(inner) != canonical_key(radicand):
            return None
        indices.add(k)
    if radicand is None:
        return None
    if len(indices) < 2 and any(isinstance(n, Root) for _, n in f.walk()):
        return None  # the root itself is a candidate already
    return Root(radicand, Int(math.lcm(*indices)))


def _root_of(n: Expr) -> tuple[Expr, int] | None:
    """``(u, k)`` for ``\\sqrt[k]{u}`` or ``u^{m/k}`` (``k ≥ 2``)."""
    if isinstance(n, Root):
        k = rational(n.index)
        if k is not None and k.denominator == 1 and k >= 2:
            return n.radicand, int(k)
    if isinstance(n, Pow):
        m = rational(n.exp)
        if m is not None and m.denominator >= 2:
            return n.base, m.denominator
    return None


def _replace(e: Expr, g: Expr, u: Sym) -> Expr:
    """``e`` with ``g`` (and powers of it) written as ``u``."""
    key = canonical_key(g)
    exp_of = _exponent(g)

    def go(n: Expr) -> Expr:
        if canonical_key(n) == key:
            return u
        if exp_of is not None:
            k = _exponent(n)
            if k is not None:
                r = rational(normalize(Frac(k, exp_of)))
                if r is not None and r.denominator == 1:
                    return Pow(u, num(r))
        if (
            isinstance(n, Pow)
            and isinstance(g, Pow)
            and canonical_key(n.base) == canonical_key(g.base)
        ):
            r = _ratio(n.exp, g.exp)
            if r is not None:
                return Pow(u, num(r))
        r = _exponential_ratio(n, g)
        if r is not None:
            return Pow(u, num(r))
        kids = n.children()
        if not kids:
            return n
        new = tuple(go(k) for k in kids)
        if new == kids:
            return n
        if isinstance(n, Pow):
            return Pow(new[0], new[1])  # drop print hints such as \sin^2
        return n.rebuild(new)

    return go(e)


def _exponent(e: Expr) -> Expr | None:
    """``a`` for ``e^a`` (or ``\\exp a``)."""
    if isinstance(e, Pow) and e.base == E:
        return e.exp
    if isinstance(e, Apply) and e.fn == "exp":
        return e.args[0]
    return None


def _exponential_ratio(n: Expr, g: Expr) -> Fraction | None:
    """``r`` with ``n = g^r`` for exponentials with numeric bases and whole
    ``r ≠ 0, 1``: ``4^x = (2^x)^2``, ``2^{-x} = (2^x)^{-1}``."""
    if not (isinstance(n, Pow) and isinstance(g, Pow)):
        return None
    a, b = rational(n.base), rational(g.base)
    if a is None or b is None or rational(n.exp) is not None or rational(g.exp) is not None:
        return None
    base = log_ratio(a, b)
    exps = rational(normalize(Frac(n.exp, g.exp)))
    if base is None or exps is None:
        return None
    r = base * exps
    return r if r.denominator == 1 and r not in (0, 1) else None


def _ratio(m: Expr, n: Expr) -> Fraction | None:
    """``m / n`` when it is a whole number at least 2."""
    a, b = rational(m), rational(n)
    if a is None or b is None or b == 0:
        return None
    r = a / b
    return r if r.denominator == 1 and r >= 2 else None


def _direct(f: Expr, g: Expr, dg: Expr, x: Sym, u: Sym) -> Expr | None:
    h = _quotient(f, g, dg, x, u)
    if h is None:
        together = _together(dg)
        if together is not None:
            h = _quotient(f, g, together, x, u)
    return h


def _together(e: Expr) -> Expr | None:
    """A sum of fractions over one denominator, or ``None`` when ``e`` is no
    such sum: ``\\frac{\\sqrt{x + 1}}{2\\sqrt{x - 1}} + \\frac{\\sqrt{x - 1}}{2\\sqrt{x + 1}}
    = \\frac{x}{\\sqrt{x - 1}\\sqrt{x + 1}}`` (``(\\sqrt{w})^2 = w``)."""
    terms = read_sum(e, TIDY)
    if len(terms) < 2:
        return None
    below: dict[str, tuple[Expr, Fraction]] = {}
    for t in terms:
        for base, k in t.factors:
            if isinstance(k, Fraction) and k < 0:
                key = canonical_key(base)
                if key not in below or k < below[key][1]:
                    below[key] = (base, k)
    if not below:
        return None
    den = tuple((base, -k) for base, k in below.values())
    top = normalize(write_sum([Term(t.coef, (*t.factors, *den)) for t in terms]), EXPANDED)
    return normalize(Frac(top, write_sum([Term(Fraction(1), den)])), QUOTIENT)


def _quotient(f: Expr, g: Expr, dg: Expr, x: Sym, u: Sym) -> Expr | None:
    q = normalize(Frac(f, dg), QUOTIENT)
    h: Expr | None = _replace(q, normalize(g, QUOTIENT), u)
    if h is not None and depends(h, x):
        h = _replace(q, g, u)
    if h is not None and depends(h, x):
        h = _even_powers(h, g, x, u)
    if h is None or depends(h, x):
        return None
    return normalize(h, QUOTIENT)


def _even_powers(e: Expr, g: Expr, x: Sym, u: Sym) -> Expr | None:
    """For ``u = \\sqrt{Ax^2 + c}``, ``e`` with each ``x^{2k}`` written as
    ``((u^2 - c)/A)^k``: ``x^2 = u^2 + 4`` for ``u = \\sqrt{x^2 - 4}``; and
    ``|x| = \\sqrt{x^2}`` the same way."""
    radicand: Expr | None = None
    if isinstance(g, Root) and rational(g.index) == 2:
        radicand = g.radicand
    elif isinstance(g, Pow) and rational(g.exp) == Fraction(1, 2):
        radicand = g.base
    p = None if radicand is None else as_poly(radicand, x)
    if p is None or len(p) != 3 or p[1] != 0 or p[2] == 0:
        return None
    c, a = p[0], p[2]
    square = sub(Pow(u, Int(2)), num(c)) if c != 0 else Pow(u, Int(2))
    value = normalize(Frac(square, num(a)), QUOTIENT) if a != 1 else square

    def go(n: Expr) -> Expr:
        if isinstance(n, Pow) and n.base == x:
            k = rational(n.exp)
            if k is not None and k.denominator == 1 and k % 2 == 0:
                half = int(k) // 2
                return bracketed(value) if half == 1 else Pow(bracketed(value), Int(half))
        if isinstance(n, Apply) and n.fn == "abs" and n.args == (x,):
            return Root(value, Int(2))  # |x| = \sqrt{x^2}
        kids = n.children()
        if not kids:
            return n
        new = tuple(go(c) for c in kids)
        return n if new == kids else n.rebuild(new)

    return go(e)


def _inverse(g: Expr, x: Sym, u: Sym) -> tuple[Expr, Expr] | None:
    """``x = φ(u)`` and ``φ'(u)`` for ``u = g(x)``, when ``g`` is linear, a
    root of a linear expression or of a quotient of two, the logarithm of a
    linear expression, or its reciprocal."""
    if isinstance(g, Apply) and g.fn == "ln" and len(g.args) == 1:
        return _log_inverse(g.args[0], x, u)
    if isinstance(g, Frac) and g.num == Int(1):
        return _reciprocal_inverse(g.den, x, u)
    inner, k = g, 1
    if isinstance(g, Root):
        index = rational(g.index)
        if index is None or index.denominator != 1 or index < 2:
            return None
        inner, k = g.radicand, int(index)
        if isinstance(inner, Frac):
            return _quotient_inverse(inner, k, x, u)
    parts = linear_parts(inner, x)
    if parts is None:
        return None
    a, b = parts
    uk: Expr = u if k == 1 else Pow(u, Int(k))
    shifted = uk if rational(b) == 0 else sub(uk, b)
    phi = tidy(shifted if rational(a) == 1 else Frac(shifted, a))
    slope = Int(1) if k == 1 else mul(Int(k), Pow(u, Int(k - 1)))
    dphi = tidy(slope if rational(a) == 1 else Frac(slope, a))
    return phi, dphi


def _quotient_inverse(q: Frac, k: int, x: Sym, u: Sym) -> tuple[Expr, Expr] | None:
    """``u = \\sqrt[k]{\\frac{ax + b}{cx + d}}`` (``ad ≠ bc``): from
    ``u^k (cx + d) = ax + b``, ``x = \\frac{b - du^k}{cu^k - a}``. The map is
    one-to-one where the radicand is real (and ``u ≥ 0`` for even ``k``),
    since the quotient is a Möbius function of ``x``."""
    top, bottom = linear_parts(q.num, x), linear_parts(q.den, x)
    if top is None or bottom is None:
        return None
    (a, b), (c, d) = top, bottom
    if rational(normalize(sub(mul(a, d), mul(b, c)), Options(combine=True))) == 0:
        return None
    uk = Pow(u, Int(k))
    phi = tidy(Frac(tidy(sub(b, mul(d, uk))), tidy(sub(mul(c, uk), a))))
    d_phi = derivative(phi, u)
    if d_phi is None:
        return None
    return phi, normalize(d_phi.result, QUOTIENT)


def _log_inverse(inner: Expr, x: Sym, u: Sym) -> tuple[Expr, Expr] | None:
    """``u = \\ln(ax + b)``: ``x = \\frac{e^u - b}{a}``, ``dx = \\frac{e^u}{a}\\,du``.
    The map is one-to-one from ``ax + b > 0``, where ``\\ln(ax + b)`` (and so
    the integrand) is real, onto all real ``u``."""
    parts = linear_parts(inner, x)
    if parts is None:
        return None
    a, b = parts
    eu = Pow(E, u)
    shifted = eu if rational(b) == 0 else sub(eu, b)
    phi = tidy(shifted if rational(a) == 1 else Frac(shifted, a))
    dphi = tidy(eu if rational(a) == 1 else Frac(eu, a))
    return phi, dphi


def _reciprocal_inverse(inner: Expr, x: Sym, u: Sym) -> tuple[Expr, Expr] | None:
    """``u = \\frac{1}{ax + b}``: ``x = \\frac{u^{-1} - b}{a}``,
    ``dx = -\\frac{1}{au^2}\\,du``; one-to-one on each side of ``x = -b/a``."""
    parts = linear_parts(inner, x)
    if parts is None:
        return None
    a, b = parts
    inv: Expr = Frac(Int(1), u)
    shifted = inv if rational(b) == 0 else sub(inv, b)
    phi = tidy(shifted if rational(a) == 1 else Frac(shifted, a))
    square = Pow(u, Int(2))
    dphi = tidy(Neg(Frac(Int(1), square if rational(a) == 1 else mul(a, square))))
    return phi, dphi


def _by_inverse(f: Expr, g: Expr, x: Sym, u: Sym) -> tuple[Expr, Expr, Expr] | None:
    inv = _inverse(g, x, u)
    if inv is None:
        return None
    phi, dphi = inv
    base = normalize(f, QUOTIENT)
    replaced = _replace(base, g, u)
    if isinstance(g, Root):
        replaced = _replace_root_powers(replaced, g, u)
    h = normalize(mul(substitute(replaced, {x: phi}), dphi), QUOTIENT)
    if depends(h, x):
        return None
    return h, phi, dphi


def _replace_root_powers(e: Expr, g: Root, u: Sym) -> Expr:
    """``(ax + b)^{m/k}`` → ``u^m`` and ``\\sqrt[j]{ax + b}`` → ``u^{k/j}`` for
    ``u = \\sqrt[k]{ax + b}`` (``u ≥ 0`` for even ``k``, so ``\\sqrt{x} = u^2``
    for ``u = \\sqrt[4]{x}``)."""
    k = rational(g.index)
    assert k is not None
    radicand = canonical_key(g.radicand)

    def go(n: Expr) -> Expr:
        if isinstance(n, Pow) and canonical_key(n.base) == radicand:
            m = rational(n.exp)
            if m is not None and (m * k).denominator == 1:
                return Pow(u, num(m * k))
        if isinstance(n, Root) and canonical_key(n.radicand) == radicand:
            j = rational(n.index)  # \\sqrt[j]{ax + b} = u^{k/j}
            if j is not None and j != 0 and (k / j).denominator == 1:
                return u if k == j else Pow(u, num(k / j))
        kids = n.children()
        if not kids:
            return n
        new = tuple(go(c) for c in kids)
        return n if new == kids else n.rebuild(new)

    return go(e)


def _settle_roots(e: Expr) -> Expr:
    """Like terms under a root combined, and ``\\sqrt{w^2} = |w|``, after
    substituting back: ``\\sqrt{u^2 + 1}`` with ``u = \\sqrt{x^2 - 1}`` is
    ``\\sqrt{x^2 - 1 + 1} = |x|``."""
    kids = e.children()
    if not kids:
        return e
    new = tuple(_settle_roots(k) for k in kids)
    out = e if new == kids else e.rebuild(new)
    if isinstance(out, Root) and isinstance(out.radicand, Add):
        radicand = normalize(out.radicand, COMBINE)
        if radicand != out.radicand:
            out = Root(radicand, out.index)
    if (
        isinstance(out, Root)
        and rational(out.index) == 2
        and isinstance(out.radicand, Pow)
        and rational(out.radicand.exp) == 2
    ):
        return Apply("abs", (out.radicand.base,))
    return out


def substitution(node: Integral, search: Search) -> Iterator[Derivation]:
    """``u = g(x)`` for each candidate ``g`` that works."""
    x, f = node.var, node.expr
    u = fresh_symbol(node)
    for g in candidates(f, x):
        d_g = derivative(g, x)
        if d_g is None or rational(d_g.result) == 0:
            continue
        dg = d_g.result
        h = _direct(f, g, dg, x, u)
        inverse: tuple[Expr, Expr] | None = None
        if h is None:
            found = _by_inverse(f, g, x, u)
            if found is None:
                continue
            h, phi, dphi = found
            inverse = (phi, dphi)
        if not depends(h, u) and (rational(h) is None or rational(h) == 0):
            continue  # a constant h is fine: ∫ x^x(1 + ln x) dx = ∫ du
        inner_node = Integral(h, u)
        inner = search.integral(inner_node)
        if inner is None:
            continue
        yield _derivation(node, g, dg, u, inner_node, inner, inverse, search.ctx)


def _derivation(  # noqa: PLR0917 - the parts of one substitution
    node: Integral,
    g: Expr,
    dg: Expr,
    u: Sym,
    inner_node: Integral,
    inner: Derivation,
    inverse: tuple[Expr, Expr] | None,
    ctx: Context,
) -> Derivation:
    x = node.var
    binding = ((u.name, g),)
    if inverse is None:
        params: dict[str, Expr | str] = {"u": u, "g": g, "du": dg, "x": x}
        message = "int-sub-rewrite"
    else:
        phi, dphi = inverse
        params = {"u": u, "g": g, "phi": phi, "dphi": dphi, "x": x}
        message = "int-sub-inverse"
    into = rewrite_step(
        "int.substitution_rewrite", message, node, inner_node, params, cost=0.5, bindings=binding
    )
    back_value = _settle_roots(tidy(substitute(inner.result, {u: g})))
    back = rewrite_step(
        "int.substitution_back",
        "int-sub-back",
        inner.result,
        back_value,
        {"u": u, "g": g},
        cost=0.3,
        level=Level.MINOR,
        bindings=binding,
    )
    tail = tidied(Derivation(inner.result, back_value, (back,), back.cost), ctx)
    children: tuple[Step, ...] = (into, *inner.steps, *tail.steps)
    cost = SUBSTITUTION_COST + inner.cost + tail.cost
    step = goal_step(
        "int.substitution",
        "int-substitution",
        node,
        tail.result,
        children,
        {"u": u, "g": g},
        cost=cost,
        bindings=binding,
    )
    return Derivation(node, tail.result, (step,), cost)


METHOD = Method("int.substitution", SUBSTITUTION_COST, substitution)
