"""Rational functions of the sine and cosine that the identities of
:mod:`.trigrational` do not reduce (docs/06 §2.6, T1 "Weierstrass").

* ``int.harmonic_form``: ``a\\sin u + b\\cos u = R\\sin(u + φ)`` with
  ``R = \\sqrt{a^2 + b^2}``, ``\\cos φ = a/R``, ``\\sin φ = b/R`` (a minus sign
  in front when ``a < 0``), for ``\\frac{c}{(a\\sin u + b\\cos u)^n}``: the
  integrand becomes a power of ``\\csc(u + φ)``.
* ``int.weierstrass``: the substitution ``t = \\tan\\frac{u}{2}`` (``u`` linear
  in ``x``), with ``\\sin u = \\frac{2t}{1 + t^2}``, ``\\cos u = \\frac{1 - t^2}{1 +
  t^2}`` and ``du = \\frac{2}{1 + t^2}\\,dt``, turns every rational function of
  ``\\sin u`` and ``\\cos u`` into a rational function of ``t``. It is the
  last resort (the highest cost of the trigonometric methods), offered for
  a sum in a denominator such as ``\\frac{1}{2 + \\cos x}``.

**Branch.** ``t = \\tan\\frac{u}{2}`` maps ``-π < u < π`` one-to-one onto all
real ``t``; the steps state ``|u| < π`` as their condition (the verifier
checks them there). The antiderivative found, ``F(\\tan\\frac{u}{2})``, has
the right derivative wherever ``\\cos\\frac{u}{2} ≠ 0``, so it is an
antiderivative on every interval ``(-π + 2kπ, π + 2kπ)``, with a different
constant on each; it may jump at ``u = π + 2kπ`` (``\\frac{2}{\\sqrt{3}}
\\arctan\\frac{\\tan(x/2)}{\\sqrt{3}}`` for ``\\frac{1}{2 + \\cos x}``), which is
why a definite integral across such a point is not done with it (see
:mod:`.definite`).
"""

from __future__ import annotations

from collections.abc import Iterator
from fractions import Fraction
from math import gcd, lcm

from incal.algebra import poly
from incal.algebra.poly import Poly
from incal.algebra.values import PI, _arctan, surd_expr, surd_of
from incal.core.steps import Derivation, Level, Param, Step
from incal.ir.build import add, mul, num, sub
from incal.ir.nodes import Add, Apply, Eq, Expr, Frac, Int, Integral, Lt, Mul, Neg, Pow, Sym
from incal.ir.normal import canonical_key
from incal.ir.subst import substitute
from incal.solvers.integral.common import (
    depends,
    fresh_symbol,
    goal_step,
    linear_parts,
    poly_expr,
    rational,
    rewrite_step,
    tidy,
)
from incal.solvers.integral.rewrite import rewritten
from incal.solvers.integral.search import Method, Search, tidied
from incal.solvers.integral.table import sqrt_rational

TRIG = ("sin", "cos", "tan", "cot", "sec", "csc")
WEIERSTRASS_COST = 3.5
HARMONIC_COST = 1.0
MAX_DEGREE = 4
"""Rational functions of ``t`` with a denominator of higher degree are not
offered (partial fractions could not finish them)."""

Rat = tuple[Poly, Poly]
"""``N(t) / D(t)``."""

_ONE: Poly = (Fraction(1),)
_PLUS: Poly = (Fraction(1), Fraction(0), Fraction(1))
"""``1 + t^2``."""
_MINUS: Poly = (Fraction(1), Fraction(0), Fraction(-1))
"""``1 - t^2``."""
_TWO_T: Poly = (Fraction(0), Fraction(2))
"""``2t``."""

_HALF_ANGLE: dict[str, Rat] = {
    "sin": (_TWO_T, _PLUS),
    "cos": (_MINUS, _PLUS),
    "tan": (_TWO_T, _MINUS),
    "cot": (_MINUS, _TWO_T),
    "sec": (_PLUS, _MINUS),
    "csc": (_PLUS, _TWO_T),
}
"""Each function of ``u`` as a rational function of ``t = \\tan\\frac{u}{2}``."""


# -- the angle -----------------------------------------------------------------------------
def _angle(f: Expr, x: Sym) -> Expr | None:
    """The argument ``u`` (linear in ``x`` with a rational slope) shared by
    every trigonometric function in ``f``."""
    found: Expr | None = None
    for _, n in f.walk():
        if isinstance(n, Apply) and n.fn in TRIG and len(n.args) == 1:
            if found is None:
                found = n.args[0]
            elif canonical_key(n.args[0]) != canonical_key(found):
                return None
    if found is None:
        return None
    parts = linear_parts(found, x)
    if parts is None or rational(parts[0]) is None:
        return None
    return found


def _sum_below(e: Expr, x: Sym) -> bool:
    """A sum that depends on ``x`` in a denominator."""
    for _, n in e.walk():
        if isinstance(n, Frac) and any(
            isinstance(m, Add) and depends(m, x) for _, m in n.den.walk()
        ):
            return True
        if isinstance(n, Pow) and isinstance(n.base, Add) and depends(n.base, x):
            k = rational(n.exp)
            if k is not None and k < 0:
                return True
    return False


# -- rational functions of t ----------------------------------------------------------------
def _read(e: Expr, u: Expr, x: Sym) -> Rat | None:
    """``e`` as a rational function of ``t = \\tan\\frac{u}{2}`` (over the
    rationals), or ``None``."""
    if not depends(e, x):
        v = rational(e)
        return None if v is None else (poly.trim([v]), _ONE)
    if isinstance(e, Apply):
        if e.fn not in _HALF_ANGLE or len(e.args) != 1:
            return None
        if canonical_key(e.args[0]) != canonical_key(u):
            return None
        return _HALF_ANGLE[e.fn]
    if isinstance(e, Add):
        acc: Rat = ((), _ONE)
        for t in e.terms:
            r = _read(t, u, x)
            if r is None:
                return None
            acc = _add(acc, r)
        return acc
    if isinstance(e, Neg):
        r = _read(e.arg, u, x)
        return None if r is None else (poly.scale(r[0], Fraction(-1)), r[1])
    if isinstance(e, Mul):
        acc = (_ONE, _ONE)
        for t in e.factors:
            r = _read(t, u, x)
            if r is None:
                return None
            acc = (poly.mul(acc[0], r[0]), poly.mul(acc[1], r[1]))
        return acc
    if isinstance(e, Frac):
        a, b = _read(e.num, u, x), _read(e.den, u, x)
        if a is None or b is None or not b[0]:
            return None
        return poly.mul(a[0], b[1]), poly.mul(a[1], b[0])
    if isinstance(e, Pow):
        k = rational(e.exp)
        base = _read(e.base, u, x) if k is not None and k.denominator == 1 else None
        if base is None or k is None or abs(k) > MAX_DEGREE:
            return None
        top, bottom = base
        if k < 0:
            if not top:
                return None
            top, bottom = bottom, top
        return poly.power(top, abs(int(k))), poly.power(bottom, abs(int(k)))
    return None


def _add(a: Rat, b: Rat) -> Rat:
    return poly.add(poly.mul(a[0], b[1]), poly.mul(b[0], a[1])), poly.mul(a[1], b[1])


def _reduced(r: Rat) -> Rat:
    """``N/D`` in lowest terms with integer coefficients, ``D`` primitive
    with a positive leading coefficient."""
    top, bottom = r
    g = poly.gcd(top, bottom)
    top, bottom = poly.divide(top, g)[0], poly.divide(bottom, g)[0]
    scale = Fraction(lcm(*(c.denominator for c in bottom)))
    ints = [int(c * scale) for c in bottom]
    common = 0
    for c in ints:
        common = gcd(common, c)
    scale /= common if ints[-1] > 0 else -common
    return poly.scale(top, scale), poly.scale(bottom, scale)


def _rational_expr(r: Rat, t: Sym) -> Expr:
    """``\\frac{N(t)}{D(t)}`` as written: whole coefficients, the sign of a
    negative numerator in front."""
    top, bottom = r
    scale = Fraction(lcm(*(c.denominator for c in top)))
    top, bottom = poly.scale(top, scale), poly.scale(bottom, scale)
    negative = top[-1] < 0
    if negative:
        top = poly.scale(top, Fraction(-1))
    body: Expr = Frac(poly_expr(top, t), poly_expr(bottom, t))
    if poly.degree(bottom) == 0:
        body = poly_expr(poly.scale(top, 1 / bottom[0]), t)
    return Neg(body) if negative else body


# -- the Weierstrass substitution -----------------------------------------------------------
def weierstrass(node: Integral, search: Search) -> Iterator[Derivation]:
    """``t = \\tan\\frac{u}{2}`` for an integrand that is a rational function
    of ``\\sin u`` and ``\\cos u`` with a sum in a denominator."""
    x, f = node.var, node.expr
    if not _sum_below(f, x):
        return
    u = _angle(f, x)
    if u is None:
        return
    r = _read(f, u, x)
    if r is None or not r[0]:
        return
    parts = linear_parts(u, x)
    assert parts is not None
    slope = rational(parts[0])
    assert slope is not None
    # dx = \frac{2}{a(1 + t^2)} dt for u = ax + b
    integrand = _reduced((poly.scale(r[0], 2 / slope), poly.mul(r[1], _PLUS)))
    if poly.degree(integrand[1]) > MAX_DEGREE or poly.degree(integrand[1]) < 1:
        return
    t = fresh_symbol(node, ("t", "s", "v", "w"))
    inner_node = Integral(_rational_expr(integrand, t), t)
    inner = search.integral(inner_node)
    if inner is None:
        return
    yield _derivation(node, u, slope, t, inner_node, inner, search)


def _half(u: Expr) -> Expr:
    return tidy(Frac(u, Int(2)))


def _derivation(  # noqa: PLR0917 - the parts of one substitution
    node: Integral,
    u: Expr,
    slope: Fraction,
    t: Sym,
    inner_node: Integral,
    inner: Derivation,
    search: Search,
) -> Derivation:
    x = node.var
    value = Apply("tan", (_half(u),))
    binding = ((t.name, value),)
    branch = (Lt(Apply("abs", (u,)), PI),)
    plus = add(Int(1), Pow(t, Int(2)))
    params: dict[str, Param] = {
        "t": t,
        "x": x,
        "value": value,
        "sin": Eq(Apply("sin", (u,)), Frac(mul(Int(2), t), plus)),
        "cos": Eq(Apply("cos", (u,)), Frac(sub(Int(1), Pow(t, Int(2))), plus)),
        "dx": tidy(Frac(num(2 / slope), plus)),
        "branch": branch[0],
    }
    into = rewrite_step(
        "int.weierstrass_rewrite",
        "int-weierstrass-rewrite",
        node,
        inner_node,
        params,
        cost=0.8,
        bindings=binding,
        conditions=branch,
    )
    back_value = tidy(substitute(inner.result, {t: value}))
    back = rewrite_step(
        "int.weierstrass_back",
        "int-weierstrass-back",
        inner.result,
        back_value,
        {"t": t, "value": value},
        cost=0.3,
        level=Level.MINOR,
        bindings=binding,
        conditions=branch,
    )
    tail = tidied(Derivation(inner.result, back_value, (back,), back.cost), search.ctx)
    children: tuple[Step, ...] = (into, *inner.steps, *tail.steps)
    cost = WEIERSTRASS_COST + inner.cost + tail.cost
    step = goal_step(
        "int.weierstrass",
        "int-weierstrass",
        node,
        tail.result,
        children,
        {"t": t, "value": value},
        cost=cost,
        bindings=binding,
    )
    return Derivation(node, tail.result, (step,), cost)


# -- the harmonic form -----------------------------------------------------------------------
def harmonic(s: Expr, x: Sym) -> Expr | None:
    """``a\\sin u + b\\cos u`` (``a``, ``b`` numbers ``c\\sqrt{n}`` with
    ``a^2 + b^2`` rational, ``u`` linear) as ``±R\\sin(u + φ)``, ``R > 0``,
    ``φ = \\arctan\\frac{b}{a}`` (an exact angle where there is one)."""
    if not isinstance(s, Add) or len(s.terms) != 2:
        return None
    coef: dict[str, tuple[Fraction, int]] = {}
    angle: Expr | None = None
    for term in s.terms:
        found = _times_function(term)
        if found is None:
            return None
        c, fn, arg = found
        if fn in coef or (angle is not None and canonical_key(arg) != canonical_key(angle)):
            return None
        coef[fn] = c
        angle = arg
    if set(coef) != {"sin", "cos"} or angle is None or linear_parts(angle, x) is None:
        return None
    (a0, an), (b0, bn) = coef["sin"], coef["cos"]
    r_squared = a0 * a0 * an + b0 * b0 * bn
    ratio = surd_of(tidy(Frac(surd_expr(coef["cos"]), surd_expr(coef["sin"]))))
    if ratio is None:
        return None
    k = _arctan(ratio)
    phi: Expr = Apply("arctan", (surd_expr(ratio),)) if k is None else _pi_times(k)
    shifted = tidy(add(angle, phi))
    body = mul(surd_expr(sqrt_rational(r_squared)), Apply("sin", (shifted,)))
    return Neg(body) if a0 < 0 else body


def _pi_times(k: Fraction) -> Expr:
    p, q = abs(k.numerator), k.denominator
    top = PI if p == 1 else mul(Int(p), PI)
    body = top if q == 1 else Frac(top, Int(q))
    return Neg(body) if k < 0 else body


def _times_function(term: Expr) -> tuple[tuple[Fraction, int], str, Expr] | None:
    """``c\\sin u`` or ``c\\cos u`` with ``c = c_0\\sqrt{n} ≠ 0``."""
    sign = Fraction(1)
    if isinstance(term, Neg):
        sign, term = Fraction(-1), term.arg
    factors = term.factors if isinstance(term, Mul) else (term,)
    funcs = [f for f in factors if isinstance(f, Apply) and f.fn in ("sin", "cos")]
    if len(funcs) != 1 or len(funcs[0].args) != 1:
        return None
    rest = [f for f in factors if f is not funcs[0]]
    c = surd_of(mul(*rest)) if rest else (Fraction(1), 1)
    if c is None or c[0] == 0:
        return None
    return (sign * c[0], c[1]), funcs[0].fn, funcs[0].args[0]


def _harmonic_form(node: Integral, search: Search) -> Iterator[Derivation]:
    """``\\frac{c}{(a\\sin u + b\\cos u)^n}`` with the harmonic form below."""
    x, f = node.var, node.expr
    if not isinstance(f, Frac) or depends(f.num, x):
        return
    den = f.den
    base = den.base if isinstance(den, Pow) else den
    form = harmonic(base, x)
    if form is None:
        return
    g = Frac(f.num, Pow(form, den.exp) if isinstance(den, Pow) else form)
    params: dict[str, Param] = {"identity": Eq(base, form)}
    out = rewritten(
        node, g, "int.harmonic_form", "int-harmonic-form", params, search, HARMONIC_COST
    )
    if out is not None:
        yield out


METHODS = [
    Method("int.harmonic_form", HARMONIC_COST, _harmonic_form),
    Method("int.weierstrass", WEIERSTRASS_COST, weierstrass),
]
