"""Powers and products of trigonometric functions (docs/06 §2.6).

Each method rewrites the integrand with an identity so that a substitution
or the table finishes the job; ``u`` below is one linear argument ``ax + b``
shared by every factor.

* ``int.trig_odd_power``: an odd power of the sine (cosine) keeps one factor
  and turns the rest into the cosine (sine): ``\\sin^3 u = (1 - \\cos^2 u)\\sin u``,
  ready for ``t = \\cos u``. Hyperbolic functions likewise with
  ``\\sinh^2 = \\cosh^2 - 1``.
* ``int.trig_power_reduce``: even powers only: ``\\sin^2 u = \\frac{1 - \\cos 2u}{2}``,
  ``\\cos^2 u = \\frac{1 + \\cos 2u}{2}``; hyperbolic:
  ``\\sinh^2 u = \\frac{\\cosh 2u - 1}{2}``, ``\\cosh^2 u = \\frac{\\cosh 2u + 1}{2}``.
* ``int.tan_power``: ``\\tan^n u = \\tan^{n-2} u(\\sec^2 u - 1)`` (and the cotangent).
* ``int.sec_even``: ``\\sec^{2k} u = (1 + \\tan^2 u)^{k-1}\\sec^2 u``, ready for
  ``t = \\tan u``.
* ``int.tan_odd_sec``: an odd power of the tangent times a secant:
  ``\\tan^{2k+1} u = (\\sec^2 u - 1)^k \\tan u``, ready for ``t = \\sec u``.
* ``int.product_to_sum``: ``\\sin A \\cos B``, ``\\sin A \\sin B``, ``\\cos A \\cos B``
  with different arguments as sums (and the hyperbolic twins, where
  ``\\sinh A \\sinh B = \\frac{\\cosh(A + B) - \\cosh(A - B)}{2}``).
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, field
from fractions import Fraction

from incal.algebra.terms import Options, normalize, read_sum
from incal.core.steps import Derivation, Param
from incal.ir.build import add, mul, num, sub
from incal.ir.nodes import Apply, Eq, Expr, Frac, Int, Integral, Neg, Root, Sym
from incal.ir.normal import canonical_key
from incal.solvers.integral.common import (
    EXPANDED,
    TIDY,
    depends,
    linear_parts,
    power,
    rational,
    rewrite_step,
    tidy,
)
from incal.solvers.integral.rewrite import rewritten
from incal.solvers.integral.search import Method, Search, tidied

_ONE = Int(1)


@dataclass(frozen=True)
class _Monomial:
    """``c · Π fn_i(u)^{n_i}`` with one linear argument ``u``."""

    coef: Fraction
    powers: dict[str, int]
    u: Expr
    roots: dict[str, Fraction] = field(default_factory=dict)
    """Fractional powers (``\\sqrt{\\sin x}``), read only when asked for."""


def _monomial(f: Expr, x: Sym, fractional: bool = False) -> _Monomial | None:
    terms = read_sum(f, TIDY)
    if len(terms) != 1:
        return None
    t = terms[0]
    powers: dict[str, int] = {}
    roots: dict[str, Fraction] = {}
    u: Expr | None = None
    for base, exp in t.factors:
        if not isinstance(base, Apply) or len(base.args) != 1:
            return None
        if not isinstance(exp, Fraction):
            return None
        if exp.denominator != 1 and not fractional:
            return None
        arg = base.args[0]
        if u is None:
            u = arg
        elif canonical_key(arg) != canonical_key(u):
            return None
        if exp.denominator == 1:
            powers[base.fn] = powers.get(base.fn, 0) + int(exp)
        else:
            roots[base.fn] = roots.get(base.fn, Fraction(0)) + exp
    if u is None or linear_parts(u, x) is None or set(powers) & set(roots):
        return None
    return _Monomial(t.coef, powers, u, roots)


def _root_power(name: str, u: Expr, n: Fraction) -> Expr:
    """``\\sin^{p/q} u`` written with a root: ``\\sqrt{\\sin u}``,
    ``\\frac{1}{\\sqrt{\\sin u}}``, ``\\sqrt{\\sin^3 u}``."""
    inner = _fn(name, u)
    if abs(n.numerator) != 1:
        inner = power(inner, Int(abs(n.numerator)))
    r = Root(inner, Int(n.denominator))
    return r if n > 0 else Frac(_ONE, r)


def _fn(name: str, u: Expr) -> Expr:
    return Apply(name, (u,))


def _pow(name: str, u: Expr, n: int) -> Expr:
    return _fn(name, u) if n == 1 else power(_fn(name, u), Int(n))


def _product(m: _Monomial, factors: list[Expr]) -> Expr:
    body = [f for f in factors if f != _ONE]
    if m.coef != 1:
        body.insert(0, num(m.coef))
    return mul(*body) if len(body) > 1 else (body[0] if body else _ONE)


def _rest(m: _Monomial, skip: tuple[str, ...]) -> list[Expr]:
    out = [_pow(name, m.u, n) for name, n in m.powers.items() if name not in skip and n]
    return out + [_root_power(name, m.u, n) for name, n in m.roots.items() if name not in skip]


# -- odd powers ------------------------------------------------------------------------------
_ODD: dict[str, tuple[str, int, int]] = {
    "sin": ("cos", 1, -1),  # sin^2 = 1 - cos^2
    "cos": ("sin", 1, -1),
    "sinh": ("cosh", -1, 1),  # sinh^2 = cosh^2 - 1
    "cosh": ("sinh", 1, 1),  # cosh^2 = 1 + sinh^2
}
"""``fn^2 = c + s·other^2`` as ``(other, c, s)``."""


def _odd_power(node: Integral, search: Search) -> Iterator[Derivation]:
    m = _monomial(node.expr, node.var, fractional=True)
    if m is None:
        return
    names = set(m.powers) | set(m.roots)
    family = {"sin", "cos"} if names <= {"sin", "cos"} else {"sinh", "cosh"}
    if not names <= family:
        return
    for odd in sorted(family):
        n = m.powers.get(odd, 0)
        others = [k for k in m.powers if k != odd and m.powers[k]] + list(m.roots)
        # sin^3 x, sin^3 x cos^2 x; also a negative odd power next to the
        # other function: \\frac{\\sin^2 x}{\\cos x} = \\frac{\\sin^2 x \\cos x}{1 - \\sin^2 x}
        if n % 2 == 0 or n == 1 or (n < 0 and not others):
            continue
        other, c, sign = _ODD[odd]
        square = power(_fn(other, m.u), Int(2))
        if sign > 0:
            identity = add(_ONE, square) if c > 0 else sub(square, _ONE)
        else:
            identity = sub(_ONE, square)
        k = (n - 1) // 2
        factors = [
            identity if k == 1 else power(identity, Int(k)),
            *_rest(m, (odd,)),
            _fn(odd, m.u),
        ]
        g = _product(m, factors)
        out = rewritten(
            node,
            g,
            "int.trig_odd_power",
            "int-trig-odd-power",
            {"fn": _fn(odd, m.u), "other": _fn(other, m.u)},
            search,
            1.0,
        )
        if out is not None:
            yield out
            return


# -- even powers: power reduction ---------------------------------------------------------------
def _power_reduce(node: Integral, search: Search) -> Iterator[Derivation]:
    m = _monomial(node.expr, node.var)
    if m is None or not m.powers:
        return
    if set(m.powers) <= {"sin", "cos"}:
        sin, cos = "sin", "cos"
    elif set(m.powers) <= {"sinh", "cosh"}:
        sin, cos = "sinh", "cosh"
    else:
        return
    if any(n < 0 or n % 2 for n in m.powers.values()):
        return
    double = tidy(mul(Int(2), m.u))
    cos2 = _fn(cos, double)
    # \sin^2 u = \frac{1 - \cos 2u}{2}, but \sinh^2 u = \frac{\cosh 2u - 1}{2}
    sin_half = Frac(sub(_ONE, cos2) if sin == "sin" else sub(cos2, _ONE), Int(2))
    cos_half = Frac(add(_ONE, cos2) if sin == "sin" else add(cos2, _ONE), Int(2))
    factors: list[Expr] = []
    for name, n in m.powers.items():
        half = sin_half if name == sin else cos_half
        factors.append(half if n == 2 else power(half, Int(n // 2)))
    g = _product(m, factors)
    params: dict[str, Param] = {
        "sin2": Eq(power(_fn(sin, m.u), Int(2)), sin_half),
        "cos2": Eq(power(_fn(cos, m.u), Int(2)), cos_half),
    }
    out = rewritten(node, g, "int.trig_power_reduce", "int-trig-power-reduce", params, search, 1.2)
    if out is not None:
        yield out


# -- tangent, cotangent, secant ---------------------------------------------------------------
def _tan_power(node: Integral, search: Search) -> Iterator[Derivation]:
    m = _monomial(node.expr, node.var)
    if m is None:
        return
    name = "tan" if "tan" in m.powers else "cot"
    partner = "sec" if name == "tan" else "csc"
    n = m.powers.get(name, 0)
    if n < 2 or not set(m.powers) <= {name, partner} or (n % 2 and m.powers.get(partner, 0)):
        return  # tan^3 x sec x: the odd-tangent method keeps sec x tan x
    identity = sub(power(_fn(partner, m.u), Int(2)), _ONE)
    factors = [_pow(name, m.u, n - 2), identity] if n > 2 else [identity]
    factors.extend(_rest(m, (name,)))
    g = _product(m, factors)
    out = rewritten(node, g, "int.tan_power", "int-tan-power", {"fn": _fn(name, m.u)}, search, 1.0)
    if out is not None:
        yield out


def _sec_even(node: Integral, search: Search) -> Iterator[Derivation]:
    m = _monomial(node.expr, node.var)
    if m is None or not set(m.powers) <= {"sec", "tan"}:
        return
    n = m.powers.get("sec", 0)
    if n < 4 or n % 2 or m.powers.get("tan", 0) < 0:
        return
    k = n // 2
    identity = add(_ONE, power(_fn("tan", m.u), Int(2)))
    factors = [
        power(identity, Int(k - 1)) if k > 2 else identity,
        *_rest(m, ("sec",)),
        power(_fn("sec", m.u), Int(2)),
    ]
    g = _product(m, factors)
    out = rewritten(node, g, "int.sec_even", "int-sec-even", {"u": m.u}, search, 1.0)
    if out is not None:
        yield out


def _tan_odd_sec(node: Integral, search: Search) -> Iterator[Derivation]:
    m = _monomial(node.expr, node.var)
    if m is None or set(m.powers) != {"sec", "tan"}:
        return
    t, s = m.powers["tan"], m.powers["sec"]
    if t < 3 or t % 2 == 0 or s < 1:
        return
    k = (t - 1) // 2
    identity = sub(power(_fn("sec", m.u), Int(2)), _ONE)
    factors = [
        power(identity, Int(k)) if k > 1 else identity,
        _pow("sec", m.u, s - 1) if s > 1 else _ONE,
        _fn("sec", m.u),
        _fn("tan", m.u),
    ]
    g = _product(m, factors)
    out = rewritten(node, g, "int.tan_odd_sec", "int-tan-odd-sec", {"u": m.u}, search, 1.0)
    if out is not None:
        yield out


# -- products with different arguments ---------------------------------------------------------
def _product_to_sum(node: Integral, search: Search) -> Iterator[Derivation]:
    """Two factors become a sum; with a third factor (``\\cos x\\cos 2x\\cos 3x``)
    the first pair with different arguments becomes a sum and the third
    factor is multiplied in, leaving products of two."""
    x, f = node.var, node.expr
    terms = read_sum(f, TIDY)
    if len(terms) != 1 or len(terms[0].factors) not in (2, 3):
        return
    t = terms[0]
    funcs: list[Apply] = []
    for base, exp in t.factors:
        if exp != 1 or not isinstance(base, Apply) or len(base.args) != 1:
            return
        if linear_parts(base.args[0], x) is None or not depends(base, x):
            return
        funcs.append(base)
    names = {b.fn for b in funcs}
    hyperbolic = names <= {"sinh", "cosh"}
    if not hyperbolic and not names <= {"sin", "cos"}:
        return
    pairs = [
        (i, j)
        for i in range(len(funcs))
        for j in range(i + 1, len(funcs))
        if canonical_key(funcs[i].args[0]) != canonical_key(funcs[j].args[0])
    ]
    if not pairs:
        return
    i, j = pairs[0]
    inner = _pair_sum(funcs[i], funcs[j], x, hyperbolic)
    rest = [b for k, b in enumerate(funcs) if k not in (i, j)]
    if rest:
        g = add(*(tidy(mul(num(t.coef / 2 * sign), term, *rest)) for sign, term in inner))
    else:
        both = add(*(term if sign > 0 else Neg(term) for sign, term in inner))
        g = tidy(mul(num(t.coef / 2), both)) if t.coef != 2 else both
    out = rewritten(node, g, "int.product_to_sum", "int-product-to-sum", {}, search, 1.0)
    if out is not None:
        yield out


def _pair_sum(b1: Apply, b2: Apply, x: Sym, hyperbolic: bool) -> list[tuple[int, Expr]]:
    """``2·b1·b2`` as signed terms: ``2\\sin A\\cos B = \\sin(A + B) + \\sin(A - B)``."""
    sin, cos = ("sinh", "cosh") if hyperbolic else ("sin", "cos")
    a, b = b1.args[0], b2.args[0]
    if b1.fn == cos and b2.fn == sin:
        b1, b2, a, b = b2, b1, b, a
    total, diff = normalize(add(a, b), EXPANDED), normalize(sub(a, b), EXPANDED)
    flip = _negative_slope(diff, x)  # sin(A - B) = -sin(B - A), cos(A - B) = cos(B - A)
    if flip:
        diff = normalize(sub(b, a), EXPANDED)
    if b1.fn == sin and b2.fn == cos:  # sin A cos B = (sin(A+B) + sin(A-B))/2, sinh too
        return [(1, _fn(sin, total)), (-1 if flip else 1, _fn(sin, diff))]
    if b1.fn == sin and hyperbolic:  # sinh A sinh B = (cosh(A+B) - cosh(A-B))/2
        return [(1, _fn(cos, total)), (-1, _fn(cos, diff))]
    if b1.fn == sin:  # sin A sin B = (cos(A-B) - cos(A+B))/2
        return [(1, _fn(cos, diff)), (-1, _fn(cos, total))]
    return [(1, _fn(cos, diff)), (1, _fn(cos, total))]  # cos A cos B, cosh too


def _negative_slope(u: Expr, x: Sym) -> bool:
    parts = linear_parts(u, x)
    slope = None if parts is None else rational(parts[0])
    return slope is not None and slope < 0


# -- reciprocals and sines/cosines -------------------------------------------------------------
_RECIPROCAL = {"sec": "cos", "csc": "sin", "cot": "tan", "tan": "cot", "cos": "sec", "sin": "csc"}
_SINCOS: dict[str, tuple[str | None, str | None]] = {
    "tan": ("sin", "cos"),
    "cot": ("cos", "sin"),
    "sec": (None, "cos"),
    "csc": (None, "sin"),
}


def _reciprocal(node: Integral, search: Search) -> Iterator[Derivation]:
    """``\\frac{1}{\\sec u} = \\cos u`` and the other reciprocal identities."""
    terms = read_sum(node.expr, TIDY)
    if len(terms) != 1:
        return
    t = terms[0]
    changed = False
    factors: list[tuple[Expr, object]] = []
    for base, exp in t.factors:
        if (
            isinstance(base, Apply)
            and base.fn in ("sec", "csc", "cot")
            and isinstance(exp, Fraction)
            and exp < 0
        ):
            factors.append((_fn(_RECIPROCAL[base.fn], base.args[0]), -exp))
            changed = True
        else:
            factors.append((base, exp))
    if not changed:
        return
    g = tidy(mul(num(t.coef), *(_power_of(b, e) for b, e in factors)))
    out = rewritten(node, g, "int.reciprocal_trig", "int-reciprocal-trig", {}, search, 0.5)
    if out is not None:
        yield out


def _power_of(base: Expr, exp: object) -> Expr:
    if isinstance(exp, Fraction):
        return base if exp == 1 else power(base, num(exp))
    assert isinstance(exp, Expr)
    return power(base, exp)


def _sin_cos(node: Integral, search: Search) -> Iterator[Derivation]:
    """Write tangents, cotangents, secants and cosecants with sines and
    cosines (a last resort for mixed products such as ``\\sin x\\tan x``)."""
    x, f = node.var, node.expr
    terms = read_sum(f, TIDY)
    if len(terms) != 1:
        return
    t = terms[0]
    names = {b.fn for b, _ in t.factors if isinstance(b, Apply)}
    if not names & set(_SINCOS) or len(t.factors) < 2:
        return
    out_factors: list[Expr] = []
    for base, exp in t.factors:
        if isinstance(base, Apply) and base.fn in _SINCOS and depends(base, x):
            top, bottom = _SINCOS[base.fn]
            u = base.args[0]
            ratio = Frac(_fn(top, u) if top else Int(1), _fn(bottom, u) if bottom else Int(1))
            out_factors.append(_power_of(ratio, exp))
        else:
            out_factors.append(_power_of(base, exp))
    g = normalize(mul(num(t.coef), *out_factors), Options(combine=True, cancel=True))
    if canonical_key(g) == canonical_key(f):
        return
    out = rewritten(node, g, "int.sin_cos", "int-sin-cos", {}, search, 1.5)
    if out is not None:
        yield out


# -- reduction formulas -----------------------------------------------------------------------
def _sec_reduction(node: Integral, search: Search) -> Iterator[Derivation]:
    """The reduction formula, for ``n ≥ 3``:
    ``\\int \\sec^n u\\,du = \\frac{\\sec^{n-2} u\\tan u}{n-1}
    + \\frac{n-2}{n-1}\\int \\sec^{n-2} u\\,du`` (the cosecant likewise, with
    ``-\\csc^{n-2} u\\cot u``)."""
    x = node.var
    m = _monomial(node.expr, x)
    if m is None or len(m.powers) != 1:
        return
    ((name, n),) = m.powers.items()
    if name not in ("sec", "csc") or n < 3:
        return
    parts = linear_parts(m.u, x)
    assert parts is not None
    a = parts[0]
    partner = "tan" if name == "sec" else "cot"
    k = Fraction(1, n - 1)
    boundary = mul(_pow(name, m.u, n - 2), _fn(partner, m.u))
    over = Frac(boundary, mul(num(n - 1), a)) if rational(a) != 1 else Frac(boundary, num(n - 1))
    first: Expr = Neg(over) if name == "csc" else over
    rest = mul(num(k * (n - 2)), Integral(_pow(name, m.u, n - 2), x))
    after = tidy(mul(num(m.coef), add(first, rest)))
    v, u = Sym("n"), Sym("u")
    edge: Expr = Frac(mul(power(_fn(name, u), sub(v, Int(2))), _fn(partner, u)), sub(v, Int(1)))
    formula = Eq(
        Integral(power(_fn(name, u), v), u),
        add(
            Neg(edge) if name == "csc" else edge,
            mul(
                Frac(sub(v, Int(2)), sub(v, Int(1))),
                Integral(power(_fn(name, u), sub(v, Int(2))), u),
            ),
        ),
    )
    step = rewrite_step(
        "int.sec_reduction", "int-sec-reduction", node, after, {"formula": formula}, cost=1.5
    )
    rest_d = search.everything(after)
    if rest_d is None:
        return
    yield tidied(Derivation(node, after, (step,), step.cost).then(rest_d), search.ctx)


METHODS = [
    Method("int.reciprocal_trig", 0.5, _reciprocal),
    Method("int.sec_reduction", 1.5, _sec_reduction),
    Method("int.sin_cos", 1.5, _sin_cos),
    Method("int.trig_odd_power", 1.0, _odd_power),
    Method("int.tan_power", 1.0, _tan_power),
    Method("int.sec_even", 1.0, _sec_even),
    Method("int.tan_odd_sec", 1.0, _tan_odd_sec),
    Method("int.product_to_sum", 1.0, _product_to_sum),
    Method("int.trig_power_reduce", 1.2, _power_reduce),
]
