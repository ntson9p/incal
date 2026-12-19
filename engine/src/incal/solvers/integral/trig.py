"""Powers and products of trigonometric functions (docs/06 §2.6).

Each method rewrites the integrand with an identity so that a substitution
or the table finishes the job; ``u`` below is one linear argument ``ax + b``
shared by every factor.

* ``int.trig_odd_power``: an odd power of the sine (cosine) keeps one factor
  and turns the rest into the cosine (sine): ``\\sin^3 u = (1 - \\cos^2 u)\\sin u``,
  ready for ``t = \\cos u``. Hyperbolic functions likewise with
  ``\\sinh^2 = \\cosh^2 - 1``.
* ``int.trig_power_reduce``: even powers only: ``\\sin^2 u = \\frac{1 - \\cos 2u}{2}``,
  ``\\cos^2 u = \\frac{1 + \\cos 2u}{2}``.
* ``int.tan_power``: ``\\tan^n u = \\tan^{n-2} u(\\sec^2 u - 1)`` (and the cotangent).
* ``int.sec_even``: ``\\sec^{2k} u = (1 + \\tan^2 u)^{k-1}\\sec^2 u``, ready for
  ``t = \\tan u``.
* ``int.tan_odd_sec``: an odd power of the tangent times a secant:
  ``\\tan^{2k+1} u = (\\sec^2 u - 1)^k \\tan u``, ready for ``t = \\sec u``.
* ``int.product_to_sum``: ``\\sin A \\cos B``, ``\\sin A \\sin B``, ``\\cos A \\cos B``
  with different arguments as sums.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from fractions import Fraction

from incal.algebra.terms import read_sum
from incal.core.steps import Derivation, Param
from incal.ir.build import add, mul, num, sub
from incal.ir.nodes import Apply, Eq, Expr, Frac, Int, Integral, Pow, Sym
from incal.ir.normal import canonical_key
from incal.solvers.integral.common import TIDY, depends, linear_parts, tidy
from incal.solvers.integral.rewrite import rewritten
from incal.solvers.integral.search import Method, Search

_ONE = Int(1)


@dataclass(frozen=True)
class _Monomial:
    """``c · Π fn_i(u)^{n_i}`` with one linear argument ``u``."""

    coef: Fraction
    powers: dict[str, int]
    u: Expr


def _monomial(f: Expr, x: Sym) -> _Monomial | None:
    terms = read_sum(f, TIDY)
    if len(terms) != 1:
        return None
    t = terms[0]
    powers: dict[str, int] = {}
    u: Expr | None = None
    for base, exp in t.factors:
        if not isinstance(base, Apply) or len(base.args) != 1:
            return None
        if not isinstance(exp, Fraction) or exp.denominator != 1:
            return None
        arg = base.args[0]
        if u is None:
            u = arg
        elif canonical_key(arg) != canonical_key(u):
            return None
        powers[base.fn] = powers.get(base.fn, 0) + int(exp)
    if u is None or linear_parts(u, x) is None:
        return None
    return _Monomial(t.coef, powers, u)


def _fn(name: str, u: Expr) -> Expr:
    return Apply(name, (u,))


def _pow(name: str, u: Expr, n: int) -> Expr:
    return _fn(name, u) if n == 1 else Pow(_fn(name, u), Int(n))


def _product(m: _Monomial, factors: list[Expr]) -> Expr:
    body = [f for f in factors if f != _ONE]
    if m.coef != 1:
        body.insert(0, num(m.coef))
    return mul(*body) if len(body) > 1 else (body[0] if body else _ONE)


def _rest(m: _Monomial, skip: tuple[str, ...]) -> list[Expr]:
    return [_pow(name, m.u, n) for name, n in m.powers.items() if name not in skip and n]


# -- odd powers ------------------------------------------------------------------------------
_ODD: dict[str, tuple[str, int, int]] = {
    "sin": ("cos", 1, -1),  # sin^2 = 1 - cos^2
    "cos": ("sin", 1, -1),
    "sinh": ("cosh", -1, 1),  # sinh^2 = cosh^2 - 1
    "cosh": ("sinh", 1, 1),  # cosh^2 = 1 + sinh^2
}
"""``fn^2 = c + s·other^2`` as ``(other, c, s)``."""


def _odd_power(node: Integral, search: Search) -> Iterator[Derivation]:
    m = _monomial(node.expr, node.var)
    if m is None:
        return
    family = {"sin", "cos"} if set(m.powers) <= {"sin", "cos"} else {"sinh", "cosh"}
    if not set(m.powers) <= family:
        return
    for odd in sorted(family):
        n = m.powers.get(odd, 0)
        if n < 3 or n % 2 == 0:
            continue
        other, c, sign = _ODD[odd]
        square = Pow(_fn(other, m.u), Int(2))
        if sign > 0:
            identity = add(_ONE, square) if c > 0 else sub(square, _ONE)
        else:
            identity = sub(_ONE, square)
        k = (n - 1) // 2
        factors = [Pow(identity, Int(k)) if k > 1 else identity, *_rest(m, (odd,)), _fn(odd, m.u)]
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
    if m is None or not set(m.powers) <= {"sin", "cos"}:
        return
    if any(n < 0 or n % 2 for n in m.powers.values()) or not m.powers:
        return
    double = tidy(mul(Int(2), m.u))
    cos2 = _fn("cos", double)
    factors: list[Expr] = []
    for name, n in m.powers.items():
        half = Frac(sub(_ONE, cos2) if name == "sin" else add(_ONE, cos2), Int(2))
        factors.append(half if n == 2 else Pow(half, Int(n // 2)))
    g = _product(m, factors)
    params: dict[str, Param] = {
        "sin2": Eq(Pow(_fn("sin", m.u), Int(2)), Frac(sub(_ONE, cos2), Int(2))),
        "cos2": Eq(Pow(_fn("cos", m.u), Int(2)), Frac(add(_ONE, cos2), Int(2))),
    }
    out = rewritten(node, g, "int.trig_power_reduce", "int-trig-power-reduce", params, search, 1.2)
    if out is not None:
        yield out


# -- tangent, cotangent, secant ---------------------------------------------------------------
def _tan_power(node: Integral, search: Search) -> Iterator[Derivation]:
    m = _monomial(node.expr, node.var)
    if m is None or len(m.powers) != 1:
        return
    ((name, n),) = m.powers.items()
    if name not in ("tan", "cot") or n < 2:
        return
    partner = "sec" if name == "tan" else "csc"
    identity = sub(Pow(_fn(partner, m.u), Int(2)), _ONE)
    factors = [_pow(name, m.u, n - 2), identity] if n > 2 else [identity]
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
    identity = add(_ONE, Pow(_fn("tan", m.u), Int(2)))
    factors = [
        Pow(identity, Int(k - 1)) if k > 2 else identity,
        *_rest(m, ("sec",)),
        Pow(_fn("sec", m.u), Int(2)),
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
    identity = sub(Pow(_fn("sec", m.u), Int(2)), _ONE)
    factors = [
        Pow(identity, Int(k)) if k > 1 else identity,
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
    x, f = node.var, node.expr
    terms = read_sum(f, TIDY)
    if len(terms) != 1 or len(terms[0].factors) != 2:
        return
    t = terms[0]
    (b1, e1), (b2, e2) = t.factors
    if e1 != 1 or e2 != 1 or not isinstance(b1, Apply) or not isinstance(b2, Apply):
        return
    if {b1.fn, b2.fn} - {"sin", "cos"}:
        return
    a, b = b1.args[0], b2.args[0]
    if linear_parts(a, x) is None or linear_parts(b, x) is None:
        return
    if canonical_key(a) == canonical_key(b) or not depends(a, x):
        return
    if b1.fn == "cos" and b2.fn == "sin":
        b1, b2, a, b = b2, b1, b, a
    diff, total = tidy(sub(a, b)), tidy(add(a, b))
    if b1.fn == "sin" and b2.fn == "cos":  # sin A cos B = (sin(A+B) + sin(A-B))/2
        inner = add(_fn("sin", total), _fn("sin", diff))
    elif b1.fn == "sin":  # sin A sin B = (cos(A-B) - cos(A+B))/2
        inner = sub(_fn("cos", diff), _fn("cos", total))
    else:  # cos A cos B = (cos(A-B) + cos(A+B))/2
        inner = add(_fn("cos", diff), _fn("cos", total))
    g = tidy(mul(num(t.coef / 2), inner)) if t.coef != 2 else inner
    out = rewritten(node, g, "int.product_to_sum", "int-product-to-sum", {}, search, 1.0)
    if out is not None:
        yield out


METHODS = [
    Method("int.trig_odd_power", 1.0, _odd_power),
    Method("int.tan_power", 1.0, _tan_power),
    Method("int.sec_even", 1.0, _sec_even),
    Method("int.tan_odd_sec", 1.0, _tan_odd_sec),
    Method("int.product_to_sum", 1.0, _product_to_sum),
    Method("int.trig_power_reduce", 1.2, _power_reduce),
]
