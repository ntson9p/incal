"""Trigonometric substitution (docs/06 §2.7).

For a square root of a quadratic ``q`` with ``u`` linear in ``x`` and
``a > 0``:

======================  ======================  ===================  ==============
``q``                   substitution            ``\\sqrt{q}``          domain
======================  ======================  ===================  ==============
``a^2 - u^2``           ``u = a\\sin θ``         ``a\\cos θ``           ``|θ| ≤ π/2``
``u^2 + a^2``           ``u = a\\tan θ``         ``a\\sec θ``           ``|θ| < π/2``
``u^2 - a^2``           ``u = a\\sec θ``         ``a\\tan θ``           ``u > a``
======================  ======================  ===================  ==============

On the stated range of ``θ`` the root is exactly the value in the table (no
absolute value needed). After integrating in ``θ`` we write each
trigonometric function of ``θ`` back in terms of ``x`` (the right triangle
with sides ``u``, ``a`` and ``\\sqrt{q}``).

For ``u^2 - a^2`` we take ``0 ≤ θ < π/2`` when ``u ≥ a`` and
``π ≤ θ < 3π/2`` when ``u ≤ -a``, so ``\\tan θ ≥ 0`` on both branches and
the triangle ratios hold on both. ``θ`` itself is written back as
``\\arctan(\\sqrt{q}/a)``, which differs from it by ``π`` on the second
branch only: a constant there, so the answer holds for ``u < -a`` as well.
The steps that bind ``θ = \\operatorname{arcsec}(u/a)`` are checked for
``u > a``; the whole result is checked on both branches.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass

from incal.algebra.terms import Options, normalize
from incal.core.steps import Derivation, Level, Step
from incal.ir.build import mul, num, sub
from incal.ir.nodes import Apply, Eq, Expr, Frac, Gt, Int, Integral, Pow, Root, Sym
from incal.ir.normal import canonical_key
from incal.ir.subst import substitute
from incal.solvers.integral.common import (
    depends,
    fresh_symbol,
    goal_step,
    linear_parts,
    power,
    rational,
    rewrite_step,
    tidy,
)
from incal.solvers.integral.search import Method, Search, tidied
from incal.solvers.integral.table import _leading_negative, _square_plus_constant, positive_root

CLEAN = Options(combine=True, cancel=True, identities=True)
TRIG_SUB_COST = 3.0


@dataclass(frozen=True)
class _Form:
    kind: str  # "sin", "tan" or "sec"
    q: Expr
    u: Expr
    a: Expr
    conditions: tuple[Expr, ...]


def _forms(f: Expr, x: Sym, given: tuple[Expr, ...]) -> list[_Form]:
    found: dict[str, _Form] = {}
    for _, n in f.walk():
        q: Expr | None = None
        if isinstance(n, Root) and rational(n.index) == 2:
            q = n.radicand
        elif isinstance(n, Pow):
            k = rational(n.exp)
            if k is not None and k.denominator == 2:
                q = n.base
        if q is None or canonical_key(q) in found:
            continue
        split = _square_plus_constant(q, x, given)
        if split is None:
            continue
        u, sign, c = split
        root = positive_root(c)
        if root is None or linear_parts(u, x) is None:
            continue
        a, conditions = root
        if sign > 0:
            kind = "tan"
        elif _leading_negative(q, x):
            kind = "sin"
        else:
            kind = "sec"
            conditions = (*conditions, Gt(u, a))
        found[canonical_key(q)] = _Form(kind, q, u, a, conditions)
    return list(found.values())


def _fn(name: str, t: Expr) -> Expr:
    return Apply(name, (t,))


_ROOT = {"sin": "cos", "tan": "sec", "sec": "tan"}
"""``\\sqrt{q} = a · ROOT(θ)``."""


def _derivative(kind: str, t: Expr) -> Expr:
    """``\\frac{d}{dθ}`` of ``\\sin θ``, ``\\tan θ`` or ``\\sec θ``."""
    if kind == "sin":
        return _fn("cos", t)
    if kind == "tan":
        return power(_fn("sec", t), Int(2))
    return mul(_fn("sec", t), _fn("tan", t))


_INVERSE = {"sin": "arcsin", "tan": "arctan", "sec": "arcsec"}


def _replace_roots(e: Expr, q: Expr, value: Expr) -> Expr:
    """``\\sqrt{q}`` → ``value`` and ``q^{k/2}`` → ``value^k``."""
    key = canonical_key(q)

    def go(n: Expr) -> Expr:
        if isinstance(n, Root) and rational(n.index) == 2 and canonical_key(n.radicand) == key:
            return value
        if isinstance(n, Pow) and canonical_key(n.base) == key:
            k = rational(n.exp)
            if k is not None and k.denominator == 2:
                return power(value, num(k * 2))
        kids = n.children()
        if not kids:
            return n
        new = tuple(go(c) for c in kids)
        return n if new == kids else n.rebuild(new)

    return go(e)


def _back_values(form: _Form, t: Sym) -> dict[Expr, Expr]:
    """Each trigonometric function of ``θ`` in terms of ``x``."""
    u, a = form.u, form.a
    r = Root(form.q, Int(2))
    sides = {  # (opposite, adjacent, hypotenuse) of the right triangle
        "sin": (u, r, a),
        "tan": (u, a, r),
        "sec": (r, a, u),
    }[form.kind]
    opp, adj, hyp = sides
    ratios = {
        "sin": (opp, hyp),
        "cos": (adj, hyp),
        "tan": (opp, adj),
        "cot": (adj, opp),
        "sec": (hyp, adj),
        "csc": (hyp, opp),
    }
    out: dict[Expr, Expr] = {
        _fn(name, t): tidy(Frac(top, bottom)) for name, (top, bottom) in ratios.items()
    }
    out[t] = _theta(form)
    return out


def _theta(form: _Form) -> Expr:
    """``θ`` in terms of ``x`` for the substitution back (see the module
    notes for the ``sec`` case)."""
    if form.kind == "sec":
        return _fn("arctan", tidy(Frac(Root(form.q, Int(2)), form.a)))
    return _fn(_INVERSE[form.kind], tidy(Frac(form.u, form.a)))


def _double_angles(e: Expr, t: Sym) -> Expr:
    """``\\sin 2θ = 2\\sin θ\\cos θ``, ``\\cos 2θ = \\cos^2 θ - \\sin^2 θ``."""
    two_t = canonical_key(normalize(mul(Int(2), t)))

    def go(n: Expr) -> Expr:
        if isinstance(n, Apply) and len(n.args) == 1 and canonical_key(n.args[0]) == two_t:
            s, c = _fn("sin", t), _fn("cos", t)
            if n.fn == "sin":
                return mul(Int(2), s, c)
            if n.fn == "cos":
                return sub(power(c, Int(2)), power(s, Int(2)))
        kids = n.children()
        if not kids:
            return n
        new = tuple(go(c) for c in kids)
        return n if new == kids else n.rebuild(new)

    return go(e)


def trig_substitution(node: Integral, search: Search) -> Iterator[Derivation]:
    """``u = a\\sin θ``, ``a\\tan θ`` or ``a\\sec θ`` for each square root."""
    x, f = node.var, node.expr
    t = fresh_symbol(node, ("theta", "phi", "t"))
    for form in _forms(f, x, search.ctx.assumptions):
        parts = linear_parts(form.u, x)
        assert parts is not None
        s, h = parts
        a_trig = mul(form.a, _fn(form.kind, t))
        shifted = a_trig if rational(h) == 0 else sub(a_trig, h)
        phi = tidy(shifted if rational(s) == 1 else Frac(shifted, s))
        slope = mul(form.a, _derivative(form.kind, t))
        dphi = tidy(slope if rational(s) == 1 else Frac(slope, s))
        root_value = tidy(mul(form.a, _fn(_ROOT[form.kind], t)))
        replaced = _replace_roots(f, form.q, root_value)
        g = normalize(mul(substitute(replaced, {x: phi}), dphi), CLEAN)
        if depends(g, x) or not depends(g, t):
            continue
        inner_node = Integral(g, t)
        inner = search.integral(inner_node)
        if inner is None:
            continue
        yield _derivation(node, form, t, phi, dphi, root_value, inner_node, inner, search)


def _derivation(  # noqa: PLR0917 - the parts of one substitution
    node: Integral,
    form: _Form,
    t: Sym,
    phi: Expr,
    dphi: Expr,
    root_value: Expr,
    inner_node: Integral,
    inner: Derivation,
    search: Search,
) -> Derivation:
    x = node.var
    theta_value = _fn(_INVERSE[form.kind], tidy(Frac(form.u, form.a)))
    binding = ((t.name, theta_value),)
    into = rewrite_step(
        "int.trig_substitution_rewrite",
        f"int-trig-sub-{form.kind}",
        node,
        inner_node,
        {
            "x": x,
            "t": t,
            "phi": phi,
            "dphi": dphi,
            "root": Root(form.q, Int(2)),
            "value": root_value,
        },
        cost=0.8,
        bindings=binding,
        conditions=form.conditions,
    )
    steps: list[Step] = [into, *inner.steps]
    result = inner.result
    doubled = _double_angles(result, t)
    if doubled != result:
        doubled = tidy(doubled)
        steps.append(
            rewrite_step(
                "int.double_angle",
                "int-double-angle",
                result,
                doubled,
                {"t": t},
                cost=0.3,
                level=Level.MINOR,
            )
        )
        result = doubled
    back_value = tidy(substitute(result, _back_values(form, t)))
    steps.append(
        rewrite_step(
            "int.trig_substitution_back",
            f"int-trig-sub-back-{form.kind}",
            result,
            back_value,
            {
                "t": t,
                "x": x,
                "ratio": Eq(_fn(form.kind, t), tidy(Frac(form.u, form.a))),
                "theta": Eq(t, _theta(form)),
            },
            cost=0.5,
            bindings=binding,
            conditions=form.conditions,
        )
    )
    tail = tidied(Derivation(back_value, back_value), search.ctx)
    steps.extend(tail.steps)
    cost = TRIG_SUB_COST + inner.cost
    step = goal_step(
        "int.trig_substitution",
        f"int-trig-substitution-{form.kind}",
        node,
        tail.result,
        tuple(steps),
        {"root": Root(form.q, Int(2)), "sub": Eq(form.u, mul(form.a, _fn(form.kind, t))), "t": t},
        cost=cost,
    )
    return Derivation(node, tail.result, (step,), cost)


METHODS = [Method("int.trig_substitution", TRIG_SUB_COST, trig_substitution)]
