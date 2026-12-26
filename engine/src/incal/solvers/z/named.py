r"""Inverse Z transforms with functions that have no formula: ``z^{-2}X(z)``, ``X(z)H(z)``."""

from __future__ import annotations

from collections.abc import Callable

from incal.algebra.terms import expand
from incal.core.steps import Param, Step
from incal.ir.nodes import Add, Apply, Derivative, Domain, Eq, Expr, Frac, Int, Pow, Sum, Sym
from incal.ir.subst import substitute
from incal.solvers.laplace.forward import has_unknown
from incal.solvers.laplace.inverse import _small
from incal.solvers.odes.common import factors_of, neat, terms_of
from incal.solvers.z.common import (
    ONE,
    ZERO,
    Found,
    Work,
    ZError,
    at_place,
    depends,
    factors,
    less,
    minus,
    power,
    power_in,
    product,
    quotient,
    split_constant,
    step,
    tidy,
    total,
)

Invert = Callable[[Expr], Found]


def named(w: Work, f: Expr, solve: Invert) -> Found | None:
    """The rules for ``X(z)``; ``None`` when ``f`` is a sum or has a constant in front"""
    pair_names(w, f)
    if isinstance(f, Add):
        return _ahead(w, f, solve)
    c, g = split_constant(f, w.s)
    if c != ONE:
        return None
    if isinstance(g, Apply):
        return _name(w, g)
    slope = _slope(w, g, solve)
    if slope is not None:
        return slope
    if _has_delay(w, g):
        return None
    opened = _opened(w, g)
    if opened is not None:
        goal = w.back(f)
        inner = solve(opened)
        first = step("expand-inverse", goal, inner.start, {"f": opened, "z": w.s})
        return Found(goal, inner.value, (first, *inner.steps))
    return product_of(w, g, solve)


def _opened(w: Work, g: Expr) -> Expr | None:
    """``X(z) - z^{-1}X(z)`` for ``(1 - z^{-1})X(z)``"""
    if any(b and depends(x, w.s) and not power_in(x, w.s) for x, b in factors(g)):
        return None
    if not any(isinstance(x, Add) and depends(x, w.s) for x, b in factors(g) if not b):
        return None
    new = tidy(expand(g))
    return new if isinstance(new, Add) else None


def pair_names(w: Work, f: Expr) -> None:
    """``X`` belongs to ``x`` when ``x[0]`` is in the same expression."""
    names = {n.fn for _, n in f.walk() if isinstance(n, Apply) and not n.is_known}
    for big in sorted(names):
        small = big.lower()
        if big != small and small in names and big not in w.names:
            w.names[big] = small


def _name(w: Work, g: Apply) -> Found:
    """``X(z)``, and ``X\\left(\\frac{z}{a}\\right)``, which belongs to ``a^nx[n]``"""
    n, z = w.t, w.s
    if g.is_known or len(g.args) != 1:
        raise ZError("z-unknown-inverse")
    if g.fn not in w.names:
        w.names[g.fn] = _small(w, g.fn)
    x = w.call(w.names[g.fn], n)
    goal = w.back(g)
    k = neat(quotient(g.args[0], z))
    if depends(k, z) or k == ZERO:
        raise ZError("z-unknown-inverse")
    whole_name = Eq(w.back(Apply(g.fn, (z,))), x)
    if k == ONE:
        return Found(goal, x, (step("name-inverse", goal, x, {"f": g, "value": x}),))
    a = neat(quotient(ONE, k))
    value = product(power(a, n), x)
    params: dict[str, Param] = {"a": a, "rule": whole_name, "n": n, "z": z}
    return Found(goal, value, (step("scale-inverse", goal, value, params),))


def _slope(w: Work, g: Expr, solve: Invert) -> Found | None:
    """``-zX'(z)`` belongs to ``nx[n]``, ``z^2X''(z)`` to ``n(n+1)x[n]``."""
    n, z = w.t, w.s
    slopes = [x for x in factors_of(g) if isinstance(x, Derivative) and x.var == z]
    if len(slopes) != 1 or not isinstance(slopes[0].expr, Apply):
        return None
    (one,) = slopes
    k = one.order
    front = tidy(quotient(g, one))
    if front != ONE and (depends(tidy(quotient(front, z)), z) and not power_in(front, z)):
        return None
    have = power_in(front, z) if front not in (ONE, z) else int(front == z)
    goal = w.back(g)
    if have < k:  # X'(z) = z^{-1}(zX'(z))
        whole_ = product(power(z, Int(k)), one)
        inner = _slope(w, whole_, solve)
        if inner is None:
            return None
        late = Int(k - have)
        value = product(at_place(inner.value, n, less(n, late)), w.switch(less(n, late)))
        params: dict[str, Param] = {
            "k": late,
            "n": n,
            "inner": Eq(inner.start, inner.value),
            "z": z,
            "delay": power(z, minus(late)),
        }
        return Found(goal, value, (step("shift-inverse", goal, value, params, inner.steps),))
    if have > k:
        return None
    inner = solve(one.expr)
    value = product(*(total(n, Int(j)) if j else n for j in range(k)), inner.value)
    value = minus(value) if k % 2 else value
    params = {"n": n, "inner": Eq(inner.start, inner.value), "z": z, "k": Int(k)}
    key = "slope-inverse" if k == 1 else "slopes-inverse"
    return Found(goal, value, (step(key, goal, value, params, inner.steps),))


def _has_delay(w: Work, g: Expr) -> bool:
    k = sum(power_in(x, w.s) * (1 if below else -1) for x, below in factors(g))
    return k > 0 and len([x for x, _ in factors(g) if not power_in(x, w.s)]) == 1


def _ahead(w: Work, f: Add, solve: Invert) -> Found | None:
    """``x[n+2]`` for ``z^2X(z) - z^2x[0] - zx[1]``"""
    n, z = w.t, w.s
    for t in terms_of(f):
        c, g = split_constant(t, z)
        big = [x for x in factors_of(g) if isinstance(x, Apply) and not x.is_known]
        if isinstance(g, Frac) or len(big) != 1 or big[0].args != (z,):
            continue
        k = power_in(tidy(quotient(g, big[0])), z)
        small = w.names.get(big[0].fn)
        if not 0 < k <= 8 or small is None:
            continue
        firsts = [minus(product(c, power(z, Int(k - j)), w.call(small, Int(j)))) for j in range(k)]
        image = total(t, *firsts)
        rest = neat(total(f, minus(image)))
        value = product(c, w.call(small, total(n, Int(k))))
        goal = w.back(f)
        params: dict[str, Param] = {"k": Int(k), "value": value, "f": image}
        if rest == ZERO:
            return Found(goal, value, (step("early-inverse", goal, value, params),))
        others = solve(rest)
        split = total(value, others.start)
        front = value
        way = others.inside(lambda e: total(front, e))  # noqa: B023 - used at once
        return Found(goal, way.value, (step("early-inverse", goal, split, params), *way.steps))
    return None


def product_of(w: Work, f: Expr, solve: Invert) -> Found:
    """``\\frac{z}{z-1}X(z)`` is a running sum; a product is a convolution."""
    n, z = w.t, w.s
    if w.two_sided:
        raise ZError("z-unknown-inverse")
    goal = w.back(f)
    top, below = (f.num, f.den) if isinstance(f, Frac) else (f, ONE)
    chosen = [x for x in factors_of(top) if has_unknown(x)] or [
        x for x in factors_of(top) if depends(x, z) and _is_other(x, z)
    ]
    if not chosen or has_unknown(below):
        raise ZError("z-unknown-inverse")
    others = [x for x in factors_of(top) if x is not chosen[0]]
    one = chosen[0]
    if isinstance(one, Pow) and isinstance(one.exp, Int) and one.exp.value > 1:  # X(z)^2
        chosen, others = [one.base], [power(one.base, Int(one.exp.value - 1)), *others]
    rest = quotient(product(*others), below)
    left = solve(chosen[0])
    k = Sym(w.new_letter("k m j p").name, Domain.INTEGER)
    w.used.add(k.name)
    first = substitute(left.value, {n: k})
    if neat(total(rest, minus(quotient(z, less(z, ONE))))) == ZERO:
        value: Expr = Sum(first, k, ZERO, n)
        params: dict[str, Param] = {
            "inner": Eq(left.start, left.value),
            "front": quotient(z, less(z, ONE)),
            "k": k,
            "n": n,
        }
        return Found(goal, value, (step("running-sum-inverse", goal, value, params, left.steps),))
    right = solve(rest)
    second = substitute(right.value, {n: less(n, k)})
    last, second = _until(w, second, k)
    value = Sum(product(first, second), k, ZERO, last)
    params = {"left": Eq(left.start, left.value), "right": Eq(right.start, right.value)}
    children: list[Step] = [*left.steps, *right.steps]
    out = Found(goal, value, (step("convolution-inverse", goal, value, params, children),))
    return out.then(_sifted(w, value), lambda a, b: step("impulse-in-sum", a, b, {}))


def _until(w: Work, g: Expr, k: Sym) -> tuple[Expr, Expr]:
    """``n - 1`` and ``2^{n-k-1}`` for ``2^{n-k-1}u[n-k-1]``: the sum ends earlier."""
    n = w.t
    for x in factors_of(g):
        if isinstance(x, Apply) and x.fn == "step":
            j = tidy(expand(total(n, minus(k), minus(x.args[0]))))
            if isinstance(j, Int) and j.value > 0:
                rest = [y for y in factors_of(g) if y is not x]
                return less(n, j), product(*rest)
    return n, g


def _sifted(w: Work, e: Sum) -> Expr:
    """``2x[n] - \\sum_{k=0}^n x[k]\\left(\frac12\right)^{n-k}`` for ``\\sum_{k=0}^n
    x[k](2\\delta[n-k] - \\dots)``: an impulse picks one number out of the sum."""
    n, k = w.t, e.var
    out: list[Expr] = []
    rest: list[Expr] = []
    for t in terms_of(tidy(expand(e.expr))):
        spike = next((x for x in factors_of(t) if isinstance(x, Apply) and x.fn == "impulse"), None)
        if spike is None:
            rest.append(t)
            continue
        place = tidy(expand(total(n, minus(k), minus(spike.args[0]))))  # j for n - k - j
        if not isinstance(place, Int) or place.value < 0:
            return e
        others = product(*(x for x in factors_of(t) if x is not spike))
        picked = tidy(substitute(others, {k: less(n, place) if place != ZERO else n}))
        out.append(product(picked, w.switch(less(n, place))) if place != ZERO else picked)
    if not out or e.upper != n:
        return e
    front, inner = split_constant(total(*rest), k) if rest else (ONE, ZERO)
    if inner == ZERO:
        return total(*out)
    if depends(front, n):
        front, inner = ONE, total(*rest)
    return total(*out, product(front, Sum(inner, k, ZERO, n)))


def _is_other(x: Expr, z: Sym) -> bool:
    return any(
        depends(y, z) if isinstance(y, Apply) else isinstance(y, Pow) and depends(y.exp, z)
        for _, y in x.walk()
    )


__all__ = ["named", "pair_names", "product_of"]
