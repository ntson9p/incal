r"""Rational functions: partial fractions and the rows for simple fractions.

With real numbers, ``\frac{1}{t^2+2t+5}``, the simple fractions are ``\frac{1}{t-p}`` and
``\frac{Bt+C}{(t-c)^2+a^2}``. An expression in ``i\omega`` with real numbers,
``\frac{1}{(1+i\omega)(2+i\omega)}``, is taken apart with ``s = i\omega``: a pole on the left
of the imaginary axis belongs to a function that is 0 for ``t < 0``, a pole on the right to
one that is 0 for ``t > 0``.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, replace
from math import factorial

from incal.algebra.terms import expand
from incal.core.steps import Param
from incal.ir.nodes import Add, Apply, Eq, Expr, Frac, Int, Mul, Neg, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.ir.transforms import step as unit_step
from incal.solvers.fourier import table
from incal.solvers.fourier.common import (
    ONE,
    PI,
    TWO,
    ZERO,
    E,
    Found,
    I,
    Work,
    depends,
    fold,
    has_i,
    less,
    minus,
    one_step,
    product,
    quotient,
    split_constant,
    step,
    surd,
    tidy,
    times_i,
    total,
)
from incal.solvers.fourier.forms import nice, settled
from incal.solvers.laplace.common import Work as LaplaceWork
from incal.solvers.laplace.common import power
from incal.solvers.laplace.fractions import (
    Coefficients,
    Factor,
    Rational,
    Simple,
    divided,
    gone,
    over,
    plus,
    read_fraction,
    simple_fractions,
    square_root,
    times,
    written,
)
from incal.solvers.laplace.inverse import _ansatz
from incal.solvers.odes.common import factors_of


def by_fractions(w: Work, f: Expr, depth: int) -> Found | None:
    """``\\frac{N(x)}{D(x)}`` by simple fractions"""
    if any(
        isinstance(n, Apply) or (isinstance(n, Pow) and depends(n.exp, w.t)) for _, n in f.walk()
    ):
        return None
    if not isinstance(f, (Frac, Mul, Pow)):
        return None
    return _turning(w, f, depth) if has_i(f) else _real(w, f, depth)


def helper(w: Work, s: Sym) -> LaplaceWork:
    """The same letters and conditions, for fractions in ``s``"""
    return LaplaceWork(w.s, s, w.ctx, w.conditions, needs=w.needs, used=w.used)


def rewritten(
    w: Work, f: Expr, new: Expr, key: str, params: dict[str, Param], *, depth: int
) -> Found:
    """``f`` in another form, and then its transform"""
    from incal.solvers.fourier.forward import transform  # noqa: PLC0415 - cycle

    inner = transform(w, new, depth + 1)
    goal = w.goal(f)
    first = step(key, goal, inner.start, {"f": new, "x": w.t, **params})
    return Found(goal, inner.value, (first, *inner.steps))


# -- real numbers --------------------------------------------------------------------------------
def _real(w: Work, f: Expr, depth: int) -> Found | None:
    x = w.t
    h = helper(w, x)
    r = _read(h, f)
    if r is None or not r.factors:
        return None
    if len(r.top) >= len(r.below):
        return _divided(w, f, r, x, None, depth=depth)
    if len(r.factors) == 1:
        found = _one_factor(w, f, r, depth)
        if found is not None:
            return found
    parts = simple_fractions(h, r)
    if parts is None or len(parts) < 2:
        return None
    new = total(*(_ordered(p.expression(x), x) for p in parts))
    return rewritten(w, f, new, "fractions", _ansatz(h, r, parts), depth=depth)


def _ordered(e: Expr, x: Sym) -> Expr:
    del x
    return e


def _divided(w: Work, f: Expr, r: Rational, s: Sym, turned: Expr | None, *, depth: int) -> Found:
    """``t + \\frac{1}{t^2+1}``: the polynomial comes out first"""
    whole, rest = divided(r.top, r.below)
    lead = r.lead
    del lead
    out = [_polynomial(whole, s, turned)]
    if rest:
        below = f.den if isinstance(f, Frac) else written(r.below, s)
        top = written(rest, s)
        if turned is not None:
            top = _in_turning(top, s, turned)
        out.append(quotient(top, below))
    return rewritten(w, f, total(*out), "divide", {}, depth=depth)


def _polynomial(p: Coefficients, s: Sym, turned: Expr | None) -> Expr:
    e = written(p, s)
    return e if turned is None else _in_turning(e, s, turned)


def _in_turning(e: Expr, s: Sym, turned: Expr) -> Expr:
    return fold(tidy(substitute(e, {s: turned})))


def _one_factor(w: Work, f: Expr, r: Rational, depth: int) -> Found | None:
    """``\\frac{C}{(x-p)^m}`` and ``\\frac{Bx+C}{((x-c)^2+\\gamma)^m}``"""
    (z,) = r.factors
    x = w.t
    top = [over(c, r.lead) for c in r.top]
    if len(top) > z.degree:
        return None
    line = less(x, z.at)
    if z.gamma is None:
        g = quotient(top[0], power(line, Int(z.times)))
        return None if g == f else rewritten(w, f, g, "normal-fraction", {}, depth=depth)
    slope = top[1] if len(top) > 1 else ZERO
    rest = plus(top[0], times(slope, z.at))
    square = Factor(z.at, z.gamma, 1).base(x)
    below = power(square, Int(z.times))
    parts = (
        [quotient(product(slope, line) if slope != ONE else line, below)] if not gone(slope) else []
    )
    parts += [quotient(rest, below)] if not gone(rest) else []
    new = total(*(_number_in_front(p, x) for p in parts))
    if new == f:
        return None
    if gone(z.at):
        return rewritten(w, f, new, "normal-fraction", {}, depth=depth)
    params: dict[str, Param] = {"square": Eq(written(z.coefficients(), x), square)}
    return rewritten(w, f, new, "square-below", params, depth=depth)


def _number_in_front(e: Expr, x: Sym) -> Expr:
    """``2 \\cdot \\frac{x}{x^2+1}`` keeps its number for the next step"""
    c, g = split_constant(e, x)
    return g if c == ONE else product(c, g)


# -- expressions in iω ---------------------------------------------------------------------------
def _turning(w: Work, f: Expr, depth: int) -> Found | None:
    x = w.t
    s = w.new_letter("s p r q")
    turned = times_i(x)
    inside = _real_in(f, x, s)
    if inside is None:
        return _with_factor(w, f, x, s, depth) or _real_and_imaginary(w, f, x, s, depth)
    h = helper(w, s)
    r = _read(h, inside)
    if r is None or not r.factors:
        return None
    r = _with_real_places(w, r)
    if len(r.top) >= len(r.below):
        return _divided_turning(w, f, r, s, turned, depth=depth)
    pole = _simple_pole(w, f, r, turned)
    if pole is not None:
        return pole
    parts = simple_fractions(h, r)
    if parts is None:
        return None
    if len(parts) == 1:
        g = _back(parts[0], s, turned)
        if tidy(g) == tidy(f) or g == f:
            return None
        square = parts[0].factor
        if square.gamma is None:
            return rewritten(w, f, g, "normal-fraction", {}, depth=depth)
        params: dict[str, Param] = {
            "square": Eq(
                fold(tidy(_put(written(square.coefficients(), s), s, turned))),
                _put(square.base(s), s, turned),
            )
        }
        return rewritten(w, f, g, "square-below", params, depth=depth)
    new = total(*(_back(p, s, turned) for p in parts))
    params = _ansatz(h, r, parts)
    params["s"] = Eq(s, turned)
    return rewritten(w, f, new, "fractions-turning", params, depth=depth)


def _read(h: LaplaceWork, f: Expr) -> Rational | None:
    """The fraction with its zeros as short as they can be: ``\\frac{\\sqrt{21}}{2}`` for
    ``\\sqrt{21/4}``"""
    r = read_fraction(h, f)
    if r is None:
        return None
    return replace(
        r,
        factors=[
            replace(z, at=_surds(z.at), gamma=None if z.gamma is None else _surds(z.gamma))
            for z in r.factors
        ],
    )


def _surds(e: Expr) -> Expr:
    children = e.children()
    if not children:
        return e
    new = tuple(_surds(c) for c in children)
    e = e if new == children else tidy(e.rebuild(new))
    return surd(e.radicand) if isinstance(e, Root) and e.index == TWO else e


def _with_real_places(w: Work, r: Rational) -> Rational:
    """``(s - r_1)(s - r_2)`` for ``(s + 5/2)^2 - 13/4``: two rows of the table"""
    factors: list[Factor] = []
    for z in r.factors:
        apart = None if z.gamma is None else tidy(minus(z.gamma))
        if apart is None or not w.is_positive(apart):
            factors.append(z)
            continue
        b = surd(apart)
        places = (fold(tidy(total(z.at, b))), fold(tidy(less(z.at, b))))
        factors += [Factor(p, None, z.times) for p in places]
    return replace(r, factors=factors)


def _real_in(f: Expr, x: Sym, s: Sym) -> Expr | None:
    """``f`` in ``s = ix``, when no ``i`` is left"""
    put = substitute(f, {x: minus(product(I, s))})

    def plain(e: Expr) -> Expr:
        children = e.children()
        if children:
            e = e.rebuild(tuple(plain(c) for c in children))
        return fold(tidy(expand(e))) if isinstance(e, Add) else fold(e)

    out = fold(tidy(plain(put)))
    return None if has_i(out) else out


def _with_factor(w: Work, f: Expr, x: Sym, s: Sym, depth: int) -> Found | None:
    """``\\frac{\\omega}{(1+i\\omega)^2} = -i\\cdot\\frac{i\\omega}{(1+i\\omega)^2}``"""
    from incal.solvers.fourier.forward import transform  # noqa: PLC0415 - cycle

    above, below = (f.num, f.den) if isinstance(f, Frac) else (f, ONE)
    free = [y for y in factors_of(below) if y == x]
    if len(free) == 1:  # one i for the factor ω below
        rest = product(*(y for y in factors_of(below) if y is not free[0]))
        c: Expr = I
        g = quotient(above, product(I, x, rest) if rest != ONE else product(I, x))
    else:
        g, c = quotient(times_i(above), below), minus(I)
    if _real_in(g, x, s) is None or g in w.seen:
        return None
    inner = transform(w, g, depth + 1)
    goal = w.goal(f)
    first = step("factor-i", goal, _times(c, w.goal(g)), {"f": _times(c, g)})
    rest_ = inner.inside(lambda e: _times(c, e))
    out = Found(goal, rest_.value, (first, *rest_.steps))
    value = settled(product(c, inner.value), w.s)
    return out.then(value, lambda a, b: step("simplify", a, b, {}))


def _real_and_imaginary(w: Work, f: Expr, x: Sym, s: Sym, depth: int) -> Found | None:
    """``\\frac{2 + \\omega}{(1+i\\omega)^2}``: one part has the factor ``i`` in ``s``"""
    if not isinstance(f, Frac) or _real_in(quotient(ONE, f.den), x, s) is None:
        return None
    above = tidy(expand(f.num))
    if not isinstance(above, Add):
        return None
    new = total(*(quotient(t, f.den) for t in above.terms))
    return rewritten(w, f, new, "expand", {}, depth=depth)


def _divided_turning(w: Work, f: Expr, r: Rational, s: Sym, turned: Expr, *, depth: int) -> Found:
    whole, rest = divided(r.top, r.below)
    out = [
        fold(tidy(_put(tidy(product(c, power(s, Int(k)))) if k else c, s, turned)))
        for k, c in enumerate(whole)
        if not gone(c)
    ]
    if rest:
        left = Rational(rest, r.lead, r.factors, r.below)
        below = f.den if isinstance(f, Frac) else _factored_below(left, s, turned)
        out.append(quotient(_ascending(rest, s, turned), below))
    return rewritten(w, f, total(*out), "divide", {}, depth=depth)


def _factored_below(r: Rational, s: Sym, turned: Expr) -> Expr:
    return product(r.lead, *(power(_line(z, s, turned), Int(z.times)) for z in r.factors))


def _put(e: Expr, s: Sym, turned: Expr) -> Expr:
    return substitute(e, {s: turned})


def _line(z: Factor, s: Sym, turned: Expr) -> Expr:
    """``2 + i\\omega`` for a pole on the left, ``(1 + i\\omega)^2 + 4`` for two poles"""
    line = turned if gone(z.at) else total(tidy(minus(z.at)), turned)
    if z.gamma is None:
        return line
    return total(Pow(line, TWO), z.gamma)


def _ascending(p: Sequence[Expr], s: Sym, turned: Expr) -> Expr:
    terms = [
        c if k == 0 else fold(tidy(product(c, _put(power(s, Int(k)), s, turned))))
        for k, c in enumerate(p)
        if not gone(c)
    ]
    return total(*terms)


def _back(p: Simple, s: Sym, turned: Expr) -> Expr:
    """A simple fraction with ``i\\omega``"""
    z = p.factor
    below = power(_line(z, s, turned), Int(p.j))
    if z.gamma is None:
        return _signed_quotient(p.top[0], below)
    rest, slope = p.top[0], p.top[1] if len(p.top) > 1 else ZERO
    rest = plus(rest, times(slope, z.at))
    line = turned if gone(z.at) else total(tidy(minus(z.at)), turned)
    out = []
    if not gone(slope):
        out.append(tidy_product(slope, quotient(line, below)))
    if not gone(rest):
        out.append(_signed_quotient(rest, below))
    return total(*out)


def tidy_product(c: Expr, e: Expr) -> Expr:
    if c == ONE:
        return e
    if c == Neg(ONE):
        return minus(e)
    return product(c, e)


def _signed_quotient(c: Expr, below: Expr) -> Expr:
    c = tidy(c)
    if isinstance(c, Neg):
        return minus(_signed_quotient(c.arg, below))
    if isinstance(c, Frac):
        return quotient(c.num, product(c.den, below))
    q = rational_value(c)
    if q is not None and q < 0:
        return minus(_signed_quotient(tidy(minus(c)), below))
    return quotient(c, below)


# -- poles that are not real ---------------------------------------------------------------------
@dataclass(frozen=True)
class _Pole:
    """``\\frac{1}{(a \\pm ix)^m}``, or with ``(a \\pm ix)^2 + b^2`` below"""

    a: Expr
    side: int
    m: int
    b: Expr | None = None
    is_above: bool = False


def _simple_pole(w: Work, f: Expr, r: Rational, turned: Expr) -> Found | None:
    """A row of the table for one simple fraction with ``i\\omega``"""
    if len(r.factors) != 1:
        return None
    (z,) = r.factors
    if gone(z.at) or len(r.top) > z.degree:
        return None
    side = 1 if w.is_positive(tidy(minus(z.at))) else -1
    a = tidy(minus(z.at)) if side > 0 else z.at
    if side < 0 and not w.is_positive(a):
        return None
    top = [over(c, r.lead) for c in r.top]
    if z.gamma is None:
        pole = _Pole(a, side, z.times)
        c = top[0]
        if side < 0 and z.times % 2:
            c = tidy(minus(c))
    else:
        if z.times > 1:
            return None
        slope = top[1] if len(top) > 1 else ZERO
        rest = plus(top[0], times(slope, z.at))
        if not gone(slope) and not gone(rest):
            return None
        b = _width(w, z.gamma)
        if b is None:
            return None
        pole = _Pole(a, side, 1, b, not gone(slope))
        c = slope if pole.is_above else rest
        if side < 0 and pole.is_above:
            c = tidy(minus(c))
    g = _function(w, pole, a, pole.b)
    if c != ONE or not _same(f, g):
        shown = tidy_product(c, g)
        return None if f == shown or (c == ONE and tidy(f) == tidy(g)) else _written_so(w, f, c, g)
    return _pole_row(w, f, pole)


def _same(f: Expr, g: Expr) -> bool:
    return f == g or tidy(f) == tidy(g)


def _written_so(w: Work, f: Expr, c: Expr, g: Expr) -> Found | None:
    """``\\frac{1}{2+3i\\omega} = \\frac13\\cdot\\frac{1}{\\frac23+i\\omega}``"""
    from incal.solvers.fourier.forward import transform  # noqa: PLC0415 - cycle

    new = tidy_product(c, g)
    if g in w.seen:
        return None
    inner = transform(w, g, len(w.seen) + 1)
    goal = w.goal(f)
    first = step("normal-fraction", goal, _times(c, w.goal(g)), {"f": new})
    value = settled(product(c, inner.value), w.s)
    rest = inner.inside(lambda e: _times(c, e))
    out = Found(goal, rest.value, (first, *rest.steps))
    return out.then(value, lambda a, b: step("simplify", a, b, {}))


def _times(c: Expr, e: Expr) -> Expr:
    return tidy_product(c, e)


def _width(w: Work, gamma: Expr) -> Expr | None:
    """``b > 0`` with ``b^2 = \\gamma``"""
    b = square_root(gamma)
    if b is None:
        if not w.is_positive(gamma):
            return None
        return surd(gamma)
    if free_letters(b) and not w.is_positive(b):
        return None
    return b


def _function(w: Work, p: _Pole, a: Expr, b: Expr | None) -> Expr:
    turned = times_i(w.t)
    line = total(a, turned if p.side > 0 else minus(turned))
    if b is None:
        return quotient(ONE, line if p.m == 1 else Pow(line, Int(p.m)))
    below = total(Pow(line, TWO), tidy(Pow(b, TWO)))
    return quotient(line if p.is_above else b, below) if p.is_above else quotient(ONE, below)


def _pole_value(w: Work, p: _Pole, a: Expr, b: Expr | None) -> Expr:
    """``2\\pi A\\,\\tau^{m-1}\\frac{e^{-a\\tau}}{(m-1)!}u(\\tau)`` with ``\\tau = \\mp W``"""
    # ∫ e^{-iWx}/(a + ix)^m dx = 2π τ^{m-1} e^{-aτ}/(m-1)! for τ = -W > 0
    on_right = (p.side > 0) == (w.sign < 0)
    y = w.s
    tau = w.speed if on_right else minus(w.speed)
    fall = Pow(E, minus(tidy(product(a, w.speed))) if on_right else tidy(product(a, w.speed)))
    jump = unit_step(y if on_right else Neg(y), w.style or ("step-u",))
    front = tidy(product(TWO, PI, w.front))
    if b is not None:
        angle = Apply("cos" if p.is_above else "sin", (tidy(product(b, w.speed)),))
        e = product(*_unless_one(front), fall, angle, jump)
        if not p.is_above:
            e = quotient(product(*_unless_one(front), fall, angle, jump), b)
            e = _fraction_first(e)
            return minus(e) if not on_right else e
        return e
    n = p.m - 1
    c = tidy(quotient(front, Int(factorial(n)))) if n > 1 else front
    t_n = [] if n == 0 else [y if n == 1 else Pow(y, Int(n))]
    more = [] if w.rate == ONE or n == 0 else [tidy(Pow(w.rate, Int(n)))]
    c = tidy(product(c, *more)) if more else c
    e = product(*_unless_one(c), *t_n, fall, jump)
    del tau
    return minus(e) if not on_right and n % 2 else e


def _fraction_first(e: Expr) -> Expr:
    """``\\frac12 e^{-t}\\sin(2t)u(t)``"""
    if not isinstance(e, Frac):
        return e
    front = [x for x in factors_of(e.num) if not _moves(x)]
    rest = [x for x in factors_of(e.num) if _moves(x)]
    return product(quotient(product(*front), e.den), *rest)


def _moves(e: Expr) -> bool:
    return any(isinstance(n, Apply) for _, n in e.walk()) or (isinstance(e, Pow) and e.base == E)


def _unless_one(e: Expr) -> list[Expr]:
    return [] if e == ONE else [e]


def _pole_row(w: Work, f: Expr, p: _Pole) -> Found:
    letter, other = table.letter_for(w, p.a)
    value = _pole_value(w, p, p.a, p.b)
    params: dict[str, Param] = {"f": f, "x": w.t}
    key = "table"
    if p.b is None:
        rule = Eq(w.goal(_function(w, p, letter, None)), _pole_value(w, p, letter, None))
        if other:
            params |= {"a": letter, "value": p.a}
            key = "table-with"
    else:
        names = [n for n in ("b", "c", "k", "d") if n not in w.used and n != letter.name]
        second = p.b if isinstance(p.b, Sym) else Sym(names[0])
        rule = Eq(w.goal(_function(w, p, letter, second)), _pole_value(w, p, letter, second))
        params |= {"a": letter, "value": p.a, "b": second, "speed": p.b}
        key = "table-with-two"
    params["rule"] = Eq(rule.lhs, nice(rule.rhs, w.s))
    return one_step(w, f, settled(value, w.s), key, params)


__all__ = ["by_fractions"]
