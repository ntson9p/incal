r"""Linear equations of order 2 that a new function or a new variable makes simple (P5.13):

* ``y = m(x)\,v`` with ``m = e^{-\frac{1}{2}\int p\,dx}`` takes the term with the first
  derivative out of ``y'' + py' + qy = g``. The equation ``v'' + Iv = \frac{g}{m}`` with
  ``I = q - \frac{p'}{2} - \frac{p^2}{4}`` has a method when ``I`` is a number or
  ``\frac{c}{(x - a)^2}``.
* A new variable ``t`` with ``t' = \sqrt{q}``, up to a number: when ``\frac{t'' + pt'}{(t')^2}``
  is a number too, the equation in ``t`` has constant coefficients.

Whether a method fits is tried with numbers first, which is fast."""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Final

import mpmath

from incal.algebra.terms import expand, is_positive
from incal.core.steps import Step
from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    Apply,
    Derivative,
    Eq,
    Expr,
    Frac,
    Int,
    Meta,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.odes.common import (
    ONE,
    ZERO,
    E,
    Question,
    Solution,
    factors_of,
    minus,
    neat,
    product,
    quotient,
    same,
    size,
    terms_of,
    total,
)
from incal.solvers.odes.higher import constant_coefficients, euler, split
from incal.solvers.odes.higher_form import Linear, linear_form
from incal.solvers.odes.lowering import integrated
from incal.solvers.odes.relation import exponential
from incal.solvers.odes.starting import interval_for
from incal.solvers.odes.variation import variation
from incal.verify.evaluate import mp_value
from incal.verify.intervals import derivative
from incal.verify.real_values import undefined_at

PLACES: Final = tuple(Fraction(k, 16) for k in (5, 9, 13, 21, 27, 37, -7, -11, -19, -27))
CLOSE: Final = mpmath.mpf(10) ** -12
INVERSE: Final = {"arcsin": "sin", "arctan": "tan"}
ENOUGH: Final = 5
"""Places with a value."""
HALF: Final = Fraction(1, 2)
MAX_SIZE: Final = 60
"""Coefficients that are longer are left to the other methods."""
KNOWN: Final = (ZERO, ONE, num(Fraction(1, 2)), num(2))


def new_function(q: Question) -> Iterator[Solution]:
    """``y = e^{x^2}v`` for ``y'' - 4xy' + (4x^2 - 1)y = 0``"""
    form = _form(q)
    if form is None or form.a[1] == ZERO:
        return
    x = q.x
    p, s = (neat(quotient(form.a[k], form.a[2])) for k in (1, 0))
    try:
        rest = total(
            s, minus(quotient(derivative(p, x), Int(2))), minus(quotient(_square(p), Int(4)))
        )
    except (ValueError, ArithmeticError):
        return
    if not _is_simple(rest, x):
        return
    own = _constant(rest, x) or _over_square(rest, x)
    found = None if own is None else q.antiderivative(neat(minus(quotient(p, Int(2)))), x)
    if own is None or found is None:
        return
    m = exponential(neat(found[0]))
    v = q.names.new("v w z")
    function = Apply(v.name, (x,), Meta(hints=("dependent",)))
    second = Derivative(function, x, 2, Meta(hints=("prime",)))
    g = neat(quotient(form.g, product(form.a[2], m)))
    lower = Eq(total(second, _in_front(own, function)), g)
    named = q.eq(q.y, product(m, function))
    said: dict[str, Expr | str | int] = {"v": v, "p": p, "factor": m, "named": named}
    step = q.fact("new-function", form.last, lower, said, found[1])
    first = replace(step, bindings=(("y", named),))
    for one, inner in _solved(q, v.name, lower):
        value = _product(m, one.rhs, x, inner.constants)
        said = {"named": named, "v": v}
        last = q.fact("back", inner.steps[-1].after, q.eq(q.y, value), said, key="back-function")
        steps = (*form.steps, first, *inner.steps, last)
        yield Solution((last.after,), steps, inner.constants, inner.conditions)


def new_variable(q: Question) -> Iterator[Solution]:
    """``t = \\sqrt{x}`` for ``4xy'' + 2y' + y = 0``"""
    form = _form(q)
    if form is None or all(e.free_of(q.x) for e in form.a):
        return
    new = _new_variable(form)
    if new is None:
        return
    g = ZERO if form.g == ZERO else _in_letter(neat(quotient(form.g, new.scale)), new, q.x)
    if g is not None:
        yield from _through(q, form, new, g)
        return
    base = q.ode.names[0].partition("_")[0]
    h, p = f"{base}_h", f"{base}_p"
    equation = form.equation_for(h, ZERO)
    whole = split(form, equation, h, p)
    part = replace(q, ode=replace(form.named(h), equations=(equation,)))
    own = replace(form, q=part, g=ZERO, lhs=equation.lhs, steps=())
    for found in _through(part, own, new, ZERO):
        (y_h,) = found.parts
        assert isinstance(y_h, Eq)
        basis = tuple(
            neat(substitute(y_h.rhs, {c: ONE if c == one else ZERO for c in found.constants}))
            for one in found.constants
        )
        other = variation(replace(form, steps=()), basis, form.equation_for(p, form.g), p)
        if other is None:
            return
        functions = [form.named(n).function(n) for n in (h, p)]
        last = Eq(q.said(q.y), total(y_h.rhs, other[0]))
        said: dict[str, Expr | str | int] = {"y_h": functions[0], "y_p": functions[1]}
        done = q.fact("sum", Eq(q.said(q.y), total(*functions)), last, said)
        steps = (*form.steps, whole, *found.steps, other[1], done)
        yield Solution((last,), steps, found.constants, found.conditions)


def _form(q: Question) -> Linear | None:
    form = linear_form(q) if q.order == 2 else None
    if form is None or form.a[0] == ZERO or any(size(e) > MAX_SIZE for e in form.a):
        return None
    return form


def _square(e: Expr) -> Expr:
    return Pow(e, Int(2))


def _in_front(c: Expr, function: Expr) -> Expr:
    """``4v``, ``\\frac{1}{x^2}v``"""
    if c == ZERO:
        return ZERO
    if isinstance(c, Neg):
        return minus(_in_front(c.arg, function))
    return function if c == ONE else product(c, function)


# -- the equation on the way -----------------------------------------------------------------------
def _solved(q: Question, name: str, lower: Eq) -> Iterator[tuple[Eq, Solution]]:
    """The solutions of the simple equation, with its steps inside of one step."""
    inner = q.about(q.ode.about(name, lower), q.names, q.plain)
    inner = replace(inner, names=replace(inner.names.copy(), several=True))
    for method in (integrated, constant_coefficients, euler):
        fresh = replace(inner, names=inner.names.copy())
        for found in method(fresh):
            (eq,) = found.parts
            assert isinstance(eq, Eq)
            said: dict[str, Expr | str | int] = {"u": Sym(name)}
            step = q.fact("inner", lower, eq, said, found.steps, conditions=found.conditions)
            yield eq, replace(found, steps=(step,))
            return


def _product(m: Expr, e: Expr, x: Sym, constants: Sequence[Sym]) -> Expr:
    """``m(C_1\\cos x + C_2\\sin x)``, with one power of ``e`` for two, and one of ``|x|``"""
    joined = _with_powers(m, e, x, constants)
    if joined is not None:
        m, e = joined
    m, e = _with_exponentials(m, e)
    if m == ONE:
        return e
    if isinstance(m, Frac) and m.num == ONE:
        return quotient(e, m.den)
    return product(e, m) if isinstance(e, Sym) else product(m, e)


def _with_exponentials(m: Expr, e: Expr) -> tuple[Expr, Expr]:
    """``x`` and ``C_1e^x + C_2`` for ``xe^{\\frac{x}{2}}`` and ``C_1e^{\\frac{x}{2}} +
    C_2e^{-\\frac{x}{2}}``, when this is shorter"""
    front, a = _taken_power(m)
    if a == ZERO:
        return m, e
    terms = []
    for t in terms_of(e):
        rest, b = _taken_power(t)
        both = neat(total(a, b))
        terms.append(rest if both == ZERO else _times(rest, Pow(E, both)))
    whole = total(*terms)
    return (front, whole) if size(front) + size(whole) < size(m) + size(e) else (m, e)


def _times(rest: Expr, f: Expr) -> Expr:
    return quotient(product(rest.num, f), rest.den) if isinstance(rest, Frac) else product(rest, f)


def _taken_power(e: Expr) -> tuple[Expr, Expr]:
    """``(x, \\frac{x}{2})`` for ``xe^{\\frac{x}{2}}``"""
    if isinstance(e, Neg):
        rest, a = _taken_power(e.arg)
        return minus(rest), a
    if isinstance(e, Frac):
        rest, a = _taken_power(e.num)
        return quotient(rest, e.den), a
    powers = [f for f in factors_of(e) if isinstance(f, Pow) and f.base == E]
    others = [f for f in factors_of(e) if f not in powers]
    return product(*others), total(*(f.exp for f in powers))


def _with_powers(m: Expr, e: Expr, x: Sym, constants: Sequence[Sym]) -> tuple[Expr, Expr] | None:
    """``e^x`` and ``C_1 + C_2x^2`` for ``\\frac{e^x}{\\sqrt{|x|}}`` and
    ``C_1\\sqrt{|x|} + C_2|x|^{\\frac{5}{2}}``. The sign of an odd power is one of a constant."""
    front, k = _taken(m, x)
    if not k:
        return None
    terms = []
    for t in terms_of(e):
        rest, own = _taken(t, x)
        n = k + own
        whole = n.denominator == 1
        is_any = neat(substitute(rest, dict.fromkeys(constants, ZERO))) == ZERO
        base = x if whole and (n % 2 == 0 or is_any) else Apply("abs", (x,))
        by = _power(base, abs(n))
        terms.append(quotient(rest, by) if n < 0 else product(rest, by))
    return front, total(*terms)


def _power(base: Expr, n: Fraction) -> Expr:
    if n == HALF:
        return Root(base, Int(2))
    return ONE if not n else base if n == 1 else Pow(base, num(n))


def _taken(e: Expr, x: Sym) -> tuple[Expr, Fraction]:
    """``(e^x, \\frac{1}{2})`` for ``e^x\\sqrt{|x|}``: the power of ``|x|``"""
    if isinstance(e, Neg):
        rest, n = _taken(e.arg, x)
        return minus(rest), n
    if isinstance(e, Mul):
        found = [_taken(f, x) for f in e.factors]
        return product(*(r for r, _ in found)), sum((n for _, n in found), Fraction(0))
    if isinstance(e, Frac):
        (above, a), (below, b) = _taken(e.num, x), _taken(e.den, x)
        return quotient(above, below), a - b
    bars = Apply("abs", (x,))
    if e == bars:
        return ONE, Fraction(1)
    if isinstance(e, Root) and e.radicand == bars and (k := rational_value(e.index)):
        return ONE, 1 / k
    if isinstance(e, Pow) and e.base == bars and (k := rational_value(e.exp)) is not None:
        return ONE, k
    return e, Fraction(0)


# -- is it simple? ---------------------------------------------------------------------------------
def _values(e: Expr, x: Sym) -> list[tuple[Fraction, mpmath.mpf]]:
    others = sorted(free_letters(e) - {x}, key=lambda s: s.name)
    env = {s: mpmath.mpf(17 + 12 * i) / 11 for i, s in enumerate(others)}
    out = []
    for at in PLACES:
        v = mp_value(e, {**env, x: mpmath.mpf(at.numerator) / at.denominator})
        if isinstance(v, mpmath.mpf) and mpmath.isfinite(v):
            out.append((at, v))
    return out[:ENOUGH]


def _is_simple(e: Expr, x: Sym) -> bool:
    """A number, or ``\\frac{c}{(x - a)^2}``: then ``\\frac{1}{e}`` is a polynomial of degree 2."""
    found = _values(e, x)
    if len(found) < ENOUGH:
        return False
    if _all_same([v for _, v in found]):
        return True
    if any(abs(v) < CLOSE for _, v in found):
        return False
    points = [(mpmath.mpf(at.numerator) / at.denominator, 1 / v) for at, v in found]
    three = points[:3]
    for at, wanted in points[3:]:
        value = mpmath.fsum(
            v * mpmath.fprod((at - b) / (a - b) for b, _ in three if b != a) for a, v in three
        )
        if abs(value - wanted) > CLOSE * (1 + abs(wanted)):
            return False
    return True


def _all_same(values: Sequence[mpmath.mpf]) -> bool:
    return all(abs(v - values[0]) <= CLOSE * (1 + abs(values[0])) for v in values)


def _constant(e: Expr, x: Sym) -> Expr | None:
    """``6`` for ``5 - \\tan^2 x + \\sec^2 x``"""
    own = neat(e)
    if own.free_of(x):
        return own
    found = _values(own, x)
    if len(found) < ENOUGH or not _all_same([v for _, v in found]):
        return None
    for at in KNOWN:
        if undefined_at(own, {x: at}) is not None:
            continue
        value = neat(substitute(own, {x: at}))
        if same(own, value):
            return value
    return None


def _over_square(e: Expr, x: Sym) -> Expr | None:
    own = neat(e)
    return own if isinstance(own, Frac | Neg) else None


# -- a new variable --------------------------------------------------------------------------------
@dataclass(frozen=True)
class _New:
    t: Sym
    of_x: Expr
    """``t(x)``"""
    rate: Expr
    """``t'``"""
    scale: Expr
    """The factor by which the equation is divided: ``a_2(t')^2``"""
    one: Expr
    """The number in front of the first derivative."""
    zero: Expr
    """The number in front of the function."""
    q: Expr
    """The factor of the function when the highest derivative has the factor 1"""
    steps: tuple[Step, ...]


def _new_variable(form: Linear) -> _New | None:
    q, x = form.q, form.q.x
    p, s = (neat(quotient(form.a[k], form.a[2])) for k in (1, 0))
    half = None if s.free_of(x) else _half(s, x, q.start)
    if half is None:
        return None
    try:
        ratio = quotient(total(derivative(half, x), product(p, half)), _square(half))
    except (ValueError, ArithmeticError):
        return None
    found = _values(ratio, x)
    if len(found) < ENOUGH - 2 or not _all_same([v for _, v in found]):
        return None
    one, zero = _constant(ratio, x), _constant(quotient(s, _square(half)), x)
    if one is None or zero is None:
        return None
    whole = q.antiderivative(half, x)
    if whole is None or not whole[0].free_of(q.y) or size(whole[0]) > MAX_SIZE:
        return None
    of_x, front = _without_number(_without_bars(neat(whole[0])))
    if front != ONE:  # a multiple of t is as good, so t = x^2 and not \frac{x^2}{2}
        half = neat(quotient(half, front))
        one, zero = neat(product(one, front)), neat(product(zero, _square(front)))
    t = q.names.new("t s z")
    return _New(t, of_x, half, neat(product(form.a[2], _square(half))), one, zero, s, whole[1])


def _without_bars(e: Expr) -> Expr:
    """``\\ln(x + \\sqrt{x^2 + 1})``: the root is greater than ``|x|``."""
    put: dict[Expr, Expr] = {}
    for _, n in e.walk():
        if isinstance(n, Apply) and n.fn == "abs" and isinstance(n.args[0], Add):
            inner = n.args[0]
            roots = [t for t in inner.terms if isinstance(t, Root) and t.index == Int(2)]
            others = [t for t in inner.terms if t not in roots]
            if len(roots) == len(others) == 1 and is_positive(
                neat(total(roots[0].radicand, minus(_square(others[0]))))
            ):
                put[n] = inner
    return substitute(e, put)


def _without_number(e: Expr) -> tuple[Expr, Expr]:
    """``(x^2, \\frac{1}{2})`` for ``\\frac{x^2}{2}``"""
    if isinstance(e, Neg):
        inner, front = _without_number(e.arg)
        return inner, minus(front)
    if isinstance(e, Mul):
        numbers = [f for f in e.factors if rational_value(f) is not None]
        if numbers:
            return product(*(f for f in e.factors if f not in numbers)), product(*numbers)
    if isinstance(e, Frac):
        (above, a), (below, b) = _without_number(e.num), _without_number(e.den)
        return neat(quotient(above, below)), neat(quotient(a, b))
    return (ONE, e) if rational_value(e) is not None and e != ONE else (e, ONE)


def _half(s: Expr, x: Sym, start: Expr | None) -> Expr | None:
    """``\\sqrt{|s|}`` without the numbers in it: ``\\frac{1}{\\sqrt x}`` for ``\\frac{4}{x}``"""
    parts: dict[Expr, Fraction] = {}
    if not _powers(s, Fraction(1), x, parts):
        return None
    above: list[Expr] = []
    below: list[Expr] = []
    under: list[tuple[Expr, Fraction]] = []
    for base, n in parts.items():
        if isinstance(base, Pow) and rational_value(base.exp) is None:  # e^{2x}
            above.append(Pow(base.base, neat(product(num(n * HALF), base.exp))))
            continue
        whole = n * HALF
        if whole.denominator == 2 and n.denominator == 1:
            under.append((base, whole))
        elif whole > 0:
            above.append(base if whole == 1 else Pow(base, num(whole)))
        else:
            below.append(base if whole == -1 else Pow(base, num(-whole)))
    for side, sign in ((above, 1), (below, -1)):
        inside = [(b, sign * w) for b, w in under if sign * w > 0]
        if not inside:
            continue
        side.extend(b if w == Fraction(3, 2) else Pow(b, num(w - HALF)) for b, w in inside if w > 1)
        radicand = expand(product(*(b for b, _ in inside)))
        side.append(Root(_positive(radicand, x, start), Int(2)))
    return neat(quotient(product(*above), product(*below)))


def _positive(e: Expr, x: Sym, start: Expr | None) -> Expr:
    """``1 - x^2`` for ``x^2 - 1`` when the solution starts at 0"""
    v = mp_value(substitute(e, {x: start or ZERO}), {})
    return neat(minus(e)) if isinstance(v, mpmath.mpf) and v < 0 else e


def _powers(e: Expr, n: Fraction, x: Sym, out: dict[Expr, Fraction]) -> bool:
    """The factors with ``x`` in them, and their powers."""
    if e.free_of(x):
        return True
    if isinstance(e, Neg):
        return _powers(e.arg, n, x, out)
    if isinstance(e, Mul):
        return all(_powers(f, n, x, out) for f in e.factors)
    if isinstance(e, Frac):
        return _powers(e.num, n, x, out) and _powers(e.den, -n, x, out)
    if isinstance(e, Pow | Root):
        base = e.base if isinstance(e, Pow) else e.radicand
        k = rational_value(e.exp if isinstance(e, Pow) else e.index)
        if k:
            return _powers(base, n * (k if isinstance(e, Pow) else 1 / k), x, out)
        if isinstance(e, Root) or not e.base.free_of(x):
            return False
    out[e] = out.get(e, Fraction(0)) + n
    return True


def _through(q: Question, form: Linear, new: _New, g: Expr) -> Iterator[Solution]:
    """The solutions of the equation in ``t``, and ``t(x)`` in them."""
    t, name = new.t, q.ode.names[0]
    function = Apply(name, (t,), Meta(hints=("dependent",)))
    rates = [Derivative(function, t, k) for k in (2, 1)]
    lhs = total(rates[0], _in_front(new.one, rates[1]), _in_front(new.zero, function))
    lower = Eq(lhs, g)
    named = Eq(t, new.of_x)
    said: dict[str, Expr | str | int] = {
        "t": t,
        "named": named,
        "rate": new.rate,
        "slope": q.said(q.slope),
        "dt": rates[1],
        "scale": new.scale,
        "q": new.q,
    }
    key = "new-variable-plain" if new.scale == ONE else "new-variable"
    where = _interval(q, new)
    step = q.fact("new-variable", form.last, lower, said, new.steps, key=key, conditions=where)
    first = replace(step, bindings=(("t", named),))
    for one, inner in _solved(q, name, lower):
        value = _back_in(one.rhs, t, new.of_x, inner.constants)
        last = q.fact(
            "back",
            inner.steps[-1].after,
            q.eq(q.y, value),
            {"named": named},
            key="back-variable",
        )
        steps = [*form.steps, first, *inner.steps, last]
        short = _without_factors(value, inner.constants)
        if short != value:
            steps.append(q.fact("rename", last.after, q.eq(q.y, short), key="rename-all"))
        conditions = (*where, *inner.conditions)
        yield Solution((steps[-1].after,), tuple(steps), inner.constants, conditions)


def _interval(q: Question, new: _New) -> tuple[Expr, ...]:
    """``-1 < x < 1`` for ``t = \\arcsin x``. Where the equation itself has a value on one side
    of 0 only, the answer says so."""
    if not any(
        isinstance(n, Root) and isinstance(n.radicand, Add) and not is_positive(n.radicand)
        for _, n in new.rate.walk()
    ):
        return ()
    return interval_for(q, (new.rate,), (), q.start or ZERO) or ()


def _without_factors(e: Expr, constants: Sequence[Sym]) -> Expr:
    """``C_2x\\sqrt{1 - x^2}`` for ``2C_2x\\sqrt{1 - x^2}``"""

    def e_has(c: Sym) -> int:
        return sum(n == c for _, n in e.walk())

    terms = []
    for t in terms_of(e):
        inner = t.arg if isinstance(t, Neg) else t
        own = [
            c for c in constants if c in factors_of(inner.num if isinstance(inner, Frac) else inner)
        ]
        terms.append(t if len(own) != 1 or e_has(own[0]) > 1 else _plain(inner))
    return total(*terms)


def _plain(e: Expr) -> Expr:
    """``Cx`` for ``\\frac{3Cx}{2}``"""
    if isinstance(e, Frac):
        return _plain(e.num) if rational_value(e.den) is not None else Frac(_plain(e.num), e.den)
    return product(*(f for f in factors_of(e) if rational_value(f) is None))


def _back_in(e: Expr, t: Sym, of_x: Expr, constants: Sequence[Sym]) -> Expr:
    """``t(x)`` for ``t``: ``x^2`` for ``e^{2\\ln x}``, ``x`` for ``\\sin(\\arcsin x)``"""
    put: dict[Expr, Expr] = {}
    for _, n in e.walk():
        if n.free_of(t) or n in put:
            continue
        if isinstance(n, Pow) and n.base == E:
            put[n] = exponential(neat(substitute(n.exp, {t: of_x})))
        if isinstance(n, Apply) and n.fn in {"sin", "cos"}:
            known = _of_inverse(n, t, of_x)
            put[n] = known or Apply(n.fn, (neat(substitute(n.args[0], {t: of_x})),))
    whole = substitute(substitute(e, put), {t: of_x})
    terms = map(_one_fraction, terms_of(whole))
    return total(*(t if free_letters(t) & {*constants} else neat(t) for t in terms))


def _one_fraction(e: Expr) -> Expr:
    """``\\frac{C_2}{x^2}`` for ``C_2\\frac{1}{x^2}``"""
    if isinstance(e, Neg):
        return minus(_one_fraction(e.arg))
    if not isinstance(e, Mul):
        return e
    above = [f.num if isinstance(f, Frac) else f for f in e.factors]
    return quotient(product(*above), product(*(f.den for f in e.factors if isinstance(f, Frac))))


def _of_inverse(e: Apply, t: Sym, of_x: Expr) -> Expr | None:
    """``\\sin(2\\arcsin u) = 2u\\sqrt{1 - u^2}``"""
    k = rational_value(neat(quotient(e.args[0], t)))
    if not isinstance(of_x, Apply) or of_x.fn != "arcsin" or k not in {1, 2}:
        return None
    u = of_x.args[0]
    other = _other_side(u)
    if k == 1:
        return u if e.fn == "sin" else other
    return (
        product(Int(2), u, other)
        if e.fn == "sin"
        else neat(total(ONE, minus(product(Int(2), _square(u)))))
    )


def _other_side(u: Expr) -> Expr:
    """``\\sqrt{1 - u^2}``: ``\\frac{\\sqrt{4 - x^2}}{2}`` for ``\\frac{x}{2}``"""
    above, below = (u.num, u.den) if isinstance(u, Frac) else (u, ONE)
    if rational_value(below) is None:
        above, below = u, ONE
    inside = expand(total(_square(below), minus(_square(above))))
    return neat(quotient(Root(inside, Int(2)), below))


# -- the right side in the new variable ------------------------------------------------------------
def _in_letter(g: Expr, new: _New, x: Sym) -> Expr | None:
    """``-2t`` for ``\\frac{1}{x^2}`` when ``t = -\\frac{1}{2x^2}``"""
    if g.free_of(x):
        return g
    t, of_x = new.t, new.of_x
    ways: list[dict[Expr, Expr]] = [{of_x: t}]
    parts: dict[Expr, Fraction] = {}
    if _powers(of_x, Fraction(1), x, parts) and len(parts) == 1:
        ((base, n),) = parts.items()
        if base == x and neat(substitute(of_x, {x: ONE})) == ONE:
            ways.append({x: t if n == 1 else neat(Pow(t, num(1 / n)))})
        if isinstance(base, Pow) and base.base == E:
            k = neat(quotient(base.exp, x))
            if k.free_of(x):
                ways.append({x: neat(quotient(Apply("ln", (t,)), k))})
    if isinstance(of_x, Apply) and of_x.args[0] == x and of_x.fn in INVERSE:
        ways.append({x: Apply(INVERSE[of_x.fn], (t,))})
    if isinstance(of_x, Apply) and of_x.fn in {"sin", "cos"}:
        other = Apply("cos" if of_x.fn == "sin" else "sin", of_x.args)
        ways.append({of_x: t, other: Root(total(ONE, minus(_square(t))), Int(2))})
    if isinstance(of_x, Apply) and of_x.fn == "ln" and x in {of_x.args[0], _inside_bars(of_x)}:
        ways.append({x: Pow(E, t)})
    for put in ways:
        found = neat(substitute(g, put))
        if found.free_of(x) and same(substitute(found, {t: of_x}), g):
            return found
    return None


def _inside_bars(e: Apply) -> Expr:
    inner = e.args[0]
    return inner.args[0] if isinstance(inner, Apply) and inner.fn == "abs" else inner


__all__ = ["new_function", "new_variable"]
