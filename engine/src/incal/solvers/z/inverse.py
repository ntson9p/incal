r"""The rules for ``\mathcal{Z}^{-1}\{X(z)\}``.

A quotient of polynomials is split into the rows of the table. The rows have a factor ``z``
above the line, ``\frac{z}{z-a}``, so ``\frac{X(z)}{z}`` is split when the numerator has this
factor; otherwise the parts are ``\frac{A}{z-a} = z^{-1}\frac{Az}{z-a}`` and begin at
``n = 1``. With a region ``r_1 < |z| < r_2`` the places on or inside the inner circle belong
to ``n \ge 0`` and the other ones to ``n < 0``.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from typing import Final

from incal.algebra.terms import expand
from incal.core.steps import Param, Step
from incal.ir.nodes import Add, Apply, Eq, Expr, Frac, Int, Mul, Neg, Pow, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.fourier.common import surd
from incal.solvers.laplace.common import Work as LaplaceWork
from incal.solvers.laplace.common import facing, whole
from incal.solvers.laplace.forward import has_unknown
from incal.solvers.laplace.fractions import (
    Coefficients,
    Factor,
    Rational,
    Simple,
    gone,
    over,
    plus,
    read_fraction,
    simple_fractions,
    square_root,
    times,
    trimmed,
    written,
)
from incal.solvers.laplace.inverse import _ansatz
from incal.solvers.odes.common import evaluated, factors_of, neat, terms_of
from incal.solvers.z.common import (
    MAX_DEPTH,
    ONE,
    PI,
    TWO,
    ZERO,
    E,
    Found,
    Work,
    ZError,
    at_place,
    depends,
    factors,
    is_row,
    less,
    minus,
    power,
    power_in,
    product,
    quotient,
    replace,
    root,
    split_constant,
    step,
    tidy,
    total,
)
from incal.solvers.z.forms import settled
from incal.solvers.z.members import angle_at, is_step, power_of, same_elements, short
from incal.solvers.z.named import named, product_of
from incal.solvers.z.table import wave_image
from incal.verify.signs import number_sign

NICE: Final = 12
"""Angles are looked up among the multiples of ``\\frac{\\pi}{12}``."""


def invert(w: Work, f: Expr, depth: int = 0) -> Found:
    """``\\mathcal{Z}^{-1}\\{X(z)\\}`` with its steps; :class:`ZError` when no way is found."""
    if depth > MAX_DEPTH:
        raise ZError("z-unknown-inverse")
    row = _row(w, f)
    if row is not None:
        return row
    if has_unknown(f):
        found = named(w, f, lambda e: invert(w, e, depth + 1))
        if found is not None:
            return found
    c, g = split_constant(f, w.s)
    if isinstance(f, Add) and not _is_whole(w, f):
        return _linear(w, f, depth)
    if not isinstance(f, Add) and (c != ONE or g == ONE):
        return _linear(w, f, depth)
    for way in (_positive, _delayed, _rational, _special):
        found = way(w, f, depth)
        if found is not None:
            return found
    if any(_is_function(x, w.s) for x, _ in factors(f)) and len(factors(f)) > 1:
        return product_of(w, f, lambda e: invert(w, e, depth + 1))
    raise ZError("z-unknown-inverse")


def _is_whole(w: Work, f: Add) -> bool:
    """A sum whose parts have no sequences alone: ``\\frac{z^2}{z-1} - z``"""
    if any(_grows(w, x) for x in f.terms):
        return True
    return any(isinstance(x, Frac) and depends(x.den, w.s) for x in f.terms) and any(
        whole_power(x, w.s) for x in f.terms
    )


def whole_power(x: Expr, z: Sym) -> bool:
    """``z`` or ``z^2`` with a number"""
    _, g = split_constant(x, z)
    k = whole(g.exp) if isinstance(g, Pow) and g.base == z else None
    return g == z or (k is not None and k > 0)


def _grows(w: Work, f: Expr) -> bool:
    r = read(w, f)
    return r is not None and len(r.top) - 1 > sum(x.degree * x.times for x in r.factors)


# -- linearity -------------------------------------------------------------------------------
def _linear(w: Work, f: Expr, depth: int) -> Found:
    goal = w.back(f)
    parts = [split_constant(x, w.s) for x in terms_of(f)]
    parts = [(c, g) for c, g in parts if c != ZERO]
    if not parts:
        return Found(goal, ZERO, (step("zero-inverse", goal, ZERO, {}),))
    found = []
    for _, g in parts:
        found.append(invert(w, g, depth + 1))
        w.seen.setdefault(g, found[-1])
    apart = total(*(product(c, x.start) for (c, _), x in zip(parts, found, strict=True)))
    values = [product(c, x.value) for (c, _), x in zip(parts, found, strict=True)]
    steps: list[Step] = []
    if apart != goal:
        steps.append(step("linear-inverse", goal, apart, {"f": f}))
    if len(parts) == 1:
        c = parts[0][0]
        steps += found[0].inside(lambda e: product(c, e)).steps
    else:
        plain = all(is_row(x) for x in found)
        children = [_as_child(x) for x in found if x.steps]
        key = "each-table-inverse" if plain else "each-inverse"
        steps.append(step(key, apart, total(*values), {}, children))
    out = Found(goal, total(*values), tuple(steps))
    new = short(w, same_elements(w, out.value))
    return out.then(new, lambda a, b: step("simplify", a, b, {}))


def _as_child(x: Found) -> Step:
    if x.is_one_step:
        return x.steps[0]
    return step("one-inverse", x.start, x.value, {"value": x.value}, x.steps)


# -- the table -------------------------------------------------------------------------------
@dataclass(frozen=True)
class Row:
    value: Expr
    rule: tuple[Expr, Expr]
    where: tuple[tuple[Sym, Expr], ...] = ()


def _row(w: Work, f: Expr) -> Found | None:
    """One line of the table, read from right to left"""
    goal = w.back(f)
    found = _entry(w, f)
    if found is None:
        return None
    params: dict[str, Param] = {"rule": Eq(w.back(found.rule[0]), found.rule[1]), "n": w.t}
    key = "table-inverse"
    if found.where:
        key = "table-inverse-with"
        ((letter, special),) = found.where
        params["a"], params["value"] = letter, special
    return Found(goal, found.value, (step(key, goal, found.value, params),))


def _letter(w: Work, special: Expr, choices: str) -> tuple[Sym, tuple[tuple[Sym, Expr], ...]]:
    if isinstance(special, Sym):
        return special, ()
    a = w.new_letter(choices)
    return a, ((a, special),)


def _entry(w: Work, f: Expr) -> Row | None:
    n, z = w.t, w.s
    if f == ONE:
        delta = w.pulse(n)
        return Row(delta, (ONE, delta))
    k = whole(f.exp) if isinstance(f, Pow) and f.base == z else None
    if isinstance(f, Frac) and f.num == ONE:
        k = -1 if f.den == z else None
        if isinstance(f.den, Pow) and f.den.base == z:
            up = whole(f.den.exp)
            k = None if up is None else -up
    if k is None and f == z:
        k = 1
    if k is not None and (k < 0 or w.two_sided):
        value = w.pulse(tidy(total(n, Int(k))))
        return Row(value, (power(z, Int(k)), value))
    if isinstance(f, Pow) and f.base == z and k is None and isinstance(f.exp, Neg):
        m = f.exp.arg
        if isinstance(m, Sym):
            value = w.pulse(less(n, m))
            return Row(value, (f, value))
    if isinstance(f, Pow) and f.base == E:
        c, g = split_constant(f.exp, z)
        if g == quotient(ONE, z) or g == Pow(z, Int(-1)):
            below = Apply("factorial", (n,))
            a, where = _letter(w, c, "a b c k") if c != ONE else (ONE, ())
            top = power_of(c, n)
            general = (Pow(E, quotient(a, z)), quotient(power_of(a, n), below))
            general = (general[0], right(w, general[1]))
            return Row(right(w, quotient(top, below)), general, where)
    return _fraction_row(w, f)


def right(w: Work, e: Expr) -> Expr:
    """``e\\,u[n]`` when the answer is for all ``n``"""
    if not w.two_sided:
        return e
    return w.switch(w.t) if e == ONE else product(e, w.switch(w.t))


def _fraction_row(w: Work, f: Expr) -> Row | None:
    """``\\frac{z}{z-a}``, ``\\frac{az}{(z-a)^2}``, ``\\frac{z}{(z-a)^{k+1}}`` and
    ``\\frac{1}{z-a}``"""
    n, z = w.t, w.s
    if not isinstance(f, Frac):
        return None
    c, above = split_constant(f.num, z)
    base, m = (f.den.base, whole(f.den.exp)) if isinstance(f.den, Pow) else (f.den, 1)
    if m is None or m < 1 or m > 6:
        return None
    a = _place(base, z)
    if a is None or a == ZERO:
        return None
    b: Expr
    if w.two_sided and not _is_inside(w, a):
        return _left_row(w, f, a, m, above, c)
    if above == z and m == 1 and c == ONE:
        if a == ONE:
            return Row(right(w, ONE), (f, right(w, ONE)))
        b, where = _letter(w, a, "a b c k")
        said = right(w, power_of(b, n))
        return Row(right(w, power_of(a, n)), (quotient(z, less(z, b)), said), where)
    if above == z and m == 2 and c == a:
        if a == ONE:
            return Row(right(w, n), (f, right(w, n)))
        b, where = _letter(w, a, "a b c k")
        said = right(w, product(n, power_of(b, n)))
        rule = (quotient(product(b, z), Pow(less(z, b), TWO)), said)
        return Row(right(w, product(n, power_of(a, n))), rule, where)
    if c != ONE:
        return None
    if above == z and m >= 2:
        value = product(_binomial(n, m - 1), power_of(a, less(n, Int(m - 1))))
        b, where = _letter(w, a, "a b c k") if a != ONE else (ONE, ())
        said = right(w, product(_binomial(n, m - 1), power_of(b, less(n, Int(m - 1)))))
        return Row(right(w, value), (quotient(z, Pow(less(z, b), Int(m))), said), where)
    if above == ONE:
        jump = w.switch(less(n, ONE))
        before = less(n, ONE)
        front = _binomial(before, m - 1)
        value = product(front, power_of(a, less(n, Int(m))), jump)
        b, where = _letter(w, a, "a b c k") if a != ONE else (ONE, ())
        said = product(front, power_of(b, less(n, Int(m))), jump)
        return Row(value, (quotient(ONE, power(less(z, b), Int(m))), said), where)
    return None


def _left_row(  # noqa: PLR0917
    w: Work, f: Frac, a: Expr, m: int, above: Expr, c: Expr
) -> Row | None:
    """The same rows for a place outside of the ring: the sequence stands left of 0."""
    n, z = w.t, w.s
    if c == a and above == z and m == 2:  # \\frac{az}{(z-a)^2}
        jump = w.switch(less(minus(n), ONE))
        c, where = _letter(w, a, "a b c k") if a != ONE else (ONE, ())
        left = minus(product(n, power_of(c, n), jump))
        rule = (quotient(product(c, z), Pow(less(z, c), TWO)), left)
        return Row(minus(product(n, power_of(a, n), jump)), rule, where)
    if c != ONE or above not in (z, ONE):
        return None
    late = 0 if above == z else 1
    b: Expr
    jump = w.switch(less(minus(n), ONE) if late == 0 else minus(n))
    at_ = n if late == 0 else less(n, ONE)
    front = _binomial(at_, m - 1)
    value = minus(product(front, power_of(a, less(n, Int(m - 1 + late))), jump))
    b, where = _letter(w, a, "a b c k") if a != ONE else (ONE, ())
    said = minus(product(front, power_of(b, less(n, Int(m - 1 + late))), jump))
    return Row(value, (quotient(above, power(less(z, b), Int(m))), said), where)


def _place(e: Expr, z: Sym) -> Expr | None:
    """``a`` for ``z - a``"""
    if e == z:
        return ZERO
    if not isinstance(e, Add) or [t for t in e.terms if depends(t, z)] != [z]:
        return None
    return tidy(minus(total(*(t for t in e.terms if t != z))))


def _binomial(n: Expr, k: int) -> Expr:
    """``\\frac{n(n-1)}{2}``"""
    if k == 0:
        return ONE
    below = 1
    for j in range(2, k + 1):
        below *= j
    return quotient(product(*(tidy(less(n, Int(j))) for j in range(k))), Int(below))


def _is_inside(w: Work, a: Expr) -> bool:
    """The place ``a`` is on or inside of the inner circle of the region."""
    for r, side in w.circles:
        gap = neat(less(modulus_of(w, a), r))
        sign = 0 if gap == ZERO else _sign_in(w, gap)
        if sign is None:
            continue
        if side == "low" and sign <= 0:
            return True
        if side == "high" and sign >= 0:
            return False
    if not any(side == "high" for _, side in w.circles):
        return True
    raise ZError("z-unknown-inverse")


def modulus_of(w: Work, a: Expr) -> Expr:
    from incal.solvers.z.region import modulus  # noqa: PLC0415 - reads the same places

    return modulus(w, a)


def _sign_in(w: Work, e: Expr) -> int | None:
    if not free_letters(e):
        found = number_sign(e)
        return None if found is None else found[0]
    if w.is_positive_now(e):
        return 1
    return -1 if w.is_positive_now(neat(minus(e))) else None


# -- positive powers -------------------------------------------------------------------------
def _positive(w: Work, f: Expr, depth: int) -> Found | None:
    """``\\frac{z}{z - \\frac12}`` for ``\\frac{1}{1 - \\frac12z^{-1}}``"""
    z = w.s
    if not any(
        isinstance(x, Add) and any(_power_below(t, z) for t in x.terms) for _, x in f.walk()
    ):
        return None
    if isinstance(f, Add):
        if any(depends(x, z) and _is_function(x, z) for _, x in f.walk()):
            return None
        above, below = _together(f, z)
        new = quotient(above, below)
        if not depends(_without_powers(below, z), z):
            return None
    else:
        parts = [(_cleared(x, z), under) for x, under in factors(f)]
        above_ = [y for (a, _), under in parts if not under for y in (a,)]
        above_ += [b for (_, b), under in parts if under]
        below_ = [b for (_, b), under in parts if not under]
        below_ += [a for (a, _), under in parts if under]
        new = _cancelled(product(*above_), product(*below_), z)
    if new == f:
        return None
    inner = invert(w, new, depth + 1)
    goal = w.back(f)
    first = step("positive-powers", goal, inner.start, {"f": new, "z": z})
    return Found(goal, inner.value, (first, *inner.steps))


def _is_function(x: Expr, z: Sym) -> bool:
    return (isinstance(x, Apply) and depends(x, z)) or (isinstance(x, Pow) and depends(x.exp, z))


def _power_below(t: Expr, z: Sym) -> int:
    """2 for ``3z^{-2}`` and for ``\\frac{3}{z^2}``"""
    _, g = split_constant(t, z)
    if isinstance(g, Pow) and g.base == z:
        k = whole(g.exp)
        return -k if k is not None and k < 0 else 0
    if isinstance(g, Frac) and g.num == ONE:
        if g.den == z:
            return 1
        if isinstance(g.den, Pow) and g.den.base == z:
            return whole(g.den.exp) or 0
    return 0


def _together(f: Expr, z: Sym) -> tuple[Expr, Expr]:
    from incal.solvers.odes.common import over_one_line  # noqa: PLC0415

    a, b = over_one_line(f)
    return facing(tidy(a), z), facing(tidy(b), z)


def _without_powers(e: Expr, z: Sym) -> Expr:
    return product(*(x for x in factors_of(e) if not (x == z or power_in(x, z))))


def _cleared(x: Expr, z: Sym) -> tuple[Expr, Expr]:
    """``z - \\frac12`` and ``z`` for ``1 - \\frac12z^{-1}``"""
    base, n = (x.base, whole(x.exp)) if isinstance(x, Pow) else (x, 1)
    if n is None or n == 0:
        return x, ONE
    if n < 0:
        a, b = _cleared(power(base, Int(-n)), z)
        return b, a
    if not isinstance(base, Add):
        return x, ONE
    k = max((_power_below(t, z) for t in base.terms), default=0)
    if k == 0:
        return x, ONE
    up = facing(total(*(tidy(product(t, power(z, Int(k)))) for t in base.terms)), z)
    up = _exponents(up, z)
    return power(up, Int(n)), power(z, Int(k * n))


def _exponents(e: Expr, z: Sym) -> Expr:
    """``z^{-1}z^2 = z`` in every term"""
    out = []
    for t in terms_of(e):
        c, g = split_constant(t, z)
        k = 0
        rest: list[Expr] = []
        for x, below in factors(g):
            p = power_in(x, z)
            if p:
                k += -p if below else p
            else:
                rest.append(x)
        out.append(product(c, *rest, power(z, Int(k))))
    return facing(total(*out), z)


def _cancelled(above: Expr, below: Expr, z: Sym) -> Expr:
    """``z`` out of both sides"""
    up = sum(power_in(x, z) for x in factors_of(above))
    low = sum(power_in(x, z) for x in factors_of(below))
    a = [x for x in factors_of(above) if not power_in(x, z)]
    b = [x for x in factors_of(below) if not power_in(x, z)]
    k = up - low
    power_ = power(z, Int(abs(k)))
    if k >= 0:
        return quotient(product(*_front(a, z), power_, *_back(a, z)), product(*b))
    return quotient(product(*a), product(power_, *b))


def _front(items: Sequence[Expr], z: Sym) -> list[Expr]:
    return [x for x in items if not depends(x, z)]


def _back(items: Sequence[Expr], z: Sym) -> list[Expr]:
    return [x for x in items if depends(x, z)]


# -- delays ----------------------------------------------------------------------------------
def _delayed(w: Work, f: Expr, depth: int) -> Found | None:
    """``z^{-k}G(z)`` belongs to ``g[n-k]u[n-k]``; in a two-sided problem to ``g[n-k]``."""
    n, z = w.t, w.s
    k = 0
    shown = False  # as in z^{-3}\frac{z^3}{...}
    above: list[Expr] = []
    below: list[Expr] = []
    for x, under in factors(f):
        p = power_in(x, z)
        if p:
            k += p if under else -p
            shown = shown or p < 0
        else:
            (below if under else above).append(x)
    rest = quotient(product(*above), product(*below))
    if k <= 0 and not shown and not (w.two_sided and _grows(w, f) and depends(rest, z)):
        return None
    r = read(w, rest)
    if r is None:
        if not any(_is_function(x, z) for _, x in rest.walk()) and not has_unknown(rest):
            return None
        g = rest
    else:
        p_, q_ = len(r.top) - 1, sum(y.degree * y.times for y in r.factors)
        if p_ > q_ or q_ == 0:
            return None  # partial fractions, or only impulses
        k += q_ - p_
        g = quotient(product(*above, power(z, Int(q_ - p_))), product(*below))
    if k <= 0 and not w.two_sided:
        return None
    seen = w.seen.get(g)
    inner = invert(w, g, depth + 1) if seen is None else seen
    goal = w.back(f)
    delay = power(z, Int(-k))
    jump = w.switch(less(n, Int(k)))
    later = at_place(inner.value, n, less(n, Int(k)))
    later = later if w.two_sided else product(later, jump)
    params: dict[str, Param] = {
        "k": Int(abs(k)),
        "n": n,
        "inner": Eq(inner.start, inner.value),
        "delay": delay,
        "g": g,
    }
    key = "delay-inverse"
    if w.two_sided:
        key = "shift-inverse" if k > 0 else "shift-inverse-early"
    # the same rest was solved before: its steps are not shown again
    first = step(key, goal, later, params, inner.steps if seen is None else ())
    out = Found(goal, later, (first,))
    return out.then(short(w, _switches_out(w, later)), lambda a, b: step("simplify", a, b, {}))


def _switches_out(w: Work, e: Expr) -> Expr:
    """``u[n-3]`` for ``u[n-1]u[n-3]``, ``\\delta[n-2]`` for ``\\delta[n-2]u[n-2]``"""
    out: list[Expr] = []
    c, g = split_constant(e, w.t)
    items = factors_of(g)
    jumps = [x for x in items if is_step(x)]
    brackets = [x for x in items if isinstance(x, Add)]
    if (
        len(jumps) == 1
        and len(brackets) == 1
        and any(isinstance(x, Apply) and x.fn in ("impulse", "step") for _, x in brackets[0].walk())
    ):
        rest = [x for x in items if x is not brackets[0]]
        return total(*(_switches_out(w, product(c, t, *rest)) for t in brackets[0].terms))
    if len(jumps) > 1:
        last = max(jumps, key=lambda x: _start(x, w.t))
        items = tuple(x for x in items if not is_step(x) or x is last)
        jumps = [last]
    spikes = [x for x in items if isinstance(x, Apply) and x.fn == "impulse"]
    if spikes and jumps and _start(spikes[0], w.t) >= _start(jumps[0], w.t):
        items = tuple(x for x in items if x is not jumps[0])
    out.append(product(c, *items))
    return total(*out)


def _start(x: Expr, n: Sym) -> int:
    assert isinstance(x, Apply)
    return whole(neat(less(n, x.args[0]))) or 0


# -- quotients of polynomials ----------------------------------------------------------------
def helper(w: Work) -> LaplaceWork:
    return LaplaceWork(w.t, w.s, w.ctx, w.conditions, needs=w.needs, used=w.used)


def read(w: Work, f: Expr) -> Rational | None:
    """The fraction with all real zeros below, and without common factors"""
    from incal.solvers.odes.common import over_one_line  # noqa: PLC0415

    z = w.s
    if any(_is_function(x, z) for _, x in f.walk()) or has_unknown(f):
        return None
    plain = _no_negative(f, z)
    r = read_fraction(helper(w), plain)
    if r is None:
        r = read_fraction(helper(w), quotient(*over_one_line(plain)))
    if r is None or not r.top:
        return None
    out: list[Factor] = []
    for x in r.factors:
        apart = None if x.gamma is None else tidy(minus(x.gamma))
        sign = None if apart is None or free_letters(apart) else number_sign(apart)
        if apart is None or sign is None or sign[0] <= 0:
            out.append(x)
            continue
        b = surd(apart)
        out += [Factor(_in_one(p), None, x.times) for p in (total(x.at, b), less(x.at, b))]
    r = replace(r, factors=out)
    return _in_lowest_terms(r)


def _in_one(p: Expr) -> Expr:
    """``\\frac{1+\\sqrt 5}{2}`` for ``\\frac12 + \\frac{\\sqrt 5}{2}``"""
    from incal.solvers.odes.common import over_one_line  # noqa: PLC0415

    p = neat(p)
    return quotient(*over_one_line(p)) if isinstance(p, Add) else p


def _no_negative(e: Expr, z: Sym) -> Expr:
    if isinstance(e, Pow) and e.base == z:
        k = whole(e.exp)
        return quotient(ONE, power(z, Int(-k))) if k is not None and k < 0 else e
    children = e.children()
    new = tuple(_no_negative(c, z) for c in children)
    return e if new == children else tidy(e.rebuild(new))


def _in_lowest_terms(r: Rational) -> Rational:
    from incal.solvers.laplace.fractions import divided  # noqa: PLC0415

    top = r.top
    kept: list[Factor] = []
    for x in r.factors:
        left = x.times
        while left:
            q, rest = divided(top, x.coefficients())
            if rest or len(top) < len(x.coefficients()):
                break
            top, left = q, left - 1
        if left:
            kept.append(replace(x, times=left))
    below: Coefficients = [ONE]
    from incal.solvers.laplace.fractions import multiplied  # noqa: PLC0415

    for x in kept:
        for _ in range(x.times):
            below = multiplied(below, x.coefficients())
    return Rational([over(c, r.lead) for c in top], ONE, kept, below)


def _rational(w: Work, f: Expr, depth: int) -> Found | None:
    z = w.s
    r = read(w, f)
    if r is None:
        return None
    degree = sum(x.degree * x.times for x in r.factors)
    if len(r.top) - 1 > degree and not w.two_sided:
        raise ZError("z-none-grows", {"f": f})
    if not [x for x in r.factors if x.at != ZERO or x.gamma is not None]:
        return _only_powers(w, f, r, degree, depth)
    if len(r.top) - 1 > degree:
        raise ZError("z-unknown-inverse")
    if len(r.factors) == 1:
        found = _one_factor(w, f, r, depth)
        if found is not None:
            return found
    over_z = (
        gone(r.top[0])
        or len(r.top) - 1 == degree
        or any(x.at == ZERO and x.gamma is None for x in r.factors)
    )
    h = helper(w)
    if over_z:
        lower = _over_z(r)
        parts = simple_fractions(h, lower)
        if parts is None:
            return None
        new = total(*(_times_z(p, z) for p in parts))
        params = _ansatz(h, lower, parts)
        key = "fractions-over-z"
        params["quotient"] = lower_expression(lower, z)
    else:
        parts = simple_fractions(h, r)
        if parts is None:
            return None
        new = total(*(p.expression(z) for p in parts))
        params = _ansatz(h, r, parts)
        key = "fractions-inverse"
    if len(parts) == 1 and tidy(new) == tidy(f):
        return None
    return _again(w, f, new, (key, params), depth)


def _again(w: Work, f: Expr, new: Expr, said: tuple[str, dict[str, Param]], depth: int) -> Found:
    """``f`` in another form, and then its sequence"""
    inner = _linear(w, new, depth + 1) if isinstance(new, Add) else invert(w, new, depth + 1)
    goal = w.back(f)
    key, params = said
    if inner.start == goal:
        return inner
    first = step(key, goal, inner.start, {"f": new, "z": w.s, **params})
    return Found(goal, inner.value, (first, *inner.steps))


def lower_expression(r: Rational, z: Sym) -> Expr:
    below = product(*(power(x.base(z), Int(x.times)) for x in _simple_first(r.factors)))
    return quotient(written(r.top, z), below)


def _simple_first(items: Sequence[Factor]) -> list[Factor]:
    return sorted(items, key=lambda x: x.at != ZERO)


def _over_z(r: Rational) -> Rational:
    """``\\frac{X(z)}{z}``"""
    from incal.solvers.laplace.fractions import multiplied  # noqa: PLC0415

    if gone(r.top[0]):
        return replace(r, top=trimmed(r.top[1:]))
    out: list[Factor] = []
    known = False
    for x in r.factors:
        if x.at == ZERO and x.gamma is None:
            out.append(replace(x, times=x.times + 1))
            known = True
        else:
            out.append(x)
    if not known:
        out = [Factor(ZERO, None, 1), *out]
    return Rational(r.top, r.lead, out, multiplied(r.below, [ZERO, ONE]))


def _times_z(p: Simple, z: Sym) -> Expr:
    """``\\frac{Az}{z-a}``, ``A`` for ``\\frac{A}{z}``"""
    e = p.expression(z)
    if p.factor.at == ZERO and p.factor.gamma is None:
        return quotient(p.top[0], power(z, Int(p.j - 1)))
    sign = isinstance(e, Neg)
    e = e.arg if isinstance(e, Neg) else e
    assert isinstance(e, Frac)
    c, g = split_constant(e.num, z)
    out = quotient(product(c, z, g) if g != ONE else product(c, z), e.den)
    return minus(out) if sign else out


def _only_powers(w: Work, f: Expr, r: Rational, degree: int, depth: int) -> Found | None:
    """``\\frac{z^2+3}{z^4} = z^{-2} + 3z^{-4}``: one impulse for every power"""
    terms = [
        product(c, power(w.s, Int(k - degree)))
        for k, c in reversed(list(enumerate(r.top)))
        if not gone(c)
    ]
    new = total(*terms)
    if new == f:
        return None
    return _again(w, f, new, ("powers-apart", {}), depth)


# one factor below
def _one_factor(w: Work, f: Expr, r: Rational, depth: int) -> Found | None:
    """``\\frac{N(z)}{(z-a)^m}`` as a sum of rows, or a pair of complex places"""
    z = w.s
    (x,) = r.factors
    if x.gamma is not None:
        if x.times == 1:
            return _wave(w, f, r, x, depth)
        return _long_row(w, f, r, x)
    if x.times == 1 and len(r.top) == 1:
        new = quotient(r.top[0], less(z, x.at))
        return None if tidy(new) == tidy(f) else _again(w, f, new, ("normal-form", {}), depth)
    if x.times == 1 and gone(r.top[0]):
        new = quotient(product(r.top[1], z), less(z, x.at))
        return None if tidy(new) == tidy(f) else _again(w, f, new, ("normal-form", {}), depth)
    if len(r.top) == 2 and gone(r.top[0]) and x.times == 2:  # \frac{cz}{(z-a)^2}
        front = over(r.top[1], x.at)
        new = product(front, quotient(product(x.at, z), Pow(less(z, x.at), TWO)))
        if tidy(new) == tidy(f) and front == ONE:
            return None
        return _again(w, f, new, ("normal-form", {}), depth)
    return None


def _wave(w: Work, f: Expr, r: Rational, x: Factor, depth: int) -> Found | None:
    """``\\frac{Bz^2+Cz}{z^2-2az\\cos b+a^2}``: the two places are ``ae^{\\pm ib}``."""
    z, n = w.s, w.t
    if not gone(r.top[0]):
        return _later_wave(w, f, r, x, depth)
    found = _size_and_angle(w, x)
    if found is None:
        return None
    a, b, fn = found
    even, odd = ("cosh", "sinh") if fn == "cosh" else ("cos", "sin")
    lead = r.top[2] if len(r.top) > 2 else ZERO
    height = _height(a, b, odd, x)
    side = over(plus(r.top[1], times(lead, x.at)), height)
    side = neat(side)
    goal = w.back(f)
    rows = [
        (c, _wave_row(name, x, height, z), product(power_of(a, n), Apply(name, (angle_at(b, n),))))
        for c, name in ((lead, even), (side, odd))
        if not gone(c)
    ]
    apart = total(*(product(c, w.back(row)) for c, row, _ in rows))
    left = w.two_sided and not _is_inside(w, a)
    value = total(*(product(c, _on_side(w, v, left=left)) for c, _, v in rows))
    used = set(w.used)
    one, a_named = (ONE, False) if a == ONE else _general(w, a, "a r c p")
    w.used.add(one.name if isinstance(one, Sym) else "")
    two, b_named = _general(w, b, "b c d q")
    w.used.clear()
    w.used.update(used)
    named_ = [(x_, v_) for x_, v_, k_ in ((one, a, a_named), (two, b, b_named)) if k_]
    params: dict[str, Param] = {
        "a": a,
        "cosine": Eq(Apply(even, (two,)), neat(quotient(x.at, a))),
        "b": b,
        "n": n,
        "z": z,
        "square": _below(wave_image(even, one, two, z)),
        "size": Eq(one, a) if a_named else a,
        "angle": Eq(two, b),
    }
    steps: list[Step] = []
    key = "as-hyperbolic" if fn == "cosh" else "as-waves"
    key += "" if a_named else "-one" if a == ONE else "-letter"
    if not named_:
        key = f"{key.removesuffix('-one').removesuffix('-letter')}-plain"
    if apart != goal:
        steps.append(step(key, goal, apart, params))
    general = [
        Eq(w.back(row), v)
        for row, v in (
            (wave_image(name, one, two, z), _on_side(w, _wave_text(name, n, one, two), left=left))
            for c, _, name in ((lead, 0, even), (side, 0, odd))
            if not gone(c)
        )
    ]
    from incal.solvers.laplace.common import listed  # noqa: PLC0415

    said = {
        f"{name}{i}": v for i, both in enumerate(named_) for name, v in zip("xv", both, strict=True)
    }
    end = ("", "-with", "-with-two")[len(named_)]
    steps.append(step(f"table-waves{end}", apart, value, {"rule": listed(general), **said}))
    out = Found(goal, value, tuple(steps))
    return out.then(short(w, value), lambda c, d: step("simplify", c, d, {}))


def _repeated(k: int, e: Expr) -> Expr:
    """``-2x``, and ``-x`` for -1"""
    return minus(_repeated(-k, e)) if k < 0 else e if k == 1 else product(Int(k), e)


def _below(e: Expr) -> Expr:
    return e.den if isinstance(e, Frac) else ONE


def _height(a: Expr, b: Expr, odd: str, x: Factor) -> Expr:
    """``a\\sin b``, the distance of the two places from the real line"""
    assert x.gamma is not None
    if not free_letters(x.gamma):
        return surd(x.gamma)
    if not free_letters(b):
        return neat(product(a, surd(neat(quotient(x.gamma, product(a, a))))))
    return neat(product(a, Apply(odd, (b,)))) if _is_wave_place(x) else _plain_root(x.gamma)


def _plain_root(e: Expr) -> Expr:
    r"""``b`` for ``\sqrt{b^2}``; ``b > 0`` is a condition of the answer here."""
    found = square_root(e)
    return root(e) if found is None else found


def _is_wave_place(x: Factor) -> bool:
    return any(isinstance(y, Apply) for _, y in x.at.walk())


def _wave_row(name: str, x: Factor, height: Expr, z: Sym) -> Expr:
    """``\\frac{z(z - \\alpha)}{z^2 - 2\\alpha z + \\rho}`` or ``\\frac{\\beta z}{\\dots}``"""
    below = facing(written(x.coefficients(), z), z)
    if name.startswith("s"):
        return quotient(tidy(product(height, z)), below)
    return quotient(product(z, less(z, x.at)), below)


def _wave_text(name: str, n: Sym, a: Expr, b: Expr) -> Expr:
    return product(power_of(a, n), Apply(name, (product(b, n),)))


def _on_side(w: Work, e: Expr, *, left: bool) -> Expr:
    """``e`` for ``n \\ge 0``, or ``-e`` for ``n < 0``"""
    if left:
        return minus(product(e, w.switch(less(minus(w.t), ONE))))
    return right(w, e)


def _general(w: Work, special: Expr, choices: str) -> tuple[Expr, bool]:
    """The letter of the rule, and whether its value must be said"""
    if isinstance(special, Sym):
        return special, False
    return w.new_letter(choices), True


def _later_wave(w: Work, f: Expr, r: Rational, x: Factor, depth: int) -> Found | None:
    """``\\frac{1}{z^2+4} = z^{-1}\\frac{z}{z^2+4}``"""
    z, n = w.s, w.t
    if len(r.top) == 3:
        lower = _over_z(r)
        h = helper(w)
        parts = simple_fractions(h, lower)
        if parts is None:
            return None
        new = total(*(_times_z(p, z) for p in parts))
        params: dict[str, Param] = _ansatz(h, lower, parts)
        params["quotient"] = lower_expression(lower, z)
        return _again(w, f, new, ("fractions-over-z", params), depth)
    up = written([ZERO, *r.top], z)
    below = written(x.coefficients(), z)
    inner = invert(w, quotient(_product_form(up, z), facing(below, z)), depth + 1)
    goal = w.back(f)
    jump = w.switch(less(n, ONE))
    later = at_place(inner.value, n, less(n, ONE))
    later = later if w.two_sided else product(later, jump)
    params = {
        "k": ONE,
        "n": n,
        "inner": Eq(inner.start, inner.value),
        "delay": power(z, Int(-1)),
        "g": up,
    }
    key = "shift-inverse" if w.two_sided else "delay-inverse"
    first = step(key, goal, later, params, inner.steps)
    out = Found(goal, later, (first,))
    return out.then(short(w, later), lambda a, b: step("simplify", a, b, {}))


def _product_form(e: Expr, z: Sym) -> Expr:
    return settled(e, z)


def _size_and_angle(w: Work, x: Factor) -> tuple[Expr, Expr, str] | None:
    """``a`` and ``b`` for ``z^2 - 2az\\cos b + a^2``"""
    assert x.gamma is not None
    square = neat(x.coefficients()[0])
    waves = [y for _, y in x.at.walk() if isinstance(y, Apply) and y.fn in ("cos", "cosh")]
    if waves:
        (u,) = {y.args[0]: None for y in waves} if len(set(waves)) == 1 else (None,)
        a = _root(w, square)
        if a is not None and u is not None:
            fn = waves[0].fn
            if neat(less(product(a, waves[0]), x.at)) == ZERO:
                return a, u, fn
            if neat(total(product(a, waves[0]), x.at)) == ZERO and fn == "cos":
                return minus(a), u, fn
        return None
    own = _root(w, square)
    if own is not None and free_letters(own):  # z^2 - az + a^2: the angle is a number
        cosine = neat(quotient(x.at, own))
        sine = neat(less(ONE, product(cosine, cosine)))
        if not free_letters(cosine) and (up := number_sign(sine)) is not None and up[0] > 0:
            return own, _angle(cosine, _slope_of(sine, cosine)), "cos"
    if free_letters(x.gamma) and not w.is_positive(x.gamma):
        return None
    if not free_letters(x.gamma):
        sign = number_sign(x.gamma)
        if sign is None or sign[0] <= 0:
            return None
    a = _root(w, square) or root(square)
    if not free_letters(a):
        a = surd(square)
    if free_letters(a) or free_letters(x.gamma):
        return a, Apply("arccos", (neat(quotient(x.at, a)),)), "cos"
    return a, _angle(neat(quotient(x.at, a)), neat(quotient(surd(x.gamma), x.at))), "cos"


def _root(w: Work, e: Expr) -> Expr | None:
    if e == ONE:
        return ONE
    if isinstance(e, Pow) and e.base == E:  # e^{-2a}
        return Pow(E, neat(quotient(e.exp, TWO)))
    found = square_root(e)
    if found is None or not free_letters(found):
        return found
    if isinstance(found, Sym) and not w.is_positive_now(found):
        return found  # a^n\cos bn is right for a < 0 too
    return found


def _slope_of(sine: Expr, cosine: Expr) -> Expr:
    """``\tan b`` from ``\\sin^2 b`` and ``\\cos b``"""
    return ZERO if cosine == ZERO else neat(quotient(surd(sine), cosine))


def _angle(cosine: Expr, slope: Expr) -> Expr:
    """``\\frac{\\pi}{3}`` for ``\\frac12``, ``\\arctan 2``, ``\\arccos\\frac{\\sqrt 2}{3}``"""
    for k in range(1, NICE):
        angle = neat(quotient(product(Int(k), PI), Int(NICE)))
        gap = neat(less(evaluated(Apply("cos", (angle,))), cosine))
        if gap == ZERO:
            return angle
    q = rational_value(slope)
    if q in {1, -1}:
        return neat(quotient(product(Int(1 if q == 1 else 3), PI), Int(4)))
    fn, value = ("arccos", cosine) if q is None else ("arctan", slope)
    sign = number_sign(value)
    if sign is not None and sign[0] < 0:
        return less(PI, Apply(fn, (neat(minus(value)),)))
    return Apply(fn, (value,))


def _long_row(w: Work, f: Expr, r: Rational, x: Factor) -> Found | None:
    """A square of ``z^2 - 2az\\cos b + a^2`` below: ``r^n`` times waves with ``n``. The
    factors come from the first four numbers of the sequence."""
    if x.times != 2 or w.two_sided:
        return None
    found = _size_and_angle(w, x)
    if found is None or found[2] != "cos":
        return None
    a, b, _ = found
    n = w.t
    late = 0 if gone(r.top[0]) else 1
    degree = 4
    if len(r.top) - 1 == degree and late:
        return None
    m = less(n, Int(late)) if late else n
    top = r.top if not late else [ZERO, *r.top]
    firsts = first_numbers(top, r.below, 4)
    waves = [Apply(fn, (angle_at(b, n),)) for fn in ("cos", "sin")]
    shapes = [product(power(n, Int(k)), power_of(a, n), v) for k in (0, 1) for v in waves]
    rows = [[neat(evaluated(tidy(substitute(s, {n: Int(j)})))) for s in shapes] for j in range(4)]
    from incal.solvers.laplace.fractions import solve_rows  # noqa: PLC0415

    values = solve_rows(rows, firsts)
    if values is None:
        return None
    g = total(*(product(neat(c), s) for c, s in zip(values, shapes, strict=True) if not gone(c)))
    value = g if not late else product(at_place(g, n, m), w.switch(m))
    goal = w.back(f)
    both = [product(power_of(a, n), v) for v in waves]
    params: dict[str, Param] = {"n": n, "first": both[0], "second": both[1]}
    return Found(goal, value, (step("table-long-inverse", goal, value, params),)).then(
        short(w, value), lambda c, d: step("simplify", c, d, {})
    )


def first_numbers(top: Coefficients, below: Coefficients, many: int) -> list[Expr]:
    """``x[0], x[1], …`` by the division of ``N`` by ``D`` in falling powers"""
    size = len(below) - 1
    up = list(reversed([*top, *[ZERO] * (size + 1 - len(top))]))
    low = list(reversed(below))
    out: list[Expr] = []
    for k in range(many):
        c = up[k] if k < len(up) else ZERO
        for j in range(1, min(k, size) + 1):
            c = plus(c, neat(minus(times(low[j], out[k - j]))))
        out.append(over(c, low[0]))
    return out


# -- other functions -------------------------------------------------------------------------
def _special(w: Work, f: Expr, depth: int) -> Found | None:
    """Logarithms and exponentials in ``\\frac1z``"""
    if any(side == "high" for _, side in w.circles):
        return None
    n, z = w.t, w.s
    if isinstance(f, Apply) and f.fn == "ln":
        return _logarithm(w, f, depth)
    if isinstance(f, Apply) and len(f.args) == 1 and f.fn in ("sin", "cos", "arctan"):
        c, g = split_constant(f.args[0], z)
        if _power_below(g, z) != 1:
            return None
        angle = quotient(product(n, PI), TWO)
        below: Expr = Apply("factorial", (n,)) if f.fn != "arctan" else n
        fn = "cos" if f.fn == "cos" else "sin"
        value = quotient(product(power_of(c, n), Apply(fn, (angle,))), below)
        late = f.fn == "arctan"
        value = product(value, w.switch(less(n, ONE))) if late else right(w, value)
        goal = w.back(f)
        params: dict[str, Param] = {"f": f, "n": n}
        return Found(goal, value, (step("series-in-one-over-z", goal, value, params),))
    if isinstance(f, Apply) and f.fn in ("sinh", "cosh"):
        back = Pow(E, tidy(minus(f.args[0])))
        ends = total(Pow(E, f.args[0]), back if f.fn == "cosh" else minus(back))
        return _again(w, f, quotient(ends, TWO), ("exponentials-inverse", {}), depth)
    if isinstance(f, (Mul, Frac)):
        return _with_factor(w, f, depth)
    return None


def _with_factor(w: Work, f: Expr, depth: int) -> Found | None:
    """``z(e^{1/z} - 1)`` and other products with a bracket"""
    found = _earlier(w, f, depth)
    if found is not None:
        return found
    new = tidy(expand(f))
    if isinstance(new, Add):
        return _again(w, f, new, ("expand-inverse", {}), depth)
    return None


def _earlier(w: Work, f: Expr, depth: int) -> Found | None:
    """``z^kG(z)`` belongs to ``g[n+k]`` when ``g[0], \\dots, g[k-1]`` are 0."""
    z, n = w.s, w.t
    k = sum(power_in(x, z) for x, under in factors(f) if not under)
    if not 0 < k <= 4:
        return None
    above = [x for x, under in factors(f) if not under and not power_in(x, z)]
    below = [x for x, under in factors(f) if under]
    g = quotient(product(*above), product(*below))
    if any(depends(x, z) for x in below):
        return None
    inner = invert(w, g, depth + 1)
    numbers = [] if w.two_sided else [_value_at(inner.value, n, j) for j in range(k)]
    if has_unknown(f):
        raise ZError("z-unknown-inverse")
    if any(v is None or v != ZERO for v in numbers):
        raise ZError("z-none-grows", {"f": f})
    goal = w.back(f)
    later = at_place(inner.value, n, total(n, Int(k)))
    params: dict[str, Param] = {
        "k": Int(k),
        "n": n,
        "inner": Eq(inner.start, inner.value),
        "z": z,
    }
    key = "shift-inverse-early" if w.two_sided else "earlier-inverse"
    first = step(key, goal, later, {**params, "delay": power(z, Int(k))}, inner.steps)
    plain = later if w.two_sided else _switches_gone(later, n)
    return Found(goal, later, (first,)).then(
        short(w, plain), lambda a, b: step("simplify", a, b, {})
    )


def _value_at(e: Expr, n: Sym, k: int) -> Expr | None:
    from incal.solvers.z.forward import _switches_at  # noqa: PLC0415

    try:
        return neat(evaluated(_switches_at(substitute(e, {n: Int(k)}))))
    except (ValueError, ZeroDivisionError, ArithmeticError):
        return None


def _switches_gone(e: Expr, n: Sym) -> Expr:
    """``u[n]`` and ``u[n+1]`` are 1 for ``n \\ge 0``."""
    put: dict[Expr, Expr] = {}
    for _, x in e.walk():
        if is_step(x):
            assert isinstance(x, Apply)
            k = whole(neat(less(x.args[0], n)))
            if k is not None and k >= 0:
                put[x] = ONE
        elif isinstance(x, Apply) and x.fn == "impulse":
            k = whole(neat(less(x.args[0], n)))
            if k is not None and k > 0:
                put[x] = ZERO
    return tidy(substitute(e, put)) if put else e


def _logarithm(w: Work, f: Apply, depth: int) -> Found | None:
    """``\\ln\\frac{z}{z-a}`` and ``\\ln\\left(1 - \\frac{a}{z}\\right)``"""
    n, z = w.t, w.s
    inner = _no_negative(f.args[0], z)
    r = read(w, inner)
    if r is None or len(r.top) - 1 != sum(x.degree * x.times for x in r.factors):
        return None
    flipped = read_fraction(helper(w), quotient(ONE, written(r.top, z)))
    if flipped is None or neat(r.top[-1]) != ONE:
        return None
    places = [(x.at, -x.times) for x in flipped.factors if x.gamma is None]
    places += [(x.at, x.times) for x in r.factors if x.gamma is None]
    if len(places) != len(flipped.factors) + len(r.factors):
        return None
    kept = [(a, k) for a, k in places if a != ZERO]
    goal = w.back(f)
    if len(kept) == 1:
        ((a, k),) = kept
        value = product(Int(k), quotient(power_of(a, n), n), w.switch(less(n, ONE)))
        value = short(w, value)
        letter = w.new_letter("a b c k")
        rule = Eq(
            w.back(Apply("ln", (quotient(z, less(z, letter)),))),
            product(quotient(Pow(letter, n), n), w.switch(less(n, ONE))),
        )
        params: dict[str, Param] = {"rule": rule, "a": letter, "value": a, "n": n}
        same = f.args[0] == quotient(z, less(z, a))
        key = "table-inverse-with" if same else "logarithm"
        return Found(goal, value, (step(key, goal, value, params),))
    new = total(*(_repeated(k, Apply("ln", (quotient(z, less(z, a)),))) for a, k in kept))
    return _again(w, f, new, ("logarithms-apart", {}), depth)


__all__ = ["first_numbers", "invert", "power_of", "read", "short"]
