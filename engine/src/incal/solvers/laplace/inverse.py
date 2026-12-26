r"""Inverse Laplace transforms with steps (ADR-0021 §5).

The rules, in the order in which they are tried:

1. a row of the table;
2. linearity, also for the parts with different factors ``e^{-as}``;
3. ``e^{-as}G(s)``: ``g(t-a)\,u(t-a)``;
4. quotients of polynomials: division, partial fractions, the square completed,
   ``G(s-a)``: ``e^{at}g(t)``;
5. logarithms and arctangents: ``f(t) = -\frac{1}{t}\mathcal{L}^{-1}\{F'(s)\}``;
6. transforms of functions without a formula: shifts, ``\frac{F(s)}{s}``, products;
7. rows of the longer tables.
"""

from __future__ import annotations

from fractions import Fraction
from math import factorial
from typing import Final

from incal.algebra.terms import expand
from incal.core.steps import Param, Step
from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    Apply,
    At,
    Derivative,
    Eq,
    Expr,
    Frac,
    Gt,
    Int,
    Integral,
    Meta,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.sequences import CALL
from incal.ir.subst import free_letters, substitute
from incal.ir.transforms import impulse
from incal.ir.transforms import step as unit_step
from incal.solvers.integral.common import derivative
from incal.solvers.laplace.common import (
    ONE,
    PI,
    ZERO,
    E,
    Found,
    LaplaceError,
    Work,
    exponential,
    gamma_value,
    gathered,
    less,
    listed,
    minus,
    neat,
    power,
    product,
    quotient,
    root,
    split_constant,
    square,
    step,
    terms_of,
    tidy,
    total,
    whole,
    worked_out,
)
from incal.solvers.laplace.forms import factors_of, short_part, short_sum, surd_below
from incal.solvers.laplace.forward import has_unknown, is_free, slope_image
from incal.solvers.laplace.fractions import (
    Factor,
    Rational,
    Simple,
    divided,
    gone,
    negative,
    over,
    plus,
    polynomial,
    read_fraction,
    simple_fractions,
    square_root,
    squares_out,
    times,
    written,
)
from incal.solvers.laplace.inverse_special import special
from incal.solvers.laplace.linear import linear
from incal.verify.constants import UnsupportedError
from incal.verify.positive import sign_where
from incal.verify.signs import number_sign
from incal.verify.transform_none import goes_to_zero
from incal.verify.transform_terms import Reader
from incal.verify.transforms import Answer

MAX_DEPTH: Final = 14


def invert(w: Work, f: Expr, depth: int = 0) -> Found:
    """``\\mathcal{L}^{-1}\\{F\\}`` with its steps; :class:`LaplaceError` when no way is
    found."""
    if depth > MAX_DEPTH:
        raise LaplaceError("laplace-unknown-inverse")
    found = _invert(w, f, depth)
    if not has_unknown(f):
        w.known[w.back(f)] = Answer(found.value, (), tuple(w.needs))
    return found


def _invert(w: Work, f: Expr, depth: int) -> Found:
    if f == ZERO:
        goal = w.back(f)
        return Found(goal, ZERO, (step("zero-inverse", goal, ZERO, {}),))
    row = from_table(w, f)
    if row is not None:
        return row
    if has_unknown(f):
        return _unknown(w, f, depth)
    c, g = split_constant(f, w.s)
    if isinstance(f, Add) and _has_logarithm(f):
        apart = _logarithms_apart(w, f)
        if apart is not None:
            return _in_groups(w, f, apart, depth)
        got = _by_derivative(w, f, depth)
        if got is not None:
            return got
    if isinstance(f, Add) or c != ONE:
        return _linear(w, f, depth)
    split = _separated(w, f)
    if split is not None:
        got = _linear(w, split, depth)
        goal = w.back(f)
        return Found(goal, got.value, (step("split", goal, got.start, {"f": split}), *got.steps))
    delay = _delay(w, f)
    if delay is not None:
        return _delayed(w, f, *delay, depth)
    fraction = read_fraction(w, g) or read_fraction(w, neat(g))
    if fraction is not None:
        return _fraction(w, f, fraction, depth)
    for way in (_long_table, _shifted, _completed, _by_derivative, _apart, _divided_by_s):
        got_ = way(w, f, depth)
        if got_ is not None:
            return got_
    raise LaplaceError("laplace-unknown-inverse")


# -- the table -------------------------------------------------------------------------
def from_table(w: Work, f: Expr) -> Found | None:
    """One row of the table, read from right to left."""
    found = _row(w, f)
    if found is None:
        return None
    value, rule, where, key = found
    goal = w.back(f)
    params: dict[str, Param] = {"f": f}
    if rule is not None:
        params["rule"] = Eq(w.back(rule[0]), rule[1])
    if where is not None:
        params |= {"a": where[0], "value": where[1]}
        key += "-with"
    return Found(goal, value, (step(key, goal, value, params),))


type _Row = tuple[Expr, tuple[Expr, Expr] | None, tuple[Sym, Expr] | None, str]


def _row(w: Work, f: Expr) -> _Row | None:
    s, t = w.s, w.t
    if f == ONE:
        return impulse(t), None, None, "inverse-one"
    n = _power_of(f, s)
    if n is not None and n > 0:
        if n.denominator != 1:
            return None
        return impulse(t, order=int(n)), None, None, "inverse-power-of-s"
    if n is not None:
        return _power_row(w, -n)
    if isinstance(f, Frac) and f.num == ONE and isinstance(f.den, Pow) and f.den.base == s:
        return _letter_power(w, f.den.exp)
    if isinstance(f, Pow) and f.base == s:
        return _letter_power(w, tidy(minus(f.exp)))
    if not isinstance(f, Frac) or f.num not in (ONE, s):
        return None
    base, j = (f.den.base, f.den.exp) if isinstance(f.den, Pow) else (f.den, ONE)
    m = whole(j)
    if m is None or not isinstance(base, Add):
        return None
    line = _line_root(w, base)
    if line is not None:
        if f.num != ONE:
            return None
        return _line_row(w, line, m)
    return _square_row(w, base, m, f.num)


def _power_of(f: Expr, s: Sym) -> Fraction | None:
    """``n`` for ``s^n``"""
    if f == s:
        return Fraction(1)
    if isinstance(f, Pow) and f.base == s:
        return rational_value(f.exp)
    if isinstance(f, Frac) and f.num == ONE:
        n = _power_of(f.den, s)
        return None if n is None else -n
    if isinstance(f, Root) and f.radicand == s:
        n = rational_value(f.index)
        return None if n is None else 1 / n
    return None


def _letter(w: Work, special_: Expr, choices: str) -> tuple[Sym, bool]:
    if isinstance(special_, Sym):
        return special_, False
    return w.new_letter(choices), True


def _power_row(w: Work, n: Fraction) -> _Row:
    """``\\frac{1}{s^n}``"""
    s, t = w.s, w.t
    if n == 1:
        return ONE, None, None, "inverse-table-one"
    value = power_value(n, t)
    a, other = _letter(w, num(n), "n m k")
    where = (a, num(n)) if other else None
    if n.denominator == 1:
        rule = (quotient(ONE, power(s, a)), _over_factorial(power(t, less(a, ONE)), a))
        return value, rule, where, "inverse-table"
    p = w.new_letter("p q r")
    rule = (
        quotient(ONE, Pow(s, p)),
        quotient(Pow(t, less(p, ONE)), Apply("Gamma", (p,))),
    )
    return value, rule, (p, num(n)), "inverse-table-gamma"


def _letter_power(w: Work, n: Expr) -> _Row | None:
    """``\\frac{1}{s^n}`` for a letter ``n > 0``"""
    if not n.free_of(w.s) or not free_letters(n) or not w.is_positive(n):
        return None
    value = quotient(Pow(w.t, tidy(less(n, ONE))), Apply("Gamma", (n,)))
    p, other = _letter(w, n, "p q r")
    rule = (
        quotient(ONE, Pow(w.s, p)),
        quotient(Pow(w.t, less(p, ONE)), Apply("Gamma", (p,))),
    )
    return value, rule, (p, n) if other else None, "inverse-table-gamma"


def _over_factorial(top: Expr, n: Expr) -> Expr:
    return quotient(top, Apply("factorial", (less(n, ONE),)))


def power_value(n: Fraction, t: Expr) -> Expr:
    """``\\frac{t^{n-1}}{\\Gamma(n)}``"""
    if n.denominator == 1:
        return quotient(power(t, num(n - 1)), Int(factorial(int(n) - 1)))
    if n.denominator != 2:
        return quotient(Pow(t, num(n - 1)), Apply("Gamma", (num(n),)))
    if n == Fraction(1, 2):
        return quotient(ONE, root(product(PI, t)))
    value, _ = gamma_value(n)
    if n == Fraction(3, 2):
        return product(Int(2), root(quotient(t, PI)))
    top = product(Int(value.denominator), Pow(t, num(n - 1)))
    return quotient(top, product(num(value.numerator), root(PI)))


def _line_root(w: Work, base: Expr) -> Expr | None:
    """``a`` for ``s - a``"""
    try:
        k, b = Reader(w.s, (*w.conditions, *w.needs)).line(base)
    except UnsupportedError:
        return None
    return tidy(minus(b)) if tidy(k) == ONE else None


def _line_row(w: Work, at: Expr, m: int) -> _Row:
    s, t = w.s, w.t
    e = exponential(at, t)
    a, other = _letter(w, at, "a b c k")
    where = (a, at) if other else None
    if m == 1:
        rule = (quotient(ONE, less(s, a)), exponential(a, t))
        return e, rule, where, "inverse-table"
    n = w.new_letter("n m k")
    rule = (
        quotient(ONE, Pow(less(s, a), n)),
        _over_factorial(product(power(t, less(n, ONE)), exponential(a, t)), n),
    )
    value = quotient(product(power(t, Int(m - 1)), e), Int(factorial(m - 1)))
    return value, rule, where, "inverse-table"


def _square_row(w: Work, base: Add, m: int, top: Expr) -> _Row | None:
    """``\\frac{1}{s^2+a^2}``, ``\\frac{s}{s^2-a^2}`` and their squares"""
    s, t = w.s, w.t
    squares = [x for x in base.terms if x == Pow(s, Int(2))]
    rest = [x for x in base.terms if x not in squares]
    if len(squares) != 1 or not total(*rest).free_of(s) or m > 2:
        return None
    gamma = tidy(total(*rest))
    found = _width(w, gamma)
    if found is None:
        return None
    outside, inside, round_ = found
    if top == ONE or m == 2:
        above = outside.num if isinstance(outside, Frac) else outside
        for x in factors_of(above):
            w.need_nonzero(x.base if isinstance(x, Pow) else x)
    k = (
        tidy(quotient(product(outside, inside.num), inside.den))
        if isinstance(inside, Frac)
        else tidy(product(outside, inside))
    )
    a, other = _letter(w, k, "a b c k")
    below = tidy(total(Pow(s, Int(2)), square(a) if round_ else minus(square(a))))
    rule = (quotient(top, power(below, Int(m))), wave_value(a, t, top == s, m, round_=round_))
    value = tidy(wave_value(k, t, top == s, m, round_=round_))
    return value, rule, (a, k) if other else None, "inverse-table"


def _width(w: Work, gamma: Expr) -> tuple[Expr, Expr, bool] | None:
    """``c`` and ``r`` with ``\\gamma = (cr)^2`` (waves) or ``\\gamma = -(cr)^2``; the sign
    of ``c`` does not matter."""
    for e, round_ in ((gamma, True), (tidy(negative(gamma)), False)):
        r = square_root(e)
        if r is not None:
            return r, ONE, round_
    known = number_sign(gamma) if not free_letters(gamma) else None
    sign = known[0] if known is not None else sign_where(gamma, (*w.conditions, *w.needs))
    if sign == 0:
        sign = -1 if isinstance(gamma, Neg) else 1
    c, inside = squares_out(gamma if sign > 0 else tidy(negative(gamma)))
    if free_letters(inside) and not w.is_positive(inside) and not _is_large(w, inside):
        return None
    return c, _root_of_number(inside), sign > 0


def _root_of_number(e: Expr) -> Expr:
    """``\\frac{1}{\\sqrt 2}``, ``\\frac{\\sqrt 6}{3}`` for the root of ``\\frac{2}{3}``"""
    q = rational_value(e)
    if q is None or q.denominator == 1:
        return tidy(root(e))
    if q.numerator == 1:
        return quotient(ONE, root(Int(q.denominator)))
    return quotient(root(Int(q.numerator * q.denominator)), Int(q.denominator))


def _is_large(w: Work, gamma: Expr) -> bool:
    """``c - b^2 > 0`` as a condition: the main case of ``s^2 + 2bs + c``."""
    positive = [x for x in terms_of(gamma) if not isinstance(x, Neg)]
    others = [x.arg for x in terms_of(gamma) if isinstance(x, Neg)]
    if not positive or not others:
        return False
    w.needs.append(Gt(total(*positive), total(*others)))
    return True


def wave_value(k: Expr, t: Sym, over_s: bool, m: int, *, round_: bool) -> Expr:
    """The inverse of ``\\frac{1}{(s^2 \\pm k^2)^m}``, with ``s`` above for ``over_s``."""
    u = tidy(product(k, t))
    sine, cosine = ("sin", "cos") if round_ else ("sinh", "cosh")
    first, second = Apply(sine, (u,)), Apply(cosine, (u,))
    if m == 1:
        return second if over_s else quotient(first, k)
    if over_s:
        return quotient(product(t, first), product(Int(2), k))
    turning = product(u, second)
    top = total(first, minus(turning)) if round_ else total(turning, minus(first))
    return quotient(top, product(Int(2), power(k, Int(3))))


# -- linearity -------------------------------------------------------------------------
def _linear(w: Work, f: Expr, depth: int) -> Found:
    goal = w.back(f)
    parts = [split_constant(x, w.s) for x in terms_of(f)]
    found = [invert(w, g, depth + 1) for _, g in parts]
    split = total(*(product(c, w.back(g)) for c, g in parts))
    values = [product(c, x.value) for (c, _), x in zip(parts, found, strict=True)]
    steps: list[Step] = []
    if split != goal:
        steps.append(step("linear-inverse", goal, split, {"f": f}))
    if len(parts) == 1:
        c = parts[0][0]
        steps += found[0].inside(lambda e: product(c, e)).steps
    else:
        plain = all(x.is_one_step for x in found)
        children = [_as_child(x) for x in found if x.steps]
        key = "each-table" if plain else "each"
        steps.append(step(key, split, total(*values), {}, children))
    out = Found(goal, total(*values), tuple(steps))
    short = total(*(short_part(v, w.t) for v in values))
    return out.then(short, lambda a, b: step("simplify", a, b, {}))


def _as_child(x: Found) -> Step:
    if x.is_one_step:
        return x.steps[0]
    return step("one-inverse", x.start, x.value, {"value": x.value}, x.steps)


# -- delays ----------------------------------------------------------------------------
def _exponent(w: Work, x: Expr) -> tuple[Expr, Expr] | None:
    """``(a, b)`` for ``e^{-as+b}``"""
    if not (isinstance(x, Pow) and x.base == E and not x.exp.free_of(w.s)):
        return None
    try:
        k, b = Reader(w.s, (*w.conditions, *w.needs)).line(x.exp)
    except UnsupportedError:
        return None
    return tidy(minus(k)), tidy(b)


def _separated(w: Work, f: Expr) -> Expr | None:
    """``\\frac{1}{s} - \\frac{e^{-s}}{s}`` for ``\\frac{1-e^{-s}}{s}``"""
    top, below = (f.num, f.den) if isinstance(f, Frac) else (f, ONE)
    if not any(_exponent(w, n) is not None for _, n in top.walk()):
        return None
    if any(isinstance(x, Add) and _has_delay(w, x) for x in factors_of(top)) or (
        isinstance(top, Pow) and _has_delay(w, top.base) and top.base != E
    ):
        whole_ = expand(top)
    elif isinstance(top, Add) and _has_delay(w, top):
        whole_ = top
    elif any(isinstance(x, Pow) and x.base != E and _has_delay(w, x) for x in factors_of(top)):
        whole_ = expand(top)
    else:
        return None
    if not isinstance(whole_, Add):
        return None
    groups: list[tuple[Expr, list[Expr]]] = []
    for x in whole_.terms:
        found = _delay(w, x)
        a, rest = found if found is not None else (ZERO, x)
        for b, parts in groups:
            if b == a:
                parts.append(rest)
                break
        else:
            groups.append((a, [rest]))
    out: list[Expr] = []
    for a, parts in groups:
        part = neat(quotient(total(*parts), below))
        front = exponential(minus(a), w.s)
        if front == ONE:
            out.append(part)
        elif isinstance(part, Frac):
            out.append(quotient(product(part.num, front), part.den))
        else:
            out.append(product(part, front))
    return total(*out)


def _has_delay(w: Work, e: Expr) -> bool:
    return any(_exponent(w, n) is not None for _, n in e.walk())


def _delay(w: Work, f: Expr) -> tuple[Expr, Expr] | None:
    """``a`` and ``G`` for ``e^{-as}G(s)``"""
    if isinstance(f, Neg):
        inner = _delay(w, f.arg)
        return None if inner is None else (inner[0], minus(inner[1]))
    top, below = (f.num, f.den) if isinstance(f, Frac) else (f, ONE)
    delay, rest = ZERO, []
    for x in factors_of(top):
        found = _exponent(w, x)
        if found is None:
            rest.append(x)
            continue
        delay = neat(total(delay, found[0]))
        rest.append(exponential(ONE, found[1]))
    under: list[Expr] = []
    for x in factors_of(below):
        found = _exponent(w, x)
        if found is None:
            under.append(x)
            continue
        delay = neat(total(delay, minus(found[0])))
        under.append(exponential(ONE, found[1]))
    if delay == ZERO:
        return None
    return delay, quotient(product(*rest), product(*under))


def _delayed(w: Work, f: Expr, a: Expr, g: Expr, depth: int) -> Found:
    """``\\mathcal{L}^{-1}\\{e^{-as}G(s)\\} = g(t-a)\\,u(t-a)``"""
    goal = w.back(f)
    if not free_letters(a):
        found = number_sign(a)
        if found is None or found[0] < 0:
            raise LaplaceError("laplace-none-advance", {"f": f})
    w.need_place(a)
    inner = invert(w, g, depth + 1)
    value = delayed_value(w, inner.value, a)
    params: dict[str, Param] = {
        "a": a,
        "t": w.t,
        "later": less(w.t, a),
        "jump": w.rule_jump(),
        "inner": Eq(inner.start, inner.value),
    }
    return Found(goal, value, (step("shift-t-inverse", goal, value, params, inner.steps),))


def delayed_value(w: Work, g: Expr, a: Expr) -> Expr:
    """``g(t-a)\\,u(t-a)``; an impulse needs no step function."""
    later = less(w.t, a)
    jump = unit_step(later, w.style)
    smooth: list[Expr] = []
    out: list[Expr] = []
    for x in terms_of(g):
        y = gathered(substitute(x, {w.t: later}))
        if any(isinstance(n, Apply) and n.fn == "impulse" for _, n in x.walk()):
            out.append(y)
        else:
            smooth.append(y)
    if smooth:
        front = total(*smooth)
        out.append(jump if front == ONE else product(front, jump))
    return total(*out)


# -- quotients of polynomials ----------------------------------------------------------
def _fraction(w: Work, f: Expr, r: Rational, depth: int) -> Found:
    goal = w.back(f)
    if not r.top:
        return Found(goal, ZERO, (step("zero-inverse", goal, ZERO, {}),))
    if not r.factors:
        g = written([over(c, r.lead) for c in r.top], w.s)
        return _then_linear(w, goal, "split", g, {}, depth)
    if len(r.top) >= len(r.below):
        whole_, rest = divided(r.top, r.below)
        parts = Rational(rest, r.lead, r.factors, r.below)
        g = total(written(whole_, w.s), _as_written(w, f, parts))
        return _then_linear(w, goal, "divide", g, {}, depth)
    if len(r.factors) == 1 and r.factors[0].times == _lowest(r):
        return _one_factor(w, f, r, depth)
    simple = simple_fractions(w, r)
    if simple is None:
        raise LaplaceError("laplace-unknown-inverse")
    g = total(*(x.expression(w.s) for x in simple))
    if g == f:
        raise LaplaceError("laplace-unknown-inverse")
    if len(r.factors) == 1 and r.factors[0].degree == 1 and gone(r.factors[0].at):
        return _then_linear(w, goal, "split", g, {}, depth)  # \\frac{s^2+1}{s^4}
    params = _ansatz(w, r, simple)
    return _then_linear(w, goal, "fractions", g, params, depth)


def _lowest(r: Rational) -> int:
    """The power of the only factor that stays below: 1 for ``\\frac{s-1}{(s-1)^2}``."""
    (x,) = r.factors
    if x.degree == 1:
        return x.times if len(r.top) == 1 else 0
    return x.times if len(r.top) <= 2 else 0


def _as_written(w: Work, f: Expr, r: Rational) -> Expr:
    """``\\frac{R}{D}`` with the denominator of the problem."""
    below = f.den if isinstance(f, Frac) else written(r.below, w.s)
    top = written(r.top, w.s)
    sign = isinstance(top, Neg)
    top = top.arg if isinstance(top, Neg) else top
    if top == ZERO:
        return ZERO
    out = quotient(top, below)
    return minus(out) if sign else out


def _then_linear(  # noqa: PLR0917
    w: Work, goal: Expr, key: str, g: Expr, params: dict[str, Param], depth: int
) -> Found:
    inner = invert(w, g, depth + 1)
    first = step(key, goal, inner.start, {"f": g, **params})
    return Found(goal, inner.value, (first, *inner.steps))


def _ansatz(w: Work, r: Rational, simple: list[Simple]) -> dict[str, Param]:
    """``\\frac{A}{s} + \\frac{Bs+C}{s^2+4}`` with the values of the letters."""
    names = [
        x for x in ["A", "B", "C", "D", "G", "H", "K", "M", "N", "P", "Q", "R"] if x not in w.used
    ]
    parts: list[Expr] = []
    values: list[Expr] = []
    multiplied: list[Expr] = []
    s = w.s
    whole = [(_plain(x, s), x.times) for x in r.factors]
    found = {(x.factor, x.j): x.top for x in simple}
    count = 0
    for x in r.factors:
        base = Simple((ONE,), x, 1).expression(s)
        below = base.den if isinstance(base, Frac) else base
        for j in range(1, x.times + 1):
            top = found.get((x, j), (ZERO,) * x.degree)
            if count + x.degree > len(names):
                return {"ansatz": w.back(ONE), "values": ONE, "equation": ONE, "below": ONE}
            letters = [Sym(n) for n in names[count : count + x.degree]]
            count += x.degree
            if x.degree == 1:
                line: Expr = letters[0]
                values.append(Eq(letters[0], tidy(top[0])))
            else:
                line = total(product(letters[0], s), letters[1])
                values += [Eq(letters[0], tidy(top[1])), Eq(letters[1], tidy(top[0]))]
            parts.append(quotient(line, power(below, Int(j))))
            left = [(b, n - j if b == _plain(x, s) else n) for b, n in whole]
            others = [power(b, Int(n)) for b, n in left if n]
            multiplied.append(product(line, *others))
    top_ = quotient(written(r.top, s), r.lead)
    return {
        "ansatz": total(*parts),
        "values": listed(values),
        "equation": Eq(tidy(top_), total(*multiplied)),
        "below": product(*(power(b, Int(n)) for b, n in whole)),
    }


def _one_factor(w: Work, f: Expr, r: Rational, depth: int) -> Found:
    """``\\frac{C}{(s-a)^m}`` or ``\\frac{Bs+C}{((s-\\alpha)^2+\\gamma)^m}``"""
    (x,) = r.factors
    goal = w.back(f)
    top = [over(c, r.lead) for c in r.top]
    if x.degree == 1:
        g = quotient(top[0], power(less(w.s, x.at), Int(x.times)))
        return _then_linear(w, goal, "normal", _in_front(g), {}, depth)
    assert x.gamma is not None
    gamma = x.gamma
    x = Factor(surd_below(x.at), gamma, x.times)
    if gone(x.at):
        return _centred(w, goal, f, top, x, depth)
    slope = top[1] if len(top) > 1 else ZERO
    rest = plus(top[0], times(slope, x.at))
    line = less(w.s, x.at)
    above = total(product(slope, line) if slope != ONE else line, rest)
    if slope == ZERO:
        above = rest
    square_ = Factor(x.at, x.gamma, 1).base(w.s)
    completed = quotient(above, power(square_, Int(x.times)))
    steps: list[Step] = []
    now: Expr = goal
    if completed != f:
        now_completed = w.back(completed)
        params: dict[str, Param] = {"square": Eq(_plain(x, w.s), square_)}
        steps.append(step("square", goal, now_completed, params))
        now = now_completed
    inner_top = written([rest, slope] if slope != ZERO else [rest], w.s)
    g = quotient(inner_top, power(tidy(total(Pow(w.s, Int(2)), gamma)), Int(x.times)))
    inner = invert(w, g, depth + 1)
    e = exponential(x.at, w.t)
    after = product(e, inner.start)
    steps.append(step("shift-s-inverse", now, after, {"a": x.at, "g": g, "s": w.s, "t": w.t}))
    steps += inner.inside(lambda y: product(e, y)).steps
    return Found(goal, product(e, inner.value), tuple(steps))


def _plain(x: Factor, s: Sym) -> Expr:
    """``s^2 + 4s + 13``"""
    return tidy(written(x.coefficients(), s))


def _in_front(g: Expr) -> Expr:
    """``\\frac{1}{2} \\cdot \\frac{1}{s+1}`` for ``\\frac{\\frac{1}{2}}{s+1}``"""
    if isinstance(g, Frac) and isinstance(g.num, Frac):
        return product(g.num, quotient(ONE, g.den))
    return g


def _centred(  # noqa: PLR0917 - the parts of one fraction
    w: Work, goal: Expr, f: Expr, top: list[Expr], x: Factor, depth: int
) -> Found:
    """``\\frac{Bs+C}{(s^2+\\gamma)^m}``"""
    assert x.gamma is not None
    below = power(tidy(total(Pow(w.s, Int(2)), x.gamma)), Int(x.times))
    parts = []
    if len(top) > 1:
        parts.append(product(top[1], quotient(w.s, below)))
    if not gone(top[0]):
        parts.append(product(top[0], quotient(ONE, below)))
    g = total(*parts)
    if g == f:
        return _higher_power(w, f, x, depth)
    return _then_linear(w, goal, "split" if len(parts) > 1 else "normal", g, {}, depth)


def _higher_power(w: Work, f: Expr, x: Factor, depth: int) -> Found:
    """``\\frac{s}{(s^2+k^2)^m}`` and ``\\frac{1}{(s^2+k^2)^m}`` for ``m \\ge 3``.

    ``\\frac{s}{(s^2+\\gamma)^m} = -\\frac{1}{2(m-1)}\\frac{d}{ds}\\frac{1}{(s^2+\\gamma)^{m-1}}``
    gives ``\\frac{t}{2(m-1)}g_{m-1}(t)``, and ``\\frac{1}{(\\dots)^m} =
    \\frac{1}{\\gamma}\\left(\\frac{1}{(\\dots)^{m-1}} - s \\cdot
    \\frac{s}{(\\dots)^m}\\right)``, where a factor ``s`` is a derivative."""
    assert x.gamma is not None and isinstance(f, Frac)
    goal, m = w.back(f), x.times
    base = tidy(total(Pow(w.s, Int(2)), x.gamma))
    lower = invert(w, quotient(ONE, power(base, Int(m - 1))), depth + 1)
    rising = short_sum(product(quotient(w.t, Int(2 * (m - 1))), lower.value), w.t)
    params: dict[str, Param] = {"m": m, "inner": Eq(lower.start, lower.value)}
    if f.num != ONE:
        return Found(goal, rising, (step("power-with-s", goal, rising, params, lower.steps),))
    d = derivative(rising, w.t)
    if d is None:
        raise LaplaceError("laplace-unknown-inverse")
    value = expand(quotient(total(lower.value, minus(neat(d.result))), x.gamma))
    value = short_sum(value, w.t)
    params |= {"h": rising, "gamma": x.gamma}
    return Found(goal, value, (step("power-alone", goal, value, params, lower.steps),))


# -- shifts, logarithms and the longer tables ------------------------------------------
def _long_table(w: Work, f: Expr, depth: int) -> Found | None:
    del depth
    value = special(w, f)
    if value is None:
        return None
    goal = w.back(f)
    return Found(goal, value, (step("inverse-table-long", goal, value, {}),))


def _shifted(w: Work, f: Expr, depth: int) -> Found | None:
    """``G(s-a)`` with every ``s`` in the bracket ``s - a``"""
    places: list[Expr] = []
    for _, n in f.walk():
        if isinstance(n, Add) and not n.free_of(w.s):
            at = _line_root(w, n)
            if at is None:
                continue
            if at not in places:
                places.append(at)
    for a in places:
        if a == ZERO:
            continue
        moved = gathered(substitute(f, {w.s: total(w.s, a)}))
        g = tidy(moved)
        if not _is_simpler(g, f, w.s):
            continue
        try:
            inner = invert(w, g, depth + 1)
        except LaplaceError:
            continue
        goal = w.back(f)
        e = exponential(a, w.t)
        first = step(
            "shift-s-inverse",
            goal,
            product(e, inner.start),
            {"a": a, "g": g, "s": w.s, "t": w.t},
        )
        way = inner.inside(lambda y, e=e: product(e, y))  # type: ignore[misc]
        out = Found(goal, way.value, (first, *way.steps))
        return out.then(short_sum(way.value, w.t), lambda p, q: step("simplify", p, q, {}))
    return None


def _completed(w: Work, f: Expr, depth: int) -> Found | None:
    """``\\frac{1}{\\sqrt{(s+1)^2+4}}`` for ``\\frac{1}{\\sqrt{s^2+2s+5}}``"""
    for _, n in f.walk():
        if not isinstance(n, Add) or n.free_of(w.s) or Pow(w.s, Int(2)) not in n.terms:
            continue
        r = read_fraction(w, quotient(ONE, n))
        if r is None or len(r.factors) != 1 or r.factors[0].gamma is None:
            continue
        x = r.factors[0]
        if gone(x.at) or x.times != 1 or neat(r.lead) != ONE:
            continue
        square_ = Factor(x.at, x.gamma, 1).base(w.s)
        new = substitute(f, {n: square_})
        try:
            got = _shifted(w, new, depth + 1)
        except LaplaceError:
            continue
        if got is None:
            continue
        goal = w.back(f)
        first = step("square-root", goal, got.start, {"square": Eq(n, square_)})
        return Found(goal, got.value, (first, *got.steps))
    return None


def _is_simpler(g: Expr, f: Expr, s: Sym) -> bool:
    def brackets(e: Expr) -> int:
        return sum(isinstance(n, Add) and not n.free_of(s) for _, n in e.walk())

    return brackets(g) < brackets(f)


def _apart(w: Work, f: Expr, depth: int) -> Found | None:
    """``\\frac{1}{\\sqrt s} + \\frac{1}{s\\sqrt s}`` for ``\\frac{s+1}{s\\sqrt s}``"""
    top, below = (f.num, f.den) if isinstance(f, Frac) else (f, ONE)
    if not any(isinstance(n, Add) and not n.free_of(w.s) for _, n in top.walk()):
        return None
    whole_ = expand(top)
    if not isinstance(whole_, Add):
        return None
    g = total(*(neat(quotient(x, below)) for x in whole_.terms))
    if g == f:
        return None
    return _then_linear(w, w.back(f), "split", g, {}, depth)


def _divided_by_s(w: Work, f: Expr, depth: int) -> Found | None:
    """``\\int_0^t g(v)\\,dv`` for ``\\frac{G(s)}{s}``"""
    if not isinstance(f, Frac) or w.s not in factors_of(f.den):
        return None
    g = quotient(f.num, product(*(x for x in factors_of(f.den) if x != w.s)))
    return _integral_of(w, w.back(f), invert(w, g, depth + 1))


def _integral_of(w: Work, goal: Expr, inner: Found) -> Found:
    v = w.new_letter("tau v x")
    value = Integral(substitute(inner.value, {w.t: v}), v, ZERO, w.t)
    params: dict[str, Param] = {"inner": Eq(inner.start, inner.value)}
    only = step("integral-inverse", goal, value, params, inner.steps)
    return Found(goal, value, (only,))


def _logarithms_apart(w: Work, f: Add) -> list[Expr] | None:
    """The logarithms together, as only their sum may go to 0, and with them the number of
    ``\\frac{\\pi}{2} - \\arctan s``. The derivative of the whole sum would lose the impulse
    that another number gives."""
    logs = [x for x in f.terms if _has_logarithm(x)]
    others = [x for x in f.terms if not _has_logarithm(x)]
    if goes_to_zero(total(*logs), w.s) is False:
        logs = [x for x in f.terms if x in logs or x.free_of(w.s)]
        others = [x for x in others if not x.free_of(w.s)]
    return [total(*others), total(*logs)] if others else None


def _in_groups(w: Work, f: Add, parts: list[Expr], depth: int) -> Found:
    found = [invert(w, g, depth + 1) for g in parts]
    split = total(*(w.back(g) for g in parts))
    value = total(*(x.value for x in found))
    children = [_as_child(x) for x in found if x.steps]
    steps = [step("linear-inverse", w.back(f), split, {"f": f})]
    steps.append(step("each", split, value, {}, children))
    return Found(w.back(f), value, tuple(steps))


def _has_logarithm(f: Expr) -> bool:
    return any(isinstance(n, Apply) and n.fn in ("ln", "arctan") for _, n in f.walk())


def _by_derivative(w: Work, f: Expr, depth: int) -> Found | None:
    """``f(t) = -\\frac{1}{t}\\mathcal{L}^{-1}\\{F'(s)\\}`` for logarithms and arctangents"""
    if not _has_logarithm(f):
        return None
    goal = w.back(f)
    g, slopes = f, []
    n = 0
    while n < 2:
        n += 1
        d = derivative(g, w.s)
        if d is None:
            return None
        g = neat(d.result)
        slopes += list(d.steps)
        if read_fraction(w, g) is not None or _is_sum_of_fractions(w, g):
            break
    else:
        return None
    inner = invert(w, g, depth + 1)
    first_value = worked_out(substitute(inner.value, {w.t: ZERO}))
    if rational_value(first_value) != 0:
        return None
    below = power(w.t, Int(n))
    after: Expr = quotient(inner.start, below)
    after = minus(after) if n % 2 else after
    slope = Derivative(f, w.s, n)
    children = [step("slope", slope, g, {"value": g}, slopes)]
    first = step("by-derivative", goal, after, {"g": g, "n": n, "t": w.t}, children)

    def around(e: Expr) -> Expr:
        out = quotient(e, below)
        return minus(out) if n % 2 else out

    way = inner.inside(around)
    out = Found(goal, way.value, (first, *way.steps))
    short = neat(way.value)
    return out.then(short, lambda p, q: step("simplify", p, q, {}))


def _is_sum_of_fractions(w: Work, g: Expr) -> bool:
    return all(read_fraction(w, x) is not None for x in terms_of(g))


# -- transforms of functions without a formula -----------------------------------------
def _unknown(w: Work, f: Expr, depth: int) -> Found:
    goal = w.back(f)
    s = w.s
    _pair_names(w, f)
    slopes = _slopes(w, f, depth)
    if slopes is not None:
        return slopes
    c, g = split_constant(f, s)
    if isinstance(f, Add) or c != ONE:
        return _linear(w, f, depth)
    delay = _delay(w, f)
    if delay is not None:
        return _delayed(w, f, *delay, depth)
    if isinstance(g, Derivative) and isinstance(g.expr, Apply) and g.expr.args == (s,):
        inner = invert(w, g.expr, depth + 1)
        value = product(power(w.t, Int(g.order)), inner.value)
        value = minus(value) if g.order % 2 else value
        return Found(goal, value, (step("slope-inverse", goal, value, {"n": g.order}),))
    if isinstance(g, At) and isinstance(g.expr, Derivative) and g.expr.expr.free_of(s):
        return _slope_moved(w, goal, g, g.expr, depth)
    if isinstance(g, Apply):
        return _named(w, goal, g)
    if isinstance(g, Frac):
        below = _power_of(quotient(ONE, g.den), s)
        others = [x for x in factors_of(g.num) if not has_unknown(x)]
        if below == -1 and all(is_free(x, s) for x in others):
            return _integral_of(w, goal, invert(w, g.num, depth + 1))
    return _convolution(w, f, depth)


def _slope_moved(w: Work, goal: Expr, g: At, slope: Derivative, depth: int) -> Found:
    """``-te^{2t}f(t)`` for ``F'(s-2)``"""
    a = tidy(expand(less(w.s, g.point)))
    if not a.free_of(w.s):
        raise LaplaceError("laplace-unknown-inverse")
    here = Derivative(
        substitute(slope.expr, {slope.var: w.s}), w.s, slope.order, Meta(hints=("prime",))
    )
    inner = invert(w, here, depth + 1)
    e = exponential(a, w.t)
    params: dict[str, Param] = {"a": a, "g": here, "s": w.s, "t": w.t}
    first = step("shift-s-inverse", goal, product(e, inner.start), params)
    way = inner.inside(lambda y: product(e, y))
    return Found(goal, way.value, (first, *way.steps))


def _pair_names(w: Work, f: Expr) -> None:
    """``F`` belongs to ``f`` when ``f(0)`` is in the same expression."""
    names = {n.fn for _, n in f.walk() if isinstance(n, Apply) and not n.is_known}
    for big in sorted(names):
        small = big.lower()
        if big != small and small in names and big not in w.names:
            w.names[big] = small


def _slopes(w: Work, f: Expr, depth: int) -> Found | None:
    """``f'(t)`` for ``sF(s) - f(0)``; what is left of a polynomial are impulses."""
    s, t = w.s, w.t
    found = linear(f, lambda e: isinstance(e, Apply) and not e.is_known and e.args == (s,))
    if found is None:
        return None
    reader = Reader(s, (*w.conditions, *w.needs))
    values: list[Expr] = []
    images: list[Expr] = []
    for unit, c in found.parts:
        assert isinstance(unit, Apply)
        p = polynomial(c, s, reader)
        if p is None:
            return None
        if len(p) < 2:
            continue
        if unit.fn not in w.names:
            w.names[unit.fn] = _small(w, unit.fn)
        y = Apply(w.names[unit.fn], (t,), Meta(hints=(CALL,)))
        for n, number in enumerate(p):
            if gone(number):
                continue
            slope: Expr = Derivative(y, t, n, Meta(hints=("prime",))) if n else y
            values.append(tidy(product(number, slope)))
            images.append(product(number, slope_image(w, y, n)))
    if not values:
        return None
    goal = w.back(f)
    rest = tidy(expand(total(f, minus(total(*images)))))
    value = total(*values)
    if rest == ZERO:
        return Found(goal, value, (step("slope-of-unknown", goal, value, {"value": value}),))
    others = invert(w, rest, depth + 1)
    split = total(value, others.start)
    first = step("slope-of-unknown", goal, split, {"value": value})
    way = others.inside(lambda e: total(value, e))
    return Found(goal, way.value, (first, *way.steps))


def _named(w: Work, goal: Expr, g: Apply) -> Found:
    """``F(s-a)`` and ``F(ks)``"""
    if g.fn not in w.names and len(g.args) == 1:
        w.names[g.fn] = _small(w, g.fn)
    k, b = Reader(w.s, (*w.conditions, *w.needs)).line(g.args[0])
    k, b = tidy(k), tidy(b)
    name = w.names[g.fn]
    at = w.t if k == ONE else tidy(quotient(w.t, k))
    value: Expr = Apply(name, (at,), Meta(hints=(CALL,)))
    if k != ONE:
        if not w.is_positive(k):
            raise LaplaceError("laplace-unknown-inverse")
        value = product(quotient(ONE, k), value)
    if b != ZERO:
        value = product(exponential(tidy(minus(quotient(b, k))), w.t), value)
    key = "name-inverse" if k == ONE and b == ZERO else "shift-s-named"
    params: dict[str, Param] = {"f": g, "value": value, "a": tidy(minus(b)), "k": k}
    if k != ONE:
        key = "scale-inverse"
    return Found(goal, value, (step(key, goal, value, params),))


def _small(w: Work, name: str) -> str:
    small = name.lower() if len(name) == 1 else name[:1].lower() + name[1:]
    for choice in (small, "f", "g", "h", "q"):
        if choice not in w.used and choice not in w.names.values():
            w.used.add(choice)
            return choice
    raise LaplaceError("laplace-no-letter")


def _convolution(w: Work, f: Expr, depth: int) -> Found:
    """``\\mathcal{L}^{-1}\\{F(s)G(s)\\} = \\int_0^t f(\\tau)\\,g(t-\\tau)\\,d\\tau``"""
    goal = w.back(f)
    top, below = (f.num, f.den) if isinstance(f, Frac) else (f, ONE)
    named = [x for x in factors_of(top) if has_unknown(x)]
    if not named or has_unknown(below):
        raise LaplaceError("laplace-unknown-inverse")
    rest = quotient(product(*(x for x in factors_of(top) if x is not named[0])), below)
    left = invert(w, named[0], depth + 1)
    right = invert(w, rest, depth + 1)
    smooth, spikes = _spikes(w, right.value)
    v = w.new_letter("tau v x")
    first = substitute(left.value, {w.t: v})
    value: Expr = product(spikes, left.value)
    if smooth != ZERO:
        second = substitute(smooth, {w.t: total(w.t, minus(v))})
        sign = isinstance(second, Neg)
        second = second.arg if isinstance(second, Neg) else second
        area = Integral(product(first, second), v, ZERO, w.t)
        value = total(value, minus(area) if sign else area)
    params: dict[str, Param] = {
        "left": Eq(left.start, left.value),
        "right": Eq(right.start, right.value),
    }
    children = [*left.steps, *right.steps]
    return Found(goal, value, (step("convolution-inverse", goal, value, params, children),))


def _spikes(w: Work, g: Expr) -> tuple[Expr, Expr]:
    """``g(t)`` and ``c`` for ``g(t) + c\\,\\delta(t)``"""
    smooth: list[Expr] = []
    front: list[Expr] = []
    for x in terms_of(g):
        if not any(isinstance(n, Apply) and n.fn == "impulse" for _, n in x.walk()):
            smooth.append(x)
            continue
        c, spike = split_constant(x, w.t)
        if spike != impulse(w.t):
            raise LaplaceError("laplace-unknown-inverse")
        front.append(c)
    return total(*smooth), total(*front)


__all__ = ["delayed_value", "invert", "wave_value"]
