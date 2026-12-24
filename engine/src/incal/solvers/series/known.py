r"""Series with a known value: ``\sum \frac{x^n}{n!} = e^x``, ``\sum
\frac{1}{n^2} = \frac{\pi^2}{6}`` and others.

Each method reads the general term (:mod:`.general`), writes the series
with the terms of the known one (another index, a constant in front, the
first terms apart) and puts in the value. :class:`Standard` is a known
series at a number ``x``; :func:`through` makes the steps to it.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import dataclass, field
from fractions import Fraction
from itertools import pairwise
from math import comb, factorial
from typing import TYPE_CHECKING, Final

import mpmath

from incal.algebra import poly
from incal.core.steps import Param
from incal.ir.build import add, mul, neg, num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Domain,
    Eq,
    Expr,
    Frac,
    Int,
    Mul,
    Neg,
    Pow,
    Root,
    Sum,
    Sym,
)
from incal.ir.normal import canonical_key, rational_value
from incal.ir.subst import substitute
from incal.solvers.integral.rational import decompose
from incal.solvers.series.general import (
    ONE,
    Central,
    General,
    central,
    compared,
    power,
    read_general,
    sign,
    size,
    square_root,
)
from incal.solvers.series.terms import INF, PI, geometric, tidy_term
from incal.solvers.sums.common import Chain, term_at
from incal.solvers.sums.forms import positive_first
from incal.solvers.sums.powers import bernoulli
from incal.verify.evaluate import mp_value

if TYPE_CHECKING:
    from incal.solvers.series.values import Solver

MAX_FIRST: Final = 20
"""At most so many first terms are added or taken away."""
MAX_POWER: Final = 12
MAX_DEGREE: Final = 8
E: Final = Const(ConstKind.E)
X: Final = Sym("x")
N: Final = Sym("n", Domain.INTEGER)
_TWO: Final = Int(2)
_ONE: Final = Int(1)


@dataclass(frozen=True, slots=True)
class Standard:
    """A known series: ``\\sum_{n=first}^{\\infty} term(n) = value``."""

    term: Callable[[Expr], Expr]
    first: int
    value: Expr
    message: str
    params: dict[str, Param] = field(default_factory=dict)
    rule: str = "sum.known_series"


def known_series(solver: Solver, op: Sum, _depth: int) -> Iterable[Chain]:
    """The first steps, up to a value or to simpler series."""
    g = read_general(op.expr, op.var)
    lower = rational_value(op.lower)
    if g is None or lower is None:
        return
    first = int(lower)
    for method in _METHODS:
        chain = method(op, g, first)
        if chain is not None:
            yield chain
    del solver


def binomial_series(_solver: Solver, op: Sum, _depth: int) -> Iterable[Chain]:
    """``\\sum \\binom{\\alpha}{n} x^n = (1+x)^{\\alpha}`` for ``|x| < 1``, for ``x
    = 1`` with ``\\alpha > -1`` and for ``x = -1`` with ``\\alpha > 0``."""
    n = op.var
    lower = rational_value(op.lower)
    parts = [f for _, f in op.expr.walk() if isinstance(f, Apply) and f.fn == "binomial"]
    if lower is None or lower < 0 or len(parts) != 1:
        return
    alpha, k = parts[0].args
    if k != n or not alpha.free_of(n):
        return
    front = tidy_term(Frac(op.expr, parts[0]))
    x: Expr = _ONE
    if not front.free_of(n):
        rest = geometric(front, n)
        if rest is None:
            return
        front, x = rest.c, rest.r
    side = compared(size(x), 1)
    least = -1 if sign(x) == 1 else 0
    if side is None or side > 0 or (side == 0 and compared(alpha, least) != 1):
        return

    def term(j: Expr, a: Expr = alpha, at: Expr = x) -> Expr:
        above = Apply("binomial", (a, j))
        return above if at == _ONE else mul(above, Pow(at, j))

    a = Sym("alpha")
    formula = formula_of(Pow(add(_ONE, X), a), term(N, a, X), 0)
    params: dict[str, Param] = {"formula": formula, "x": x, "a": alpha}
    value = power(tidy_term(add(_ONE, x)), alpha)
    chain = through(op, front, 0, Standard(term, 0, value, "value-binomial", params))
    if chain is not None:
        yield chain


# -- from the given series to the known one ----------------------------------------------------
def through(op: Sum, front: Expr, shift: int, known: Standard) -> Chain | None:
    """``op = front \\cdot \\sum_{n} term(n)`` with ``n + shift`` written as
    ``n``: the steps to ``front \\cdot value``."""
    n = op.var
    lower = rational_value(op.lower)
    assert lower is not None
    start = int(lower) + shift
    missing = start - known.first
    if abs(missing) > MAX_FIRST:
        return None
    chain = Chain(op)
    front = tidy_term(front)
    term = known.term(n)
    series = Sum(term, n, num(Fraction(start)), INF)
    same = shift == 0 and front == _ONE and same_term(term, op.expr)
    if not same:
        if shift:
            old = add(n, num(Fraction(shift)))
            params: dict[str, Param] = {"index": n, "old": old, "start": num(Fraction(start))}
            chain.go(_times(front, series), "sum.standard_form", "value-shifted-form", params)
        else:
            chain.go(_times(front, series), "sum.standard_form", "value-standard-form")
    whole = Sum(term, n, num(Fraction(known.first)), INF)
    if same and not missing:
        whole = op
    if missing:
        ks = range(known.first, start) if missing > 0 else range(start, known.first)
        terms = [term_at(Sum(term, n, _ONE, INF), num(Fraction(k))) for k in ks]
        shown = [t for t in terms if rational_value(tidy_term(t)) != 0]
        if missing > 0:
            body = add(whole, *(neg(t) for t in shown))
            message = "value-first-terms-less"
        else:
            body = add(*shown, whole)
            message = "value-first-terms-more"
        params = {"index": n, "first": num(Fraction(known.first))}
        chain.go(_times(front, body), "sum.first_terms_apart", message, params)
    after = substitute(chain.current, {whole: known.value})
    chain.go(after, known.rule, known.message, known.params)
    return chain


def _times(front: Expr, body: Expr) -> Expr:
    if front == _ONE:
        return body
    if isinstance(front, Neg):
        return Neg(_times(front.arg, body))
    return Mul((front, body))


def same_term(a: Expr, b: Expr) -> bool:
    return canonical_key(tidy_term(a)) == canonical_key(tidy_term(b))


def formula_of(value: Expr, term: Expr, first: int) -> Eq:
    return Eq(value, Sum(term, N, num(Fraction(first)), INF))


def _over(top: Expr, below: Expr) -> Expr:
    return top if below == _ONE else Frac(top, below)


def _alternating(n: Expr) -> Expr:
    return Pow(Int(-1), n)


def _fact(n: Expr) -> Expr:
    return Apply("factorial", (n,))


def fn(name: str, x: Expr) -> Expr:
    return Apply(name, (x,))


# -- factorials below: e^x, sin, cos, sinh, cosh -----------------------------------------------
def _exponential(op: Sum, g: General, first: int) -> Chain | None:
    """``c \\frac{P(n) r^n}{(an + b)!}`` for ``a = 1, 2``."""
    if len(g.factorials) != 1 or g.below or g.waves:
        return None
    a, b, k = g.factorials[0]
    if k != -1 or a * first + b < 0:
        return None
    if a in (3, 4) and g.r == _ONE and g.is_constant_top and b >= 0:
        known = (
            _every_third() if (a, b) == (3, 0) else _every_fourth(b) if a == 4 and b < 4 else None
        )
        return None if known is None else through(op, mul(g.c, num(g.top[0])), 0, known)
    if a not in (1, 2):
        return None
    if not g.is_constant_top:
        return _falling(op, g, first)
    c = mul(g.c, num(g.top[0]))
    if a == 1:
        front = mul(c, power(g.r, num(Fraction(-b))))
        return through(op, front, b, _exp(g.r))
    odd = b % 2
    half = (b - odd) // 2
    front = mul(c, power(g.r, num(Fraction(-half))))
    x = square_root(size(g.r))
    known = _even_or_odd(x, odd=bool(odd), alternating=sign(g.r) == -1)
    return through(op, Frac(front, x) if odd else front, half, known)


def _exp(x: Expr) -> Standard:
    def term(n: Expr) -> Expr:
        return Frac(_ONE if x == _ONE else Pow(x, n), _fact(n))

    formula = formula_of(Pow(E, X), Frac(Pow(X, N), _fact(N)), 0)
    return Standard(term, 0, power(E, x), "value-exponential", {"formula": formula, "x": x})


def _even_or_odd(x: Expr, *, odd: bool, alternating: bool) -> Standard:
    """``\\cos``, ``\\sin``, ``\\cosh`` or ``\\sinh``."""

    def place(n: Expr) -> Expr:
        return add(mul(_TWO, n), _ONE) if odd else mul(_TWO, n)

    def term(n: Expr, at: Expr = x) -> Expr:
        top: list[Expr] = [_alternating(n)] if alternating else []
        if at != _ONE:
            top.append(Pow(at, place(n)))
        return Frac(mul(*top) if top else _ONE, _fact(place(n)))

    name = {(0, 1): "cos", (1, 1): "sin", (0, 0): "cosh", (1, 0): "sinh"}[
        int(odd), int(alternating)
    ]
    formula = formula_of(fn(name, X), term(N, X), 0)
    params: dict[str, Param] = {"formula": formula, "x": x}
    return Standard(term, 0, fn(name, x), "value-exponential", params)


def _every_third() -> Standard:
    """``\\sum \\frac{1}{(3n)!}``: the series of ``e^x`` at the three cube
    roots of 1, added."""

    def term(n: Expr) -> Expr:
        return Frac(_ONE, _fact(mul(Int(3), n)))

    half = Frac(Root(Int(3), _TWO), _TWO)
    wave = mul(_TWO, Pow(E, Neg(Frac(_ONE, _TWO))), fn("cos", half))
    value = mul(Frac(_ONE, Int(3)), add(E, wave))
    formula = Eq(_shown(term, 0), value)
    return Standard(term, 0, value, "value-every-third", {"formula": formula})


def _every_fourth(b: int) -> Standard:
    """``\\sum \\frac{1}{(4n+b)!}``: the series of ``\\cosh`` and ``\\cos``, or
    ``\\sinh`` and ``\\sin``, added or subtracted."""

    def term(n: Expr) -> Expr:
        return Frac(_ONE, _fact(_line(4, b, n)))

    names = ("sinh", "sin") if b % 2 else ("cosh", "cos")
    one, two = (fn(name, _ONE) for name in names)
    value = Frac(add(one, neg(two) if b >= 2 else two), _TWO)
    pair: dict[str, Param] = {
        "one": Eq(one, Sum(Frac(_ONE, _fact(_line(2, b % 2, N))), N, Int(0), INF)),
        "two": Eq(two, Sum(Frac(_alternating(N), _fact(_line(2, b % 2, N))), N, Int(0), INF)),
    }
    message = "value-every-fourth-less" if b >= 2 else "value-every-fourth"
    return Standard(term, 0, value, message, pair)


def _falling(op: Sum, g: General, first: int) -> Chain | None:
    """``\\frac{n^2}{n!} = \\frac{n(n-1)}{n!} + \\frac{n}{n!}``: the factors
    ``n(n-1)`` cancel with the factorial."""
    if poly.degree(g.top) > MAX_DEGREE:
        return None
    a, b, _ = g.factorials[0]
    n = op.var
    u = _line(a, b, n)
    basis = _newton(g.top, a, b)
    pieces: list[Expr] = []
    series: list[Expr] = []
    for j, d in enumerate(basis):
        if not d:
            continue
        falling = [_line(a, b - i, n) for i in range(j)]
        pieces.append(mul(num(d), *falling) if d != 1 or not falling else mul(*falling))
        start = first
        while a * start + b - j < 0:
            start += 1
        front = tidy_term(mul(g.c, num(d)))
        ratio = _ONE if g.r == _ONE else Pow(g.r, n)
        term = Frac(ratio, _fact(_line(a, b - j, n)))
        series.append(_times(front, Sum(term, n, num(Fraction(start)), INF)))
    chain = Chain(op)
    params: dict[str, Param] = {
        "identity": Eq(polynomial(g.top, n), add(*reversed(pieces))),
        "factorial": _fact(u),
    }
    chain.go(add(*reversed(series)), "sum.falling_factors", "value-falling-factors", params)
    return chain


def _line(a: int, b: int, n: Expr) -> Expr:
    body = n if a == 1 else mul(Int(a), n)
    return add(body, num(Fraction(b))) if b else body


def polynomial(p: poly.Poly, n: Sym) -> Expr:
    from incal.algebra.closed_form import closed_form  # noqa: PLC0415 - one use

    terms = [mul(num(c), power(n, Int(i))) for i, c in enumerate(p) if c]
    return closed_form(add(*reversed(terms)))


def _newton(p: poly.Poly, a: int, b: int) -> list[Fraction]:
    """``d_j`` with ``p(n) = \\sum d_j u(u-1)\\dots(u-j+1)`` for ``u = an + b``."""
    values = [poly.value(p, Fraction(i - b, a)) for i in range(len(p))]
    out: list[Fraction] = []
    for j in range(len(p)):
        out.append(values[0] / factorial(j))
        values = [w - v for v, w in pairwise(values)]
    return out


# -- r^n over a line: logarithms and arctangents -------------------------------------------------
def _logarithm(op: Sum, g: General, first: int) -> Chain | None:
    """``c \\frac{r^n}{n + b}`` and ``c \\frac{r^n}{2n + b}``."""
    base = g.base if g.is_rational else None
    if base is None or base[2] != 1 or base[0] not in (1, 2):
        return None
    if compared(size(g.r), 1) != -1 and rational_value(g.r) != -1:
        return None
    a, b, _ = base
    c = mul(g.c, num(g.top[0]))
    negative = sign(g.r) == -1
    if a == 1:
        if first + b < 1:
            return None
        x = size(g.r)
        front = mul(c, power(g.r, num(Fraction(-b))))
        return through(op, neg(front) if negative else front, b, _log(x, alternating=negative))
    half = (b - 1) // 2
    if first + half < 0:
        return None
    x = square_root(size(g.r))
    front = Frac(mul(c, power(g.r, num(Fraction(-half)))), x)
    return through(op, front, half, _arctan(x, alternating=negative))


def _log(x: Expr, *, alternating: bool) -> Standard:
    def term(n: Expr, at: Expr = x) -> Expr:
        top: list[Expr] = [_alternating(add(n, _ONE))] if alternating else []
        if at != _ONE:
            top.append(Pow(at, n))
        return Frac(mul(*top) if top else _ONE, n)

    def value(at: Expr) -> Expr:
        inside = add(_ONE, at if alternating else neg(at))
        return fn("ln", inside) if alternating else Neg(fn("ln", inside))

    message = "value-logarithm-plus" if alternating else "value-logarithm-minus"
    params: dict[str, Param] = {"formula": formula_of(value(X), term(N, X), 1), "x": x}
    return Standard(term, 1, value(x), message, params)


def _arctan(x: Expr, *, alternating: bool) -> Standard:
    def term(n: Expr, at: Expr = x) -> Expr:
        place = add(mul(_TWO, n), _ONE)
        top: list[Expr] = [_alternating(n)] if alternating else []
        if at != _ONE:
            top.append(Pow(at, place))
        return Frac(mul(*top) if top else _ONE, place)

    def value(at: Expr) -> Expr:
        if alternating:
            return fn("arctan", at)
        return mul(Frac(_ONE, _TWO), fn("ln", Frac(add(_ONE, at), add(_ONE, neg(at)))))

    message = "value-arctangent" if alternating else "value-artanh"
    params: dict[str, Param] = {"formula": formula_of(value(X), term(N, X), 0), "x": x}
    return Standard(term, 0, value(x), message, params)


# -- powers of a line: \zeta(2) and its relatives ------------------------------------------------
def _powers(op: Sum, g: General, first: int) -> Chain | None:
    """``\\frac{c}{(n+b)^p}`` and ``\\frac{c}{(2n+b)^p}`` with ``p \\ge 2``, with
    or without alternating signs."""
    base = g.base if g.is_rational else None
    if base is None or not 2 <= base[2] <= MAX_POWER or base[0] not in (1, 2):
        return None
    a, b, p = base
    c = mul(g.c, num(g.top[0]))
    r = rational_value(g.r)
    if r == Fraction(1, 2) and a == 1 and p == 2 and first + b >= 1:
        return through(op, mul(c, Pow(_TWO, num(Fraction(b)))), b, _dilogarithm())
    if r not in (1, -1):
        return None
    odd_only = a == 2
    if r == -1 and odd_only:
        half = (b - 1) // 2
        turned = neg(c) if half % 2 else c
        return through(op, turned, half, _euler(p)) if p % 2 else None
    if p % 2:
        return None
    if r == 1:
        if odd_only:
            return through(op, c, (b + 1) // 2, _part_of_zeta(p, "odd"))
        return through(op, c, b, _zeta(p)) if first + b >= 1 else None
    turned = c if b % 2 else neg(c)
    return through(op, turned, b, _part_of_zeta(p, "alternating")) if first + b >= 1 else None


def zeta_value(p: int) -> Expr:
    """``\\zeta(p) = \\frac{|B_p| (2\\pi)^p}{2 \\cdot p!}`` for an even ``p``."""
    c = abs(bernoulli(p)) * 2 ** (p - 1) / factorial(p)
    return Frac(mul(num(Fraction(c.numerator)), Pow(PI, Int(p))), num(Fraction(c.denominator)))


def _whole_powers(p: int) -> Sum:
    return Sum(Frac(_ONE, Pow(N, Int(p))), N, _ONE, INF)


def _zeta(p: int) -> Standard:
    value = zeta_value(p)
    if isinstance(value, Frac) and isinstance(value.num, Mul) and value.num.factors[0] == _ONE:
        value = Frac(mul(*value.num.factors[1:]), value.den)
    params: dict[str, Param] = {"formula": Eq(_whole_powers(p), value), "p": Int(p)}
    message = "value-basel" if p == 2 else "value-even-zeta"
    return Standard(lambda n: Frac(_ONE, Pow(n, Int(p))), 1, value, message, params)


def _part_of_zeta(p: int, kind: str) -> Standard:
    """The odd numbers only, or alternating signs: a multiple of
    ``\\sum \\frac{1}{n^p}``."""
    share = Pow(_TWO, Int(p))
    if kind == "odd":

        def term(n: Expr) -> Expr:
            return Frac(_ONE, Pow(add(mul(_TWO, n), Int(-1)), Int(p)))

        factor = add(_ONE, neg(Frac(_ONE, share)))
    else:

        def term(n: Expr) -> Expr:
            return Frac(_alternating(add(n, _ONE)), Pow(n, Int(p)))

        factor = add(_ONE, neg(Frac(_TWO, share)))
    evens = Eq(
        Sum(Frac(_ONE, Pow(mul(_TWO, N), Int(p))), N, _ONE, INF),
        _times(Frac(_ONE, share), _whole_powers(p)),
    )
    params: dict[str, Param] = {"evens": evens, "p": Int(p)}
    value = Mul((factor, _whole_powers(p)))
    return Standard(term, 1, value, f"value-{kind}-powers", params, "sum.part_of_series")


def _euler(p: int) -> Standard:
    """``\\sum \\frac{(-1)^n}{(2n+1)^p}`` for an odd ``p``, with an Euler number."""

    def term(n: Expr) -> Expr:
        return Frac(_alternating(n), Pow(add(mul(_TWO, n), _ONE), Int(p)))

    c = Fraction(abs(_euler_number(p - 1)), 4 ** ((p + 1) // 2) * factorial(p - 1))
    top = Pow(PI, Int(p)) if c.numerator == 1 else mul(Int(c.numerator), Pow(PI, Int(p)))
    value = Frac(top, Int(c.denominator))
    params: dict[str, Param] = {"formula": Eq(Sum(term(N), N, Int(0), INF), value)}
    return Standard(term, 0, value, "value-euler-numbers", params)


def _euler_number(m: int) -> int:
    """``E_m`` for an even ``m``: ``1, -1, 5, -61, …``"""
    out = [1]
    for k in range(1, m // 2 + 1):
        out.append(-sum(comb(2 * k, 2 * i) * out[i] for i in range(k)))
    return out[-1]


def _dilogarithm() -> Standard:
    value = add(Frac(Pow(PI, _TWO), Int(12)), neg(Frac(Pow(fn("ln", _TWO), _TWO), _TWO)))

    def term(n: Expr) -> Expr:
        return Frac(_ONE, mul(Pow(n, _TWO), Pow(_TWO, n)))

    formula = Eq(Sum(term(N), N, _ONE, INF), value)
    return Standard(term, 1, value, "value-dilogarithm", {"formula": formula})


# -- quadratic denominators: \coth and \cot -----------------------------------------------------
def _quadratic(op: Sum, g: General, first: int) -> Chain | None:
    """``\\frac{c}{n^2 + s}`` with ``s \\ne 0``, after completing the square."""
    if not g.is_rational or not g.is_constant_top or len(g.below) != 1:
        return None
    q, k = g.below[0]
    r = rational_value(g.r)
    if len(q) != 3 or k > 2 or r not in (1, -1):
        return None
    u, v, w = q[2], q[1], q[0]
    h = v / (2 * u)
    s = w / u - h * h
    if s == 0:
        return None
    c = mul(g.c, num(g.top[0] / u**k))
    a = square_root(num(abs(s)))
    if h.denominator == 1:
        whole = rational_value(a)
        if s < 0 and whole is not None and whole.denominator == 1:
            return None  # telescoping
        shift = int(h)
        if k == 2:
            return through(op, c, shift, _squared_quadratic(s, a)) if r == 1 else None
        turned = neg(c) if r == -1 and shift % 2 else c
        return through(op, turned, shift, _cotangent(s, a, alternating=r == -1))
    if h.denominator != 2 or r == -1 or k == 2:
        return None
    shift = int(h - Fraction(1, 2))
    b = tidy_term(mul(_TWO, a))
    if s < 0 and rational_value(b) is not None:
        return None
    return through(op, mul(Int(4), c), shift, _tangent(4 * s, b))


def turned_by_pi(a: Expr) -> Expr:
    """``\\pi a``, with the factors in order for a number."""
    return PI if a == _ONE else tidy_or_kept(mul(PI, a))


def _cotangent(s: Fraction, a: Expr, *, alternating: bool) -> Standard:
    """``\\sum_{n=1}^{\\infty} \\frac{1}{n^2 + a^2} = \\frac{\\pi a \\coth(\\pi a) -
    1}{2a^2}``, and with ``\\cot``, ``\\operatorname{csch}``, ``\\csc``."""

    def term(n: Expr, square: Expr | None = None) -> Expr:
        shown = add(Pow(n, _TWO), num(s) if square is None else square)
        return Frac(_alternating(n) if alternating else _ONE, shown)

    plus = s > 0
    name = {(1, 0): "coth", (1, 1): "csch", (0, 0): "cot", (0, 1): "csc"}[
        int(plus), int(alternating)
    ]

    def value(at: Expr) -> Expr:
        angle = turned_by_pi(at)
        wave = mul(angle, fn(name, angle))
        top = add(wave, Int(-1)) if plus else add(_ONE, neg(wave))
        return Frac(top, mul(_TWO, Pow(at, _TWO)) if at != _ONE else _TWO)

    letter = Sym("a")
    square: Expr = Pow(letter, _TWO)
    formula = formula_of(value(letter), term(N, square if plus else neg(square)), 1)
    params: dict[str, Param] = {"formula": Eq(formula.rhs, formula.lhs), "a": a}
    return Standard(term, 1, value(a), "value-partial-fractions-of-cotangent", params)


def _squared_quadratic(s: Fraction, a: Expr) -> Standard:
    """``\\sum_{n=1}^{\\infty} \\frac{1}{(n^2 + a^2)^2}``: the series before,
    differentiated by ``a``."""

    def term(n: Expr, square: Expr | None = None) -> Expr:
        return Frac(_ONE, Pow(add(Pow(n, _TWO), num(s) if square is None else square), _TWO))

    plus = s > 0

    def value(at: Expr) -> Expr:
        angle = turned_by_pi(at)
        wave = mul(angle, fn("coth" if plus else "cot", angle))
        square = mul(Pow(angle, _TWO), Pow(fn("csch" if plus else "csc", angle), _TWO))
        below = mul(Int(4), Pow(at, Int(4))) if at != _ONE else Int(4)
        return Frac(add(wave, square, Int(-2)), below)

    letter = Sym("a")
    shown = term(N, Pow(letter, _TWO) if plus else neg(Pow(letter, _TWO)))
    params: dict[str, Param] = {"formula": Eq(Sum(shown, N, _ONE, INF), value(letter)), "a": a}
    return Standard(term, 1, value(a), "value-derivative-of-cotangent", params)


def _tangent(s: Fraction, b: Expr) -> Standard:
    """``\\sum_{n=0}^{\\infty} \\frac{1}{(2n+1)^2 + b^2} = \\frac{\\pi}{4b}
    \\tanh\\frac{\\pi b}{2}``, and with ``\\tan`` for a minus."""

    def term(n: Expr, square: Expr | None = None) -> Expr:
        odd = Pow(add(mul(_TWO, n), _ONE), _TWO)
        return Frac(_ONE, add(odd, num(s) if square is None else square))

    name = "tanh" if s > 0 else "tan"

    def value(at: Expr) -> Expr:
        angle = tidy_or_kept(Frac(turned_by_pi(at), _TWO))
        return mul(Frac(PI, mul(Int(4), at) if at != _ONE else Int(4)), fn(name, angle))

    letter = Sym("b")
    square: Expr = Pow(letter, _TWO)
    shown = term(N, square if s > 0 else neg(square))
    formula = Eq(Sum(shown, N, Int(0), INF), value(letter))
    params: dict[str, Param] = {"formula": formula, "a": b}
    return Standard(term, 0, value(b), "value-partial-fractions-of-tangent", params)


# -- central binomial coefficients --------------------------------------------------------------
def _binomials(op: Sum, g: General, first: int) -> Chain | None:
    if g.waves or not g.factorials:
        return None
    found = central(g)
    if found is None or len(found.top) != 1 or first < 0:
        return None
    c = mul(g.c, num(found.top[0]))
    known = _above(found, g.r) if found.k == 1 else _below(found, g.r)
    if known is None:
        return None
    standard, front = known
    return through(op, mul(c, front), 0, standard)


def _binomial_parts(op: Sum, g: General, first: int) -> Chain | None:
    r"""``\binom{2n+1}{n} = \frac{2n+1}{n+1} \binom{2n}{n}``, which is ``2
    \binom{2n}{n} - \frac{1}{n+1} \binom{2n}{n}``: one known series for each part."""
    if g.waves or not g.factorials or first < 0:
        return None
    found = central(g)
    if found is None or not found.below or (len(found.top) == 1 and len(found.below) == 1):
        return None
    below: poly.Poly = (Fraction(1),)
    for p, k in found.below:
        below = poly.mul(below, poly.power(p, k))
    whole, rest = poly.divide(found.top, below)
    if len(whole) > 1 or not rest:
        return None
    n = op.var
    fraction = Frac(polynomial(rest, n), polynomial(below, n))
    parts = decompose(rest, below, n) if poly.degree(below) > 1 else fraction
    if parts is None:
        return None
    shown = _central(n)
    pieces = [mul(num(c), shown) for c in whole if c]
    for part in parts.terms if isinstance(parts, Add) else (parts,):
        minus = isinstance(part, Neg)
        t = part.arg if isinstance(part, Neg) else part
        if not isinstance(t, Frac):
            return None
        piece = Frac(mul(t.num, shown) if t.num != _ONE else shown, t.den)
        pieces.append(neg(piece) if minus else piece)
    ratio = _ONE if g.r == _ONE else Pow(g.r, n)
    terms = [tidy_term(mul(g.c, ratio, p)) for p in pieces]
    return _apart(op, terms, "value-binomial-parts") if len(terms) > 1 else None


_CENTRAL: Final = "binomial"


def _central(n: Expr) -> Expr:
    return Apply(_CENTRAL, (mul(_TWO, n), n))


def _lines(found: Central) -> tuple[Line, ...] | None:
    """The denominators ``(an + b)^k``."""
    if any(len(p) != 2 for p, _ in found.below):
        return None
    return tuple((int(p[1]), int(p[0]), k) for p, k in found.below)


def _above(found: Central, r: Expr) -> tuple[Standard, Expr] | None:
    """``\\binom{2n}{n} r^n`` over 1, ``2n+1``, ``n+1``, ``2n-1`` or ``n``."""
    four = tidy_term(mul(Int(4), r))
    inside = compared(size(four), 1)
    lines = _lines(found)
    if inside is None or inside == 1 or lines is None:
        return None
    if lines == () and rational_value(four) == 1:
        return None
    turned = sign(r) == -1 and lines == ((2, 1, 1),)  # \\operatorname{arsinh}
    made = _ABOVE.get(lines)
    if made is None:
        return None
    below, first, value = made

    def term(n: Expr, at: Expr = r) -> Expr:
        return _over(mul(_central(n), Pow(at, n)), below(n))

    x = size(r) if turned else r
    params: dict[str, Param] = {
        "formula": Eq(_shown(lambda n: term(n, Neg(X) if turned else X), first), value(X, turned)),
        "x": x,
    }
    return Standard(term, first, value(x, turned), "value-central-binomial", params), _ONE


def _root_below(x: Expr) -> Expr:
    """``\\sqrt{1 - 4x}``."""
    return Root(tidy_or_kept(add(_ONE, neg(mul(Int(4), x)))), _TWO)


def tidy_or_kept(e: Expr) -> Expr:
    """A number worked out; anything with a letter as it is written."""
    return e if e.free_symbols() else tidy_term(e)


def _arcsine(x: Expr, turned: bool) -> Expr:
    at = tidy_or_kept(mul(_TWO, Root(x, _TWO)))
    return Frac(fn("arsinh" if turned else "arcsin", at), at)


Line = tuple[int, int, int]
_ABOVE: Final[
    dict[tuple[Line, ...], tuple[Callable[[Expr], Expr], int, Callable[[Expr, bool], Expr]]]
] = {
    (): (lambda _: _ONE, 0, lambda x, _: Frac(_ONE, _root_below(x))),
    ((2, 1, 1),): (lambda n: add(mul(_TWO, n), _ONE), 0, _arcsine),
    ((1, 1, 1),): (
        lambda n: add(n, _ONE),
        0,
        lambda x, _: Frac(add(_ONE, neg(_root_below(x))), mul(_TWO, x)),
    ),
    ((2, -1, 1),): (lambda n: add(mul(_TWO, n), Int(-1)), 0, lambda x, _: Neg(_root_below(x))),
    ((1, 0, 1),): (
        lambda n: n,
        1,
        lambda x, _: mul(_TWO, fn("ln", Frac(_TWO, add(_ONE, _root_below(x))))),
    ),
}
"""For each denominator: how it is written, the first index and the value."""


def _below(found: Central, r: Expr) -> tuple[Standard, Expr] | None:
    """``\\frac{r^n}{\\binom{2n}{n}}`` over 1, ``n``, ``n^2`` or ``2n+1``."""
    quarter = tidy_term(Frac(r, Int(4)))
    lines = _lines(found)
    if compared(size(quarter), 1) != -1 or lines is None:
        return None
    plus = sign(r) == 1
    first = 0 if lines in ((), ((2, 1, 1),)) else 1
    x = square_root(size(quarter))
    value = _reciprocal(lines, x, plus)
    general = _reciprocal(lines, X, plus)
    if value is None or general is None:
        return None

    def term(n: Expr, top: Expr | None = None) -> Expr:
        shown = [power(_line(a, b, n), Int(k)) for a, b, k in lines]
        above = (_ONE if r == _ONE else Pow(r, n)) if top is None else top
        return Frac(above, mul(*shown, _central(n)))

    powers: Expr = Pow(mul(_TWO, X), mul(_TWO, N))
    if not plus:
        powers = mul(_alternating(N), powers)
    params: dict[str, Param] = {
        "formula": Eq(_shown(lambda n: term(n, powers), first), general),
        "x": x,
    }
    message = "value-reciprocal-binomial" if plus else "value-reciprocal-binomial-alternating"
    return Standard(term, first, value, message, params), _ONE


def _reciprocal(lines: tuple[Line, ...], x: Expr, plus: bool) -> Expr | None:
    """The value with ``(2x)^{2n}`` above, or ``(-1)^n (2x)^{2n}``."""
    square = tidy_or_kept(Pow(x, _TWO))
    rest = tidy_or_kept(add(_ONE, neg(square) if plus else square))
    root = Root(rest, _TWO)
    angle = fn("arcsin" if plus else "arsinh", x)
    turn: Callable[[Expr], Expr] = (lambda e: e) if plus else neg
    if lines == ():
        return add(Frac(_ONE, rest), turn(Frac(mul(x, angle), mul(rest, root))))
    if lines == ((1, 0, 1),):
        return turn(Frac(mul(_TWO, x, angle), root))
    if lines == ((1, 0, 2),):
        return turn(mul(_TWO, Pow(angle, _TWO)))
    if lines == ((2, 1, 1),):
        return Frac(angle, mul(x, root))
    return None


def _shown(term: Callable[[Expr], Expr], first: int) -> Sum:
    return Sum(term(N), N, num(Fraction(first)), INF)


# -- sines and cosines -------------------------------------------------------------------------
def _fourier(op: Sum, g: General, first: int) -> Chain | None:
    """``\\frac{\\sin(\\theta n)}{n}`` and others, also with ``r^n``."""
    if len(g.waves) != 1 or not g.is_constant_top:
        return None
    (name, theta) = g.waves[0]
    c = mul(g.c, num(g.top[0]))
    r = rational_value(g.r)
    if g.factorials:
        if g.factorials != ((1, 0, -1),) or g.below:
            return None
        return through(op, c, 0, _wave_exponential(name, theta, g.r))
    if len(g.below) != 1 or g.below[0][0] != (Fraction(0), Fraction(1)) or first < 1:
        return None
    p = g.below[0][1]
    if r not in (1, -1):
        return through(op, c, 0, _wave_logarithm(name, theta, g.r)) if p == 1 else None
    known = _wave_powers(name, theta, p, alternating=r == -1)
    return None if known is None else through(op, c, 0, known)


def _wave(name: str, theta: Expr, n: Expr) -> Expr:
    return fn(name, n if theta == _ONE else tidy_term(mul(theta, n)))


def _reduced(theta: Expr) -> tuple[Expr, int] | None:
    """``\\theta - 2k\\pi`` in ``[0, 2\\pi)``, and ``k``."""
    turns = rational_value(tidy_term(Frac(theta, mul(_TWO, PI))))
    if turns is not None:
        k = turns.numerator // turns.denominator
        return tidy_term(mul(num(2 * (turns - k)), PI)), k
    with mpmath.workdps(30):
        v = mp_value(theta, {})
        if v is None or mpmath.im(v) != 0:
            return None
        k = int(mpmath.floor(mpmath.re(v) / (2 * mpmath.pi)))
    return tidy_term(add(theta, num(Fraction(-2 * k)) if not k else mul(Int(-2 * k), PI))), k


def _wave_powers(name: str, theta: Expr, p: int, *, alternating: bool) -> Standard | None:
    """The Fourier series of the Bernoulli polynomials, for ``0 \\le x \\le
    2\\pi``; ``(-1)^n \\cos(\\theta n) = \\cos((\\theta + \\pi) n)``."""
    found = _reduced(add(theta, PI) if alternating else theta)
    if found is None:
        return None
    x, _ = found
    zero = rational_value(x) == 0
    if zero and p == 1:
        return None

    def value(at: Expr) -> Expr | None:
        def part(c: Fraction, i: int, j: int) -> Expr:
            powers = [f for f in (power(PI, Int(i)), power(at, Int(j))) if f != _ONE]
            body = (
                mul(num(Fraction(abs(c.numerator))), *powers)
                if abs(c.numerator) != 1
                else mul(*powers)
            )
            shown = body if c.denominator == 1 else Frac(body, num(Fraction(c.denominator)))
            return Neg(shown) if c < 0 else shown

        q = Fraction
        if (name, p) == ("sin", 1):
            return Frac(add(PI, neg(at)), _TWO)
        if (name, p) == ("cos", 1):
            return Neg(fn("ln", mul(_TWO, fn("sin", Frac(at, _TWO)))))
        if (name, p) == ("cos", 2):
            return add(part(q(1, 6), 2, 0), part(q(-1, 2), 1, 1), part(q(1, 4), 0, 2))
        if (name, p) == ("sin", 3):
            return add(part(q(1, 6), 2, 1), part(q(-1, 4), 1, 2), part(q(1, 12), 0, 3))
        if (name, p) == ("cos", 4):
            return add(
                part(q(1, 90), 4, 0),
                part(q(-1, 12), 2, 2),
                part(q(1, 12), 1, 3),
                part(q(-1, 48), 0, 4),
            )
        return None

    general, at_x = value(X), value(x)
    if general is None or at_x is None:
        return None
    sign_first = [_alternating(N)] if alternating else []
    del sign_first

    def term(n: Expr) -> Expr:
        wave = _wave(name, theta, n)
        top = mul(_alternating(n), wave) if alternating else wave
        return Frac(top, power(n, Int(p)))

    shown = Frac(fn(name, mul(N, X)), power(N, Int(p)))
    params: dict[str, Param] = {"formula": Eq(Sum(shown, N, _ONE, INF), general), "x": x}
    message = "value-fourier"
    if alternating:
        message = "value-fourier-alternating"
    elif x != theta:
        message = "value-fourier-turned"
    params["angle"] = theta
    return Standard(term, 1, at_x, message, params)


def _wave_logarithm(name: str, theta: Expr, r: Expr) -> Standard:
    """``\\sum \\frac{r^n \\cos(n\\theta)}{n}``: the real part of
    ``-\\ln(1 - re^{i\\theta})``."""

    def term(n: Expr) -> Expr:
        return Frac(mul(Pow(r, n), _wave(name, theta, n)), n)

    if name == "cos":
        middle = tidy_term(mul(_TWO, r, fn("cos", theta)))
        inside = add(_ONE, neg(middle), tidy_term(Pow(r, _TWO)))
        value: Expr = Neg(Frac(fn("ln", inside), _TWO))
    else:  # r = p/q: both parts of the fraction times q
        q = Fraction(1) if (v := rational_value(r)) is None else Fraction(v.denominator)
        up = tidy_term(mul(num(q), r, fn("sin", theta)))
        down = tidy_term(mul(num(q), r, fn("cos", theta)))
        value = fn("arctan", Frac(up, add(num(q), neg(down))))
    params: dict[str, Param] = {"r": r, "angle": theta}
    return Standard(term, 1, value, f"value-wave-logarithm-{name}", params)


def _wave_exponential(name: str, theta: Expr, r: Expr) -> Standard:
    """``\\sum \\frac{r^n \\cos(n\\theta)}{n!}``: the real part of
    ``e^{re^{i\\theta}}``."""

    def term(n: Expr) -> Expr:
        wave = _wave(name, theta, n)
        return Frac(wave if r == _ONE else mul(Pow(r, n), wave), _fact(n))

    across, up = (tidy_term(mul(r, fn(f, theta))) for f in ("cos", "sin"))
    value = mul(Pow(E, across), fn(name, up))
    params: dict[str, Param] = {"r": r, "angle": theta}
    return Standard(term, 0, value, f"value-wave-exponential-{name}", params)


# -- rational terms -------------------------------------------------------------------------------
def _fractions(op: Sum, g: General, first: int) -> Chain | None:
    """Partial fractions, then one series for each part that converges on
    its own; parts such as ``\\frac{1}{n} - \\frac{2}{2n+1}`` stay together."""
    del first
    if not g.is_rational or not g.below:
        return None
    below = g.denominator()
    whole, rest = poly.divide(g.top, below)
    parts = decompose(rest, below, op.var) if rest and poly.degree(below) > 1 else None
    if parts is None and not whole:
        return None
    n = op.var
    pieces: list[Expr] = [
        mul(num(c), power(n, Int(i))) if i else num(c) for i, c in enumerate(whole) if c
    ]
    if parts is not None:
        pieces += list(parts.children()) if type(parts).__name__ == "Add" else [parts]
    elif rest:
        pieces.append(Frac(polynomial(rest, n), polynomial(below, n)))
    if g.r == _ONE:
        pieces = [q for p in pieces for q in _completed(p, n)]
    if len(pieces) < 2:
        return None
    ratio = _ONE if g.r == _ONE else Pow(g.r, n)
    terms = [tidy_term(mul(g.c, ratio, p)) for p in pieces]
    return _apart(op, terms, "value-partial-fractions")


def _apart(op: Sum, terms: list[Expr], message: str) -> Chain | None:
    """The term written as a sum, and one series for each part that converges
    on its own."""
    n = op.var
    written = add(*positive_first(terms))
    chain = Chain(op)
    from incal.solvers.series.values import (  # noqa: PLC0415 - cycle
        again,
        converges,
        split_terms,
        with_factors,
    )

    params: dict[str, Param] = {"identity": Eq(op.expr, written)}
    chain.go(again(op, written), "sum.partial_fractions", message, params)
    alone = [t for t in terms if converges(op, t)]
    together = [t for t in terms if t not in alone]
    if not alone:
        return chain  # the parts belong together
    groups = [*alone, add(*positive_first(together))] if together else alone
    if together and not converges(op, groups[-1]):
        return None
    if len(groups) > 1:
        after = with_factors([split_terms(t, n) for t in groups], lambda e: again(op, e))
        chain.go(after, "sum.split_series", "value-split")
    return chain


def _completed(p: Expr, n: Sym) -> list[Expr]:
    """``\\frac{n+2}{n^2+2n+2}`` as ``\\frac{n+1}{n^2+2n+2} +
    \\frac{1}{n^2+2n+2}``: the first part telescopes with others, the second
    converges."""
    g = read_general(p, n)
    if g is None or not g.is_rational or len(g.below) != 1 or len(g.top) != 2:
        return [p]
    q, k = g.below[0]
    if len(q) != 3 or k != 1:
        return [p]
    half = q[1] / (2 * q[2])
    rest = g.top[0] - g.top[1] * half
    c = rational_value(g.c)
    if not rest or c is None:
        return [p]
    below = polynomial(q, n)
    parts = []
    for top in (poly.trim([half * g.top[1], g.top[1]]), (rest,)):
        whole = tidy_term(Frac(mul(num(c), polynomial(top, n)), below))
        parts.append(whole)
    return parts


_METHODS: Final = (
    _exponential,
    _logarithm,
    _powers,
    _quadratic,
    _binomials,
    _binomial_parts,
    _fourier,
    _fractions,
)

__all__ = [
    "MAX_FIRST",
    "ONE",
    "N",
    "Standard",
    "X",
    "fn",
    "formula_of",
    "known_series",
    "polynomial",
    "same_term",
    "through",
    "tidy_or_kept",
    "turned_by_pi",
    "zeta_value",
]
