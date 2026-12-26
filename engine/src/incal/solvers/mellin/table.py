r"""The table of Mellin transforms.

A row is a function ``h(x)`` with its transform and strip. It is used for ``h(ax^p)`` with

.. math:: \mathcal{M}\{h(ax^p)\} = \frac{1}{|p|}a^{-s/p}H\left(\frac{s}{p}\right).
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from typing import Final

from incal.ir.build import num
from incal.ir.nodes import Add, Apply, Expr, Frac, Int, Meta, Neg, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.solvers.mellin.common import (
    HALF,
    ONE,
    PI,
    TWO,
    ZERO,
    E,
    Strip,
    Work,
    binomial,
    depends,
    exponent,
    factors,
    gamma,
    less,
    ln,
    minus,
    monomial,
    neat,
    power,
    product,
    quotient,
    root,
    tidy,
    total,
)

type Function = Callable[[Expr], Expr]


@dataclass(frozen=True)
class Row:
    """``h``, its transform ``H`` and the ends of the strip"""

    key: str
    h: Function
    image: Function
    strip: Strip
    needs: tuple[Expr, ...] = ()
    """Letters or terms with letters that have to be positive"""


@dataclass(frozen=True)
class Read:
    """``f(x) = c h(ax^p)``"""

    row: Row
    c: Expr
    a: Expr
    p: Expr


def sine(e: Expr) -> Expr:
    return Apply("sin", (e,))


def cosine(e: Expr) -> Expr:
    return Apply("cos", (e,))


def cotangent(e: Expr) -> Expr:
    return Apply("cot", (e,))


def zeta(e: Expr) -> Expr:
    return Apply("zeta", (e,))


def angle(s: Expr, k: Expr = ONE) -> Expr:
    """``\\pi s``, ``\\frac{\\pi s}{2}``"""
    return tidy(quotient(product(PI, s), k))


def _two_to(e: Expr) -> Expr:
    return Pow(TWO, e)


def _minus_exp(x: Expr) -> Expr:
    return Pow(E, minus(x))


def _strip(low: int | None, high: int | None) -> Strip:
    return Strip(
        () if low is None else (num(low),),
        () if high is None else (num(high),),
    )


ROWS: Final[dict[str, Row]] = {
    r.key: r
    for r in (
        Row("exp", _minus_exp, gamma, _strip(0, None)),
        Row("sine", sine, lambda s: product(gamma(s), sine(angle(s, TWO))), _strip(-1, 1)),
        Row("cosine", cosine, lambda s: product(gamma(s), cosine(angle(s, TWO))), _strip(0, 1)),
        Row(
            "reflection",
            lambda x: Frac(ONE, Add((ONE, x))),
            lambda s: quotient(PI, sine(angle(s))),
            _strip(0, 1),
        ),
        Row(
            "log",
            lambda x: ln(Add((ONE, x))),
            lambda s: quotient(PI, product(s, sine(angle(s)))),
            _strip(-1, 0),
        ),
        Row(
            "log-pole",
            lambda x: ln(Apply("abs", (Add((ONE, Neg(x))),))),
            lambda s: quotient(product(PI, cotangent(angle(s))), s),
            _strip(-1, 0),
        ),
        Row(
            "log-poles",
            lambda x: ln(Apply("abs", (Frac(Add((ONE, x)), Add((ONE, Neg(x)))),))),
            lambda s: quotient(product(PI, Apply("tan", (angle(s, TWO),))), s),
            _strip(-1, 1),
        ),
        Row(
            "arctan",
            lambda x: Apply("arctan", (x,)),
            lambda s: minus(quotient(PI, product(TWO, s, cosine(angle(s, TWO))))),
            _strip(-1, 0),
        ),
        Row(
            "arccot",
            lambda x: Apply("arccot", (x,)),
            lambda s: quotient(PI, product(TWO, s, cosine(angle(s, TWO)))),
            _strip(0, 1),
        ),
        Row(
            "erfc",
            lambda x: Apply("erfc", (x,)),
            lambda s: quotient(gamma(quotient(total(s, ONE), TWO)), product(root(PI), s)),
            _strip(0, None),
        ),
        Row(
            "erf",
            lambda x: Apply("erf", (x,)),
            lambda s: minus(quotient(gamma(quotient(total(s, ONE), TWO)), product(root(PI), s))),
            _strip(-1, 0),
        ),
        Row(
            "exp-integral",
            lambda x: Apply("expint", (ONE, x)),
            lambda s: quotient(gamma(s), s),
            _strip(0, None),
        ),
        Row(
            "exp-integral-negative",
            lambda x: Apply("Ei", (minus(x),)),
            lambda s: minus(quotient(gamma(s), s)),
            _strip(0, None),
        ),
        Row(
            "bose",
            lambda x: Frac(ONE, Add((Pow(E, x), Int(-1)))),
            lambda s: product(gamma(s), zeta(s)),
            _strip(1, None),
        ),
        Row(
            "fermi",
            lambda x: Frac(ONE, Add((Pow(E, x), ONE))),
            lambda s: product(less(ONE, _two_to(less(ONE, s))), gamma(s), zeta(s)),
            _strip(0, None),
        ),
        Row(
            "csch",
            lambda x: Frac(ONE, Apply("sinh", (x,))),
            lambda s: product(TWO, less(ONE, _two_to(minus(s))), gamma(s), zeta(s)),
            _strip(1, None),
        ),
        Row(
            "csch-squared",
            lambda x: Frac(ONE, Pow(Apply("sinh", (x,)), TWO)),
            lambda s: product(_two_to(less(TWO, s)), gamma(s), zeta(less(s, ONE))),
            _strip(2, None),
        ),
        Row(
            "sech-squared",
            lambda x: Frac(ONE, Pow(Apply("cosh", (x,)), TWO)),
            lambda s: product(
                _two_to(less(TWO, s)),
                less(ONE, _two_to(less(TWO, s))),
                gamma(s),
                zeta(less(s, ONE)),
            ),
            _strip(0, None),
        ),
        Row(
            "log-bose",
            lambda x: ln(Add((ONE, Neg(_minus_exp(x))))),
            lambda s: minus(product(gamma(s), zeta(total(s, ONE)))),
            _strip(0, None),
        ),
        Row(
            "log-fermi",
            lambda x: ln(Add((ONE, _minus_exp(x)))),
            lambda s: product(less(ONE, _two_to(minus(s))), gamma(s), zeta(total(s, ONE))),
            _strip(0, None),
        ),
        Row(
            "log-quotient",
            lambda x: Frac(ln(x), Add((x, Int(-1)))),
            lambda s: quotient(Pow(PI, TWO), Pow(sine(angle(s)), TWO, Meta(hints=("fn_power",)))),
            _strip(0, 1),
        ),
        Row(
            "pole",
            lambda x: Frac(ONE, Add((ONE, Neg(x)))),
            lambda s: product(PI, cotangent(angle(s))),
            _strip(0, 1),
        ),
    )
}


def beta_row(r: Expr) -> Row:
    """``\\frac{1}{(1+x)^r}``"""
    n = rational_value(r)
    front = ONE if n is not None and n in (1, 2) else gamma(r)
    return Row(
        "beta",
        lambda x: Frac(ONE, power(Add((ONE, x)), r)),
        lambda s: quotient(product(gamma(s), gamma(less(r, s))), front),
        Strip((ZERO,), (r,)),
    )


def part_row(b: Expr) -> Row:
    """``(1-x)^{b-1}u(1-x)``"""
    return Row(
        "part",
        lambda x: product(
            power(Add((ONE, Neg(x))), less(b, ONE)), Apply("step", (Add((ONE, Neg(x))),))
        ),
        lambda s: quotient(product(gamma(b), gamma(s)), gamma(total(s, b))),
        Strip((ZERO,), ()),
    )


def part_after_row(b: Expr) -> Row:
    """``(x-1)^{b-1}u(x-1)``"""
    return Row(
        "part-after",
        lambda x: product(
            power(Add((x, Int(-1))), less(b, ONE)), Apply("step", (Add((x, Int(-1))),))
        ),
        lambda s: quotient(product(gamma(b), gamma(less(less(ONE, b), s))), gamma(less(ONE, s))),
        Strip((), (less(ONE, b),)),
    )


def bessel_row(n: Expr) -> Row:
    """``J_n(x)``"""
    half = neat(quotient(n, TWO))
    return Row(
        "bessel",
        lambda x: Apply("besselj", (n, x)),
        lambda s: quotient(
            product(_two_to(less(s, ONE)), gamma(tidy(total(half, quotient(s, TWO))))),
            gamma(tidy(total(neat(total(ONE, half)), minus(quotient(s, TWO))))),
        ),
        Strip((neat(minus(n)),), (num(Fraction(3, 2)),)),
    )


def gauss_row(c: Expr) -> Row:
    """``e^{-c(\\ln x)^2}``"""
    return Row(
        "gauss",
        lambda x: Pow(E, minus(product(c, Pow(ln(x), TWO)))),
        lambda s: product(
            root(quotient(PI, c)), Pow(E, quotient(Pow(s, TWO), tidy(product(Int(4), c))))
        ),
        Strip(),
    )


# -- reading a function ---------------------------------------------------------------------------
def read(w: Work, f: Expr) -> Read | None:
    """The row for ``f``"""
    for way in (
        _exponential,
        _wave,
        _named,
        _from_exponentials,
        _hyperbolic,
        _logarithm,
        _log_quotient,
        _part,
        _binomial_power,
        _gauss,
    ):
        found = way(w, f)
        if found is not None:
            return found
    return None


def _scaled(w: Work, row: Row, u: Expr, c: Expr = ONE) -> Read | None:
    """``c h(u)`` for ``u = ax^p`` with ``a > 0``"""
    found = monomial(u, w.x)
    if found is None or found[1] == ZERO:
        return None
    a, p = found
    if not w.is_positive(a):
        return None
    if rational_value(p) is None and w.side(p) == 0 and not w.is_positive(p):
        return None
    return Read(row, c, a, p)


def exponent_of_e(f: Expr) -> Expr | None:
    """``u`` for ``e^u``; ``x\\ln 2`` for ``2^x``"""
    if isinstance(f, Apply) and f.fn == "exp":
        return f.args[0]
    if isinstance(f, Frac) and f.num == ONE:
        u = exponent_of_e(f.den)
        return None if u is None else minus(u)
    if isinstance(f, Pow):
        if f.base == E:
            return f.exp
        if rational_value(f.base) not in (None, 1) or isinstance(f.base, Sym):
            return tidy(product(f.exp, ln(f.base)))
    return None


def _exponential(w: Work, f: Expr) -> Read | None:
    u = exponent_of_e(f)
    if u is None or not depends(u, w.x):
        return None
    found = monomial(u, w.x)
    if found is None or w.side(found[0]) > 0:
        return None
    return _scaled(w, ROWS["exp"], minus(u))


def _wave(w: Work, f: Expr) -> Read | None:
    if not (isinstance(f, Apply) and f.fn in ("sin", "cos")):
        return None
    u, c = f.args[0], ONE
    found = monomial(u, w.x)
    if found is None:
        return None
    if w.side(found[0]) < 0:
        u, c = minus(u), minus(ONE) if f.fn == "sin" else ONE
    return _scaled(w, ROWS["sine" if f.fn == "sin" else "cosine"], u, c)


def _named(w: Work, f: Expr) -> Read | None:
    if not isinstance(f, Apply):
        return None
    if f.fn in ("arctan", "arccot", "erfc", "erf"):
        return _scaled(w, ROWS[f.fn], f.args[0])
    if f.fn == "besselj":
        n = f.args[0]
        if not n.free_of(w.x) or not (n == ZERO or w.is_positive(n)):
            return None
        return _scaled(w, bessel_row(n), f.args[1])
    if f.fn == "expint" and f.args[0] == ONE:
        return _scaled(w, ROWS["exp-integral"], f.args[1])
    if f.fn == "Ei":
        return _scaled(w, ROWS["exp-integral-negative"], minus(f.args[0]))
    return None


def _from_exponentials(w: Work, f: Expr) -> Read | None:
    """``\\frac{1}{e^u \\pm 1}``, ``\\frac{e^{-u}}{1 \\pm e^{-u}}``"""
    if not (isinstance(f, Frac) and isinstance(f.den, Add) and len(f.den.terms) == 2):
        return None
    free = [t for t in f.den.terms if not depends(t, w.x)]
    rest = [t for t in f.den.terms if depends(t, w.x)]
    if len(free) != 1 or len(rest) != 1:
        return None
    wave, sign = (rest[0].arg, -1) if isinstance(rest[0], Neg) else (rest[0], 1)
    u = exponent_of_e(wave)
    c = rational_value(free[0])
    if u is None or c not in (1, -1):
        return None
    if f.num == ONE and sign > 0:
        return _scaled(w, ROWS["fermi" if c == 1 else "bose"], u)
    if f.num == ONE and c == 1:  # \\frac{1}{1 - e^{u}}
        return _scaled(w, ROWS["bose"], u, minus(ONE))
    top = exponent_of_e(f.num)
    if top is not None and c == 1 and neat(less(top, u)) == ZERO:
        return _scaled(w, ROWS["fermi" if sign > 0 else "bose"], minus(u))
    return None


def _hyperbolic(w: Work, f: Expr) -> Read | None:
    base, n = f, 1
    if isinstance(f, Frac) and f.num == ONE:
        base, n = f.den, -1
    k = 1
    if isinstance(base, Pow) and base.exp == TWO:
        base, k = base.base, 2
    if not isinstance(base, Apply):
        return None
    name = {("sinh", -1): "csch", ("cosh", -1): "sech"}.get((base.fn, n), base.fn if n == 1 else "")
    row = {("csch", 1): "csch", ("csch", 2): "csch-squared", ("sech", 2): "sech-squared"}
    if (name, k) not in row:
        return None
    return _scaled(w, ROWS[row[name, k]], base.args[0])


def _logarithm(w: Work, f: Expr) -> Read | None:
    if not (isinstance(f, Apply) and f.fn == "ln"):
        return None
    inside = f.args[0]
    is_size = isinstance(inside, Apply) and inside.fn == "abs"
    u = inside.args[0] if isinstance(inside, Apply) and is_size else inside
    if isinstance(u, Add) and len(u.terms) == 2 and not is_size:
        free = [t for t in u.terms if t == ONE]
        rest = [t for t in u.terms if t != ONE]
        if len(free) == 1:
            wave, sign = (rest[0].arg, -1) if isinstance(rest[0], Neg) else (rest[0], 1)
            inner = exponent_of_e(wave)
            if inner is not None and monomial(inner, w.x) is not None and depends(inner, w.x):
                return _scaled(w, ROWS["log-fermi" if sign > 0 else "log-bose"], minus(inner))
    if is_size and isinstance(u, Frac):
        return _two_poles(w, u)
    found = binomial(u, w.x)
    if found is None:
        return None
    b, c, p = found
    if is_size and b == minus(ONE):
        b, c = ONE, tidy(minus(c))
    if b != ONE:
        return None
    if w.side(c) < 0 and is_size:
        return _scaled(w, ROWS["log-pole"], product(minus(c), power(w.x, p)))
    if w.side(c) < 0:
        return None
    return _scaled(w, ROWS["log"], product(c, power(w.x, p)))


def _two_poles(w: Work, u: Frac) -> Read | None:
    """``\\ln\\left|\\frac{1+cx^p}{1-cx^p}\\right|``"""
    top, below = binomial(u.num, w.x), binomial(u.den, w.x)
    if top is None or below is None or top[2] != below[2] or w.side(top[2]) <= 0:
        return None
    a, b = (neat(quotient(c, front)) for front, c, _ in (top, below))
    if not w.same(top[0], below[0]) and not w.same(top[0], minus(below[0])):
        return None
    if not w.same(a, minus(b)) or w.side(a) == 0:
        return None
    up = w.side(a) > 0
    size = a if up else b
    return _scaled(
        w, ROWS["log-poles"], product(size, power(w.x, top[2])), ONE if up else minus(ONE)
    )


def _log_quotient(w: Work, f: Expr) -> Read | None:
    """``\\frac{\\ln x}{x^p - 1}``"""
    if not (isinstance(f, Frac) and isinstance(f.num, Apply) and f.num == ln(w.x)):
        return None
    found = binomial(f.den, w.x)
    if found is None or ({found[0], found[1]} != {ONE, minus(ONE)} and found[:2] != (Int(-1), ONE)):
        return None
    b, _, p = found
    c = quotient(ONE, p)
    return _scaled(w, ROWS["log-quotient"], power(w.x, p), minus(c) if b == ONE else c)


def _powered(f: Expr, x: Sym) -> tuple[Expr, Expr] | None:
    """``g`` and ``n`` for ``g^n``: ``1 + x`` and ``-\\frac12`` for ``\\frac{1}{\\sqrt{1+x}}``"""
    if isinstance(f, Frac) and f.num == ONE:
        inner = _powered(f.den, x)
        return None if inner is None else (inner[0], neat(minus(inner[1])))
    if isinstance(f, Pow) and f.exp.free_of(x):
        inner = _powered(f.base, x)
        return None if inner is None else (inner[0], neat(product(inner[1], f.exp)))
    if isinstance(f, Root) and f.index.free_of(x):
        inner = _powered(f.radicand, x)
        return None if inner is None else (inner[0], neat(quotient(inner[1], f.index)))
    return (f, ONE) if isinstance(f, Add) else None


def _binomial_power(w: Work, f: Expr) -> Read | None:
    """``\\frac{1}{(b + cx^p)^r}``"""
    found = _powered(f, w.x)
    if found is None:
        return None
    base, n = found
    parts = binomial(base, w.x)
    if parts is None:
        return None
    b, c, p = parts
    r = neat(minus(n))
    if r == ONE and w.side(b) * w.side(c) < 0:
        ratio = neat(minus(quotient(c, b)))
        w.principal = _root_of(ratio, p)
        return _scaled(w, ROWS["pole"], product(ratio, power(w.x, p)), neat(quotient(ONE, b)))
    if w.side(b) < 0:
        if rational_value(r) is None or rational_value(r) != int(rational_value(r) or 0):
            return None
        even = int(rational_value(r) or 0) % 2 == 0
        b, c = neat(minus(b)), neat(minus(c))
        front = ONE if even else minus(ONE)
    else:
        front = ONE
    if not (w.is_positive(b) and w.is_positive(c)) or not w.is_positive(r):
        return None
    row = ROWS["reflection"] if r == ONE else beta_row(r)
    front = neat(product(front, power(b, minus(r))))
    return _scaled(w, row, product(neat(quotient(c, b)), power(w.x, p)), front)


def _root_of(ratio: Expr, p: Expr) -> Expr:
    """``x`` with ``\\text{ratio} \\cdot x^p = 1``"""
    inside = neat(quotient(ONE, ratio))
    return inside if p == ONE else neat(power(inside, neat(quotient(ONE, p))))


def _part(w: Work, f: Expr) -> Read | None:
    """``(b - cx^p)^{\\beta-1}u(d - ex^p)`` with one place at which both begin"""
    jumps = [x for x, under in factors(f) if not under and isinstance(x, Apply) and x.fn == "step"]
    others = [(x, under) for x, under in factors(f) if x not in jumps]
    if len(jumps) != 1 or len(others) != 1:
        return None
    whole = others[0][0] if not others[0][1] else Frac(ONE, others[0][0])
    found = _powered(whole, w.x)
    ends = binomial(jumps[0].args[0], w.x)
    if found is None or ends is None:
        return None
    base = binomial(found[0], w.x)
    if base is None:
        return None
    b, c, p = base
    if base[2] != ends[2]:  # u(1 - x) = u(1 - x^2)
        place = step_place(w, jumps[0])
        if place is None or w.side(p) <= 0:
            return None
        height = neat(power(place[0], p))
        ends = (height, minus(ONE), p) if place[1] else (minus(height), ONE, p)
    before = w.side(ends[1]) < 0
    if before != (w.side(c) < 0):
        return None
    beta = neat(total(found[1], ONE))
    if before:
        a, front = neat(minus(quotient(c, b))), b
        same = w.same(a, neat(minus(quotient(ends[1], ends[0]))))
        row = part_row(beta)
    else:
        a, front = neat(minus(quotient(c, b))), minus(b)
        same = w.same(a, neat(minus(quotient(ends[1], ends[0]))))
        row = part_after_row(beta)
    if not same or not w.is_positive(a) or not w.is_positive(beta):
        return None
    c0 = neat(power(front, less(beta, ONE)))
    return _scaled(w, row, product(a, power(w.x, p)), c0)


def _gauss(w: Work, f: Expr) -> Read | None:
    u = exponent_of_e(f)
    if u is None:
        return None
    c = neat(minus(quotient(u, Pow(ln(w.x), TWO))))
    if depends(c, w.x) or not w.is_positive(c):
        return None
    return Read(gauss_row(c), ONE, ONE, ONE)


def step_place(w: Work, jump: Apply) -> tuple[Expr, bool] | None:
    """``x_0`` and whether the step function is 1 before it: ``u(2 - x)``"""
    found = binomial(jump.args[0], w.x)
    if found is None:
        return None
    b, c, p = found
    if w.side(b) == 0 and not w.is_positive(b) and not w.is_positive(minus(b)):
        return None
    if w.side(b) * w.side(c) >= 0:
        return None
    place = neat(minus(quotient(b, c)))
    n = rational_value(p)
    if n is None:
        return None
    if n != 1:
        place = neat(power(place, neat(quotient(ONE, p))))
    return place, (w.side(c) < 0) == (n > 0)


__all__ = [
    "HALF",
    "ROWS",
    "Read",
    "Row",
    "angle",
    "beta_row",
    "cosine",
    "exponent",
    "exponent_of_e",
    "gauss_row",
    "part_after_row",
    "part_row",
    "read",
    "sine",
    "step_place",
    "zeta",
]
