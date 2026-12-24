r"""The series that every calculus course knows, in powers of ``u``:
``\sin u = \sum_{n=0}^{\infty} \frac{(-1)^n u^{2n+1}}{(2n+1)!}``.

:func:`unit_of` recognises a function whose argument is ``b t^k``;
:func:`standard` gives its series. The other functions are first written with
these (:mod:`incal.solvers.taylor.rewrite`).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import factorial
from typing import Final, Literal

from incal.algebra import poly
from incal.algebra.simplify import tidy
from incal.ir.build import add, mul, num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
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
from incal.ir.normal import rational_value
from incal.solvers.integral.common import FN_POWER
from incal.solvers.taylor.general import ONE, General, N, Part, Power

type Where = Literal["all", "open", "high", "low", "closed"]
"""Where a series in ``u`` holds: everywhere, for ``|u| < 1``, ``-1 < u \\le
1``, ``-1 \\le u < 1`` or ``|u| \\le 1``."""

E: Final = Const(ConstKind.E)
MAX_ORDER: Final = 8
"""The largest ``p`` for ``\\frac{1}{(1-u)^p}`` with the coefficients written
as products; above it is the binomial series of ``(1-u)^{-p}``."""
_ZERO: Final = Fraction(0)
_Q1: Final = Fraction(1)
U: Final = Sym("u")


@dataclass(frozen=True, slots=True)
class Unit:
    """A function with a known series: ``name`` of ``u = b t^k``, where ``alpha``
    is the exponent of ``(1+u)^{\\alpha}``."""

    name: str
    b: Expr
    k: int
    alpha: Fraction | None = None


@dataclass(frozen=True, slots=True)
class Standard:
    """``\\sum_{n \\ge first} a_n u^{step \\cdot n + start}``."""

    a: General
    step: int
    start: int
    first: int
    where: Where

    def series(self, u: Expr) -> Expr:
        part = Part((self.a,), self.step, self.start, self.first)
        return part.series(u)


def _fact(a: int, b: int, e: int = -1) -> tuple[tuple[int, int, int], ...]:
    return ((a, b, e),)


_SQRT_PI: Final = Root(Const(ConstKind.PI), Int(2))
_ERF: Final = Frac(ONE, _SQRT_PI)

_TABLE: Final[dict[str, Standard]] = {
    "geometric": Standard(General(), 1, 0, 0, "open"),
    "exponential": Standard(General(factorials=_fact(1, 0)), 1, 0, 0, "all"),
    "sine": Standard(General(sign=1, factorials=_fact(2, 1)), 2, 1, 0, "all"),
    "cosine": Standard(General(sign=1, factorials=_fact(2, 0)), 2, 0, 0, "all"),
    "sinh": Standard(General(factorials=_fact(2, 1)), 2, 1, 0, "all"),
    "cosh": Standard(General(factorials=_fact(2, 0)), 2, 0, 0, "all"),
    "logarithm-plus": Standard(General(q=-_Q1, sign=1, below=((1, 0),)), 1, 0, 1, "high"),
    "logarithm-minus": Standard(General(q=-_Q1, below=((1, 0),)), 1, 0, 1, "low"),
    "arctangent": Standard(General(sign=1, below=((2, 1),)), 2, 1, 0, "closed"),
    "artanh": Standard(General(below=((2, 1),)), 2, 1, 0, "open"),
    "arcsine": Standard(
        General(
            powers=(Power(Int(2), -2, 0),),
            below=((2, 1),),
            factorials=((2, 0, 1), (1, 0, -2)),
        ),
        2,
        1,
        0,
        "closed",
    ),
    "arsinh": Standard(
        General(
            sign=1,
            powers=(Power(Int(2), -2, 0),),
            below=((2, 1),),
            factorials=((2, 0, 1), (1, 0, -2)),
        ),
        2,
        1,
        0,
        "closed",
    ),
    "reciprocal-root": Standard(
        General(sign=1, powers=(Power(Int(2), -2, 0),), factorials=((2, 0, 1), (1, 0, -2))),
        1,
        0,
        0,
        "high",
    ),
    "erf": Standard(
        General(q=Fraction(2), front=_ERF, sign=1, below=((2, 1),), factorials=_fact(1, 0)),
        2,
        1,
        0,
        "all",
    ),
    "erfi": Standard(
        General(q=Fraction(2), front=_ERF, below=((2, 1),), factorials=_fact(1, 0)), 2, 1, 0, "all"
    ),
    "sine-integral": Standard(
        General(sign=1, below=((2, 1),), factorials=_fact(2, 1)), 2, 1, 0, "all"
    ),
    "sinh-integral": Standard(General(below=((2, 1),), factorials=_fact(2, 1)), 2, 1, 0, "all"),
}

_NAMES: Final = {
    "exp": "exponential",
    "sin": "sine",
    "cos": "cosine",
    "sinh": "sinh",
    "cosh": "cosh",
    "arctan": "arctangent",
    "artanh": "artanh",
    "arcsin": "arcsine",
    "arsinh": "arsinh",
    "erf": "erf",
    "erfi": "erfi",
    "Si": "sine-integral",
    "Shi": "sinh-integral",
}
KNOWN: Final = frozenset(_NAMES)


def standard(unit: Unit) -> Standard:
    """The series of the function in ``u``."""
    alpha = unit.alpha
    if unit.name == "power":
        assert alpha is not None
        p = int(-alpha)
        top: poly.Poly = (Fraction(1, factorial(p - 1)),)
        for i in range(1, p):
            top = poly.mul(top, (Fraction(i), _Q1))
        return Standard(General(top=top).cancelled(), 1, 0, 0, "open")
    if unit.name == "binomial":
        assert alpha is not None
        if alpha == Fraction(-1, 2):  # \binom{-1/2}{n} = \frac{(-1)^n (2n)!}{4^n (n!)^2}
            return _TABLE["reciprocal-root"]
        where: Where = "closed" if alpha > 0 else "high" if alpha > -1 else "open"
        return Standard(General(binomials=((alpha, 0),)), 1, 0, 0, where)
    return _TABLE[unit.name]


def function(unit: Unit, u: Expr) -> Expr:
    """The function at ``u``: ``\\frac{1}{1-u}``."""
    minus = Neg(u)
    if unit.name == "geometric":
        return Frac(ONE, add(ONE, minus))
    if unit.name == "power":
        assert unit.alpha is not None
        return Frac(ONE, Pow(add(ONE, minus), num(-unit.alpha)))
    if unit.name == "binomial":
        assert unit.alpha is not None
        half = Fraction(1, 2)
        root = Root(add(ONE, u), Int(2))
        if abs(unit.alpha) == half:
            return root if unit.alpha > 0 else Frac(ONE, root)
        return Pow(add(ONE, u), num(unit.alpha))
    if unit.name == "exponential":
        return Pow(E, u)
    if unit.name.startswith("logarithm"):
        return Apply("ln", (add(ONE, u if unit.name.endswith("plus") else minus),))
    return Apply(_FUNCTIONS[unit.name], (u,))


_FUNCTIONS: Final = {v: k for k, v in _NAMES.items()}


# -- reading -------------------------------------------------------------------------------------
def flat(e: Expr, k: Fraction = _Q1) -> list[tuple[Expr, Expr]]:
    """``e^k`` as a product of powers."""
    if isinstance(e, Neg):
        inner = flat(e.arg, k)
        return [(Int(-1), num(k)), *inner] if k.denominator == 1 else [(e, num(k))]
    if isinstance(e, Mul) and k.denominator == 1:
        return [f for x in e.factors for f in flat(x, k)]
    if isinstance(e, Frac) and k.denominator == 1:
        return [*flat(e.num, k), *flat(e.den, -k)]
    if isinstance(e, Root):
        index = rational_value(e.index)
        if index is not None and index.denominator == 1 and index > 0:
            return _rooted(e.radicand, k / index)
    if isinstance(e, Pow):
        if e.base == E:
            return [(E, e.exp if k == 1 else tidy(mul(num(k), e.exp)))]
        r = rational_value(e.exp)
        if r is not None and k.denominator != 1:
            return _rooted(e, k)
        if r is not None:
            return flat(e.base, r * k)
        if k == 1:
            return [(e.base, e.exp)]
        return [(e.base, tidy(mul(num(k), e.exp)))]
    if isinstance(e, Apply) and e.fn == "exp":
        return flat(Pow(E, e.args[0]), k)
    return [(e, num(k))]


def _rooted(e: Expr, k: Fraction) -> list[tuple[Expr, Expr]]:
    """``e^k`` for a fraction ``k``: ``\\sqrt{(1+t)^3} = (1+t)^{3/2}``, but
    ``\\sqrt{t^2}`` is not ``t``."""
    if k.denominator == 1:
        return flat(e, k)
    if isinstance(e, Pow) and e.base != E:
        r = rational_value(e.exp)
        if r is not None and (r.numerator % 2 or not e.base.free_symbols()):
            return flat(e.base, r * k)
        return [(e, num(k))]
    return flat(e, k)


def product(factors: list[tuple[Expr, Expr]]) -> Expr:
    """Powers multiplied, those with a negative exponent below."""
    above, below = [], []
    for base, exp in factors:
        r = rational_value(exp)
        if r is not None and r < 0:
            below.append(_raised(base, -r))
        elif base == ONE or r == 0:
            continue
        else:
            above.append(_raised(base, r) if r is not None else Pow(base, exp))
    signs = sum(1 for f in above + below if f == Int(-1))
    above = [f for f in above if f != Int(-1)]
    below = [f for f in below if f != Int(-1)]
    top = mul(*above) if above else ONE
    whole = Frac(top, mul(*below)) if below else top
    return Neg(whole) if signs % 2 else whole


def _raised(base: Expr, r: Fraction) -> Expr:
    if r == 1:
        return base
    if r == Fraction(1, 2):
        return Root(base, Int(2))
    if isinstance(base, Apply) and base.is_known:
        return Pow(base, num(r), FN_POWER)
    return Pow(base, num(r))


def ascending(p: poly.Poly, t: Expr, *, sorted_: bool = False) -> Expr:
    """``1 - 3t + t^2``; a positive term comes first (``t - 1``) unless the
    order of the powers matters (``-1 + t``)."""
    terms: list[Expr] = []
    for i, c in enumerate(p):
        if not c:
            continue
        power = ONE if not i else t if i == 1 else Pow(t, Int(i))
        size = abs(c)
        top = (
            power
            if size.numerator == 1
            else mul(Int(size.numerator), power)
            if i
            else (Int(size.numerator))
        )
        body = top if size.denominator == 1 else Frac(top, Int(size.denominator))
        terms.append(Neg(body) if c < 0 else body)
    if not sorted_ and len(terms) > 1 and isinstance(terms[0], Neg):
        place = next((i for i, s in enumerate(terms) if not isinstance(s, Neg)), 0)
        terms.insert(0, terms.pop(place))
    return add(*terms) if terms else Int(0)


def monomial(e: Expr, t: Sym) -> tuple[Expr, int] | None:
    """``(b, k)`` with ``e = b t^k`` and ``k \\ge 1``."""
    k = 0
    rest: list[tuple[Expr, Expr]] = []
    for base, exp in flat(e):
        if base == t:
            r = rational_value(exp)
            if r is None or r.denominator != 1:
                return None
            k += int(r)
        elif base.free_of(t) and exp.free_of(t):
            rest.append((base, exp))
        elif isinstance(base, Add) and rational_value(exp) == 1:
            inner = line_of(base, t)
            if inner is None or inner[0] != Int(0):
                return None
            rest.append((inner[1], ONE))
            k += inner[2]
        else:
            return None
    return (tidy(product(rest)) if rest else ONE, k) if k >= 1 else None


def line_of(e: Expr, t: Sym) -> tuple[Expr, Expr, int] | None:
    """``(c, b, k)`` with ``e = c + b t^k`` and ``k \\ge 1``."""
    fixed: list[Expr] = []
    moving: dict[int, list[Expr]] = {}
    for term in terms_of(e):
        if term.free_of(t):
            fixed.append(term)
            continue
        found = monomial(term, t)
        if found is None:
            return None
        moving.setdefault(found[1], []).append(found[0])
    kept = [(k, tidy(add(*bs)) if len(bs) > 1 else bs[0]) for k, bs in moving.items()]
    kept = [(k, b) for k, b in kept if rational_value(b) != 0]
    if len(kept) != 1:
        return None
    k, b = kept[0]
    return (tidy(add(*fixed)) if fixed else Int(0)), b, k


def terms_of(e: Expr) -> list[Expr]:
    """The terms of a sum."""
    if isinstance(e, Add):
        return [s for x in e.terms for s in terms_of(x)]
    if isinstance(e, Neg) and isinstance(e.arg, (Add, Neg)):
        return [x.arg if isinstance(x, Neg) else Neg(x) for x in terms_of(e.arg)]
    return [e]


def unit_of(base: Expr, exp: Expr, t: Sym) -> Unit | None:
    """The known function ``base^exp``, when its argument has the form that the
    table needs."""
    if base == E:
        found = _argument(exp, t)
        return None if found is None else Unit("exponential", *found)
    r = rational_value(exp)
    if isinstance(base, Apply) and len(base.args) == 1 and r == 1:
        if base.fn == "ln":
            line = line_of(base.args[0], t)
            if line is None or line[0] != ONE:
                return None
            b, k = line[1:]
            if is_negative(b):
                return Unit("logarithm-minus", minus(b), k)
            return Unit("logarithm-plus", b, k)
        if base.fn in _NAMES:
            found = _argument(base.args[0], t)
            return None if found is None else Unit(_NAMES[base.fn], *found)
        return None
    if isinstance(base, Add) and r is not None:
        line = line_of(base, t)
        if line is None or line[0] != ONE or r == 0 or (r > 0 and r.denominator == 1):
            return None
        b, k = line[1:]
        if r.denominator != 1 or r < -MAX_ORDER:
            return Unit("binomial", b, k, r)
        return Unit("geometric" if r == -1 else "power", minus(b), k, r)
    return None


def _argument(e: Expr, t: Sym) -> tuple[Expr, int] | None:
    """``b t^k`` with ``b`` other than 0."""
    found = monomial(e, t)
    return None if found is None or rational_value(found[0]) == 0 else found


def is_negative(e: Expr) -> bool:
    """A minus sign stands in front."""
    q = rational_value(e)
    if q is not None:
        return q < 0
    return isinstance(e, Neg)


def minus(e: Expr) -> Expr:
    q = rational_value(e)
    if q is not None:
        return num(-q)
    return e.arg if isinstance(e, Neg) else tidy(Neg(e))


def raw_series(unit: Unit, u: Expr) -> Expr:
    """The series of the unit with ``u`` put in."""
    found = standard(unit).series(u)
    assert any(isinstance(n, Sum) for _, n in found.walk())
    return found


__all__ = [
    "KNOWN",
    "N",
    "Standard",
    "Unit",
    "Where",
    "ascending",
    "flat",
    "function",
    "line_of",
    "monomial",
    "product",
    "raw_series",
    "standard",
    "terms_of",
    "unit_of",
]
