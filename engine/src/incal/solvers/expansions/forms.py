r"""The function written with parts whose expansions are known.

Each rule is one step with its identities: ``x^x = e^{x\ln x}``, ``|x| = -x``
for ``x < 0``, ``\tanh x = \frac{1 - e^{-2x}}{1 + e^{-2x}}`` for a large ``x``,
``\arctan x = \frac{\pi}{2} - \arctan\frac{1}{x}``, and ``\arcsin u =
\frac{\pi}{2} - 2\arcsin\sqrt{\frac{1-u}{2}}`` near ``u = 1``. Which one is
used depends on where the argument goes, which the verifier's expansions tell.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from fractions import Fraction
from math import factorial, isqrt
from typing import Final

from incal.algebra import poly
from incal.algebra.factorials import cancel_factorials
from incal.algebra.simplify import CANCEL, tidy
from incal.algebra.terms import normalize
from incal.ir.build import add, mul, num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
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
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.expansions.change import all_factors
from incal.solvers.integral.common import poly_expr
from incal.solvers.limit.series import QUOTIENTS
from incal.solvers.sums.common import Chain
from incal.solvers.taylor.series import collected
from incal.verify.constants import ONE as ONE_NUM
from incal.verify.constants import ZERO, Num, of
from incal.verify.expansions import Side, asked
from incal.verify.growth import Series, constant, direction
from incal.verify.polynomial import read_polynomial

_ONE: Final = Int(1)
_TWO: Final = Int(2)
_E: Final = Const(ConstKind.E)
_HALF_PI: Final = Frac(Const(ConstKind.PI), _TWO)
_BARE: Final = Meta(hints=("bare",))


@dataclass
class Look:
    """Where the parts of a function go as ``x`` comes close to the point."""

    side: Side
    found: dict[Expr, Series] = field(default_factory=dict)

    def of(self, e: Expr) -> Series:
        if e not in self.found:
            self.found[e] = asked(self.side, lambda reader: _known(reader.of(e)))
        return self.found[e]

    def grows(self, e: Expr) -> int:
        """1 or -1 for an ``e`` that tends to ``\\pm\\infty``, else 0."""
        s = self.of(e)
        return s.sign() if s.terms and direction(s.terms[0][1]) > 0 else 0

    def tends_to(self, e: Expr, c: Num) -> bool:
        """``e \\to c``, and is not ``c`` all the time."""
        s = self.of(e)
        if s.terms and direction(s.terms[0][1]) > 0:
            return False
        middle = next((d for d, m in s.terms if direction(m) == 0), ZERO)
        return middle == c and s != constant(c)


def _known(s: Series) -> Series:
    """An expansion whose first term is known."""
    if not s.is_zero:
        s.sign()
    return s


type Rule = Callable[[Expr, Look], Expr | None]


def shortened(chain: Chain, x: Sym, side: Side) -> None:
    """The rules for polynomials, which have to be used before ``\\pi + t`` is
    put in for ``x``."""
    rewritten(chain, x, side, ("one_fraction", "reduce", "square", "absolute"))


def rewritten(chain: Chain, x: Sym, side: Side, only: tuple[str, ...] = ()) -> None:
    """The steps to a form whose parts have known expansions."""
    look = Look(side)
    for name, rule in _RULES:
        if only and name not in only:
            continue
        seen: dict[Expr, Expr] = {}
        before = chain.current
        after = _everywhere(before, x, look, rule, seen)
        if not seen:
            continue
        items = tuple(Eq(a, b) for a, b in seen.items())
        listed = items[0] if len(items) == 1 else Tuple(items, _BARE)
        params = {"identity": listed, "x": x, "side": side.condition}
        key = f"series-{name.replace('_', '-')}"
        signs = absolute_values(before) if name == "absolute" and not side.infinite else []
        if signs and not any(look.tends_to(u, ZERO) for u in signs):
            key = "series-absolute-around"
        chain.go(after, f"series.{name}", key, params)


def _everywhere(e: Expr, x: Sym, look: Look, rule: Rule, seen: dict[Expr, Expr]) -> Expr:
    """``rule`` used on every part, the inner ones first."""
    if e.free_of(x):
        return e
    kids = e.children()
    new = tuple(_everywhere(c, x, look, rule, seen) for c in kids)
    out = e if new == kids else _joined(e, new)
    after = rule(out, look)
    if after is None or after == out:
        return out
    seen[out] = after
    return after


def _joined(e: Expr, kids: tuple[Expr, ...]) -> Expr:
    """No sum in a sum and no product in a product."""
    if isinstance(e, Add):
        return add(*(t for k in kids for t in (k.terms if isinstance(k, Add) else (k,))))
    if isinstance(e, Mul):
        return mul(*(f for k in kids for f in (k.factors if isinstance(k, Mul) else (k,))))
    return e.rebuild(kids)


# -- the rules -------------------------------------------------------------------------------------
def _binomials(e: Expr, look: Look) -> Expr | None:
    """``\\binom{2n}{n} = \\frac{(2n)!}{n!\\,n!}`` and ``\\binom{n}{2} =
    \\frac{n(n-1)}{2}``."""
    if not (isinstance(e, Apply) and e.fn == "binomial"):
        return None
    a, b = e.args
    rest = _neat(add(a, Neg(b)), look)
    low = next((q for q in map(rational_value, (b, rest)) if q is not None), None)
    if low is None:
        below = [Apply("factorial", (b,)), Apply("factorial", (rest,))]
        under = Pow(below[0], _TWO) if below[0] == below[1] else mul(*below)
        return Frac(Apply("factorial", (a,)), under)
    if low.denominator != 1 or not 0 <= low <= _LONGEST:
        return None
    k = int(low)
    if k == 0:
        return _ONE
    top = mul(*(_neat(add(a, num(-i)), look) if i else a for i in range(k)))
    return top if k == 1 else Frac(top, Int(factorial(k)))


def _reduce(e: Expr, look: Look) -> Expr | None:
    """``\\frac{x^2-1}{x-1} = x + 1``."""
    if not isinstance(e, Frac):
        return None
    if e.num == e.den:
        return _ONE
    p, q = (read_polynomial(s, look.side.x) for s in (e.num, e.den))
    if p is None or q is None or poly.degree(poly.gcd(p, q)) < 1:
        return None
    return normalize(e, CANCEL)


def _one_fraction(e: Expr, look: Look) -> Expr | None:
    """``\\frac{\\frac{a}{b}}{\\frac{c}{d}} = \\frac{ad}{bc}``."""
    del look
    if not isinstance(e, Frac):
        return None
    inside = [*_factors(e.num), *_factors(e.den)]
    if not any(isinstance(f, Frac) and rational_value(f) is None for f in inside):
        return None
    parts = [(f, up) for f, up in all_factors(e) if f != _ONE]
    above, below = ([f for f, up in parts if up is side] for side in (True, False))
    return Frac(mul(*above), mul(*below)) if below else mul(*above)


def _cancel(e: Expr, look: Look) -> Expr | None:
    """``\\frac{\\Gamma(x+1)}{\\Gamma(x)} = x`` and ``\\frac{(n+1)!}{n!} = n +
    1``."""
    if not isinstance(e, (Mul, Frac)):
        return None
    gammas = [n for _, n in e.walk() if isinstance(n, Apply) and n.fn == "Gamma"]
    known: dict[Expr, Expr] = {
        g: Apply("factorial", (_neat(add(g.args[0], Neg(_ONE)), look),)) for g in gammas
    }
    back: dict[Expr, Expr] = {}
    for g, made in known.items():
        back.setdefault(made, g)
    before = substitute(e, known)
    after = cancel_factorials(before)
    return None if after == before else substitute(after, back)


_LONGEST: Final = 6
"""The factors of a binomial coefficient that are written out."""


def _base_e(e: Expr, look: Look) -> Expr | None:
    """``x^x = e^{x\\ln x}`` and ``2^x = e^{x \\ln 2}``; ``\\log_2 u =
    \\frac{\\ln u}{\\ln 2}``, ``\\sqrt[x]{u} = e^{\\frac{\\ln u}{x}}``."""
    if isinstance(e, Apply) and e.fn == "log":
        return Frac(Apply("ln", (e.args[1],)), Apply("ln", (e.args[0],)))
    if isinstance(e, Root) and not e.index.free_of(look.side.x):
        return Pow(_E, Frac(Apply("ln", (e.radicand,)), e.index))
    if not isinstance(e, Pow) or e.exp.free_of(look.side.x) or e.base == _E:
        return None
    s = look.of(e)
    if s.rest is None and len(s.terms) == 1:
        return None  # 2^x is a term of its own
    log, k = Apply("ln", (e.base,)), e.exp
    if isinstance(k, Frac):
        top = log if k.num == _ONE else mul(*_factors(k.num), log)
        return Pow(_E, Frac(top, k.den))
    return Pow(_E, mul(*_factors(k), log))


def _square(e: Expr, look: Look) -> Expr | None:
    """``\\sqrt{x^2-2x+1} = \\sqrt{(x-1)^2}``."""
    if not isinstance(e, Root) or e.index != _TWO or not isinstance(e.radicand, Add):
        return None
    p = read_polynomial(e.radicand, look.side.x)
    q = None if p is None else _polynomial_root(p)
    return None if q is None else Root(Pow(poly_expr(q, look.side.x), _TWO), _TWO)


def _polynomial_root(p: poly.Poly) -> poly.Poly | None:
    """``q`` with ``q^2 = p``."""
    half, odd = divmod(poly.degree(p), 2)
    top = p[-1] if p else Fraction(0)
    size = Fraction(isqrt(abs(top.numerator)), isqrt(top.denominator))
    if odd or not half or size * size != top:
        return None
    q = [Fraction(0)] * half + [size]
    for k in range(half - 1, -1, -1):  # the coefficient of x^{half + k}
        known = sum((q[i] * q[half + k - i] for i in range(k + 1, half)), Fraction(0))
        q[k] = (p[half + k] - known) / (2 * size)
    found = poly.trim(q)
    return found if poly.mul(found, found) == p else None


def _absolute(e: Expr, look: Look) -> Expr | None:
    """``|u| = u`` or ``-u``, and ``\\sqrt{u^2}`` the same."""
    u = _in_absolute(e)
    if u is None:
        return None
    return _neat(Neg(u), look) if look.of(u).sign() < 0 else u


def _in_absolute(e: Expr) -> Expr | None:
    if isinstance(e, Apply) and e.fn == "abs":
        return e.args[0]
    if isinstance(e, Root) and e.index == _TWO:
        inside = e.radicand
        if isinstance(inside, Pow) and inside.exp == _TWO:
            return inside.base
    return None


def absolute_values(e: Expr) -> list[Expr]:
    """The ``u`` of every ``|u|`` and ``\\sqrt{u^2}``."""
    found = (_in_absolute(n) for _, n in e.walk())
    return list(dict.fromkeys(u for u in found if u is not None))


def _other_names(e: Expr, look: Look) -> Expr | None:
    """``\\operatorname{arcsec} u = \\arccos\\frac{1}{u}``, and for a large ``u``
    or one close to 0 ``\\operatorname{arccot} u`` with the arctangent."""
    if not isinstance(e, Apply):
        return None
    u = e.args[0]
    if e.fn in ("arcsec", "arccsc"):
        return Apply("arccos" if e.fn == "arcsec" else "arcsin", (_over(u),))
    if e.fn != "arccot":
        return None
    if look.tends_to(u, ZERO):
        half = _HALF_PI if look.of(u).sign() > 0 else Neg(_HALF_PI)
        return add(half, Neg(Apply("arctan", (u,))))
    return Apply("arctan", (_over(u),))


def _large(e: Expr, look: Look) -> Expr | None:
    """Functions of an argument that grows without bound."""
    if not isinstance(e, Apply) or len(e.args) != 1 or e.fn not in _FAR:
        return None
    u = e.args[0]
    way = look.grows(u)
    return _FAR[e.fn](u, way) if way else None


def _hyperbolic_far(fn: str) -> Callable[[Expr, int], Expr]:
    def made(u: Expr, way: int) -> Expr:
        up, down = Pow(_E, u), Pow(_E, tidy(Neg(u)))
        if fn in ("sinh", "cosh"):
            return Frac(add(up, down if fn == "cosh" else Neg(down)), _TWO)
        small = Pow(_E, tidy(mul(Int(-2), u) if way > 0 else mul(_TWO, u)))
        plus, minus = add(_ONE, small), add(_ONE, Neg(small))
        top = {"tanh": minus, "coth": plus}.get(fn, mul(_TWO, down if way > 0 else up))
        out = Frac(top, plus if fn in ("tanh", "sech") else minus)
        return out if way > 0 or fn == "sech" else Neg(out)

    return made


def _arctangent_far(u: Expr, way: int) -> Expr:
    return add(_HALF_PI if way > 0 else Neg(_HALF_PI), Neg(Apply("arctan", (_over(u),))))


def _arsinh_far(u: Expr, way: int) -> Expr:
    if way < 0:
        return Neg(_arsinh_far(tidy(Neg(u)), 1))
    return Apply("ln", (_with_root(u, _ONE),))


def _arcosh_far(u: Expr, way: int) -> Expr:
    del way
    return Apply("ln", (_with_root(u, Neg(_ONE)),))


def _with_root(u: Expr, c: Expr) -> Expr:
    """``u + \\sqrt{u^2 + c}``."""
    root = Root(add(tidy(Pow(u, _TWO)), c), _TWO)
    return add(*(u.terms if isinstance(u, Add) else (u,)), root)


_FAR: Final[dict[str, Callable[[Expr, int], Expr]]] = {
    **{fn: _hyperbolic_far(fn) for fn in ("sinh", "cosh", "tanh", "coth", "sech", "csch")},
    "arctan": _arctangent_far,
    "arsinh": _arsinh_far,
    "arcosh": _arcosh_far,
}


def _near_one(e: Expr, look: Look) -> Expr | None:
    """``\\arcsin u`` and ``\\arccos u`` near ``u = \\pm 1``,
    ``\\operatorname{arcosh} u`` near 1, ``\\operatorname{artanh} u`` near
    ``\\pm 1``."""
    if not isinstance(e, Apply) or e.fn not in ("arcsin", "arccos", "arcosh", "artanh"):
        return None
    u = e.args[0]
    if e.fn == "artanh":
        if not (look.tends_to(u, ONE_NUM) or look.tends_to(u, of(-1))):
            return None
        plus, minus = _neat(add(_ONE, u), look), _neat(add(_ONE, Neg(u)), look)
        logs = add(Apply("ln", (plus,)), Neg(Apply("ln", (minus,))))
        return Frac(logs, _TWO)
    if e.fn == "arcosh":
        if not look.tends_to(u, ONE_NUM):
            return None
        root = Root(_half(add(u, Neg(_ONE)), look), _TWO)
        return mul(_TWO, Apply("arsinh", (root,)))
    if look.tends_to(u, ONE_NUM):
        twice = _twice_arcsine(add(_ONE, Neg(u)), look)
        return twice if e.fn == "arccos" else add(_HALF_PI, Neg(twice))
    if look.tends_to(u, of(-1)):
        twice = _twice_arcsine(add(_ONE, u), look)
        if e.fn == "arccos":
            return add(Const(ConstKind.PI), Neg(twice))
        return add(twice, Neg(_HALF_PI))
    return None


def _twice_arcsine(gap: Expr, look: Look) -> Expr:
    """``2\\arcsin\\sqrt{\\frac{v}{2}}``."""
    return mul(_TWO, Apply("arcsin", (Root(_half(gap, look), _TWO),)))


def _half(e: Expr, look: Look) -> Expr:
    return tidy(Frac(_neat(e, look), _TWO))


def _neat(e: Expr, look: Look) -> Expr:
    """Polynomials sorted by their powers: ``x`` for ``1 - (1 - x)``."""
    return collected(tidy(e), look.side.x)


def _quotients(e: Expr, look: Look) -> Expr | None:
    """``\\cot u = \\frac{\\cos u}{\\sin u}``; the tangent of a small argument
    has a known expansion."""
    if not isinstance(e, Apply) or e.fn not in QUOTIENTS:
        return None
    u = e.args[0]
    if e.fn in ("tan", "tanh") and look.tends_to(u, ZERO):
        return None
    top, below = QUOTIENTS[e.fn]
    return Frac(_ONE if top is None else Apply(top, (u,)), Apply(below, (u,)))


def _no_fraction(e: Expr, look: Look) -> Expr | None:
    """``\\frac{1}{e^u} = e^{-u}``."""
    if not isinstance(e, Frac):
        return None
    powers = [f for f in _factors(e.den) if _is_exponential(f, look.side.x)]
    if not powers:
        return None
    below = [f for f in _factors(e.den) if f not in powers]
    above = [Pow(_E, tidy(Neg(f.exp))) for f in powers if isinstance(f, Pow)]
    front = [] if e.num == _ONE else _factors(e.num)
    top = mul(*front, *above)
    return Frac(top, mul(*below)) if below else top


def _is_exponential(e: Expr, x: Sym) -> bool:
    return isinstance(e, Pow) and e.base == _E and not e.exp.free_of(x)


def _over(u: Expr) -> Expr:
    """``\\frac{1}{u}``."""
    if isinstance(u, Frac):
        return u.den if u.num == _ONE else Frac(u.den, u.num)
    if isinstance(u, Neg):
        return Neg(_over(u.arg))
    q = rational_value(u)
    return Frac(_ONE, u) if q is None else num(1 / q)


def _factors(e: Expr) -> list[Expr]:
    return list(e.factors) if isinstance(e, Mul) else [e]


_RULES: Final[tuple[tuple[str, Rule], ...]] = (
    ("one_fraction", _one_fraction),
    ("reduce", _reduce),
    ("binomial", _binomials),
    ("cancel", _cancel),
    ("base_e", _base_e),
    ("square", _square),
    ("absolute", _absolute),
    ("reduce", _reduce),
    ("other_names", _other_names),
    ("large", _large),
    ("near_one", _near_one),
    ("quotients", _quotients),
    ("no_fraction", _no_fraction),
)


__all__ = ["Look", "absolute_values", "rewritten", "shortened"]
