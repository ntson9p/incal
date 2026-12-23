r"""How textbooks write the values of sums with functions in them:
``\sin\frac{(2n+1)x}{2}`` for ``\sin(nx + \frac{x}{2})``,
``\cot\frac{x}{2^n}`` for ``\cot(x \cdot 2^{-n})``, ``(-1)^n a`` for
``-(-1)^{n+1} a``, and ``\sin\frac{\pi}{n}`` for ``\sin(2\pi +
\frac{\pi}{n})``."""

from __future__ import annotations

from fractions import Fraction
from math import floor
from typing import Final

from incal.algebra.closed_form import closed_form
from incal.algebra.simplify import tidy
from incal.algebra.terms import Options, Term, expand, read_sum, write_sum
from incal.ir.build import add, mul
from incal.ir.nodes import (
    COMBINATORIAL,
    Add,
    Apply,
    Const,
    ConstKind,
    Domain,
    Expr,
    Frac,
    Int,
    Mul,
    Neg,
    Pow,
    Sym,
)
from incal.ir.normal import canonical_key, rational_value
from incal.solvers.sums.forms import COMBINED, combined, is_long, positive_first

CIRCULAR: Final = frozenset({"sin", "cos", "tan", "cot", "sec", "csc"})
ANGLES: Final = CIRCULAR | {"sinh", "cosh", "tanh", "coth"}
EVEN: Final = frozenset({"cos", "sec", "cosh"})
_PI: Final = ((Const(ConstKind.PI), Fraction(1)),)
_MINUS_ONE: Final = Neg(Int(1))


def neat(e: Expr) -> Expr:
    """``e`` with its angles, powers and signs as they are usually written.
    The value stays the same."""
    kids = e.children()
    new = tuple(neat(c) for c in kids)
    if isinstance(e, Apply) and e.fn not in COMBINATORIAL:
        new = tuple(powers_below(c) for c in new)
        if e.fn in ANGLES:
            return _function(e, new[0])
    out = e if new == kids else e.rebuild(new)
    if isinstance(out, Mul):
        return _in_order(out.factors)
    if isinstance(out, Frac):
        out = _one_power(out) or out
        if isinstance(e, Frac) and isinstance(e.num, Add) and not isinstance(new[0], Add):
            out = tidy(out)  # \\frac{\\sin a + \\sin a}{2 \\sin b}
        if isinstance(out, Frac):
            out = _as_cotangent(out) or out
    if isinstance(out, Neg):
        out = _without_double_sign(out)
    if isinstance(out, Add):
        return _flat(out)
    if not has_angle(out):
        return out
    return _parts_apart(out) if isinstance(out, Frac) else out


def _function(e: Apply, angle: Expr) -> Expr:
    """``\\sin(-a) = -\\sin a``, ``\\cos(-a) = \\cos a`` and ``\\cos(\\pi + a) =
    -\\cos a``."""
    half = 0
    if e.fn in CIRCULAR:
        angle, half = _turned(angle)
    negative = half == 1 and e.fn not in ("tan", "cot")
    if is_negative(angle) or _is_minus(angle):
        angle = combined(expand(Neg(angle)))
        negative ^= e.fn not in EVEN
    out = Apply(e.fn, (_angle(angle),))
    return Neg(out) if negative else out


def _is_minus(e: Expr) -> bool:
    return isinstance(e, Neg) and not e.free_symbols()


def _as_cotangent(e: Frac) -> Expr | None:
    """``\\frac{n \\cos u}{2 \\sin u}`` as ``\\frac{n \\cot u}{2}``."""
    above, below = (list(p.factors) if isinstance(p, Mul) else [p] for p in (e.num, e.den))
    for i, a in enumerate(above):
        for j, b in enumerate(below):
            if not (isinstance(a, Apply) and isinstance(b, Apply) and a.args == b.args):
                continue
            name = {("cos", "sin"): "cot", ("sin", "cos"): "tan"}.get((a.fn, b.fn))
            if name is None:
                continue
            above[i] = Apply(name, a.args)
            del below[j]
            return Frac(mul(*above), mul(*below)) if below else mul(*above)
    return None


def _in_order(factors: tuple[Expr, ...]) -> Expr:
    """``(n-1) \\ln 2`` and ``\\binom{n}{m} x^{n-m}``: functions last, and
    binomial coefficients before powers with a letter in the exponent."""
    functions = [f for f in factors if _kind(f) == "function"]
    others = [f for f in factors if _kind(f) != "function"]
    first = next((i for i, f in enumerate(others) if _kind(f) == "power"), len(others))
    rows = [f for f in others[first:] if _kind(f) == "binomial"]
    after = [f for f in others[first:] if _kind(f) != "binomial"]
    return mul(*others[:first], *rows, *after, *functions)


def _kind(factor: Expr) -> str:
    base = factor.base if isinstance(factor, Pow) else factor
    if isinstance(base, Apply) and base.fn != "factorial":
        return "binomial" if base.fn == "binomial" else "function"
    if isinstance(factor, Pow) and factor.exp.free_symbols() and base != _MINUS_ONE:
        return "power"
    return ""


def _one_power(e: Frac) -> Expr | None:
    """``\\frac{4^n}{2}`` as ``2^{2n-1}``."""
    if not (isinstance(e.num, Pow) and isinstance(e.num.base, Int) and isinstance(e.den, Int)):
        return None
    above, below = (_prime_power(v) for v in (e.num.base.value, e.den.value))
    if above is None or below is None or above[0] != below[0]:
        return None
    exponent = add(mul(Int(above[1]), e.num.exp), Neg(Int(below[1])))
    return Pow(Int(above[0]), combined(expand(exponent)))


def _prime_power(v: int) -> tuple[int, int] | None:
    p = next((d for d in range(2, 100) if v % d == 0), None)
    if v < 2 or p is None:
        return None
    count = 0
    while v % p == 0:
        v, count = v // p, count + 1
    return (p, count) if v == 1 else None


def has_angle(e: Expr) -> bool:
    return any(isinstance(n, Apply) and n.fn in ANGLES for _, n in e.walk())


def _flat(e: Add) -> Expr:
    """``\\frac{n}{2} - (a - \\frac{1}{4})`` as ``\\frac{n}{2} + \\frac{1}{4} -
    a``."""
    terms: list[Expr] = []
    for t in e.terms:
        inner = t.arg if isinstance(t, Neg) else t
        if isinstance(inner, Add):
            terms += [_minus(u) for u in inner.terms] if isinstance(t, Neg) else inner.terms
        else:
            terms.append(t)
    if len(terms) == len(e.terms):
        if not has_angle(e):
            return add(*positive_first(sorted(terms, key=_rank))) if _has_binomial(e) else e
        return combined(e) if _repeats(terms) else add(*positive_first(terms))
    special = [t for t in terms if has_angle(t) or _has_binomial(t)]
    plain = combined(add(*(t for t in terms if t not in special), Int(0)))
    if is_long(plain):  # (x + 2999) 2^{3001} - (x - 2) stays
        return e
    more = [] if rational_value(plain) == 0 else plain.terms if isinstance(plain, Add) else [plain]
    in_order = [*more, *special] if has_angle(e) else [*special, *more]
    return add(*positive_first(in_order))


def _repeats(terms: list[Expr]) -> bool:
    """The same term twice, perhaps with opposite signs or other factors."""
    keys = [canonical_key(write_sum([Term(Fraction(1), t.factors)])) for t in _read(terms)]
    return len(set(keys)) < len(keys)


def _read(terms: list[Expr]) -> list[Term]:
    return [t for e in terms for t in read_sum(e, Options())]


def _rank(e: Expr) -> int:
    """``2^{2n-1} + \\binom{2n}{n} - n``."""
    if _has_binomial(e):
        return 1
    return 0 if any(isinstance(n, Pow) and n.exp.free_symbols() for _, n in e.walk()) else 2


def _has_binomial(e: Expr) -> bool:
    return any(isinstance(n, Apply) and n.fn == "binomial" for _, n in e.walk())


def _minus(e: Expr) -> Expr:
    return e.arg if isinstance(e, Neg) else Neg(e)


# -- angles -----------------------------------------------------------------------------------
def _angle(e: Expr) -> Expr:
    terms = read_sum(combined(expand(e)), Options())
    if not terms:
        return e
    if len(terms) > 1:
        return _factored(terms) or e
    return _powers_first(e, terms[0])


def _turned(e: Expr) -> tuple[Expr, int]:
    """``e`` without its half turns, and how many there were (0 for whole
    turns): ``\\frac{21\\pi}{20}`` is one half turn and ``\\frac{\\pi}{20}``."""
    terms = read_sum(combined(expand(e)), Options())
    kept = [t for t in terms if not _is_turn(t)]
    half = sum(int(t.coef) % 2 for t in terms if _is_turn(t))
    if len(kept) == 1 and kept[0].factors == _PI:  # between -1/2 and 1/2
        c = kept[0].coef
        away = floor(c + Fraction(1, 2))
        if away and (rest := c - away):
            kept, half = [Term(rest, _PI)], half + away
        elif away:
            return e, 0
    if not kept or (len(kept) == len(terms) and not half):
        return e, 0
    return write_sum(kept), half % 2


def _is_turn(t: Term) -> bool:
    """``\\pi`` times a whole number, or ``2\\pi m`` for a whole letter ``m``."""
    others = [f for f in t.factors if f != _PI[0]]
    return (
        len(others) == len(t.factors) - 1
        and t.coef.denominator == 1
        and (t.coef % 2 == 0 or not others)
        and all(isinstance(b, Sym) and b.domain is Domain.INTEGER and x == 1 for b, x in others)
    )


def _factored(terms: list[Term]) -> Expr | None:
    """``nx + \\frac{x}{2}`` as ``\\frac{(2n+1)x}{2}``."""
    common = [
        f
        for f in terms[0].factors
        if isinstance(f[1], Fraction)
        and not (isinstance(f[0], Sym) and f[0].domain is Domain.INTEGER)
        and all(f in t.factors for t in terms[1:])
    ]
    if not common:
        return None
    rest = write_sum([Term(t.coef, tuple(f for f in t.factors if f not in common)) for t in terms])
    if not all(s.domain is Domain.INTEGER for s in rest.free_symbols()):
        return None
    whole = closed_form(rest)
    front = whole.num if isinstance(whole, Frac) else whole
    factors = front.factors if isinstance(front, Mul) else (front,)
    if not any(isinstance(f, Add) for f in factors) or any(x != 1 for _, x in common):
        return None
    out = mul(*factors, *(b for b, _ in common))
    return Frac(out, whole.den) if isinstance(whole, Frac) else out


def _powers_first(e: Expr, t: Term) -> Expr:
    """``2^n x`` for ``x \\cdot 2^n``."""
    powers = [f for f in t.factors if isinstance(f[1], Expr) and rational_value(f[0]) is not None]
    if not powers or len(powers) == len(t.factors) or isinstance(e, Frac):
        return e
    others = write_sum([Term(t.coef, tuple(f for f in t.factors if f not in powers))])
    if isinstance(others, (Neg, Frac)):
        return e
    return mul(*(Pow(b, x) for b, x in powers if isinstance(x, Expr)), others)


# -- powers in the denominator ------------------------------------------------------------------
def powers_below(e: Expr) -> Expr:
    """``\\frac{4^{-n} (2n)!}{(n!)^2}`` as ``\\frac{(2n)!}{4^n (n!)^2}``."""
    terms = read_sum(e, Options())
    if len(terms) != 1:
        return e
    t = terms[0]
    down: list[tuple[Expr, Fraction | Expr]] = [
        (b, _opposite(x)) for b, x in t.factors if isinstance(x, Expr) and is_negative(x)
    ]
    if not down:
        return e
    down += [(b, -x) for b, x in t.factors if isinstance(x, Fraction) and x < 0]
    up = [
        (b, x) for b, x in t.factors if not (x < 0 if isinstance(x, Fraction) else is_negative(x))
    ]
    top = write_sum([Term(Fraction(t.coef.numerator), tuple(up))])
    return Frac(top, write_sum([Term(Fraction(t.coef.denominator), tuple(down))]))


def is_negative(e: Expr) -> bool:
    """``-n``, ``-2n - 1`` and ``1 - k``: no letter with a plus sign."""
    letters = [t for t in read_sum(e, COMBINED) if t.factors]
    return bool(letters) and all(t.coef < 0 for t in letters)


def _opposite(e: Expr) -> Expr:
    return combined(expand(Neg(e)))


# -- signs ------------------------------------------------------------------------------------
def _without_double_sign(e: Neg) -> Expr:
    """``-(-1)^{n+1} a`` as ``(-1)^n a``."""
    whole = e.arg
    top = whole.num if isinstance(whole, Frac) else whole
    factors = list(top.factors) if isinstance(top, Mul) else [top]
    for i, f in enumerate(factors):
        if not (isinstance(f, Pow) and f.base == _MINUS_ONE):
            continue
        fixed = sum((t.coef for t in read_sum(f.exp, COMBINED) if not t.factors), Fraction(0))
        if fixed.denominator != 1 or fixed % 2 == 0:
            continue
        factors[i] = Pow(_MINUS_ONE, combined(add(f.exp, Neg(Int(1)))))
        out = mul(*factors)
        return Frac(out, whole.den) if isinstance(whole, Frac) else out
    return e


# -- fractions of several terms -------------------------------------------------------------------
def _parts_apart(e: Frac) -> Expr:
    r"""``\frac{\tan((n+1)x) - \tan x - n \tan x}{\tan x}`` as
    ``\frac{\tan((n+1)x)}{\tan x} - n - 1``, and a fraction above the bar
    joined to the one below."""
    if not isinstance(e.num, Add) or not has_angle(e.den):
        return e
    parts = [(t, tidy(Frac(t, e.den))) for t in e.num.terms]
    whole = [q for _, q in parts if not has_angle(q)]
    nested = any(_is_fraction(t) for t, _ in parts)
    if not whole and not nested:
        return e
    if nested:
        return add(*positive_first([neat(q) for _, q in parts]))
    rest = add(*positive_first([t for t, q in parts if has_angle(q)]))
    ends = combined(add(*whole))
    more = ends.terms if isinstance(ends, Add) else (ends,)
    if rational_value(ends) == 0:
        return Frac(rest, e.den)
    return add(*positive_first([Frac(rest, e.den), *more]))


def _is_fraction(t: Expr) -> bool:
    inner = t.arg if isinstance(t, Neg) else t
    factors = inner.factors if isinstance(inner, Mul) else (inner,)
    return any(isinstance(f, Frac) and has_angle(f.den) for f in factors)


__all__ = ["has_angle", "is_negative", "neat", "powers_below"]
