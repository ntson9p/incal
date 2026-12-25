r"""Sums of ``x^k e^{ax}\cos bx`` and ``x^k e^{ax}\sin bx`` with letters in their numbers,
for the solutions of linear equations (P5.11).

The derivative of ``e^{ax}(P\cos bx + Q\sin bx)`` is ``e^{ax}((P' + aP + bQ)\cos bx + (Q' + aQ
- bP)\sin bx)``, so these functions never leave their kind: the reason why the right side of
an equation with constant coefficients tells the form of a solution.

For Cauchy-Euler equations the same holds in ``t = \ln|x|``: ``e^{at} = |x|^a``. A
:class:`World` knows how the functions of ``t`` are written."""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Final

from incal.algebra.terms import expand
from incal.ir.build import num, power
from incal.ir.nodes import (
    Add,
    Apply,
    Expr,
    Frac,
    Int,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.solvers.integral.common import constant_coefficients
from incal.solvers.odes.common import (
    ONE,
    ZERO,
    E,
    evaluated,
    minus,
    neat,
    product,
    quotient,
    same,
    shortest,
    total,
)
from incal.verify.evaluate import mp_value

HALF: Final = Fraction(1, 2)
MAX_POWER: Final = 8

type Form = dict[Sym | None, Expr]
"""``2A + 3B + 1`` as the numbers in front of the unknown letters; None stands for 1."""
type Line = tuple[Form, ...]
"""A polynomial in ``t`` whose coefficients are forms, the constant one first."""


# -- numbers ---------------------------------------------------------------------------------------
def times(a: Expr, b: Expr) -> Expr:
    p, q = rational_value(a), rational_value(b)
    if p is not None and q is not None:
        return num(p * q)
    if p == 1 or q == 1:
        return b if p == 1 else a
    return worked(product(a, b))


def plus(a: Expr, b: Expr) -> Expr:
    p, q = rational_value(a), rational_value(b)
    if p is not None and q is not None:
        return num(p + q)
    if p == 0 or q == 0:
        return b if p == 0 else a
    found = worked(total(a, b))
    return ZERO if found != ZERO and same(found, ZERO) else found


def worked(e: Expr) -> Expr:
    """A number, or an expression in the letters of the equation, in a short form."""
    e = evaluated(e)
    return shortest(neat(e), neat(expand(e)))


def same_number(a: Expr, b: Expr) -> bool:
    p, q = rational_value(a), rational_value(b)
    return p == q if p is not None and q is not None else same(a, b)


# -- linear forms and polynomials ------------------------------------------------------------------
def scaled(f: Form, c: Expr) -> Form:
    return _kept({s: times(c, v) for s, v in f.items()})


def added(f: Form, g: Form) -> Form:
    keys = dict.fromkeys((*f, *g))
    return _kept({s: plus(f.get(s, ZERO), g.get(s, ZERO)) for s in keys})


def _kept(f: Form) -> Form:
    return {s: v for s, v in f.items() if v != ZERO}


def form_expr(f: Form) -> Expr:
    """``2A + 3B``, letters first."""
    letters = [times_letter(v, s) for s, v in f.items() if s is not None]
    return total(*letters, f.get(None, ZERO))


def times_letter(c: Expr, s: Sym) -> Expr:
    """``\\frac{A}{2}``, not ``\\frac{1}{2}A``"""
    if isinstance(c, Neg):
        return minus(times_letter(c.arg, s))
    if isinstance(c, Frac):
        return quotient(product(c.num, s), c.den)
    return product(c, s)


def line_sum(p: Line, q: Line) -> Line:
    size = max(len(p), len(q))
    both = [added(p[i] if i < len(p) else {}, q[i] if i < len(q) else {}) for i in range(size)]
    return trimmed(both)


def trimmed(p: Iterable[Form]) -> Line:
    out = list(p)
    while out and not out[-1]:
        out.pop()
    return tuple(out)


def line_times(p: Line, c: Expr) -> Line:
    return trimmed(scaled(f, c) for f in p)


def line_product(p: Line, q: Line) -> Line:
    """One of the two has no unknown letters."""
    if any(set(f) - {None} for f in q):
        p, q = q, p
    out: list[Form] = [{} for _ in range(len(p) + len(q) - 1)] if p and q else []
    for i, f in enumerate(p):
        for j, g in enumerate(q):
            out[i + j] = added(out[i + j], scaled(f, g.get(None, ZERO)))
    return trimmed(out)


def line_rate(p: Line) -> Line:
    return trimmed(scaled(f, num(k)) for k, f in enumerate(p) if k)


# -- one kind of function --------------------------------------------------------------------------
@dataclass(frozen=True)
class Wave:
    """``e^{at}(P\\cos bt + Q\\sin bt)``; for ``b = 0`` there is no ``Q``."""

    a: Expr
    b: Expr
    cos: Line
    sin: Line = ()

    @property
    def degree(self) -> int:
        return max(len(self.cos), len(self.sin)) - 1

    def is_like(self, a: Expr, b: Expr) -> bool:
        return same_number(self.a, a) and same_number(self.b, b)

    def rate(self) -> Wave:
        """The derivative for ``t``."""
        cos = line_sum(line_rate(self.cos), line_times(self.cos, self.a))
        sin = line_sum(line_rate(self.sin), line_times(self.sin, self.a))
        if self.b != ZERO:
            cos = line_sum(cos, line_times(self.sin, self.b))
            sin = line_sum(sin, line_times(self.cos, minus(self.b)))
        return replace(self, cos=cos, sin=sin)

    def times(self, c: Expr) -> Wave:
        return replace(self, cos=line_times(self.cos, c), sin=line_times(self.sin, c))

    def with_values(self, values: Mapping[Sym, Expr]) -> Wave:
        def put(p: Line) -> Line:
            return trimmed(_valued(f, values) for f in p)

        return replace(self, cos=put(self.cos), sin=put(self.sin))


def _valued(f: Form, values: Mapping[Sym, Expr]) -> Form:
    out: Form = {None: f.get(None, ZERO)}
    for s, c in f.items():
        if s is not None:
            out = added(out, {None: times(c, values[s])} if s in values else {s: c})
    return _kept(out)


type Waves = tuple[Wave, ...]


def together(waves: Iterable[Wave]) -> Waves:
    """The parts of the same kind added."""
    out: list[Wave] = []
    for w in waves:
        for i, u in enumerate(out):
            if u.is_like(w.a, w.b):
                out[i] = replace(u, cos=line_sum(u.cos, w.cos), sin=line_sum(u.sin, w.sin))
                break
        else:
            out.append(w)
    return tuple(w for w in out if w.cos or w.sin)


def multiplied(p: Waves, q: Waves) -> Waves:
    return together(w for u in p for v in q for w in _product(u, v))


def _product(u: Wave, v: Wave) -> list[Wave]:
    """With ``\\cos b\\cos d = \\frac{1}{2}(\\cos(b - d) + \\cos(b + d))`` and the like."""
    a = plus(u.a, v.a)
    if ZERO in (u.b, v.b):
        if v.b != ZERO:
            u, v = v, u
        return [Wave(a, u.b, line_product(u.cos, v.cos), line_product(u.sin, v.cos))]
    half = num(HALF)
    cc, ss = (line_times(line_product(*pair), half) for pair in ((u.cos, v.cos), (u.sin, v.sin)))
    sc, cs = (line_times(line_product(*pair), half) for pair in ((u.sin, v.cos), (u.cos, v.sin)))
    up = Wave(a, plus(u.b, v.b), line_sum(cc, line_times(ss, num(-1))), line_sum(sc, cs))
    down = Wave(a, plus(u.b, minus(v.b)), line_sum(cc, ss), line_sum(sc, line_times(cs, num(-1))))
    return [upright(down), up]


def upright(w: Wave) -> Wave:
    """With a positive ``b``: ``\\cos(-bt) = \\cos bt`` and ``\\sin(-bt) = -\\sin bt``."""
    if w.b == ZERO:
        return replace(w, sin=())
    if is_negative(w.b):
        return replace(w, b=worked(minus(w.b)), sin=line_times(w.sin, num(-1)))
    return w


def is_negative(e: Expr) -> bool:
    """Negative as it is written; letters count as positive numbers."""
    if not e.free_symbols():
        v = mp_value(e, {})
        return v is not None and bool(v < 0)
    if isinstance(e, Neg):
        return not is_negative(e.arg)
    if isinstance(e, Add):
        return is_negative(e.terms[0])
    if isinstance(e, Mul):
        return sum(is_negative(f) for f in e.factors) % 2 == 1
    return isinstance(e, Frac) and is_negative(e.num) != is_negative(e.den)


# -- how the functions are written -----------------------------------------------------------------
@dataclass(frozen=True)
class World:
    """``t = x`` for constant coefficients, ``t = \\ln|u|`` for Cauchy-Euler equations with
    ``u = x`` or ``u = x - c``."""

    x: Sym
    u: Expr | None = None
    positive: bool = False
    """The equation has values only for ``u > 0``."""
    slope: Expr = ONE
    """``a`` for ``u = ax + b``"""
    bars: bool = False
    """``|u|^{\\frac{1}{2}}`` is read too. A sign can get lost with it, as in ``u\\sqrt{|u|}``: only
    for a reader that compares the two."""

    @property
    def moved(self) -> bool:
        """The powers are those of ``2x + 1``, not of ``x``."""
        return self.u is not None and self.u != self.x

    @property
    def size(self) -> Expr:
        """``|u|``"""
        assert self.u is not None
        return self.u if self.positive else Apply("abs", (self.u,))

    @property
    def t(self) -> Expr:
        return self.x if self.u is None else Apply("ln", (self.size,))

    def exponential(self, a: Expr) -> Expr:
        """``e^{ax}``, or ``|u|^a``"""
        if a == ZERO:
            return ONE
        if self.u is None:
            return exponential_of(a, self.x)
        q = rational_value(a)
        if q is None:
            return Pow(self.size, a)
        base = self.u if q.denominator == 1 else self.size
        size = _root_or_power(base, abs(q))
        return size if q > 0 else Frac(ONE, size)

    def angle(self, b: Expr) -> Expr:
        return neat(product(b, self.t))

    def of_power(self, k: int) -> Expr:
        return ONE if not k else self.t if k == 1 else Pow(self.t, Int(k))

    def polynomial(self, p: Line, *, rising: bool = False) -> Expr:
        """``Ax^2 + Bx + D``, or with the lowest power first."""
        terms = []
        for k, f in enumerate(p) if rising else reversed(list(enumerate(p))):
            if f:
                terms.append(in_front(form_expr(f), self.of_power(k)))
        if len(terms) == 2 and isinstance(terms[0], Neg) and not isinstance(terms[1], Neg):
            terms.reverse()  # 1 - x, not -x + 1
        return total(*terms)

    def written(self, w: Wave, *, rising: bool = False, raised: int = 0) -> Expr:
        """``x^s e^{ax}(P\\cos bx + Q\\sin bx)`` with ``s = raised`` in front."""
        parts = []
        lowest = min((k for p in (w.cos, w.sin) for k, f in enumerate(p) if f), default=0)
        raised = min(raised, lowest)
        for fn, p in (("cos", w.cos), ("sin", w.sin)):
            if p:
                back = ONE if w.b == ZERO else Apply(fn, (self.angle(w.b),))
                f = self.polynomial(p[raised:], rising=rising)
                if isinstance(f, Add) and all(isinstance(t, Neg) for t in f.terms):
                    f = f if w.a == w.b == ZERO else Neg(minus(f))  # -(t + 1)\sin t
                parts.append(in_front(f, back))
        if len(parts) == 2 and isinstance(parts[0], Neg) and not isinstance(parts[1], Neg):
            parts.reverse()  # \sin x - \cos x
        inner = total(*parts)
        front, e = self.of_power(raised), self.exponential(w.a)
        if len(parts) > 1:  # e^{ax} stands before the brackets
            return in_front(front, in_front(e, inner))
        if front != ONE:
            alone = isinstance(inner, Sym) or (isinstance(inner, Mul) and w.b != ZERO)
            inner = in_front(inner, front) if alone else in_front(front, inner)
        return _with_exponential(inner, e, has_wave=w.b != ZERO)


def exponential_of(a: Expr, x: Sym) -> Expr:
    """``e^{ax}``; ``2^x`` for ``a = \\ln 2``"""
    if isinstance(a, Apply) and a.fn == "ln" and isinstance(a.args[0], Int):
        return Pow(a.args[0], x)
    return Pow(E, neat(product(a, x)))


def _root_or_power(base: Expr, q: Fraction) -> Expr:
    if q == HALF:
        return Root(base, Int(2))
    return base if q == 1 else power(base, num(q))


def _with_exponential(inner: Expr, e: Expr, *, has_wave: bool) -> Expr:
    """``xe^{x}\\cos x``: the exponential stands before the sine, after a polynomial."""
    if e == ONE:
        return inner
    if has_wave:
        if isinstance(inner, Neg):
            return minus(_with_exponential(inner.arg, e, has_wave=True))
        if isinstance(inner, Frac):
            return quotient(_with_exponential(inner.num, e, has_wave=True), inner.den)
        if isinstance(inner, Mul):
            return in_front(product(*inner.factors[:-1]), in_front(e, inner.factors[-1]))
        return in_front(e, inner)
    return in_front(inner, e)


def in_front(front: Expr, back: Expr) -> Expr:
    """``front \\cdot back`` with a fraction on one line: ``\\frac{C_1}{x^2}``,
    ``\\frac{3\\cos x}{2}``."""
    if ONE in {front, back}:
        return back if front == ONE else front
    if ZERO in {front, back}:
        return ZERO
    if isinstance(front, Neg):
        return minus(in_front(front.arg, back))
    if isinstance(back, Neg):
        return minus(in_front(front, back.arg))
    if isinstance(front, Frac) and isinstance(back, Frac):
        return quotient(in_front(front.num, back.num), product(front.den, back.den))
    if isinstance(front, Frac):
        return quotient(in_front(front.num, back), front.den)
    if isinstance(back, Frac):
        return quotient(in_front(front, back.num), back.den)
    return product(front, back)


# -- reading ---------------------------------------------------------------------------------------
def read(e: Expr, world: World) -> Waves | None:
    """``e`` as a sum of these functions; ``None`` for anything else."""
    x = world.x
    if e.free_of(x):
        return () if e == ZERO else (Wave(ZERO, ZERO, ({None: e},)),)
    if e == x or (world.u is not None and e == world.u):
        return _first_power(e, world)
    if world.moved and (line := _line(e, x)) is not None:
        return _of_line(line, world)
    if isinstance(e, Neg):
        inner = read(e.arg, world)
        return None if inner is None else tuple(w.times(num(-1)) for w in inner)
    if isinstance(e, (Add, Mul)):
        found = [read(c, world) for c in e.children()]
        parts = [p for p in found if p is not None]
        if len(parts) < len(found):
            return None
        if isinstance(e, Add):
            return together(w for p in parts for w in p)
        out = parts[0]
        for p in parts[1:]:
            out = multiplied(out, p)
        return out
    if isinstance(e, Frac):
        above, below = read(e.num, world), _inverse(read(e.den, world))
        return None if above is None or below is None else multiplied(above, below)
    if isinstance(e, Root):
        q = rational_value(e.index)
        return None if q is None else _raised(e.radicand, 1 / q, world)
    if isinstance(e, Pow):
        q = rational_value(e.exp)
        if q is not None:
            return _raised(e.base, q, world)
        if e.base.free_of(x) and world.u is None:
            line = _line(e.exp, x)
            if line is None:
                return None
            front, rise = (1, line[1]) if e.base == E else (0, Apply("ln", (e.base,)))
            a = rise if front else times(line[1], rise)
            start = ONE if line[0] == ZERO else worked(Pow(e.base, line[0]))
            return (Wave(worked(a), ZERO, ({None: start},)),)
        if world.u is not None and e.base in (world.u, world.size) and e.exp.free_of(x):
            return (Wave(e.exp, ZERO, ({None: ONE},)),)
        return None
    return _of_function(e, world) if isinstance(e, Apply) else None


def _first_power(e: Expr, world: World) -> Waves | None:
    """``x`` itself."""
    if world.u is None:
        return (Wave(ZERO, ZERO, ({}, {None: ONE})),)
    if e != world.u:
        return _of_line((ZERO, ONE), world)
    return (Wave(ONE, ZERO, ({None: ONE},)),)


def _of_line(line: tuple[Expr, Expr], world: World) -> Waves | None:
    """``\\frac{u - 1}{2}`` for ``x``, when ``u = 2x + 1``"""
    assert world.u is not None
    own = _line(world.u, world.x)
    if own is None:
        return None
    front = worked(quotient(line[1], own[1]))
    rest = worked(expand(total(line[0], minus(product(front, own[0])))))
    first = Wave(ONE, ZERO, ({None: front},))
    return (first,) if rest == ZERO else (first, Wave(ZERO, ZERO, ({None: rest},)))


def _raised(base: Expr, q: Fraction, world: World) -> Waves | None:
    if world.bars and q.denominator != 1 and base == world.size:
        return (Wave(num(q), ZERO, ({None: ONE},)),)
    if q.denominator == 1:
        inner = read(base, world)
        if inner is not None and q < 0:
            inner = _inverse(inner)
        if inner is None or abs(q) > MAX_POWER * (1 if len(inner) > 1 else 10):
            return None
        out: Waves = (Wave(ZERO, ZERO, ({None: ONE},)),)
        for _ in range(abs(int(q))):
            out = multiplied(out, inner)
        return out
    inner = read(base, world)
    if inner is None or len(inner) != 1 or inner[0].b != ZERO or len(inner[0].cos) != 1:
        return None
    c = inner[0].cos[0].get(None, ZERO)
    if world.u is not None and not world.positive and base != world.size:
        return None
    start = ONE if c == ONE else worked(Pow(c, num(q)))
    return (Wave(times(num(q), inner[0].a), ZERO, ({None: start},)),)


def _inverse(p: Waves | None) -> Waves | None:
    """``\\frac{1}{ce^{ax}}``"""
    if p is None or len(p) != 1 or p[0].b != ZERO or len(p[0].cos) != 1:
        return None
    c = p[0].cos[0].get(None, ZERO)
    return (Wave(worked(minus(p[0].a)), ZERO, ({None: worked(quotient(ONE, c))},)),)


def _line(e: Expr, x: Sym) -> tuple[Expr, Expr] | None:
    """``(c, a)`` for ``ax + c``"""
    found = constant_coefficients(e, x)
    if found is None or len(found) != 2:
        return None
    return found[0], found[1]


def same_line(e: Expr, u: Expr, x: Sym) -> bool:
    """``1 + 2x`` and ``2x + 1``"""
    return e == u or ((own := _line(e, x)) is not None and own == _line(u, x))


def _of_function(e: Apply, world: World) -> Waves | None:
    inner = e.args[0]
    if world.u is not None and e.fn in {"ln", "abs"}:
        if world.moved and same_line(inner, world.u, world.x):
            e = Apply(e.fn, (world.u,))
        if e == world.t or e.args[0] == world.u:
            if e.fn == "ln":
                return (Wave(ZERO, ZERO, ({}, {None: ONE})),) if e == world.t else None
            return (Wave(ONE, ZERO, ({None: ONE},)),) if world.positive else None
        return None
    if e.fn not in {"sin", "cos", "sinh", "cosh"}:
        return None
    line = _line(inner, world.x) if world.u is None else _of_logarithm(inner, world)
    if line is None:
        return None
    c, b = line
    if e.fn in {"sinh", "cosh"}:
        sign = num(1 if e.fn == "cosh" else -1)
        half = num(HALF)
        up, down = (
            (half, half)
            if c == ZERO
            else (
                worked(product(half, Pow(E, c))),
                worked(product(half, Pow(E, minus(c)))),
            )
        )
        return (
            Wave(b, ZERO, ({None: up},)),
            Wave(worked(minus(b)), ZERO, ({None: times(sign, down)},)),
        )
    cos, sin = (
        (ONE, ZERO)
        if c == ZERO
        else (
            worked(Apply("cos", (c,))),
            worked(Apply("sin", (c,))),
        )
    )
    one, two = (cos, minus(sin)) if e.fn == "cos" else (sin, cos)
    return (upright(Wave(ZERO, b, trimmed([_kept({None: one})]), trimmed([_kept({None: two})]))),)


def _of_logarithm(e: Expr, world: World) -> tuple[Expr, Expr] | None:
    """``b`` for ``b\\ln|u|``"""
    inner = read(e, world)
    if inner is None or len(inner) != 1 or inner[0].a != ZERO or inner[0].b != ZERO:
        return None
    line = inner[0].cos
    if len(line) != 2:
        return None
    return line[0].get(None, ZERO), line[1][None]


def is_plain(e: Expr, x: Sym) -> bool:
    """A sum of ``x^k e^{ax}\\cos bx`` as it is written, without ``\\sin^2 x``, ``\\sin
    x\\cos x`` or ``\\sinh x``."""
    for _, n in e.walk():
        if isinstance(n, Apply) and n.fn in {"sinh", "cosh"} and not n.free_of(x):
            return False
        if isinstance(n, Pow) and _has_wave(n.base, x):
            return False
        if isinstance(n, Mul) and sum(_has_wave(f, x) for f in n.factors) > 1:
            return False
    return True


def _has_wave(e: Expr, x: Sym) -> bool:
    return any(
        isinstance(n, Apply) and n.fn in {"sin", "cos", "sinh", "cosh"} and not n.free_of(x)
        for _, n in e.walk()
    )


__all__ = [
    "Form",
    "Line",
    "Wave",
    "Waves",
    "World",
    "form_expr",
    "in_front",
    "is_negative",
    "is_plain",
    "plus",
    "read",
    "same_number",
    "times",
    "together",
    "trimmed",
    "worked",
]
