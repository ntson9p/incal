r"""Shared parts of the solvers for Laplace transforms: steps, letters, short forms."""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from typing import Final

from incal.algebra.simplify import tidy
from incal.algebra.terms import expand
from incal.core.rules import Context
from incal.core.steps import Level, Param, Step
from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    Apply,
    At,
    Const,
    ConstKind,
    Derivative,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Meta,
    Mul,
    Ne,
    Neg,
    Pow,
    Root,
    Sym,
    Transform,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.sequences import CALL
from incal.ir.subst import free_letters, substitute
from incal.ir.transforms import step as unit_step
from incal.ir.transforms import style_of
from incal.solvers.analysis.common import fact
from incal.solvers.odes.common import (
    evaluated,
    factors_of,
    minus,
    neat,
    product,
    quotient,
    shortest,
    terms_of,
    total,
)
from incal.verify.positive import sign_where
from incal.verify.signs import number_sign
from incal.verify.transform_terms import Parts, Reader, Term, is_zero
from incal.verify.transforms import Answer

ZERO: Final[Expr] = Int(0)
ONE: Final[Expr] = Int(1)
E: Final = Const(ConstKind.E)
PI: Final = Const(ConstKind.PI)
INF: Final = Const(ConstKind.INF)

LAPLACE: Final = "laplace"
INVERSE: Final = "inverse_laplace"


class LaplaceError(Exception):
    """There is no answer, or none that is known: ``key`` is the message."""

    def __init__(self, key: str, params: Mapping[str, Param] | None = None) -> None:
        super().__init__(key)
        self.key = key
        self.params = dict(params or {})


@dataclass(frozen=True)
class Found:
    """A value with the steps to it."""

    start: Expr
    value: Expr
    steps: tuple[Step, ...]

    @property
    def is_one_step(self) -> bool:
        return len(self.steps) <= 1

    def then(self, after: Expr, step: Callable[[Expr, Expr], Step]) -> Found:
        """One more step."""
        if after == self.value:
            return self
        return Found(self.start, after, (*self.steps, step(self.value, after)))

    def faced(self, s: Sym) -> Found:
        """The same steps with sums in falling powers of ``s``."""
        steps = tuple(
            replace(x, before=facing(x.before, s), after=facing(x.after, s)) for x in self.steps
        )
        return Found(self.start, facing(self.value, s), steps)

    def inside(self, around: Callable[[Expr], Expr]) -> Found:
        """The same steps inside a larger expression."""
        steps = tuple(
            replace(x, before=around(x.before), after=around(x.after)) for x in self.steps
        )
        return Found(around(self.start), around(self.value), steps)


@dataclass
class Work:
    """One problem: its letters and what was found."""

    t: Sym
    s: Sym
    ctx: Context
    conditions: tuple[Expr, ...] = ()
    names: dict[str, str] = field(default_factory=dict)
    """``F``: ``f``. The transforms of functions without a formula."""
    known: dict[Expr, Answer] = field(default_factory=dict)
    """Values of transforms that are not sums of known terms."""
    used: set[str] = field(default_factory=set)
    """All names in the problem."""
    needs: list[Expr] = field(default_factory=list)
    """Conditions on letters that the solution needs."""
    style: tuple[str, ...] = ()
    """How the problem writes the unit step function: ``H(t - 2)``, ``u_2(t)``."""

    def note_letters(self, *parts: Expr) -> None:
        for p in parts:
            self.style = self.style or style_of(p)
            for _, n in p.walk():
                if isinstance(n, Sym):
                    self.used.add(n.name)
                elif isinstance(n, Apply) and not n.is_known:
                    self.used.add(n.fn)

    def rule_jump(self) -> Expr:
        """``u(t-a)`` in a rule, in the notation of the problem"""
        return unit_step(less(Sym("t"), Sym("a")), self.style)

    def new_letter(self, choices: str) -> Sym:
        """A letter that is not in use."""
        for name in choices.split():
            if name not in self.used:
                return Sym(name)
        raise LaplaceError("laplace-no-letter")

    def need_place(self, a: Expr) -> None:
        """A step or an impulse at a letter: ``a \\ge 0``."""
        if is_letter_free(a) or sign_where(a, self.conditions) > 0:
            return
        need = Ge(a, ZERO)
        if need not in (*self.needs, *self.conditions):
            self.needs.append(need)

    def is_positive(self, c: Expr) -> bool:
        """``c > 0``; letters without a condition get one: ``a > 0``."""
        if is_letter_free(c):
            found = number_sign(c)
            return found is not None and found[0] > 0
        known = (*self.conditions, *self.needs)
        if sign_where(c, known) > 0:
            return True
        letters = sorted(free_letters(c), key=lambda x: x.name)
        needs = [Gt(x, ZERO) for x in letters if sign_where(x, known) == 0]
        if sign_where(c, (*known, *needs)) <= 0:
            if isinstance(c, Frac):  # \frac{1}{a+b}
                before = list(self.needs)
                if self.is_positive(c.num) and self.is_positive(c.den):
                    return True
                self.needs[:] = before
            return False
        self.needs += needs
        return True

    def is_positive_now(self, c: Expr) -> bool:
        """``c > 0`` follows from the conditions; nothing is added to them."""
        return sign_where(c, (*self.conditions, *self.needs)) > 0

    def is_known_nonzero(self, c: Expr) -> bool:
        """``c \\ne 0`` follows from the conditions."""
        known = (*self.conditions, *self.needs)
        if sign_where(c, known) != 0:
            return True
        return any(isinstance(x, Ne) and x == Ne(c, ZERO) for x in known)

    def need_nonzero(self, c: Expr) -> None:
        """``c \\ne 0``; for a product or a quotient this is said about its factors."""
        if is_letter_free(c) or self.is_known_nonzero(c):
            return
        if isinstance(c, Neg):
            self.need_nonzero(c.arg)
        elif isinstance(c, Frac):
            self.need_nonzero(c.num)
        elif isinstance(c, Mul):
            for x in c.factors:
                self.need_nonzero(x)
        elif isinstance(c, Pow) and is_letter_free(c.exp):
            self.need_nonzero(c.base)
        else:
            self.needs.append(Ne(c, ZERO))

    def forward(self, f: Expr) -> Transform:
        return Transform(LAPLACE, f, self.t, self.s)

    def back(self, f: Expr) -> Transform:
        return Transform(INVERSE, f, self.s, self.t)

    def reader(self) -> Reader:
        return Reader(self.t, (*self.conditions, *self.needs))

    def transform_name(self, name: str) -> str:
        """``F`` for ``f``."""
        for big, small in self.names.items():
            if small == name:
                return big
        big = name.upper() if len(name) == 1 else name[:1].upper() + name[1:]
        for choice in (big, "F", "G", "H", "Q", "R"):
            if choice not in self.used and choice not in self.names:
                self.names[choice] = name
                self.used.add(choice)
                return choice
        raise LaplaceError("laplace-no-letter")

    def transform_of(self, name: str, at: Expr | None = None) -> Apply:
        """``F(s)``"""
        return Apply(
            self.transform_name(name), (self.s if at is None else at,), Meta(hints=(CALL,))
        )


# -- steps -----------------------------------------------------------------------------
def step(
    rule: str,
    before: Expr,
    after: Expr,
    params: Mapping[str, Param] | None = None,
    children: Iterable[Step] = (),
    *,
    level: Level = Level.MAJOR,
) -> Step:
    """The step ``laplace.<rule>`` with the message ``laplace-<rule>``."""
    return fact(
        f"laplace.{rule}",
        f"laplace-{rule}",
        before,
        after,
        params,
        children=tuple(children),
        level=level,
    )


def sub_steps(found: Found) -> tuple[Step, ...]:
    """The steps to a value that another step uses."""
    return found.steps


def listed(items: Sequence[Expr]) -> Expr:
    return items[0] if len(items) == 1 else Tuple(tuple(items), Meta(hints=("bare",)))


# -- short forms -----------------------------------------------------------------------
def less(a: Expr, b: Expr) -> Expr:
    """``a - b``, tidied: ``s + 2`` for ``b = -2``."""
    return tidy(total(a, minus(b)))


def square(e: Expr) -> Expr:
    """``4`` for 2, ``a^2``, ``5`` for ``\\sqrt 5``."""
    return tidy(Pow(e, Int(2)))


def power(base: Expr, n: Expr) -> Expr:
    q = rational_value(n)
    if q == 1:
        return base
    return ONE if q == 0 else Pow(base, n)


def exponential(rate: Expr, x: Expr) -> Expr:
    """``e^{-2t}``"""
    u = tidy(product(rate, x))
    return ONE if u == ZERO else Pow(E, u)


def root(e: Expr) -> Expr:
    return Root(e, Int(2))


def with_time(e: Expr, t: Sym) -> Expr:
    """``f'(0)`` with the letter ``t`` inside, and not another one"""
    put: dict[Expr, Expr] = {}
    for _, n in e.walk():
        if not (isinstance(n, At) and isinstance(n.expr, Derivative) and n.var != t):
            continue
        d, f = n.expr, n.expr.expr
        if d.var == n.var and isinstance(f, Apply) and f.args == (n.var,):
            inner = replace(d, expr=replace(f, args=(t,)), var=t)
            put[n] = replace(n, expr=inner, var=t)
    return substitute(e, put) if put else e


def depends(e: Expr, x: Sym) -> bool:
    return not e.free_of(x)


def rooted(e: Expr) -> Expr:
    """Square roots of products together: ``\\sqrt{\\frac{\\pi}{s}}`` for
    ``\\frac{\\sqrt\\pi}{\\sqrt s}``, ``\\frac{1}{\\sqrt s}`` for
    ``\\frac{1}{\\sqrt\\pi}\\sqrt{\\frac{\\pi}{s}}``."""
    children = e.children()
    if children:
        e = e.rebuild(tuple(rooted(c) for c in children))
    if not isinstance(e, (Mul, Frac)):
        return e
    top: list[Expr] = []
    low: list[Expr] = []
    out: list[Expr] = []
    below: list[Expr] = []
    count = 0
    for x, is_below in _all_factors(e):
        if isinstance(x, Root) and x.index == Int(2) and not isinstance(x.radicand, (Add, Neg)):
            count += 1
            (low if is_below else top).append(x.radicand)
        else:
            (below if is_below else out).append(x)
    if count < 2:
        return e
    inside = neat(quotient(product(*top), product(*low)))
    sign = sum(isinstance(x, Neg) for x in out) % 2
    out = [x.arg if isinstance(x, Neg) else x for x in out]
    above, inside_top = _squares_out(inside.num if isinstance(inside, Frac) else inside)
    under, inside_low = _squares_out(inside.den if isinstance(inside, Frac) else ONE)
    if above or under:
        out, below = [*above, *out], [*under, *below]
        inside = quotient(inside_top, inside_low)
    if isinstance(inside, Frac) and inside.num == ONE:
        below, inside = [*below, root(inside.den)], ONE
    whole = tidy(quotient(product(*(x for x in out if x != ONE)), product(*below)))
    if inside != ONE:
        top_part, below_part = (whole.num, whole.den) if isinstance(whole, Frac) else (whole, ONE)
        number = rational_value(top_part) is not None and top_part != ONE
        both = (top_part, root(inside)) if number else (root(inside), top_part)
        whole = quotient(product(*both), below_part)
    return minus(whole) if sign else whole


def _squares_out(e: Expr) -> tuple[list[Expr], Expr]:
    """``\\pi`` and ``t`` for ``\\pi^2 t`` under a root"""
    out: list[Expr] = []
    rest: list[Expr] = []
    for x in e.factors if isinstance(e, Mul) else (e,):
        if isinstance(x, Pow) and isinstance(x.base, Const) and isinstance(x.exp, Int):
            half, odd = divmod(x.exp.value, 2)
            if half:
                out.append(power(x.base, Int(half)))
                rest += [x.base] if odd else []
                continue
        rest.append(x)
    return out, product(*rest)


def gathered(e: Expr) -> Expr:
    """``\\sqrt{s}`` for ``\\sqrt{s - 1 + 1}``; ``(s-1)^2 + 1`` stays."""
    children = e.children()
    if children:
        e = e.rebuild(tuple(gathered(c) for c in children))
    if isinstance(e, Add) and any(isinstance(x, Add) for x in e.terms):
        flat = total(*(y for x in e.terms for y in terms_of(x)))
        if not any(isinstance(n, Add) and p for p, n in flat.walk()):
            return tidy(expand(flat))
    return e


def split_constant(f: Expr, x: Sym) -> tuple[Expr, Expr]:
    """``f = c g`` with ``c`` free of ``x``."""
    front: list[Expr] = []
    below: list[Expr] = []
    rest: list[Expr] = []
    rest_below: list[Expr] = []
    sign = False
    for e, is_below in _all_factors(f):
        inner = e
        while isinstance(inner, Neg):
            sign, inner = not sign, inner.arg
        if inner == ONE:
            continue
        if depends(inner, x):
            (rest_below if is_below else rest).append(inner)
        else:
            (below if is_below else front).append(inner)
    c = quotient(product(*front), product(*below))
    g = quotient(product(*rest), product(*rest_below))
    if below or len(front) > 1:
        c = tidy(c)
    return minus(c) if sign else c, g


def _is_product(e: Expr) -> bool:
    """A product of numbers, letters and powers without a minus."""
    if isinstance(e, Neg):
        return False
    return isinstance(e, (Mul, Frac)) and all(not isinstance(x, (Neg, Add)) for x in e.children())


def _all_factors(f: Expr) -> Iterable[tuple[Expr, bool]]:
    if isinstance(f, Neg):
        yield Neg(ONE), False
        yield from _all_factors(f.arg)
    elif isinstance(f, Mul):
        for x in f.factors:
            yield from _all_factors(x)
    elif isinstance(f, Frac):
        yield from _all_factors(f.num)
        for e, below in _all_factors(f.den):
            yield e, not below
    elif isinstance(f, Root) and f.index == Int(2) and _is_product(f.radicand):
        for e, below in _all_factors(f.radicand):  # \\sqrt{\\pi t} = \\sqrt{\\pi}\\sqrt{t}
            yield root(e), below
    else:
        yield f, False


def with_front(c: Expr, e: Expr) -> Expr:
    """``c e`` as it is written in a sum."""
    return product(c, e)


def combined(e: Expr) -> Expr:
    """One fraction where this is short."""
    return neat(e)


def moved_to(e: Expr, s: Sym, place: Expr) -> Expr:
    """``e`` at another place: ``F'(s-2)`` for ``F'(s)``"""
    slopes = {x for _, x in e.walk() if isinstance(x, Derivative) and x.var == s}
    put: dict[Expr, Expr] = {x: At(x, s, place) for x in slopes}  # looked up only
    return substitute(e, {**put, s: place})


def facing(e: Expr, s: Sym) -> Expr:
    """The highest power of ``s`` first: ``\\frac{s^2-a^2}{(s^2+a^2)^2}`` for
    ``-\\frac{a^2-s^2}{(a^2+s^2)^2}``."""
    children = e.children()
    if children:
        e = e.rebuild(tuple(facing(c, s) for c in children))
    if isinstance(e, Add) and not e.free_of(s):
        order = [_degree(x, s) for x in e.terms]
        if None not in order:
            ranked = sorted(range(len(order)), key=lambda i: (-(order[i] or 0), i))
            e = Add(tuple(e.terms[i] for i in ranked), e.meta)
    if isinstance(e, Neg) and isinstance(e.arg, Frac):
        inner = e.arg
        if isinstance(inner.num, Add) and _falls(inner.num):
            return Frac(_turned(inner.num), inner.den, inner.meta)
    return e


def _degree(e: Expr, s: Sym) -> Fraction | None:
    """The power of ``s`` in one term; ``None`` for a term that is not a power."""
    while isinstance(e, Neg):
        e = e.arg
    out = Fraction(0)
    for x in factors_of(e):
        if x.free_of(s):
            continue
        base, exp = (x.base, x.exp) if isinstance(x, Pow) else (x, ONE)
        q = rational_value(exp)
        if base != s or q is None:
            return None
        out += q
    return out


def _falls(e: Add) -> bool:
    return isinstance(e.terms[0], Neg)


def _turned(e: Add) -> Expr:
    return Add(tuple(minus(x) for x in e.terms), e.meta)


# -- sums of known terms ---------------------------------------------------------------
def joined(parts: Parts) -> list[Term]:
    """The terms, tidied, with like terms added up."""
    out: list[Term] = []
    for x in parts.terms:
        y = _tidied(x)
        if y is None:
            continue
        for i, z in enumerate(out):
            if _alike(y, z):
                out[i] = replace(z, c=like_joined(total(z.c, y.c)))
                break
        else:
            out.append(y)
    return [x for x in out if x.c != ZERO and not is_zero(x.c)]


def _alike(a: Term, b: Term) -> bool:
    return (a.p, a.rate, a.wave, a.speed, a.start) == (b.p, b.rate, b.wave, b.speed, b.start)


def worked_out(e: Expr) -> Expr:
    """``-1`` for ``\\cos\\pi`` and for ``\\cos(\\omega\\frac{\\pi}{\\omega})``,
    ``\\frac{3}{2}`` for ``\\frac{1}{2} + 1``"""
    if any(isinstance(n, Apply) and free_letters(n) for _, n in e.walk()):
        e = tidy(e)
    return neat(evaluated(e))


def like_joined(e: Expr) -> Expr:
    """``2a`` for ``a + a``, 0 for ``a - a``, 1 for ``\\frac{1}{4} + \\frac{3}{4}``"""
    if free_letters(e):
        return shortest(tidy(e), tidy(expand(e)))
    return worked_out(e) if isinstance(e, Add) else tidy(e)


def _tidied(x: Term) -> Term | None:
    c, p, rate, speed = worked_out(x.c), neat(x.p), like_joined(x.rate), like_joined(x.speed)
    wave = x.wave
    if wave and isinstance(speed, Neg):
        speed = speed.arg
        c = tidy(minus(c)) if wave == "sin" else c
    elif wave and _all_negative(speed):
        speed = tidy(minus(speed))
        c = tidy(minus(c)) if wave == "sin" else c
    if wave and speed == ZERO:
        if wave == "sin":
            return None
        wave = ""
    start = None if x.start is None else like_joined(x.start)
    return Term(c, p, rate, wave, speed if wave else ZERO, start)


def _all_negative(e: Expr) -> bool:
    q = rational_value(e)
    if q is not None:
        return q < 0
    return isinstance(e, Frac) and isinstance(e.num, Neg)


def shape(x: Term, t: Sym) -> Expr:
    """The function of a term without its number: ``t e^{2t}\\sin 3t``."""
    parts: list[Expr] = []
    if x.p != ZERO:
        parts.append(power(t, x.p))
    if x.rate != ZERO:
        parts.append(exponential(x.rate, t))
    if x.wave:
        parts.append(Apply(x.wave, (tidy(product(x.speed, t)),)))
    return product(*parts)


def written(terms: Sequence[Term], t: Sym) -> Expr:
    """A sum of terms without steps: ``t^2 + 2t + 1``."""
    return total(*(member(x, t) for x in terms))


def member(x: Term, t: Sym) -> Expr:
    """``\\frac{t^2}{2}``, ``e^{3} e^{2t}``"""
    c, e = x.c, shape(x, t)
    sign = isinstance(c, Neg)
    c = c.arg if isinstance(c, Neg) else c
    if isinstance(c, Frac):
        out = quotient(product(c.num, e), c.den)
    else:
        out = c if e == ONE else product(c, e)
    return minus(out) if sign else out


def whole(e: Expr) -> int | None:
    q = rational_value(e)
    return int(q) if q is not None and q.denominator == 1 else None


def fraction(e: Expr) -> Fraction | None:
    return rational_value(e)


def is_half(q: Fraction) -> bool:
    return q.denominator == 2


def gamma_value(q: Fraction) -> tuple[Fraction, bool]:
    """``\\Gamma(q)`` for a whole or half number ``q > 0`` (or a negative half number):
    a number, and whether ``\\sqrt\\pi`` is in it."""
    value = Fraction(1)
    if q.denominator == 1:
        for k in range(1, int(q)):
            value *= k
        return value, False
    at = Fraction(1, 2)
    while at < q:
        value *= at
        at += 1
    while at > q:
        at -= 1
        value /= at
    return value, True


def is_letter_free(e: Expr) -> bool:
    return not free_letters(e)


def is_before_zero(w: Work, a: Expr) -> bool:
    """A place that is known to be left of 0"""
    if is_letter_free(a):
        found = number_sign(a)
        return found is not None and found[0] < 0
    return sign_where(a, w.conditions) < 0


def at(e: Expr, x: Sym, value: Expr) -> Expr:
    return substitute(e, {x: value})


def equation(a: Expr, b: Expr) -> Eq:
    return Eq(a, b)


__all__ = [
    "INF",
    "INVERSE",
    "LAPLACE",
    "ONE",
    "PI",
    "ZERO",
    "Add",
    "Answer",
    "E",
    "Found",
    "LaplaceError",
    "Work",
    "at",
    "combined",
    "depends",
    "equation",
    "exponential",
    "facing",
    "factors_of",
    "fraction",
    "gamma_value",
    "gathered",
    "is_before_zero",
    "is_half",
    "is_letter_free",
    "joined",
    "less",
    "listed",
    "member",
    "minus",
    "moved_to",
    "neat",
    "num",
    "power",
    "product",
    "quotient",
    "root",
    "rooted",
    "shape",
    "split_constant",
    "square",
    "step",
    "sub_steps",
    "terms_of",
    "tidy",
    "total",
    "whole",
    "with_front",
    "worked_out",
    "written",
]
