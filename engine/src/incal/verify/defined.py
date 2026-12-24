r"""Where a function has a real value, proved for every number of a set.

``e^{\ln x} = x`` holds for ``x > 0`` and not for all ``x``, and
``\frac{x\sin x}{\sin x} = x`` where ``\sin x \ne 0``. An answer with a set
says that the function has a value on the whole of it, which values at some
places cannot show.

Every part of a function needs something of its own parts
(:func:`incal.verify.real_values.needs`): a denominator is not 0, the number
in a logarithm is positive. Such an expression has no jumps where its own parts
have values, so between two neighbours of its zeros and poles it keeps its sign,
and one number in between decides. When the zeros are not known, the signs over all
real numbers or interval arithmetic on the set decide, or nothing does.
"""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import dataclass
from fractions import Fraction
from itertools import pairwise
from math import gcd, lcm
from typing import Any, Final

import mpmath

from incal.algebra import poly
from incal.algebra.terms import Options, normalize
from incal.core.steps import Verification, VStatus
from incal.ir.build import mul, num, sub
from incal.ir.nodes import (
    REALS,
    Add,
    And,
    Apply,
    Const,
    ConstKind,
    Domain,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    In,
    Int,
    Le,
    Lt,
    Mul,
    Ne,
    Neg,
    Or,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.verify.constants import UndecidedError
from incal.verify.evaluate import mp_value
from incal.verify.intervals import UnsupportedError as NoIntervalError
from incal.verify.intervals import box, enclose, precision
from incal.verify.power_series import ends_of, is_true, real_roots, zeros_of
from incal.verify.real_values import Need, needs, signs

_ZERO: Final = Int(0)
_E: Final = Const(ConstKind.E)
_CANCEL: Final = Options(expand=True, cancel=True)
_DPS: Final = 40
_PIECES: Final = 64
"""An interval is cut into at most so many pieces."""
_GOOD: Final = {"positive": (1,), "not negative": (0, 1), "not zero": (-1, 1)}


@dataclass(frozen=True, slots=True)
class Gap:
    """A need that is not proved on the set."""

    need: Need
    is_known: bool
    """There is a number in the set for which it fails."""


# -- what the parts need ---------------------------------------------------------------------------
def requirements(f: Expr, x: Sym) -> tuple[Need, ...]:
    """What ``f`` needs of its parts with ``x``, each once; a product is not 0
    when its factors are not."""
    found: dict[tuple[str, Expr], Need] = {}
    for _, n in f.walk():
        if n.free_of(x):
            continue
        for need in _needs(n, x):
            for one in _simple(need):
                if not one.expr.free_of(x):
                    found.setdefault((one.kind, one.expr), one)
    return tuple(found.values())


def _needs(n: Expr, x: Sym) -> Iterator[Need]:
    if isinstance(n, Pow) and not n.exp.free_of(x):
        if n.base.free_of(x) or x.domain is Domain.INTEGER:
            return  # 2^x and (-1)^n; the value of a number is looked at elsewhere
        yield Need("positive", n.base, "power")
    elif isinstance(n, Root) and not n.index.free_of(x):
        yield Need("positive", n.radicand, "root")
        yield Need("not zero", n.index, "division")
    elif isinstance(n, Apply) and n.fn == "factorial":
        yield Need("not negative", n.args[0], "factorial")
    elif isinstance(n, Apply) and n.fn in ("Gamma", "digamma"):
        # enough, not necessary: \\Gamma(-\\frac{1}{2}) is a number too
        yield Need("positive", n.args[0], "function")
    else:
        yield from needs(n)


def _simple(need: Need) -> Iterator[Need]:
    e = need.expr
    if isinstance(e, Apply) and e.fn == "abs" and need.kind == "not negative":
        return
    if isinstance(e, Apply) and e.fn == "abs" and need.kind == "positive":
        yield from _simple(Need("not zero", e.args[0], need.reason))
        return
    if need.kind == "not zero":
        if isinstance(e, Mul):
            for f in e.factors:
                yield from _simple(Need(need.kind, f, need.reason))
            return
        if isinstance(e, Neg):
            yield from _simple(Need(need.kind, e.arg, need.reason))
            return
        if isinstance(e, Pow) and (rational_value(e.exp) or 0) > 0:
            yield from _simple(Need(need.kind, e.base, need.reason))
            return
        if isinstance(e, Apply) and e.fn in _NEVER_ZERO:
            return
        if isinstance(e, Apply) and e.fn in _ZERO_AT_ZERO:
            yield from _simple(Need(need.kind, e.args[0], need.reason))
            return
    yield need


_NEVER_ZERO: Final = ("Gamma", "factorial", "cosh", "sech", "csch", "sec", "csc")
_ZERO_AT_ZERO: Final = ("sinh", "tanh", "arsinh", "artanh", "arctan", "arcsin", "abs", "erf")
"""0 for the number 0 and for no other one."""


def _turns(e: Expr, x: Sym) -> list[Expr] | None:
    """The numbers at which ``e`` can change its sign: zeros, poles, and 0 in
    an arccotangent, which jumps there. ``None``: not known."""
    inner = [n.expr for n in requirements(e, x) if n.kind == "not zero"]
    inner += [n.args[0] for _, n in e.walk() if isinstance(n, Apply) and n.fn == "arccot"]
    out: list[Expr] = []
    for part in (e, *inner):
        here = zeros(part, x)
        if here is None:
            if part is not e and 0 not in signs(part):
                continue
            return None
        out += here
    return out


# -- zeros -----------------------------------------------------------------------------------------
type _Quotient = tuple[poly.Poly, poly.Poly]


def zeros(e: Expr, x: Sym) -> list[Expr] | None:
    """The numbers ``x`` with ``e = 0``, also for quotients of polynomials in
    ``x`` or in one part ``w`` of ``e``: ``1 + \\frac{1}{x}``, ``e^{2x} - 3e^x +
    2``, ``\\ln x - 1``. ``None``: not found."""
    if isinstance(e, Apply) and e.fn in _ZERO_AT_ZERO:
        return zeros(e.args[0], x)
    found = zeros_of(e, x)
    if found is not None:
        return found
    for w in _letters(e, x):
        q = _quotient(e, w)
        if q is None:
            continue
        roots = real_roots(q[0]) if q[0] else None
        if roots is None:
            return None
        out: dict[Expr, None] = {}
        for r in roots:
            back = _where_equal(w, r, x)
            if back is None:
                return None
            out |= dict.fromkeys(back)
        return list(out)
    return None


def _letters(e: Expr, x: Sym) -> Iterator[Expr]:
    """``x``, and the parts that every ``x`` is in: ``e^x`` for ``e^{2x} -
    e^x``, ``\\ln x``, ``\\sqrt{x}``."""
    yield x
    for _, n in e.walk():
        if n.free_of(x):
            continue
        if isinstance(n, Pow) and n.base == _E:
            step = _step_of(e, n.exp, x)
            if step is not None:
                yield Pow(_E, step)
        elif (isinstance(n, Apply) and n.fn == "ln") or _is_square_root(n):
            yield n


def _is_square_root(e: Expr) -> bool:
    return isinstance(e, Root) and rational_value(e.index) == 2


def _step_of(e: Expr, u: Expr, x: Sym) -> Expr | None:
    """``x`` for ``e^{2x} - 3e^{-x}``: the exponents are its multiples."""
    ratios: list[Fraction] = []
    for _, n in e.walk():
        if isinstance(n, Pow) and n.base == _E and not n.free_of(x):
            q = _multiple(n.exp, u)
            if q is None:
                return None
            ratios.append(q)
    top, low = 0, 1
    for q in ratios:
        low = lcm(low, q.denominator)
    for q in ratios:
        top = gcd(top, int(q * low))
    return normalize(mul(num(Fraction(top, low)), u), _CANCEL)


def _multiple(a: Expr, b: Expr) -> Fraction | None:
    return rational_value(normalize(Frac(a, b), _CANCEL))


def _quotient(e: Expr, w: Expr) -> _Quotient | None:
    """``e`` as a quotient of polynomials in ``w``."""
    q = rational_value(e)
    if q is not None:
        return ((q,) if q else ()), (Fraction(1),)
    if e == w:
        return (Fraction(0), Fraction(1)), (Fraction(1),)
    if isinstance(e, Pow) and isinstance(w, Pow) and e.base == w.base == _E:
        k = _multiple(e.exp, w.exp)
        if k is None or k.denominator != 1 or abs(k) > _HIGHEST:
            return None
        power = (*(Fraction(0),) * abs(int(k)), Fraction(1))
        return (power, (Fraction(1),)) if k > 0 else ((Fraction(1),), power)
    if isinstance(e, Neg):
        return _times(((Fraction(-1),), (Fraction(1),)), _quotient(e.arg, w))
    if isinstance(e, Add):
        out: _Quotient | None = ((), (Fraction(1),))
        for t in e.terms:
            out = _plus(out, _quotient(t, w))
        return out
    if isinstance(e, Mul):
        out = ((Fraction(1),), (Fraction(1),))
        for f in e.factors:
            out = _times(out, _quotient(f, w))
        return out
    if isinstance(e, Frac):
        return _times(_quotient(e.num, w), _inverse(_quotient(e.den, w)))
    if isinstance(e, Pow):
        k = rational_value(e.exp)
        base = _quotient(e.base, w)
        if k is None or k.denominator != 1 or not 0 < abs(k) <= _HIGHEST:
            return None
        out = base
        for _ in range(abs(int(k)) - 1):
            out = _times(out, base)
        return out if k > 0 else _inverse(out)
    return None


_HIGHEST: Final = 12


def _times(a: _Quotient | None, b: _Quotient | None) -> _Quotient | None:
    if a is None or b is None:
        return None
    return poly.mul(a[0], b[0]), poly.mul(a[1], b[1])


def _plus(a: _Quotient | None, b: _Quotient | None) -> _Quotient | None:
    if a is None or b is None:
        return None
    return poly.add(poly.mul(a[0], b[1]), poly.mul(b[0], a[1])), poly.mul(a[1], b[1])


def _inverse(a: _Quotient | None) -> _Quotient | None:
    return None if a is None or not a[0] else (a[1], a[0])


def _where_equal(w: Expr, r: Expr, x: Sym) -> list[Expr] | None:
    """The ``x`` with ``w = r``."""
    if w == x:
        return [r]
    sign = is_true(Gt(r, _ZERO), x, _ZERO)
    if sign is None:
        return None
    if isinstance(w, Pow):
        target: Expr = _ZERO if rational_value(r) == 1 else Apply("ln", (r,))
        return zeros_of(sub(w.exp, target), x) if sign else []
    if isinstance(w, Apply):
        return zeros_of(sub(w.args[0], Pow(_E, r)), x)
    assert isinstance(w, Root)
    if not sign and rational_value(r) != 0:
        return []
    return zeros_of(sub(w.radicand, Pow(r, Int(2))), x)


# -- is a need met everywhere? ---------------------------------------------------------------------
def gaps(
    f: Expr,
    x: Sym,
    where: Expr,
    holes: Sequence[Expr] = (),
    given: Sequence[Expr] = (),
) -> tuple[Gap, ...]:
    """The needs of ``f`` that are not proved for all ``x`` in the set
    ``where`` without the ``holes``; ``given`` are expressions that are said
    to be not 0. None: ``f`` has a real value on the whole set."""
    out: list[Gap] = []
    for need in requirements(f, x):
        if need.kind == "not zero" and need.expr in given:
            continue
        met = is_met(need, x, where, holes)
        if met is not True:
            out.append(Gap(need, met is False))
    return tuple(out)


def unproved(
    f: Expr,
    x: Sym,
    where: Expr,
    holes: Sequence[Expr] = (),
    given: Sequence[Expr] = (),
) -> Verification | None:
    """Why it is not shown that ``f`` has a real value on the whole set."""
    needed = {n.expr for n in requirements(f, x) if n.kind == "not zero"}
    if not needed.issuperset(given):
        return Verification(VStatus.FAILED, "a condition that the function does not need")
    left = gaps(f, x, where, holes, given)
    if not left:
        return None
    if any(g.is_known for g in left):
        return Verification(VStatus.FAILED, "numbers in the set without a value")
    return Verification(VStatus.UNKNOWN, "numbers in the set perhaps without a value")


def is_met(need: Need, x: Sym, where: Expr, holes: Sequence[Expr]) -> bool | None:
    """Whether the need is met on the whole set; ``None``: not proved."""
    turns = _turns(need.expr, x)
    if turns is None:
        if signs(need.expr) <= frozenset(_GOOD[need.kind]):
            return True
        return True if _enclosed(need, x, where) else None
    line = Line.of(x, [*ends_of(where, x), *turns, *holes])
    if line is None:
        return None
    out: bool | None = True
    for v in line.numbers():
        if any(is_true(Eq(x, h), x, v) for h in holes):
            continue
        inside = is_true(where, x, v)
        met = None if inside is None else not inside or _holds(need, x, v)
        if met is False:
            return False
        if met is None:
            out = None
    return out


def _holds(need: Need, x: Sym, v: Expr) -> bool | None:
    relation = {"positive": Gt, "not negative": Ge, "not zero": Ne}[need.kind]
    return is_true(relation(need.expr, _ZERO), x, v)


def _enclosed(need: Need, x: Sym, where: Expr) -> bool:
    """By interval arithmetic on every piece of the set."""
    ends = Line.of(x, ends_of(where, x))
    if ends is None:
        return False
    low = [None, *ends.values]
    high = [*ends.values, None]
    with precision():
        for a, b, middle in zip(low, high, ends.between(), strict=True):
            if is_true(where, x, middle) is False:
                continue
            left = None if a is None else _fraction(a, down=True)
            right = None if b is None else _fraction(b, down=False)
            if not _on(need, x, left, right):
                return False
    return True


def _on(need: Need, x: Sym, lo: Fraction | None, hi: Fraction | None) -> bool:
    todo = [(lo, hi)]
    if lo is None or hi is None:  # half-lines have one piece without an end
        start = Fraction(0) if lo is None and hi is None else hi if lo is None else lo
        assert start is not None
        steps = [start + d for d in (1, 4, 16)] if hi is None else []
        back = [start - d for d in (16, 4, 1)] if lo is None else []
        cuts = [lo, *back, *([start] if lo is None and hi is None else []), *steps, hi]
        todo = list(pairwise(cuts))
    work = 0
    while todo:
        a, b = todo.pop()
        work += 1
        if work > _PIECES:
            return False
        if _is_good(need, x, a, b):
            continue
        if a is None or b is None:
            return False
        middle = (a + b) / 2
        todo += [(a, middle), (middle, b)]
    return True


def _is_good(need: Need, x: Sym, lo: Fraction | None, hi: Fraction | None) -> bool:
    try:
        v = enclose(need.expr, x, box(lo, hi))
    except (NoIntervalError, ArithmeticError, ValueError):
        return False
    if v is None:
        return False
    low, high = mpmath.mpf(v.a), mpmath.mpf(v.b)
    if need.kind == "not negative":
        return bool(low >= 0)
    return bool(low > 0 or (need.kind == "not zero" and high < 0))


def _fraction(v: Any, *, down: bool) -> Fraction:
    """A fraction a little outside."""
    size = Fraction(1, 2**80)
    scaled = int(mpmath.floor(v * 2**80)) + (0 if down else 1)
    return scaled * size


# -- numbers in order ------------------------------------------------------------------------------
@dataclass(frozen=True, slots=True)
class Line:
    """Different numbers in order, with their values."""

    x: Sym
    cuts: tuple[Expr, ...]
    values: tuple[Any, ...]

    @staticmethod
    def of(x: Sym, numbers: Sequence[Expr]) -> Line | None:
        """``None`` when two of them cannot be told apart, or one has no
        value."""
        found: list[tuple[Any, Expr]] = []
        with mpmath.workdps(_DPS):
            for e in dict.fromkeys(numbers):
                v = mp_value(e, {})
                if v is None or mpmath.im(v) != 0 or not mpmath.isfinite(v):
                    return None
                found.append((mpmath.re(v), e))
            found.sort(key=lambda item: item[0])
            kept: list[tuple[Any, Expr]] = []
            for v, e in found:
                if kept and abs(v - kept[-1][0]) < mpmath.mpf(10) ** -20:
                    if is_true(Eq(x, e), x, kept[-1][1]) is not True:
                        return None
                    continue
                kept.append((v, e))
        return Line(x, tuple(e for _, e in kept), tuple(v for v, _ in kept))

    def between(self) -> list[Expr]:
        """A rational number below the first one, between two neighbours, and
        above the last one."""
        if not self.values:
            return [_ZERO]
        out = [self.values[0] - 1]
        out += [(a + b) / 2 for a, b in pairwise(self.values)]
        out.append(self.values[-1] + 1)
        return [num(_simplest(v, gap)) for v, gap in zip(out, self._room(), strict=True)]

    def _room(self) -> list[Any]:
        inner = [(b - a) / 4 for a, b in pairwise(self.values)]
        return [mpmath.mpf(1) / 4, *inner, mpmath.mpf(1) / 4]

    def numbers(self) -> list[Expr]:
        """The numbers and those in between, in order."""
        between = self.between()
        out = [between[0]]
        for cut, after in zip(self.cuts, between[1:], strict=True):
            out += [cut, after]
        return out


def _simplest(v: Any, room: Any) -> Fraction:
    """A fraction with a small denominator that is closer to ``v`` than
    ``room``."""
    q = 1
    while abs(mpmath.nint(v * q) / q - v) > room:
        q *= 2
    return Fraction(int(mpmath.nint(v * q)), q)


# -- the whole set on which a function has values --------------------------------------------------
def natural_set(
    f: Expr, x: Sym, within: Expr | None = None
) -> tuple[Expr, tuple[Expr, ...], tuple[Expr, ...]] | None:
    """The set of all ``x`` for which ``f`` has a value, the single numbers in
    it that are left out, and expressions that are not 0 there: ``\\sin x``
    for ``\\frac{x\\sin x}{\\sin x}``. ``within`` is a condition that is
    demanded too. ``None`` when the set is not found, or is empty."""
    needed: list[Need] = []
    cuts: list[Expr] = []
    named: dict[Expr, None] = {}
    for need in requirements(f, x):
        turns = _turns(need.expr, x)
        if turns is not None:
            needed.append(need)
            cuts += turns
        elif not signs(need.expr) <= frozenset(_GOOD[need.kind]):
            if need.kind != "not zero":
                return None
            named[need.expr] = None
    everywhere = In(x, REALS)
    if within is not None:
        cuts += ends_of(within, x)
    line = Line.of(x, cuts)
    if line is None:
        return None
    inside: list[bool] = []
    for v in line.numbers():
        held = [_holds(need, x, v) for need in needed]
        held.append(is_true(within or everywhere, x, v))
        if None in held and False not in held:
            return None
        inside.append(False not in held)
    try:
        where, holes = _written(line, inside)
    except UndecidedError:
        return None
    return where, holes, tuple(named)


def _written(line: Line, inside: list[bool]) -> tuple[Expr, tuple[Expr, ...]]:
    """The set as intervals and the single numbers missing in them."""
    x = line.x
    holes: list[Expr] = []
    pieces: list[Expr] = []
    low: tuple[Expr, bool] | None = None
    is_open = inside[0]
    for i, cut in enumerate(line.cuts):
        before, at, after = inside[2 * i : 2 * i + 3]
        if before and after:
            if not at:
                holes.append(cut)
        elif before:
            pieces.append(_interval(x, low, (cut, at)))
            is_open = False
        elif after:
            low, is_open = (cut, at), True
        elif at:
            raise UndecidedError("a single number")
    if is_open:
        pieces.append(_interval(x, low, None))
    if not pieces:
        raise UndecidedError("no numbers")
    return pieces[0] if len(pieces) == 1 else Or(tuple(pieces)), tuple(holes)


def _interval(x: Sym, low: tuple[Expr, bool] | None, high: tuple[Expr, bool] | None) -> Expr:
    if low is None and high is None:
        return In(x, REALS)
    if low is None:
        assert high is not None
        return (Le if high[1] else Lt)(x, high[0])
    if high is None:
        return (Ge if low[1] else Gt)(x, low[0])
    return And(((Le if low[1] else Lt)(low[0], x), (Le if high[1] else Lt)(x, high[0])))


__all__ = ["Gap", "Line", "gaps", "is_met", "natural_set", "requirements", "unproved", "zeros"]
