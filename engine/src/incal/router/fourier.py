r"""Reading Fourier series (ADR-0022 §2).

* The function: an expression, ``f(x) = …``, a function in pieces, or its pieces one after
  the other: ``f(x) = -1,\ -\pi < x < 0,\ f(x) = 1,\ 0 < x < \pi``.
* The interval: ``-\pi < x < \pi``, ``[-\pi, \pi]``, ``(-\pi, \pi)``, ``x \in [-\pi, \pi]``,
  the ends of the pieces, or half of a period on both sides of 0. Without anything the
  interval is ``[-\pi, \pi]``, which the solution says.
* The period: ``f(x + 2\pi) = f(x)``, ``T = 2\pi`` or ``\text{period } 2\pi``. It has to be
  the length of the interval.
* Conditions on letters. That ``L > 0`` follows from ``-L < x < L``.

A sine or a cosine series takes the function on ``0 < x < L``, half of a period. Under
``auto`` a function with an interval and ``f(x + T) = f(x)`` is read as a question for its
Fourier series.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import pairwise
from math import gcd, lcm
from typing import Final

from incal.ir.build import num
from incal.ir.fourier import COSINE, FULL, SERIES_TASKS, SINE
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Claim,
    Const,
    ConstKind,
    Derivative,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Integral,
    Interval,
    Le,
    Limit,
    Lt,
    Mul,
    Neg,
    Piecewise,
    Sym,
    Transform,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.router import conditions
from incal.router.pieces import joined_pieces, period_of
from incal.router.problem import Problem, RouteError, is_inequality
from incal.solvers.fourier_series.places import is_nothing, order
from incal.solvers.odes.common import (
    evaluated,
    minus,
    neat,
    product,
    quotient,
    terms_of,
    total,
)
from incal.verify.fourier_series import Part, Question
from incal.verify.given import inside, never_together, sign_given, signs, with_signs

TASKS: Final = SERIES_TASKS
VARIABLES: Final = ("x", "t", "y", "z", "u", "s", "r")
"""The usual letters for the variable, the most usual first."""
LETTERS: Final = ("theta", "phi")
PERIODS: Final = ("T", "P", "p", "tau")
PI: Final = Const(ConstKind.PI)
MAX_PARTS: Final = 8
_RELATIONS: Final = (Lt, Le, Gt, Ge)

type Range = tuple[Expr | None, Expr | None]


def is_periodic_function(expr: Expr) -> bool:
    """``f(x) = x,\\ -\\pi < x < \\pi,\\ f(x + 2\\pi) = f(x)``: with the task ``auto`` this asks
    for the Fourier series."""
    if not (isinstance(expr, Tuple) and "bare" in expr.hints() and len(expr.items) > 1):
        return False
    first, *rest = expr.items
    head = _head(first)
    if head is None or not isinstance(first, Eq):
        return False
    x = head.args[0]
    assert isinstance(x, Sym)
    return any(isinstance(i, Eq) and period_of(i, x) is not None for i in rest) and (
        isinstance(first.rhs, Piecewise) or any(is_inequality(i) for i in rest)
    )


def series_problem(expr: Expr, task: str) -> Problem:
    """The question for a Fourier series."""
    form = FULL if task == "auto" else task
    items = expr.items if isinstance(expr, Tuple) and "bare" in expr.hints() else (expr,)
    head = _head(items[0])
    if head is not None and sum(_head(i) == head for i in items) > 1:
        items = tuple(joined_pieces(items, (head.fn,)))
    body = _body(items[0], head)
    x = _variable(body, head, items[1:])
    facts = _facts(items[1:], x)
    f, low, high, notes = _on_interval(body, x, facts, form)
    q = Question(f.whole(x), x, low, high, form, f.parts, _name(body, x, head), facts.given)
    q = _with_signs(q)
    if task == "auto":
        notes = ("assume-fourier-series", *notes)
    return Problem(
        form,
        q.f,
        q.x,
        kind="fourier_series",
        shown=expr,
        fourier=q,
        given=q.conditions,
        notes=notes,
    )


# -- the function ----------------------------------------------------------------------
def _head(item: Expr) -> Apply | None:
    """``f(x)`` in ``f(x) = …``"""
    if not isinstance(item, Eq) or not isinstance(item.lhs, Apply) or item.lhs.is_known:
        return None
    args = item.lhs.args
    return item.lhs if len(args) == 1 and isinstance(args[0], Sym) else None


def _body(first: Expr, head: Apply | None) -> Expr:
    if head is not None:
        assert isinstance(first, Eq)
        body = first.rhs
    elif isinstance(first, Eq) and isinstance(first.lhs, Sym) and first.rhs.free_of(first.lhs):
        body = first.rhs  # y = x^2
    else:
        body = first
    if isinstance(body, (And, Claim, Eq, Interval, Tuple)) or is_inequality(body):
        raise _form()
    for _, n in body.walk():
        if isinstance(n, (Integral, Derivative, Limit, Transform)) or (
            isinstance(n, Apply) and not n.is_known
        ):
            raise _form()
        if isinstance(n, Apply) and n.fn == "impulse":
            raise RouteError(
                "route-fourier-impulse", "Fourier series of impulses are not supported yet"
            )
        if isinstance(n, Const) and n.kind is ConstKind.I:
            raise RouteError(
                "route-fourier-real", "Fourier series of complex functions are not supported yet"
            )
    return body


def _variable(body: Expr, head: Apply | None, items: tuple[Expr, ...]) -> Sym:
    if head is not None:
        x = head.args[0]
        assert isinstance(x, Sym)
        return x
    for item in items:  # -L < x < L
        if isinstance(item, And) and all(isinstance(p, _RELATIONS) for p in item.items):
            first, second = item.items[:2]
            common = set(free_letters(first)) & set(free_letters(second))
            middle = [s for s in common if s in first.children() and s in second.children()]
            if len(middle) == 1:
                return middle[0]
    letters = {s.name: s for s in free_letters(body)}
    for name in (*VARIABLES, *LETTERS):
        if name in letters:
            return letters[name]
    if len(letters) == 1:
        return next(iter(letters.values()))
    return Sym("x")


def _name(body: Expr, x: Sym, head: Apply | None) -> Apply:
    if head is not None:
        return head
    used = {s.name for s in free_letters(body)}
    return Apply(next(n for n in "fghuvw" if n not in used), (x,))


# -- interval, period and conditions -----------------------------------------------------
@dataclass(frozen=True)
class _Facts:
    range: Range | None = None
    period: Expr | None = None
    given: tuple[Expr, ...] = ()


def _facts(items: tuple[Expr, ...], x: Sym) -> _Facts:
    where: Range | None = None
    period: Expr | None = None
    others: list[Expr] = []
    for item in items:
        found = _ends(item, x)
        if found is not None:
            if where is not None:
                raise _form()
            where = found
        elif (length := _period(item, x)) is not None:
            if period is not None:
                raise _form()
            period = length
        else:
            others.append(item)
    given = conditions.read(others)
    if given is None or any(x in free_letters(c) for c in given):
        raise _form()
    return _Facts(where, period, given)


def _ends(item: Expr, x: Sym) -> Range | None:
    """``-\\pi`` and ``\\pi`` for ``-\\pi < x < \\pi``, ``[-\\pi, \\pi]``, ``|x| < \\pi``"""
    if isinstance(item, Interval):
        return item.lo, item.hi
    if isinstance(item, Tuple) and len(item.items) == 2 and "bare" not in item.hints():
        return item.items[0], item.items[1]
    low: Expr | None = None
    high: Expr | None = None
    for part in item.items if isinstance(item, And) else (item,):
        if not isinstance(part, _RELATIONS):
            return None
        a, b = part.lhs, part.rhs
        if isinstance(part, (Gt, Ge)):
            a, b = b, a
        if a == x and x not in free_letters(b):
            high = b
        elif b == x and x not in free_letters(a):
            low = a
        elif a == Apply("abs", (x,)) and x not in free_letters(b):
            low, high = minus(b), b
        else:
            return None
    return low, high


def _period(item: Expr, x: Sym) -> Expr | None:
    if not isinstance(item, Eq):
        return None
    if isinstance(item.lhs, Sym) and item.lhs.name in PERIODS and item.lhs != x:
        return item.rhs
    return period_of(item, x)


@dataclass(frozen=True)
class _Function:
    parts: tuple[Part, ...]
    plain: Expr | None = None

    def whole(self, x: Sym) -> Expr:
        """One expression for the function"""
        if self.plain is not None:
            return self.plain
        rows = tuple((p.f, And((Lt(p.low, x), Lt(x, p.high)))) for p in self.parts)
        return Piecewise(rows)


def _on_interval(
    body: Expr, x: Sym, facts: _Facts, form: str
) -> tuple[_Function, Expr, Expr, tuple[str, ...]]:
    notes: tuple[str, ...] = ()
    where = facts.range
    places = _places(body, x) if isinstance(body, Piecewise) else ()
    half = form in (SINE, COSINE)
    if where is None or None in where:
        if where is not None and where != (None, None):
            raise _form()
        if places and _is_bounded(body, x):
            low, high = places[0], places[-1]
        elif facts.period is not None:
            part = _halved(facts.period)
            low, high = (Int(0) if half else minus(part)), part
        elif not half and (own := _own_period(body, x)) is not None:
            low, high = minus(_halved(own)), _halved(own)
            notes = ("assume-fourier-own-period",)
        else:
            low, high = (Int(0) if half else Neg(PI)), PI
            notes = ("assume-fourier-half" if half else "assume-fourier-interval",)
    else:
        assert where[0] is not None
        assert where[1] is not None
        low, high = where[0], where[1]
    low, high = evaluated(low), evaluated(high)
    given = facts.given
    _check_ends(low, high)
    if order(low, high, given) <= 0 and not _can_be_positive(low, high):
        raise RouteError("route-fourier-interval", "the interval has no length")
    if half and is_nothing(total(low, high)) and low != Int(0):
        low, notes = Int(0), (*notes, "assume-fourier-from-zero")
    if half and low != Int(0):
        raise RouteError(
            "route-fourier-half", "a sine or cosine series needs the function for 0 < x < L"
        )
    _check_period(facts.period, low, high, half=half)
    if not isinstance(body, Piecewise):
        return _Function((Part(low, high, body),), body), low, high, notes
    return _Function(_parts(body, x, (low, high), places, given)), low, high, notes


def _own_period(body: Expr, x: Sym) -> Expr | None:
    """``\\frac{2\\pi}{\\omega}`` for ``\\sin\\omega t``: the function has ``x`` only in sines and
    cosines. ``None`` when ``2\\pi`` is a period."""
    speeds: list[Expr] = []

    def read(e: Expr) -> bool:
        if x not in free_letters(e):
            return True
        if isinstance(e, Apply) and e.fn in ("sin", "cos"):
            u = e.args[0]
            at = [neat(substitute(u, {x: Int(k)})) for k in (0, 1, 2)]
            speed = neat(total(at[1], minus(at[0])))
            if not is_nothing(total(at[2], minus(at[0]), minus(product(Int(2), speed)))):
                return False
            speeds.append(speed)
            return True
        return bool(e.children()) and e != x and all(read(c) for c in e.children())

    if not read(body) or not speeds:
        return None
    first = speeds[0]
    ratios = [rational_value(neat(quotient(s, first))) for s in speeds]
    whole = [rational_value(s) for s in speeds]
    if any(r is None for r in ratios) or all(q is not None and q.denominator == 1 for q in whole):
        return None
    known = [r for r in ratios if r is not None and r]
    top = gcd(*(r.numerator * lcm(*(q.denominator for q in known)) // r.denominator for r in known))
    step = Fraction(top, lcm(*(q.denominator for q in known)))
    return neat(quotient(product(Int(2), PI), product(num(step), first)))


def _halved(period: Expr) -> Expr:
    return neat(quotient(period, Int(2)))


def _check_ends(low: Expr, high: Expr) -> None:
    if any(Const(ConstKind.INF) in (e, minus(e)) for e in (low, high)):
        raise RouteError("route-fourier-infinite", "the interval has to have two ends")


def _check_period(period: Expr | None, low: Expr, high: Expr, *, half: bool) -> None:
    if period is None:
        return
    length = total(high, minus(low))
    if half and is_nothing(total(period, minus(length))):
        raise RouteError(
            "route-fourier-half", "a sine or cosine series needs the function for 0 < x < L"
        )
    expected = Mul((Int(2), length)) if half else length
    if not is_nothing(total(period, minus(expected))):
        raise RouteError(
            "route-fourier-period", "the interval has to be one period of the function long"
        )


def _can_be_positive(a: Expr, b: Expr) -> bool:
    return bool(free_letters(neat(total(b, minus(a)))))


# -- pieces ----------------------------------------------------------------------------------
def _ranges(condition: Expr, x: Sym) -> list[Range]:
    """The ranges of a condition: two for ``1 < |x| < 2``"""
    if isinstance(condition, Claim) and condition.kind == "otherwise":
        return []
    found = _ends(condition, x)
    if found is not None:
        return [found]
    size = Apply("abs", (x,))
    inner = _ends(substitute(condition, {size: x}), x)
    if inner is not None and x not in free_letters(substitute(condition, {size: Int(0)})):
        low, high = inner
        if low is None:
            raise _form()
        return [(None if high is None else minus(high), minus(low)), (low, high)]
    if condition.children() and not isinstance(condition, (*_RELATIONS, Eq, And)):
        return [r for c in condition.children() for r in _ranges(c, x)]  # or
    if isinstance(condition, Eq) and condition.lhs == x:
        return [(condition.rhs, condition.rhs)]
    raise RouteError("route-fourier-pieces", "write the pieces with ranges such as 0 < x < \\pi")


def _places(body: Piecewise, x: Sym) -> tuple[Expr, ...]:
    """The ends of all ranges, from left to right (as they are written when this is not
    known)"""
    out: list[Expr] = []
    for _, c in body.pieces:
        for low, high in _ranges(c, x):
            for e in (low, high):
                if e is not None and not any(e == o or is_nothing(total(e, minus(o))) for o in out):
                    out.append(e)
    return _sorted(out, _said(body, x))


def _said(body: Piecewise, x: Sym) -> tuple[Expr, ...]:
    """``d < T``: what the ranges say about their ends"""
    ranges = [r for _, c in body.pieces for r in _ranges(c, x)]
    return tuple(Lt(a, b) for a, b in ranges if a is not None and b is not None and a != b)


def _is_bounded(body: Expr, x: Sym) -> bool:
    """Every range has two ends."""
    assert isinstance(body, Piecewise)
    rows = [_ranges(c, x) for _, c in body.pieces]
    return all(rows) and all(None not in r for row in rows for r in row)


def _sorted(places: list[Expr], given: tuple[Expr, ...]) -> tuple[Expr, ...]:
    """From left to right. Letters are taken as positive for the order; what this needs is
    said as a condition."""
    positive = tuple(Gt(s, Int(0)) for e in places for s in free_letters(e))
    out: list[Expr] = []
    for e in places:
        at = len(out)
        for i, o in enumerate(out):
            if order(e, o, (*given, *positive)) > 0:
                at = i
                break
        out.insert(at, e)
    return tuple(out)


def _parts(
    body: Piecewise,
    x: Sym,
    ends: tuple[Expr, Expr],
    places: tuple[Expr, ...],
    given: tuple[Expr, ...],
) -> tuple[Part, ...]:
    """The function on each part of the interval. A place of a letter is inside of it:
    ``d < 2L`` for ``|t| < \\frac{d}{2}`` and ``-L < t < L``."""
    low, high = ends
    positive = tuple(Gt(s, Int(0)) for e in (*places, low, high) for s in free_letters(e))
    known = (*given, *positive, *_said(body, x))
    within: list[Expr] = []
    for p in places:
        if any(is_nothing(total(p, minus(e))) for e in (low, high)):
            continue
        if order(p, low, known) > 0 or order(high, p, known) > 0:
            continue
        within.append(p)
        known = (*known, Lt(low, p), Lt(p, high))
    if len(within) >= MAX_PARTS:
        raise RouteError("route-fourier-order", "too many pieces")
    edges = [low, *_sorted(within, known), high]
    if any(order(a, b, known) <= 0 for a, b in pairwise(edges)):
        raise RouteError("route-fourier-order", "the order of the ends of the pieces is not clear")
    return tuple(Part(a, b, _value_between(body, x, (a, b), known)) for a, b in pairwise(edges))


def _value_between(
    body: Piecewise, x: Sym, ends: tuple[Expr, Expr], given: tuple[Expr, ...]
) -> Expr:
    """The piece between two neighbours of the ends: nothing changes there."""
    a, b = ends
    found: list[Expr] = []
    for f, c in body.pieces:
        if isinstance(c, Claim) and c.kind == "otherwise":
            found += [] if found else [f]
            continue
        for low, high in _ranges(c, x):
            begins = low is None or _reaches(low, a, given)
            stops = high is None or _reaches(b, high, given)
            if begins and stops:
                found.append(f)
    if any(not is_nothing(total(f, minus(found[0]))) for f in found):
        raise RouteError("route-fourier-overlap", "two pieces give different values")
    if found:
        return found[0]
    raise RouteError(
        "route-fourier-gap", "the pieces do not give the function on the whole interval"
    )


def _reaches(a: Expr, b: Expr, given: tuple[Expr, ...]) -> bool:
    """``a \\le b``"""
    return is_nothing(total(a, minus(b))) or order(a, b, given) > 0


# -- letters ----------------------------------------------------------------------------------
def _with_signs(q: Question) -> Question:
    """The question with ``L > 0`` for ``-L < x < L``."""
    needed: list[Expr] = []
    for p in q.parts:
        gap = neat(total(p.high, minus(p.low)))
        if free_letters(gap) and sign_given(gap, (*q.conditions, *needed)) <= 0:
            needed.append(_condition(gap, p))
    given = inside((*q.conditions, *needed))
    if never_together(given):
        raise RouteError("route-conditions-never", "the conditions do not hold together")
    known = signs(given)

    def put(e: Expr) -> Expr:
        return with_signs(e, known)

    parts = tuple(Part(put(p.low), put(p.high), put(p.f)) for p in q.parts)
    return Question(
        put(q.f), q.x, put(q.low), put(q.high), q.form, parts, q.name, tuple(put(c) for c in given)
    )


def _condition(gap: Expr, p: Part) -> Expr:
    """``L > 0`` for ``2L > 0``, and ``a < \\pi`` for ``\\pi - a > 0``"""
    letters = free_letters(gap)
    if len(letters) == 1 and not isinstance(gap, Add):
        (s,) = letters
        for positive in (Gt(s, Int(0)), Lt(s, Int(0))):
            if sign_given(gap, (positive,)) > 0:
                return positive
    out = neat(total(p.high, minus(p.low)))  # d < 2L for L - d/2 > 0
    top = out.num if isinstance(out, Frac) else out
    left = [minus(t) for t in terms_of(top) if isinstance(t, Neg)]
    right = [t for t in terms_of(top) if not isinstance(t, Neg)]
    return Lt(total(*left), total(*right)) if left and right else Gt(top, Int(0))


def _form() -> RouteError:
    return RouteError(
        "route-fourier-form",
        "write a function with its interval, such as f(x)=x,\\ -\\pi<x<\\pi, and after it only "
        "its period and conditions such as a > 0",
    )


__all__ = ["TASKS", "is_periodic_function", "series_problem"]
