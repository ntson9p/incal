r"""The sum of a power series is a function (ADR-0019 §6, P5.4):
``\sum_{n=1}^{\infty} \frac{x^n}{n} = -\ln(1-x)`` for ``-1 \le x < 1``.

The steps of such a solution are equalities between expressions with series
and the letter ``x``. They have to hold for every ``x`` of the set in the
answer, and are checked in two ways:

* **at numbers** (:func:`places`): both sides are numbers for ``x = -\frac{7}{9}``,
  and :mod:`incal.verify.series_values` compares them, with a proven enclosure
  for each series. The numbers lie all over the set, and every end that belongs
  to it is one of them;
* **for all** ``x``: the terms of the series are equal, or a series is a
  polynomial times ``w^n``, whose value is known. Then the steps are proven when
  every series in them converges on the whole set, which the certificate of
  :mod:`incal.verify.power_series` decides.

At some numbers the function has no value although the series has one, or it
has another value: ``-\frac{\ln(1-x)}{x}`` for ``x = 0``, and ``1 + x^2`` for the
series ``\sum \frac{x^2}{(1+x^2)^n}``, whose terms are all 0 there.
:func:`exceptions` finds them; the answer leaves them out.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from itertools import pairwise
from typing import Final

import mpmath

from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import mul, num
from incal.ir.nodes import (
    REALS,
    And,
    Apply,
    Const,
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
    Pow,
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.verify.check import equivalent
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.evaluate import exact_value, mp_value
from incal.verify.power_series import (
    as_power,
    ends_of,
    is_true,
    linear_in,
    read_powers,
    region,
    values_of_letters,
    zeros_of,
)
from incal.verify.real_values import undefined_part
from incal.verify.relations import same_solutions
from incal.verify.series_values import check_functions, check_values, has_series

_OK: Final = (VStatus.PASSED, VStatus.NUMERIC)
_ORDER: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)
_BETWEEN: Final = tuple(Fraction(*q) for q in ((1, 9), (2, 7), (1, 2), (3, 5), (8, 9)))
"""Where in an interval the numbers lie."""
_BEYOND: Final = tuple(Fraction(*q) for q in ((1, 7), (3, 2), (5, 1), (11, 1)))
"""How far from the end of a half-line."""
_ANYWHERE: Final = tuple(Fraction(p, 7) for p in (-24, -11, -4, -1, 1, 4, 11, 24))
_LARGEST: Final = Fraction(20)
"""``|x|^k`` for a series in powers of ``x^k``."""
ENOUGH: Final = 3
"""So many numbers have to be decided."""
_DPS: Final = 30


@dataclass(frozen=True)
class Domain:
    """The numbers ``x`` for which the steps have to hold: ``where`` without
    ``without``."""

    x: Sym
    where: Expr
    without: tuple[Expr, ...] = ()
    conditions: tuple[Expr, ...] = ()
    """About the other letters: ``a \\ne 0``."""
    known: dict[Sum, bool | None] = field(default_factory=dict)
    """The series that converge on the whole set."""

    def relations(self) -> tuple[Expr, ...]:
        """The set as conditions for samples; those in an "or" are left
        out."""
        items = self.where.items if isinstance(self.where, And) else (self.where,)
        turned = {Gt: Lt, Ge: Le}
        items = tuple(
            turned[type(i)](i.rhs, i.lhs) if isinstance(i, (Gt, Ge)) else i for i in items
        )
        simple = tuple(i for i in items if isinstance(i, (Lt, Le, Ne)))
        return (*simple, *self.conditions, *(Ne(self.x, v) for v in self.without))

    def statement(self) -> Expr:
        parts = (self.where, *(Ne(self.x, v) for v in self.without))
        return parts[0] if len(parts) == 1 else And(parts)

    def converges(self, s: Sum) -> bool | None:
        """Whether ``s`` converges for every ``x`` of the set."""
        if s not in self.known:
            self.known[s] = self._converges(s)
        return self.known[s]

    def _converges(self, s: Sum) -> bool | None:
        if self.x not in free_letters(s.expr):
            return None
        try:
            own = region(s, self.x)
        except (UndecidedError, UnsupportedError):
            return None
        if own == In(self.x, REALS):
            return True
        here = self.statement()
        found = same_solutions(
            And((here, own)),
            here,
            self.x,
            lambda a, b, c: equivalent(a, b, None, c),
            self.conditions,
        )
        return True if found.status in _OK else None


# -- numbers x -------------------------------------------------------------------------------------
def places(domain: Domain, series: Sum) -> list[dict[Expr, Expr]]:
    """Values for the letters all over the set, with every end that belongs
    to it."""
    x = domain.x
    others = tuple(
        sorted(
            (free_letters(series.expr) | free_letters(domain.where)) - {x, series.var},
            key=lambda s: s.name,
        )
    )
    out: list[dict[Expr, Expr]] = []
    for place in values_of_letters(others, domain.conditions):
        said = substitute(domain.where, place)
        gone = [substitute(v, place) for v in domain.without]
        ends = ends_of(said, x)
        spread = list(_spread(ends))
        for numbers in (_near_enough(spread, series, x), spread):
            looked = [num(q) for q in numbers]
            if others:  # fewer for each value of the other letters
                looked = looked[::2]
            found = [
                v
                for v in (*ends, *looked)
                if is_true(said, x, v) and not any(is_true(Eq(x, g), x, v) for g in gone)
            ]
            if len(found) >= ENOUGH:
                break
        out += [{**place, x: v} for v in found]
    return out


def _spread(ends: Sequence[Expr]) -> Iterable[Fraction]:
    if not ends:
        return _ANYWHERE
    with mpmath.workdps(_DPS):
        values = sorted({mpmath.re(mp_value(v, {})) for v in ends})
        out = [
            _near(a + (b - a) * q.numerator / q.denominator, b - a)
            for a, b in pairwise(values)
            for q in _BETWEEN
        ]
        low, high = _near(values[0], mpmath.mpf(1)), _near(values[-1], mpmath.mpf(1))
    return [*out, *(low - d for d in _BEYOND), *(high + d for d in _BEYOND)]


def _near_enough(numbers: Iterable[Fraction], series: Sum, x: Sym) -> list[Fraction]:
    """Numbers near the centre of the series. For ``\\sum \\frac{(2x-9)^{5n}}{n!}``
    and all numbers ``q``: ``2x - 9 = q``; and ``2x - 9 = \\sqrt[5]{q}`` where the
    first terms are too large to add up."""
    p = read_powers(series.expr, series.var)
    k, line = (1, None) if p is None else _line(p.main, x)
    alpha, beta = line or (Fraction(1), Fraction(0))
    every = tuple(numbers)
    out: dict[Fraction, None] = {}
    with mpmath.workdps(_DPS):
        for q in every:
            w = q if every == _ANYWHERE else alpha * q + beta
            if abs(w) ** k > _LARGEST:
                size = min(abs(w), _LARGEST)
                exact = mpmath.root(mpmath.mpf(size.numerator) / size.denominator, k)
                size = _near(exact, mpmath.mpf(1))
                out[((size if w > 0 else -size) - beta) / alpha] = None
            else:
                out[(w - beta) / alpha] = None
    return list(out)


def _line(w: Expr, x: Sym) -> tuple[int, tuple[Fraction, Fraction] | None]:
    """``k`` and ``(\\alpha, \\beta)``, or numbers near them, for ``w = \\pm(\\alpha
    x + \\beta)^k``; ``25(x-8)^2`` is ``(5x-40)^2``."""
    w = w.arg if isinstance(w, Neg) else w
    factors = w.factors if isinstance(w, Mul) else (w,)
    inner = [f for f in factors if not f.free_of(x)]
    if len(inner) != 1:
        return 1, None
    u, k = as_power(inner[0])
    slope = linear_in(u, x)
    if slope is None:
        return k, None
    outer = mul(*(f for f in factors if f.free_of(x))) if len(factors) > 1 else Int(1)
    with mpmath.workdps(_DPS):
        found = [mp_value(v, {}) for v in (outer, slope, substitute(u, {x: Int(0)}))]
        if any(v is None or not mpmath.isfinite(v) for v in found):
            return k, None
        c, alpha, beta = (mpmath.re(v) for v in found)
        size = mpmath.root(abs(c), k)
        line = _near(size * alpha, mpmath.mpf(1)), _near(size * beta, mpmath.mpf(1))
    return k, line if line[0] else None


def _near(v: mpmath.mpf, length: mpmath.mpf) -> Fraction:
    """A simple number near ``v``."""
    most = int(mpmath.ceil(60 / min(length, mpmath.mpf(1))))
    return Fraction(str(mpmath.nstr(v, 25))).limit_denominator(most)


# -- numbers for which the function is not the sum -------------------------------------------------
def exceptions(goal: Sum, states: Sequence[Expr], domain: Domain) -> tuple[Expr, ...] | None:
    """The numbers ``x`` of the set at which a state of the solution has no
    value, or the last one is not the sum of the series; ``None`` when they are
    not found."""
    x = domain.x
    p = read_powers(goal.expr, goal.var)
    if p is None:
        return None
    shorter = min((goal, *(s for s in states if isinstance(s, Sum))), key=_size)
    looked: dict[Expr, None] = {}
    for v in ends_of(domain.where, x):
        looked[v] = None
    for e in (p.front, p.base, *(d for s in states for d in critical(s, x))):
        for v in zeros_of(e, x) or ():
            looked[v] = None
    out: list[Expr] = []
    for v in looked:
        if v.free_symbols() or is_true(domain.where, x, v) is not True:
            continue
        here: dict[Expr, Expr] = {x: v}
        at = [at_number(s, here) for s in states]
        if any(undefined_part(s) is not None for s in at) or not _is_sum(
            shorter, at[-1], here, domain
        ):
            out.append(v)
    return tuple(out)


def at_number(e: Expr, place: Mapping[Expr, Expr]) -> Expr:
    """``e`` with numbers for its letters. ``x^0`` is 1 for ``x = 0`` too, as
    in every power series."""
    if isinstance(e, Pow) and rational_value(e.exp) == 0:
        return Int(1)
    if isinstance(e, Sym):
        return place.get(e, e)
    kids = e.children()
    new = tuple(at_number(c, place) for c in kids)
    out = e if new == kids else e.rebuild(new)
    if isinstance(out, Apply) and len(out.args) == 1 and not out.free_symbols():
        q = exact_value(out.args[0], {})
        if out.fn == "abs" and q is not None:
            return num(abs(q))
        if q is not None and q == _GIVES_ZERO.get(out.fn):
            return Int(0)
    return out


_GIVES_ZERO: Final = {"sin": 0, "tan": 0, "ln": 1, "arctan": 0, "arcsin": 0, "sinh": 0, "tanh": 0}
"""``\\ln 1`` becomes 0: then the terms with ``(\\ln 1)^n`` are 0."""


def critical(e: Expr, x: Sym) -> list[Expr]:
    """What may not be 0 in ``e``: denominators, and the numbers in a
    logarithm."""
    out: list[Expr] = []
    for _, n in e.walk():
        if isinstance(n, Frac):
            out.append(n.den)
        elif isinstance(n, Pow) and (rational_value(n.exp) or 0) < 0:
            out.append(n.base)
        elif isinstance(n, Apply) and n.fn in ("ln", "log"):
            out += [f for a in n.args for f in ((a.num, a.den) if isinstance(a, Frac) else (a,))]
    return [d for d in out if not d.free_of(x)]


def _size(e: Expr) -> int:
    return sum(1 for _ in e.walk())


def _is_sum(goal: Sum, value: Expr, here: dict[Expr, Expr], domain: Domain) -> bool:
    letters = tuple(
        sorted(
            free_letters(value) | free_letters(substitute(goal.expr, here)) - {goal.var},
            key=lambda s: s.name,
        )
    )
    for place in values_of_letters(letters, domain.conditions):
        at = {**here, **place}
        found = _compared(at_number(goal, at), at_number(value, at))
        if found.status not in _OK:
            return False
    return True


def other_conditions(states: Sequence[Expr], x: Sym) -> tuple[Expr, ...]:
    """``a \\ne 0`` for the letters ``a`` other than ``x`` in a
    denominator."""
    out: dict[Expr, None] = {}
    for s in states:
        outside = free_letters(s) - {x}  # not the index of a sum
        for f in (f for _, d in s.walk() if isinstance(d, Frac) for f in _factors(d.den)):
            if free_letters(f) and free_letters(f) <= outside:
                out[Ne(f, Int(0))] = None
    return tuple(out)


def needs(e: Expr, condition: Ne) -> bool:
    """``e`` has no value where ``x \\ne v`` or ``a \\ne 0`` fails."""
    if isinstance(condition.lhs, Sym):
        return undefined_part(at_number(e, {condition.lhs: condition.rhs})) is not None
    return condition in other_conditions([e], Sym(""))


def _factors(e: Expr) -> list[Expr]:
    if isinstance(e, Mul):
        return [f for c in e.factors for f in _factors(c)]
    if isinstance(e, Neg):
        return _factors(e.arg)
    if isinstance(e, Pow) and rational_value(e.exp) is not None:
        return _factors(e.base)
    return [] if isinstance(e, (Int, Const)) else [e]


# -- the steps -------------------------------------------------------------------------------------
def verify_functions(d: Derivation, domain: Domain) -> Derivation:
    """Every step from a power series to its sum verified on the set."""
    goal = d.start
    assert isinstance(goal, Sum)
    at = places(domain, goal)
    return replace(d, steps=tuple(_verified(s, domain, at) for s in d.steps))


def _verified(step: Step, domain: Domain, at: list[dict[Expr, Expr]]) -> Step:
    children = tuple(_verified(c, domain, at) for c in step.children)
    found = check_equal(step.before, step.after, domain, at)
    return replace(step, children=children, verification=found)


def check_equal(a: Expr, b: Expr, domain: Domain, at: list[dict[Expr, Expr]]) -> Verification:
    """``a = b`` on the set."""
    limits = domain.relations()
    if not (has_series(a) or has_series(b)):
        found = equivalent(a, b, None, limits)
        if found.status is not VStatus.UNKNOWN:
            return found
        return check_at(a, b, at)
    numbers = check_at(a, b, at)
    if numbers.status is not VStatus.NUMERIC:
        return numbers
    proof = check_functions(a, b, lambda u, v: equivalent(u, v, None, limits), domain.converges)
    return numbers if proof is None else replace(proof, method=f"{proof.method}; {numbers.method}")


def check_at(a: Expr, b: Expr, at: list[dict[Expr, Expr]]) -> Verification:
    """``a = b`` at the given numbers."""
    agreed = 0
    for place in at:
        found = _compared(at_number(a, place), at_number(b, place))
        if found.status is VStatus.FAILED:
            return replace(found, method=f"at {_shown(place)}: {found.method}")
        agreed += found.status in _OK
    if agreed < min(ENOUGH, len(at)) or not agreed or agreed < len(at):
        return Verification(VStatus.UNKNOWN, f"only {agreed} of {len(at)} numbers decided")
    return Verification(VStatus.NUMERIC, f"proven enclosures at {agreed} places")


def _compared(a: Expr, b: Expr) -> Verification:
    """Two numbers."""
    for side in (a, b):
        if undefined_part(side) is not None:
            return Verification(VStatus.FAILED, "a side has no value")
    if has_series(a) or has_series(b):
        found = check_values(a, b, equivalent)
        if found is not None:
            return found
    return equivalent(a, b)


def _shown(place: dict[Expr, Expr]) -> str:
    with mpmath.workdps(_DPS):
        return ", ".join(
            f"{s.name} = {mpmath.nstr(mp_value(v, {}), 8)}"  # type: ignore[attr-defined]
            for s, v in place.items()
        )


__all__ = [
    "Domain",
    "check_at",
    "check_equal",
    "critical",
    "exceptions",
    "needs",
    "other_conditions",
    "places",
    "verify_functions",
]
