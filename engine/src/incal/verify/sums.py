r"""The certificate of finite sums and products (ADR-0019 §6): induction.

``\sum_{k=1}^{n} t(k) = F(n)`` holds for every whole ``n \ge s`` when

* it holds at ``n = s`` (the sum is added up exactly), and
* ``F(n+1) - F(n) = t(n+1)`` for every ``n \ge s``.

A product uses ``F(n+1) = F(n) \cdot t(n+1)``. Comparing a few values of
``n`` is not a proof: :func:`incal.verify.equivalent` reports ``numeric``
for a sum with a letter in its bounds unless one of these holds.

**Several sums in one equality** (``\sum (a_k + b_k) = \sum a_k + \sum
b_k``): each sum is a letter of its own, with the rule for how it changes
from ``n`` to ``n + 1``. The equality is solved for one of them, ``S =
F(n, others)``, and the step is checked for arbitrary values of the others.

**Bounds** ``\alpha n + \beta`` (``2n``, ``n - 1``, also below, and ``-n``)
add or take away ``|\alpha|`` terms per step. For any other upper bound ``U`` the more general
equality with a letter for ``U`` is proven (``\sum_{k=1}^{n^2} k``).

**Terms with** ``n`` **in them** (``\sum_{k=1}^{n} nk``): the more general
equality with a new letter for the ``n`` in the bounds is tried. When that
is false (``\sum_{k=0}^{n} \binom{n}{k} = 2^n``) the certificate is a recurrence
for the sum (:mod:`incal.verify.telescoping`). Two sums with the same terms are
compared term by term (:mod:`incal.verify.same_terms`).

The step is an equality of ordinary expressions at whole numbers. It is
evaluated exactly at :data:`STEPS` successive ``n`` (the ones after the
start, so also where an expression with few terms is special) for several
values of the other letters. Two rational functions of ``n`` whose degrees
add up to less than that are then equal everywhere. Terms that are not
rational (``\ln k``) are compared with 50 digits: ``numeric``.
"""

from __future__ import annotations

import random
from collections.abc import Callable, Iterator, Mapping
from dataclasses import dataclass, field
from fractions import Fraction
from itertools import chain, count, islice, pairwise
from typing import Any, Final

import mpmath

from incal.algebra import poly
from incal.algebra.factorials import COMBINED, difference
from incal.algebra.terms import Options, normalize, read_sum, write_sum
from incal.core.steps import Verification, VStatus
from incal.ir.build import add, num, sub
from incal.ir.nodes import (
    BigOperator,
    Domain,
    Expr,
    Frac,
    Ge,
    Int,
    Le,
    Ne,
    Product,
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.verify.evaluate import MAX_TERMS, exact_value, mp_value
from incal.verify.row_differences import over_a_row
from incal.verify.same_terms import same_terms
from incal.verify.sum_ranges import same_places
from incal.verify.sum_terms import undefined_term
from incal.verify.telescoping import by_recurrence, least_value_of

STEPS: Final = 30
"""Successive ``n`` at which the step from ``n`` to ``n + 1`` is checked."""
MORE_STEPS: Final = 8
"""The same for the second and later values of the other letters."""
PLACES: Final = 6
"""Values of the other letters (when there are any)."""
SPARE: Final = 4
"""Values that a polynomial through the others has to meet."""
EXACT_STEPS: Final = 12
"""Exact comparisons a proof needs at least; with fewer it is ``numeric``."""
MAX_SLOPE: Final = 6
"""The largest ``\\alpha`` of a bound ``\\alpha n + \\beta``."""
MAX_START: Final = 60
MAX_BITS: Final = 5_000
DIGITS: Final = 50
CLOSE: Final = mpmath.mpf(10) ** -25

Compare = Callable[[Expr, Expr], Verification]
Number = Any
"""A :class:`~fractions.Fraction`, or an mpmath number in the numeric mode."""

_ORDER: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)
_ACCEPTED: Final = (VStatus.NUMERIC, VStatus.PASSED)


def has_open_sum(e: Expr) -> bool:
    """A finite sum or product with a letter in its bounds occurs in ``e``."""
    return any(isinstance(n, BigOperator) and _is_open(n) for _, n in e.walk())


def _is_open(s: BigOperator) -> bool:
    return not s.is_infinite and bool(s.lower.free_symbols() or s.upper.free_symbols())


def with_open_bounds(a: Expr, b: Expr) -> tuple[Expr, Expr] | None:
    """``a = b`` with a letter for the upper bound of its sums with very many
    terms: ``\\sum_{k=1}^{5000} k = \\frac{5000 \\cdot 5001}{2}`` follows from
    ``\\sum_{k=1}^{N} k = \\frac{N(N+1)}{2}`` for every ``N``."""
    uppers = [
        int(high)
        for e in (a, b)
        for _, s in e.walk()
        if isinstance(s, BigOperator)
        and (low := rational_value(s.lower)) is not None
        and (high := rational_value(s.upper)) is not None
        and high - low >= MAX_TERMS
    ]
    if not uppers:
        return None
    top, new = uppers[0], _fresh(a, b)

    def general(e: Expr) -> Expr:
        if isinstance(e, Int) and abs(e.value - top) <= NEAR:
            return add(new, num(Fraction(e.value - top))) if e.value != top else new
        kids = e.children()
        new_kids = tuple(general(c) for c in kids)
        return e if new_kids == kids else e.rebuild(new_kids)

    return general(a), general(b)


NEAR: Final = 3
"""5001 next to a bound 5000 is ``N + 1``."""


def proven(
    a: Expr, b: Expr, compare: Compare, conditions: tuple[Expr, ...] = ()
) -> Verification | None:
    """The proof of ``a = b`` for every whole value of the letters in the
    bounds, or ``None`` when this module finds none (which does not mean
    that the equality is false). ``compare`` decides the parts without such
    sums."""
    if a == b:
        return Verification(VStatus.PASSED, "identical")
    if not has_open_sum(a) and not has_open_sum(b):
        v = compare(a, b)
        return v if v.status in _ACCEPTED else None
    found = _proof(a, b, compare, conditions)
    if found is not None and found.status is VStatus.PASSED:
        place = _differs_at(a, b, conditions)
        if place is not None:
            return Verification(VStatus.FAILED, f"values differ at {place}")
    return found


def _proof(a: Expr, b: Expr, compare: Compare, conditions: tuple[Expr, ...]) -> Verification | None:
    found = _part_by_part(a, b, compare, conditions) or _by_induction(a, b, conditions)
    if found is not None and found.status is VStatus.PASSED:
        return found
    return (
        same_places(a, b, compare, conditions)
        or _moved_index(a, b, compare)
        or over_a_row(a, b, compare, conditions)
        or same_terms(a, b, conditions)
        or by_recurrence(a, b, conditions)
        or found
    )


FARTHEST: Final = 200
"""Places of constants are looked at up to here."""
MOST_PLACES: Final = 16
NESTED_PLACES: Final = 5
"""First values at which a sum inside another one may lack a value."""


def _differs_at(a: Expr, b: Expr, conditions: tuple[Expr, ...]) -> str | None:
    r"""A proof looks at the first values of ``n``. Constants can make a
    difference later: ``\frac{n-45}{n-45}`` has no value at 45, and
    ``\binom{n}{70}`` is 0 before 70. Both sides are compared at these places."""
    from incal.verify.check import (  # noqa: PLC0415 - cycle
        _draw,
        conditions_hold,
        seed_for,
    )
    from incal.verify.denominators import denominators, zero_from  # noqa: PLC0415 - cycle

    letters = sorted(
        {s for e in (a, b) for s in free_letters(e)}, key=lambda s: (s.name, s.domain.value)
    )
    nodes = [x for e in (a, b) for _, x in e.walk()]
    bounds = [c for x in nodes if isinstance(x, BigOperator) for c in (x.lower, x.upper)]
    moving = [s for s in letters if any(not c.free_of(s) for c in bounds)]
    if len(moving) != 1:
        return None
    (n,) = moving
    first = least_value_of(n, conditions)
    constants = {abs(v) for x in nodes if isinstance(x, Int) and (v := x.value)}
    slopes = {c for c in constants if c <= MAX_SLOPE} | {1}
    places = {c // s for c in constants for s in slopes if c % s == 0 and c // s <= FARTHEST}
    if any(
        isinstance(y, BigOperator)
        for x in nodes
        if isinstance(x, BigOperator)
        for _, y in x.expr.walk()
    ):
        places |= set(range(first, first + NESTED_PLACES))
    for e in (a, b):
        for d in denominators(e, n, first):
            if d.n == n and set(d.e.free_symbols()) <= {n}:
                places |= {v for v in (zero_from(d),) if v is not None}
    rng = random.Random(seed_for(a, b) + 5)
    about = tuple(c for c in conditions if set(c.free_symbols()) <= set(letters))
    with mpmath.workdps(DIGITS):
        for v in sorted((v for v in places if v >= first), reverse=True)[:MOST_PLACES]:
            env = {s: _draw(rng, s) for s in letters} | {n: Fraction(v)}
            if not conditions_hold(about, env):
                continue
            verdict = _agree(a, b, env)
            if verdict is None and len(letters) == 1:
                verdict = _no_value(a, b, env)
            if verdict is False:
                return ", ".join(f"{s.name}={env[s]}" for s in letters)
    return None


def _part_by_part(
    a: Expr, b: Expr, compare: Compare, conditions: tuple[Expr, ...]
) -> Verification | None:
    """Equal parts in the same places: ``\\frac{1}{n} \\sum k`` and
    ``\\frac{1}{n} \\cdot \\frac{n(n+1)}{2}``; also the terms of two sums
    with the same index and bounds."""
    ka, kb = a.children(), b.children()
    if a.head() != b.head() or len(ka) != len(kb) or not ka:
        return None
    if isinstance(a, BigOperator):
        if ka[1:] != kb[1:] or _lacks_a_term(a, b):
            return None
        if not a.is_infinite:
            conditions = (*conditions, Ge(a.var, a.lower), Le(a.var, a.upper))
    found: list[Verification] = []
    for x, y in zip(ka, kb, strict=True):
        if x != y:
            v = proven(x, y, compare, conditions)
            if v is None:
                return None
            found.append(v)
    worst = min((v.status for v in found), key=_ORDER.index)
    return Verification(worst, "; ".join(dict.fromkeys(v.method for v in found)))


def _moved_index(a: Expr, b: Expr, compare: Compare) -> Verification | None:
    r"""The same terms counted from another place, or backwards: ``\sum_{k=-n}^{n}
    \binom{2n}{n+k} = \sum_{k=0}^{2n} \binom{2n}{k}``."""
    if not isinstance(a, BigOperator) or not isinstance(b, BigOperator) or type(a) is not type(b):
        return None
    if a.is_infinite or b.is_infinite or _lacks_a_term(a, b):
        return None
    if a.var != b.var and not a.expr.free_of(b.var):
        return None
    if difference(sub(a.upper, a.lower), sub(b.upper, b.lower)) != 0:
        return None
    for place in (
        add(b.var, sub(a.lower, b.lower)),
        sub(add(a.lower, b.upper), b.var),
    ):
        moved = substitute(a.expr, {a.var: place})
        if normalize(moved, COMBINED) == normalize(b.expr, COMBINED):  # \sqrt{n - (n - k)}
            v = Verification(VStatus.PASSED, "identical")
        else:
            v = compare(moved, b.expr)
        if v.status is VStatus.PASSED:
            return Verification(
                v.status, f"the same terms, counted from another index ({v.method})"
            )
    return None


def _lacks_a_term(*sides: Expr) -> bool:
    r"""A sum with an undefined term has no value: ``\frac{k^2}{k} = k``
    says nothing about sums from ``k = 0`` on."""
    return any(isinstance(s, BigOperator) and undefined_term(s) is not None for s in sides)


# -- the equality with its sums as letters ---------------------------------------------------
@dataclass(frozen=True)
class _Moving:
    """A sum or product ``S`` as the letter ``atom``, with its bounds as
    functions of the induction variable: ``lower = p·n + lower0`` and
    ``upper = q·n + upper0``."""

    node: BigOperator
    atom: Sym
    p: int
    lower0: Expr
    q: int
    upper0: Expr


@dataclass(frozen=True)
class _Claim:
    """``a = b`` with the sums replaced by letters, to be proven for every
    whole ``n`` from some start on."""

    a: Expr
    b: Expr
    whole_a: Expr
    whole_b: Expr
    n: Sym
    sums: tuple[_Moving, ...]


def _by_induction(a: Expr, b: Expr, conditions: tuple[Expr, ...]) -> Verification | None:
    for x, y, n in _variants(a, b):
        claim = _claim(x, y, n)
        if claim is None:
            continue
        # conditions on a letter that the variant replaced say nothing here
        found = _prove(claim, conditions if (x, y) == (a, b) else _without(conditions, n))
        if found is not None:
            return found
    return None


def _without(conditions: tuple[Expr, ...], n: Sym) -> tuple[Expr, ...]:
    return tuple(c for c in conditions if c.free_of(n))


def outer_sums(e: Expr) -> Iterator[BigOperator]:
    """The sums and products of ``e`` that are not inside another one."""
    if isinstance(e, BigOperator):
        yield e
        return
    for c in e.children():
        yield from outer_sums(c)


def _variants(a: Expr, b: Expr) -> Iterator[tuple[Expr, Expr, Sym]]:
    """The equality with each letter of the bounds as the variable of the
    induction; then more general ones (see the module docstring)."""
    sums = list(dict.fromkeys((*outer_sums(a), *outer_sums(b))))
    letters = dict.fromkeys(
        s
        for bound in (*(u.upper for u in sums), *(u.lower for u in sums))
        for s in bound.free_symbols()
        if s.domain is Domain.INTEGER
    )
    new = _fresh(a, b)
    for n in letters:
        if all(s.expr.free_of(n) for s in sums if _moves(s, n)):
            yield a, b, n
    for n in letters:
        if any(not s.expr.free_of(n) for s in sums if _moves(s, n)):
            yield _rename_bounds(a, n, new), _rename_bounds(b, n, new), new
    for upper in dict.fromkeys(s.upper for s in sums):
        if upper.children() and upper.free_symbols():
            yield _replace(a, upper, new), _replace(b, upper, new), new


def _moves(s: BigOperator, n: Sym) -> bool:
    return not (s.lower.free_of(n) and s.upper.free_of(n))


def _fresh(a: Expr, b: Expr) -> Sym:
    used = {s.name for e in (a, b) for _, s in e.walk() if isinstance(s, Sym)}
    return next(
        Sym(name, Domain.INTEGER)
        for name in chain(("N", "M"), (f"N_{i}" for i in count(1)))
        if name not in used
    )


def _rename_bounds(e: Expr, n: Sym, new: Sym) -> Expr:
    """``e`` with ``n`` written ``new`` in the bounds of its outer sums."""
    if isinstance(e, BigOperator):
        lower, upper = _replace(e.lower, n, new), _replace(e.upper, n, new)
        return type(e)(e.expr, e.var, lower, upper, e.meta)
    kids = e.children()
    new_kids = tuple(_rename_bounds(c, n, new) for c in kids)
    return e if new_kids == kids else e.rebuild(new_kids)


def _replace(e: Expr, old: Expr, new: Expr) -> Expr:
    if e == old:
        return new
    kids = e.children()
    new_kids = tuple(_replace(c, old, new) for c in kids)
    return e if new_kids == kids else e.rebuild(new_kids)


def _claim(a: Expr, b: Expr, n: Sym) -> _Claim | None:
    moving: list[_Moving] = []
    atoms: dict[Expr, Expr] = {}
    for i, s in enumerate(dict.fromkeys((*outer_sums(a), *outer_sums(b)))):
        if s.is_infinite or s.var == n:
            return None
        lower, upper = _affine(s.lower, n), _affine(s.upper, n)
        if lower is None or upper is None or upper[0] < lower[0]:
            return None
        if (lower[0] or upper[0]) and not s.expr.free_of(n):
            return None
        atom = Sym(f"{type(s).__name__}#{i}")
        atoms[s] = atom
        moving.append(_Moving(s, atom, *lower, *upper))
    if not any(m.p or m.q for m in moving):
        return None
    letters = [_atoms(e, atoms) for e in (a, b)]
    return _Claim(letters[0], letters[1], a, b, n, tuple(moving))


def _atoms(e: Expr, atoms: Mapping[Expr, Expr]) -> Expr:
    if e in atoms:
        return atoms[e]
    kids = e.children()
    new = tuple(_atoms(c, atoms) for c in kids)
    return e if new == kids else e.rebuild(new)


def _affine(e: Expr, n: Sym) -> tuple[int, Expr] | None:
    """``e = q·n + r`` with a whole ``|q| \\le`` :data:`MAX_SLOPE` and ``r``
    free of ``n``."""
    if e.free_of(n):
        return 0, e
    slope, rest = Fraction(0), []
    for t in read_sum(e, Options(expand=True, combine=True)):
        if t.factors == ((n, Fraction(1)),):
            slope += t.coef
        elif any(isinstance(x, Expr) or not base.free_of(n) for base, x in t.factors):
            return None
        else:
            rest.append(t)
    if slope.denominator != 1 or abs(slope) > MAX_SLOPE:
        return None
    return int(slope), write_sum(rest) if rest else Int(0)


# -- the proof -------------------------------------------------------------------------------
@dataclass(frozen=True)
class _Mode:
    """Exact fractions, or 50-digit numbers where a value is not rational."""

    exact: bool

    def value(self, e: Expr, env: Mapping[Sym, Number]) -> Number | None:
        if self.exact:
            return exact_value(e, env)
        v = mp_value(e, {s: _mp(x) for s, x in env.items()})
        return None if v is None or not mpmath.isfinite(v) else v

    def same(self, u: Number, v: Number) -> bool:
        if self.exact:
            return bool(u == v)
        return bool(abs(u - v) <= CLOSE * max(1, abs(u), abs(v)))

    def zero(self, u: Number, scale: Number) -> bool:
        if self.exact:
            return bool(u == 0)
        return bool(abs(u) <= CLOSE * max(1, abs(scale)))


def _mp(v: Number) -> Number:
    return mpmath.mpf(v.numerator) / v.denominator if isinstance(v, Fraction) else v


_EXACT: Final = _Mode(exact=True)
_NUMERIC: Final = _Mode(exact=False)


def _prove(claim: _Claim, conditions: tuple[Expr, ...]) -> Verification | None:
    with mpmath.workdps(DIGITS):
        places = [_with_room(claim, p, conditions) for p in _places(claim, conditions)]
        if not places:
            return None
        for target in claim.sums:
            found = _prove_for(claim, target, places, conditions)
            if found is not None:
                return found
        return _same_sums(claim, places)


def _places(claim: _Claim, conditions: tuple[Expr, ...]) -> Iterator[dict[Sym, Fraction]]:
    """Values of the letters other than the induction variable that satisfy
    the conditions on them."""
    from incal.verify.check import (  # noqa: PLC0415 - cycle
        _draw,
        _sampled_symbols,
        conditions_hold,
        seed_for,
    )

    letters = sorted(
        {s for e in (claim.whole_a, claim.whole_b) for s in _sampled_symbols(e)} - {claim.n},
        key=lambda s: (s.name, s.domain.value),
    )
    if not letters:
        yield {}
        return
    rng = random.Random(seed_for(claim.whole_a, claim.whole_b) + 2)
    about = tuple(
        c for c in conditions if set(c.free_symbols()) <= set(letters) and not isinstance(c, Ne)
    )
    draws = ({s: _draw(rng, s) for s in letters} for _ in range(40 * PLACES))
    yield from islice((d for d in draws if conditions_hold(about, d)), PLACES)


def _with_room(
    claim: _Claim, place: dict[Sym, Fraction], conditions: tuple[Expr, ...]
) -> dict[Sym, Fraction]:
    r"""``place`` with larger whole numbers when the conditions limit the
    induction variable from above: ``\prod_{k=0}^{m-1} (n-k) =
    \frac{n!}{(n-m)!}`` holds for ``m \le n``, so ``n`` has to be large
    enough for all the steps."""
    first = _start(claim, place)
    if first is None or _allowed(claim, place, conditions, first + STEPS + 1):
        return place
    wide = {
        s: v + 2 * STEPS if s.domain is Domain.INTEGER and v.denominator == 1 else v
        for s, v in place.items()
    }
    return wide if _allowed(claim, wide, conditions, first + STEPS + 1) else place


def _allowed(
    claim: _Claim, place: Mapping[Sym, Fraction], conditions: tuple[Expr, ...], n: int
) -> bool:
    """The conditions with the induction variable in them hold at ``n``."""
    from incal.verify.check import conditions_hold  # noqa: PLC0415 - cycle

    known = {claim.n, *place}
    about = tuple(
        c for c in conditions if not c.free_of(claim.n) and set(c.free_symbols()) <= known
    )
    return conditions_hold(about, {**place, claim.n: Fraction(n)})


def _start(claim: _Claim, place: Mapping[Sym, Fraction]) -> int | None:
    """The first ``n`` from which on no bound pair is the wrong way round
    (an empty sum is allowed)."""
    first: int | None = None
    for m in claim.sums:
        if not (m.p or m.q):
            continue
        lower, upper = exact_value(m.lower0, place), exact_value(m.upper0, place)
        if lower is None or upper is None or (lower.denominator, upper.denominator) != (1, 1):
            return None
        gap = lower - 1 - upper  # (q - p) n >= gap
        if m.q == m.p:
            if gap > 0:
                return None
            continue
        at = -int(-gap // (m.q - m.p))
        first = at if first is None else max(first, at)
    return 0 if first is None else first


@dataclass
class _Tally:
    exact: int = 0
    start: int | None = None
    large: bool = False
    """The numbers have more than :data:`MAX_BITS` digits by now
    (``3^{2^n}``): the steps from here on are compared with 50 digits."""
    coefficients: list[Number] = field(default_factory=list)
    """The factor of the target sum at the successive ``n`` of one place."""


def _prove_for(
    claim: _Claim,
    target: _Moving,
    places: list[dict[Sym, Fraction]],
    conditions: tuple[Expr, ...],
) -> Verification | None:
    """The induction, with the equality solved for the sum ``target``."""
    tally = _Tally()
    never_zero = True
    rng = random.Random(len(places) + STEPS)
    for i, place in enumerate(places):
        s = _base(claim, place, conditions)
        if s is None:
            return None
        tally.start = s if tally.start is None else tally.start
        for j in range(STEPS if i == 0 else MORE_STEPS):
            others = {m.atom: Fraction(rng.randint(1, 12)) for m in claim.sums if m is not target}
            if not _step(claim, target, {**place, **others}, s + j, tally):
                return None
        never_zero = never_zero and never_zero_values(tally.coefficients)
        tally.coefficients.clear()
        tally.large = False
    exact = tally.exact >= EXACT_STEPS and never_zero
    at = f" from {claim.n.name} = {tally.start}" if len(places) == 1 else ""
    how = f"exact, {tally.exact} steps" if exact else f"{DIGITS} digits"
    return Verification(
        VStatus.PASSED if exact else VStatus.NUMERIC,
        f"induction on {claim.n.name}{at} ({how})",
    )


def _base(claim: _Claim, place: Mapping[Sym, Fraction], conditions: tuple[Expr, ...]) -> int | None:
    """The start of the induction: the first ``n``, from the empty sum on,
    where both sides are equal. It is at most the first ``n`` with a term,
    or the first one that satisfies the conditions."""
    first = _start(claim, place)
    if first is None:
        return None
    last = max(first + 1, _first_allowed(claim, place, conditions, first))
    for s in range(first, last + 1):
        env = {**place, claim.n: Fraction(s)}
        for mode in (_EXACT, _NUMERIC):
            u, v = mode.value(claim.whole_a, env), mode.value(claim.whole_b, env)
            if u is not None and v is not None:
                if mode.same(u, v):
                    return s
                break
    return None


def _first_allowed(
    claim: _Claim, place: Mapping[Sym, Fraction], conditions: tuple[Expr, ...], first: int
) -> int:
    allowed = (s for s in range(first, first + MAX_START) if _allowed(claim, place, conditions, s))
    return next(allowed, first)


def _step(claim: _Claim, target: _Moving, env: dict[Sym, Fraction], n: int, tally: _Tally) -> bool:
    """``F(n+1)`` is what the sum becomes when it is ``F(n)`` and goes on by
    its next terms, for ``S = F(n, others)`` from the equality."""
    for mode in (_NUMERIC,) if tally.large else (_EXACT, _NUMERIC):
        verdict = _step_in(claim, target, env, n, mode)
        if verdict is None:
            continue
        holds, coefficient, value = verdict
        tally.large = isinstance(value, Fraction) and _bits(value) > MAX_BITS
        tally.exact += mode.exact
        tally.coefficients.append(coefficient)
        return holds
    return False


def _step_in(
    claim: _Claim, target: _Moving, env: dict[Sym, Fraction], n: int, mode: _Mode
) -> tuple[bool, Number, Number] | None:
    """Whether the step from ``n`` holds, with the factor of the sum there
    and the value of the sum at ``n + 1``."""
    now: dict[Sym, Number] = {**env, claim.n: Fraction(n)}
    solved = _solved(claim, target, now, mode)
    if solved is None:
        return None
    value, c = solved
    after = dict(now)
    after[claim.n] = Fraction(n + 1)
    for m in claim.sums:
        old = value if m is target else now[m.atom]
        new = _advanced(m, old, now, mode)
        if new is None:
            return None
        after[m.atom] = new
    expected = after.pop(target.atom)
    solved = _solved(claim, target, after, mode)
    if solved is None:
        return None
    return mode.same(solved[0], expected), c, expected


def _bits(v: Fraction) -> int:
    return max(v.numerator.bit_length(), v.denominator.bit_length())


def never_zero_values(values: list[Number]) -> bool:
    """The factor ``c(n)`` of the sum, given at successive ``n``, is not 0
    at any later whole number either: it is a polynomial without such a
    root, or 1 over a polynomial. (Where it is 0, the equality says nothing
    about the sum.)"""
    if any(not isinstance(v, Fraction) or v == 0 for v in values):
        return False
    if interpolated([1 / v for v in values]) is not None:
        return True
    p = interpolated(values)
    roots = None if p is None else poly.rational_roots(p)
    return roots is not None and all(r.denominator != 1 or r < 0 for r in roots)


def interpolated(values: list[Fraction]) -> poly.Poly | None:
    """The polynomial with these values at 0, 1, 2, …, when its degree is
    low enough to leave :data:`SPARE` of them as a check."""
    rows, row = [values], values
    while row and any(row):
        row = [b - a for a, b in pairwise(row)]
        rows.append(row)
    if len(row) < SPARE:
        return None
    out: poly.Poly = ()
    falling: poly.Poly = (Fraction(1),)  # x(x-1)…(x-j+1)/j!
    for j, r in enumerate(rows[:-1]):
        out = poly.add(out, poly.scale(falling, r[0]))
        step = (Fraction(-j, j + 1), Fraction(1, j + 1))
        falling = poly.mul(falling, step)
    return out


def _solved(
    claim: _Claim, target: _Moving, env: Mapping[Sym, Number], mode: _Mode
) -> tuple[Number, Number] | None:
    """``(F, c)``: ``a - b = c·S + d`` at this point, and ``S = F = -d/c``."""
    d: list[Number] = []
    for x in (0, 1, 2):
        at = {**env, target.atom: Fraction(x)}
        u, v = mode.value(claim.a, at), mode.value(claim.b, at)
        if u is None or v is None:
            return None
        d.append(u - v)
    c = d[1] - d[0]
    if mode.zero(c, d[0]) or not mode.same(d[2] - d[1], c):
        return None
    return -d[0] / c, c


def _advanced(m: _Moving, old: Number, env: Mapping[Sym, Number], mode: _Mode) -> Number | None:
    """The sum at ``n + 1`` from its value ``old`` at ``n``: ``q`` more
    terms at the top, ``p`` fewer at the bottom (or the other way round when
    these are negative). The new terms come first."""
    if not (m.p or m.q):
        return old
    lower, upper = _EXACT.value(m.node.lower, env), _EXACT.value(m.node.upper, env)
    if lower is None or upper is None:
        return None
    more = [upper + i for i in range(1, m.q + 1)] + [lower - i for i in range(1, -m.p + 1)]
    fewer = [lower + i for i in range(m.p)] + [upper - i for i in range(-m.q)]
    out = old
    for k in more:
        t = mode.value(m.node.expr, {**env, m.node.var: k})
        if t is None:
            return None
        out = out + t if isinstance(m.node, Sum) else out * t
    for k in fewer:
        t = mode.value(m.node.expr, {**env, m.node.var: k})
        if t is None or (isinstance(m.node, Product) and t == 0):
            return None
        out = out - t if isinstance(m.node, Sum) else out / t
    return out


def _same_sums(claim: _Claim, places: list[dict[Sym, Fraction]]) -> Verification | None:
    """Both sides are the same expression in their sums: nothing about the
    sums themselves is used (``2S + S = 3S``)."""
    rng = random.Random(STEPS)
    exact = 0
    for i, place in enumerate(places):
        s = _start(claim, place)
        if s is None:
            return None
        for j in range(STEPS if i == 0 else MORE_STEPS):
            atoms = {m.atom: Fraction(rng.randint(1, 12)) for m in claim.sums}
            env = {**place, **atoms, claim.n: Fraction(s + j)}
            for mode in (_EXACT, _NUMERIC):
                u, v = mode.value(claim.a, env), mode.value(claim.b, env)
                if u is None or v is None:
                    continue
                if not mode.same(u, v):
                    return None
                exact += mode.exact
                break
    if not exact:
        return None
    status = VStatus.PASSED if exact >= EXACT_STEPS else VStatus.NUMERIC
    return Verification(status, "the same sums on both sides")


# -- without a proof ----------------------------------------------------------------------------
def compared(a: Expr, b: Expr, conditions: tuple[Expr, ...] = ()) -> Verification:
    """The values of ``a`` and ``b`` where there is no proof: at
    :data:`STEPS` successive values of the letters in the bounds (each from
    its condition on, else from 1 on), for several values of the other
    letters. Never more than ``numeric``."""
    from incal.verify.check import (  # noqa: PLC0415 - cycle
        _draw,
        _sampled_symbols,
        conditions_hold,
        seed_for,
    )

    letters = sorted(
        {s for e in (a, b) for s in _sampled_symbols(e)}, key=lambda s: (s.name, s.domain.value)
    )
    bounds = {
        s
        for e in (a, b)
        for _, n in e.walk()
        if isinstance(n, BigOperator)
        for bound in (n.lower, n.upper)
        for s in bound.free_symbols()
    }
    whole = [s for s in letters if s in bounds]
    bounds &= set(whole)
    about = tuple(
        c for c in conditions if set(c.free_symbols()) <= set(letters) and not isinstance(c, Ne)
    )
    first = {s: least_value_of(s, conditions) for s in whole}
    rng = random.Random(seed_for(a, b) + 3)
    agreed = 0
    with mpmath.workdps(DIGITS):
        for i in range(MAX_COMPARED):
            env = {s: _draw(rng, s) for s in letters if s not in bounds}
            # successive values for the first letter, near ones for the rest
            env |= {
                s: Fraction(first[s] + (i if j == 0 else max(0, i + rng.randint(-6, 6))))
                for j, s in enumerate(whole)
            }
            if not conditions_hold(about, env):
                continue
            verdict = _agree(a, b, env)
            if verdict is None and len(letters) == 1:
                verdict = _no_value(a, b, env)
            if verdict is False:
                at = ", ".join(f"{s.name}={env[s]}" for s in letters)
                return Verification(VStatus.FAILED, f"values differ at {at}")
            agreed += verdict is True
            if agreed == STEPS:
                break
    if agreed < EXACT_STEPS:
        return Verification(VStatus.UNKNOWN, f"only {agreed} values to compare")
    return Verification(VStatus.NUMERIC, f"compared at {agreed} whole numbers, no proof for all")


MAX_COMPARED: Final = 100


def _no_value(a: Expr, b: Expr, env: Mapping[Sym, Fraction]) -> bool | None:
    """``False`` when one side has an exact value and the other one none at
    all: ``0^n`` for ``n = 0``. A side with a sum in it may only be too long;
    there a denominator has to be 0."""
    for x, y in ((a, b), (b, a)):
        nodes = [z for _, z in y.walk()]
        closed = not any(isinstance(z, BigOperator) for z in nodes) or any(
            isinstance(z, Frac) and exact_value(z.den, env) == 0 for z in nodes
        )
        closed = closed or _ends_too_early(y, env)
        here = [mode.value(y, env) for mode in (_EXACT, _NUMERIC)]
        if closed and here == [None, None] and _EXACT.value(x, env) is not None:
            return False
    return None


def _ends_too_early(e: Expr, env: Mapping[Sym, Fraction], *, inside: bool = False) -> bool:
    r"""A sum inside another one has no value because it ends before it starts:
    ``\sum_{i=1}^{2n} \sum_{j=i+1}^{n} j``, for the last ``i``. The outer sum tells
    for which ``n`` the equality is meant, so it does not count."""
    if not isinstance(e, BigOperator):
        return any(_ends_too_early(c, env, inside=inside) for c in e.children())
    low, high = exact_value(e.lower, env), exact_value(e.upper, env)
    if low is None or high is None:
        return False
    if high < low - 1:
        return inside
    ends = (low, high) if high >= low else ()
    return any(_ends_too_early(e.expr, {**env, e.var: i}, inside=True) for i in ends)


def _agree(a: Expr, b: Expr, env: Mapping[Sym, Fraction]) -> bool | None:
    for mode in (_EXACT, _NUMERIC):
        u, v = mode.value(a, env), mode.value(b, env)
        if u is not None and v is not None:
            return mode.same(u, v)
    return None


__all__ = [
    "compared",
    "has_open_sum",
    "interpolated",
    "never_zero_values",
    "outer_sums",
    "proven",
    "with_open_bounds",
]
