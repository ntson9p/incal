r"""The interval on which the solution with given values holds (ADR-0020 §4).

``y = \frac{1}{1 - x}`` with ``y(0) = 1`` holds for ``x < 1``. The claim has three parts:
the starting place is inside, everything that the formula, its derivative and the
equation need (``1 - x \ne 0``) is met on the whole interval, and at each end one of these
needs fails, so the interval is the largest one.

Several given values belong to one solution only when it holds between their places: ``y =
\frac{1}{1 - x}`` has the value ``-1`` at 2, but the solution with ``y(0) = 1`` ends at 1.

What is needed is known from the parts (:func:`incal.verify.analysis.function_domain`).
That it is met is looked at in many places, and between them where a need comes closest to
failing."""

from __future__ import annotations

from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Final, TypeGuard

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.build import num, sub
from incal.ir.nodes import And, Expr, Ge, Gt, Le, Lt, Ne, Sym
from incal.ir.subst import free_letters, substitute
from incal.verify.analysis import function_domain
from incal.verify.check import conditions_hold, seed_for
from incal.verify.evaluate import Mpc, exact_value, mp_value
from incal.verify.intervals import UnsupportedError, derivative
from incal.verify.odes import Branch, Ode, affine_root, draws, jet, sides
from incal.verify.open_integrals import as_letters
from incal.verify.real_values import undefined_at

DIGITS: Final = 60
PLACES: Final = 160
"""Places between the ends at which the needs are looked at."""
CLOSER: Final = 70
"""Steps towards the place where a need comes closest to failing. A value that is much
smaller after as many steps again goes to 0, also the one of ``\\sqrt[3]{u}``."""
SMALLER: Final = mpmath.mpf(1) / 100
NOTHING: Final = mpmath.mpf(10) ** -15
NEXT: Final = Fraction(1, 10**9)
"""A place next to the starting place."""
SAMPLES: Final = 3
"""Numbers that are tried in place of letters."""
HALVES: Final = 30
"""Steps towards an end, or the place where a condition fails. The last one is far larger
than :data:`NOTHING`: a value right next to a zero would be read as 0."""


@dataclass(frozen=True)
class Way:
    """What has to have a value, and the sides of the equations that have to agree."""

    parts: tuple[Expr, ...]
    sides: tuple[tuple[Expr, Expr], ...]

    def at(self, put: dict[Expr, Expr]) -> Way:
        """With numbers for the letters"""
        pairs = tuple((substitute(a, put), substitute(b, put)) for a, b in self.sides)
        return Way(tuple(substitute(e, put) for e in self.parts), pairs)


type Ways = tuple[Way, ...]


def needed(ode: Ode, branch: Branch) -> Ways:
    """What must have a value for the formula to be a solution, in one of two ways: the
    formula ``f``, its derivatives, and the sides of the equation with these; or ``f`` and the
    lower derivatives, the highest one ``g(x, f, f', …)`` that the equation gives, and the
    sides with this one. The second is enough because a continuous function whose derivative
    is continuous next to a place has it there too: ``y = \\frac{3}{4}x\\sqrt[3]{x}`` at 0,
    where the rule for the derivative of ``\\sqrt[3]{x}`` divides by 0."""
    f = branch.formula
    if f is None:
        raise UnsupportedError("a solution that is no formula")
    n = ode.orders[0]
    rows = branch.derivatives(n)
    lower: dict[Expr, Expr] = {jet(branch.name, k): e for k, e in enumerate(rows[:-1])}
    ((lhs, rhs),) = sides(ode)
    out = []
    for rate in (rows[-1], slope_from(lhs, rhs, jet(branch.name, n))):
        if rate is not None:
            top = substitute(rate, lower)
            put = {**lower, jet(branch.name, n): top}
            pair = (substitute(lhs, put), substitute(rhs, put))
            a, b = as_letters(pair, ode.x)
            out.append(Way((*rows[:-1], top, *pair), ((a, b),)))
    return tuple(out)


def slope_from(lhs: Expr, rhs: Expr, p: Sym) -> Expr | None:
    """``g(x, y)`` when the equation says ``y' = g(x, y)``."""
    if lhs == p and rhs.free_of(p):
        return rhs
    return affine_root(sub(lhs, rhs), p)


def largest_interval(ways: Ways, x: Sym, at: Expr, where: Expr) -> Verification:
    """``where`` is the largest open interval around ``at`` on which the parts have
    values; ``x \\ge a`` starts at ``at``."""
    with mpmath.workdps(DIGITS):
        lo, hi = _ends((where,), x)
        start = _number(at)
        from_start = _from_start(where, at, x)
        if from_start is not None:
            if start != (lo if isinstance(from_start, Ge) else hi):
                return _failed("the interval does not start at the starting place")
        elif not lo < start < hi:
            return _failed("the starting place is outside the interval")
        return largest_from(ways, x, start, (lo, hi))


def largest_around(ode: Ode, branch: Branch, at: Expr, where: Expr) -> Verification:
    """The same for a formula or a place with letters: ``r > 0`` for ``\\ln r`` around ``r =
    a`` with ``a > 0``"""
    ways = needed(ode, branch)
    if not free_letters(at):
        return largest_interval(ways, ode.x, at, where)
    return _for_letters(
        ode,
        (at, where),
        lambda put: largest_interval(
            tuple(w.at(put) for w in ways), ode.x, substitute(at, put), substitute(where, put)
        ),
    )


def largest_from(ways: Ways, x: Sym, start: Mpc, ends: tuple[Mpc, Mpc]) -> Verification:
    """The parts have values between the ends, and the interval cannot be larger. Nothing is
    said about an end that is the starting place."""
    lo, hi = ends
    with mpmath.workdps(DIGITS):
        needs = _needs(ways, x)
        if not any(all(_is_met(need, lo, hi) for need in way) for way in needs):
            return _failed("the formula has no value in a place of the interval")
        for end, out in ((lo, -1), (hi, 1)):
            if end == start or not mpmath.isfinite(end) or _all_fail_at(needs, end):
                continue
            if _works_beside(ways, needs, x, end, out):
                return _failed("the interval can be larger")
    return Verification(VStatus.NUMERIC, f"{len(needs[0])} conditions at {PLACES} places")


def one_side(ode: Ode, branch: Branch, at: Expr, where: Expr) -> Verification:
    """The formula solves the equation from the starting place on, and not on the other
    side of it: ``y = \\frac{x^2}{4}`` for ``y' = \\sqrt y`` with ``y(0) = 0``."""
    from_start = _from_start(where, at, ode.x)
    if from_start is None:
        raise UnsupportedError("a condition of another form")
    ways = needed(ode, branch)
    out = -1 if isinstance(from_start, Ge) else 1
    with mpmath.workdps(DIGITS):
        if _works_beside(ways, _needs(ways, ode.x), ode.x, _number(at), out):
            return _failed("the formula holds on the other side too")
    return largest_interval(ways, ode.x, at, where)


def from_edge(ode: Ode, branch: Branch, at: Expr, where: Expr) -> Verification:
    """The equation has no value at the starting place, an end of the interval, and the
    formula has one: ``y = \\sqrt x + 1`` for ``y' = \\frac{1}{2\\sqrt x}`` with ``y(0) = 1``."""
    if branch.formula is None or not _is_edge(ode, at):
        raise UnsupportedError("an equation with a value at the starting place")
    with mpmath.workdps(DIGITS):
        start = _number(at)
        both = [Gt(ode.x, at), Lt(ode.x, at)] if where == Ne(ode.x, at) else [where]
        if mp_value(branch.formula, {ode.x: start}) is None:
            return _failed("the formula has no value at the starting place")
        checks = []
        for one in both:
            lo, hi = _ends((one,), ode.x)
            if start not in {lo, hi}:
                return _failed("the starting place is no end of the interval")
            inside = start + (1 if start == lo else -1) * mpmath.mpf(10) ** -9
            checks.append(largest_from(needed(ode, branch), ode.x, inside, (lo, hi)))
        return next((c for c in checks if c.status is VStatus.FAILED), checks[0])


def _is_edge(ode: Ode, at: Expr) -> bool:
    """The equation has no value at the starting place."""
    ((lhs, rhs),) = sides(ode)
    put: dict[Expr, Expr] = {jet(ode.names[0], g.order): g.value for g in ode.given if g.at == at}
    given = jet(ode.names[0], 0) in put
    return given and undefined_at(substitute(sub(lhs, rhs), {ode.x: at, **put}), {}) is not None


def _from_start(where: Expr, at: Expr, x: Sym) -> Ge | Le | None:
    """``x \\ge a`` with the starting place ``a``, also in ``a \\le x < b``."""
    for c in where.items if isinstance(where, And) else (where,):
        if isinstance(c, (Ge, Le)) and {c.lhs, c.rhs} == {x, at}:
            return Ge(x, at) if isinstance(c, Ge) == (c.lhs == x) else Le(x, at)
    return None


def on_one_interval(ode: Ode, branch: Branch, conditions: Sequence[Expr]) -> Verification:
    """The places of the given values are in one interval on which the solution holds. With
    no condition on ``x``, it holds everywhere."""
    places = tuple(dict.fromkeys(g.at for g in ode.given))
    if not places:
        return Verification(VStatus.PASSED, "no values are given")
    if branch.formula is None:
        if len(places) > 1:
            raise UnsupportedError("a relation with several places")
        return Verification(VStatus.PASSED, "one place on a relation")
    where = [c for c in conditions if not c.free_of(ode.x)]
    known = {ode.x}
    (formula,) = as_letters((branch.formula,), ode.x)
    known |= {*formula.free_symbols()} - {*branch.formula.free_symbols()}
    if any({*e.free_symbols()} - known for e in (formula, *places, *where)):
        several = len(places) > 1
        if several and (where or not always(needed(ode, branch), ode.x)):
            return _with_numbers(ode, branch, places, where)
        if where and not starts_inside(ode, where, places[0]):
            return Verification(VStatus.FAILED, "the starting place is outside")
        return Verification(VStatus.PASSED, "one place, or a formula that always has a value")
    if where == [Ne(ode.x, places[0])]:
        return from_edge(ode, branch, places[0], where[0])
    return on_interval(
        needed(ode, branch), ode.x, places, where, is_edge=lambda at: _is_edge(ode, at)
    )


def _with_numbers(
    ode: Ode, branch: Branch, places: Sequence[Expr], where: Sequence[Expr]
) -> Verification:
    """Several places with letters in them or in the formula: ``y(a) = c`` and ``y(b) = d``.
    The places must be in one interval for all numbers in place of the letters, and a few are
    tried."""
    ways = needed(ode, branch)

    def check(put: dict[Expr, Expr]) -> Verification:
        at = tuple(dict.fromkeys(substitute(e, put) for e in places))
        inside = [substitute(c, put) for c in where]
        return on_interval(tuple(w.at(put) for w in ways), ode.x, at, inside)

    return _for_letters(ode, (*places, *where), check)


def _for_letters(
    ode: Ode, about: Sequence[Expr], check: Callable[[dict[Expr, Expr]], Verification]
) -> Verification:
    """The check for a few numbers in place of the letters."""
    letters = {*ode.letters}
    if any(free_letters(e) - {*letters, ode.x} for e in about):
        raise UnsupportedError("an interval with constants")
    seen = 0
    for point in draws(about[0], about[-1], seed_for(about[0], about[-1]), *letters_of(ode)):
        if not conditions_hold(ode.conditions, point):
            continue
        found = check({s: num(q) for s, q in point.items() if s in letters})
        if found.status is VStatus.FAILED:
            return found
        seen += 1
        if seen == SAMPLES:
            break
    if seen < SAMPLES:
        raise UnsupportedError("letters without numbers that fit")
    return Verification(VStatus.NUMERIC, f"an interval for {seen} values of the letters")


def letters_of(ode: Ode) -> tuple[Expr, ...]:
    return (*ode.letters, *ode.conditions)


def starts_inside(ode: Ode, conditions: Sequence[Expr], at: Expr) -> bool:
    """The conditions hold at the starting place or right next to it for some values of the
    letters: ``kt < 2a`` does at ``t = 0`` when ``a > 0``, and ``kt < -2a`` does not."""
    seen = False
    for point in draws(at, at, seed_for(at, conditions[0]), *conditions, *ode.conditions):
        if not conditions_hold(ode.conditions, point):
            continue
        place = exact_value(at, dict(point))
        if place is None:
            return True  # not a number that can be put in
        seen = True
        for aside in (0, NEXT, -NEXT):
            if conditions_hold(tuple(conditions), {**point, ode.x: place + aside}):
                return True
    return not seen


def on_interval(
    ways: Ways,
    x: Sym,
    places: Sequence[Expr],
    where: Sequence[Expr],
    is_edge: Callable[[Expr], bool] = lambda _: False,
) -> Verification:
    """The places are in the interval that the conditions say, and the parts have values
    there. ``is_edge``: the equation has no value at a place, which can be an end then."""
    with mpmath.workdps(DIGITS):
        bounds = [c for c in where if _is_bound(c, x)]
        lo, hi = _ends(bounds, x)
        if len(bounds) < len(where):
            others = [_need(c, x) for c in where if c not in bounds]
            if len(places) > 1:
                raise UnsupportedError("a condition that is no interval")
            return _where_met(_needs(ways, x), others, places[0], (lo, hi))
        strict = {
            _number(c.rhs if c.lhs == x else c.lhs)
            for w in where
            for c in (w.items if isinstance(w, And) else (w,))
            if _is_strict(c)
        }
        for at in places:
            place = _number(at)
            if not lo <= place <= hi or (place in strict and not is_edge(at)):
                return _failed("a given place is outside the interval")
        needs = _needs(ways, x)
        if not any(all(_is_met(need, lo, hi) for need in way) for way in needs):
            return _failed("the formula has no value in a place of the interval")
    return Verification(VStatus.NUMERIC, f"{len(needs[0])} conditions at {PLACES} places")


def always(ways: Ways, x: Sym) -> bool:
    """In one of the ways, every part has a value for every ``x``."""
    return any(_always(way.parts, x) for way in ways)


def _always(parts: Iterable[Expr], x: Sym) -> bool:
    """Every part has a value for every ``x``."""
    return not any(_own(e, x) for e in parts)


def _is_strict(c: Expr) -> TypeGuard[Lt | Gt]:
    return isinstance(c, (Lt, Gt))


def only_one(ode: Ode, branch: Branch) -> Verification:
    """No other solution leaves this one between the given places: there the slope changes
    smoothly with ``y`` (Picard and Lindel\u00f6f)."""
    ((lhs, rhs),) = sides(ode)
    y, p = jet(branch.name, 0), jet(branch.name, 1)
    slope = slope_from(lhs, rhs, p)
    if slope is None:
        raise UnsupportedError("an equation that is not linear in the derivative")
    if slope.free_of(y):
        return Verification(VStatus.PASSED, "a slope that does not change with the function")
    if branch.formula is None:
        raise UnsupportedError("a relation with several places")
    change = substitute(derivative(slope, y), {y: branch.formula})
    needs = _conditions((substitute(slope, {y: branch.formula}), change), ode.x)
    with mpmath.workdps(DIGITS):
        places = [_number(g.at) for g in ode.given]
        lo, hi = min(places), max(places)
        if not all(_is_met(_need(c, ode.x), lo, hi) for c in needs):
            return Verification(VStatus.UNKNOWN, "solutions can be joined between the places")
    return Verification(VStatus.NUMERIC, f"{len(needs)} conditions at {PLACES} places")


def has_values_between(parts: Iterable[Expr], x: Sym, places: Sequence[Expr]) -> bool:
    """The parts have values at the places and between them."""
    whole = [e for e in parts if not e.free_of(x)]
    if any({*e.free_symbols()} - {x} for e in (*whole, *places)):
        return _always(whole, x)
    needs = [_need(c, x) for c in _conditions(whole, x)]
    with mpmath.workdps(DIGITS):
        ends = [_number(at) for at in places]
        lo, hi = min(ends), max(ends)
        inside = lo == hi or all(_is_met(need, lo, hi) for need in needs)
        return inside and not any(_fails_at(need, at) for need in needs for at in ends)


def _is_bound(c: Expr, x: Sym) -> bool:
    """``x < 1``, or ``-1 < x < 1``"""
    if isinstance(c, And):
        return all(_is_bound(p, x) for p in c.items)
    if not isinstance(c, (Lt, Gt, Le, Ge)):
        return False
    return (c.lhs == x and c.rhs.free_of(x)) or (c.rhs == x and c.lhs.free_of(x))


def _where_met(
    needs: list[list[_Need]], others: Sequence[_Need], at: Expr, ends: tuple[Mpc, Mpc]
) -> Verification:
    """Conditions such as ``x^2 + \\tan x + 25 > 0`` hold at the starting place, and wherever
    they hold, the formula solves the equation."""
    lo, hi = ends
    start = _number(at)

    def hold(v: Mpc) -> bool:
        return lo < v < hi and not any(_fails_at(c, v) for c in others)

    if not hold(start):
        return _failed("a condition does not hold at the starting place")
    near = [start + s * mpmath.mpf(2) ** k for k in range(-20, 8) for s in (1, -1)]
    far = [_place(mpmath.mpf(2 * i + 1) / (2 * PLACES), lo, hi) for i in range(PLACES)]
    places = [v for v in (start, *near, *far) if hold(v)]
    places += _last_places(hold, start, sorted((lo, hi, *near, *far)))
    if not any(all(not _fails_at(need, v) for need in way for v in places) for way in needs):
        return _failed("the conditions hold in a place where the formula has no value")
    return Verification(VStatus.NUMERIC, f"the conditions at {len(places)} places")


def _last_places(hold: Callable[[Mpc], bool], start: Mpc, line: Sequence[Mpc]) -> list[Mpc]:
    """The places next to the first ones, on both sides, at which the conditions fail."""
    out = []
    for side in ([v for v in line if v > start], [v for v in reversed(line) if v < start]):
        inside = start
        for v in side:
            if hold(v):
                inside = v
                continue
            outside = v if mpmath.isfinite(v) else inside
            for _ in range(HALVES):
                middle = (inside + outside) / 2
                inside, outside = (middle, outside) if hold(middle) else (inside, middle)
            out.append(inside)
            break
    return out


def _own(e: Expr, x: Sym) -> tuple[Expr, ...]:
    found = function_domain(e, x)
    if found is None:
        raise UnsupportedError("a formula with a part whose domain is not known")
    return found


def _failed(reason: str) -> Verification:
    return Verification(VStatus.FAILED, reason)


def _conditions(parts: Iterable[Expr], x: Sym) -> list[Expr]:
    found: dict[Expr, None] = {}
    for e in dict.fromkeys(parts):
        found |= dict.fromkeys(_own(e, x))
    if any(c.free_symbols() != (x,) for c in found):
        raise UnsupportedError("a formula with letters on an interval")
    return list(found)


def _needs(ways: Ways, x: Sym) -> list[list[_Need]]:
    """The needs of each way whose parts are known."""
    out, unknown = [], None
    for way in ways:
        try:
            out.append([_need(c, x) for c in _conditions(way.parts, x)])
        except UnsupportedError as e:
            unknown = e
    if not out:
        raise unknown or UnsupportedError("a solution without a slope")
    return out


def _works_beside(ways: Ways, needs: list[list[_Need]], x: Sym, end: Mpc, out: int) -> bool:
    """The formula solves the equation also a little further out than the end."""
    sides = ways[0].sides
    found = {s for pair in sides for e in pair for s in e.free_symbols()} - {x}
    letters = sorted(found, key=lambda s: s.name)
    numbers = {s: mpmath.mpf(13 + 4 * i) / 9 for i, s in enumerate(letters)}
    for k in (4, 6, 8):
        at = end + out * mpmath.mpf(10) ** -k
        if any(_fails_at(need, at) for need in needs[0]):
            return False
        for lhs, rhs in sides:
            a, b = mp_value(lhs, {**numbers, x: at}), mp_value(rhs, {**numbers, x: at})
            if a is None or b is None or abs(a - b) > NOTHING * max(1, abs(a), abs(b)):
                return False
    return True


def _all_fail_at(needs: list[list[_Need]], at: Mpc) -> bool:
    """No way works at this place."""
    return all(any(_fails_at(need, at) for need in way) for way in needs)


def _ends(where: Iterable[Expr], x: Sym) -> tuple[Mpc, Mpc]:
    lo, hi = -mpmath.inf, mpmath.inf
    for c in (p for w in where for p in (w.items if isinstance(w, And) else (w,))):
        if not isinstance(c, (Lt, Gt, Le, Ge)) or x not in {c.lhs, c.rhs}:
            raise UnsupportedError("a condition that is no interval")
        small, large = (c.lhs, c.rhs) if isinstance(c, (Lt, Le)) else (c.rhs, c.lhs)
        if large == x:
            lo = max(lo, _number(small))
        else:
            hi = min(hi, _number(large))
    return lo, hi


def _number(e: Expr) -> Mpc:
    v = None if e.free_symbols() else mp_value(e, {})
    if v is None or mpmath.im(v) != 0:
        raise UnsupportedError("an end that is no number")
    return mpmath.re(v)


type _Need = Callable[[Mpc], Mpc | None]
"""A number that has to be positive. For ``u \\ge 0`` this is ``u + 1`` where ``u`` is not
negative."""


def _need(c: Expr, x: Sym) -> _Need:
    if not isinstance(c, (Ne, Gt, Ge, Lt, Le)):
        raise UnsupportedError("a condition of another form")
    gap = sub(c.rhs, c.lhs) if isinstance(c, (Lt, Le)) else sub(c.lhs, c.rhs)
    either_sign, may_be_zero = isinstance(c, Ne), isinstance(c, (Ge, Le))

    def value(at: Mpc) -> Mpc | None:
        v = mp_value(gap, {x: at})
        if v is None or not mpmath.isfinite(v) or abs(mpmath.im(v)) > NOTHING:
            return None
        u = abs(v) if either_sign else mpmath.re(v)
        return u + 1 if may_be_zero and u >= -NOTHING else u

    return value


def _place(t: Mpc, lo: Mpc, hi: Mpc) -> Mpc:
    """From ``0 < t < 1`` to the interval; ``t = 0`` is the end of a half line."""
    if mpmath.isfinite(lo) and mpmath.isfinite(hi):
        return lo + t * (hi - lo)
    far = t / (1 - t)
    if mpmath.isfinite(lo):
        return lo + far
    if mpmath.isfinite(hi):
        return hi - far
    return (2 * t - 1) / (t * (1 - t))


def _is_met(need: _Need, lo: Mpc, hi: Mpc) -> bool:
    """The need is met at many places, more and more of them towards an end, and where it
    comes closest to 0 between them."""

    def at(t: Mpc) -> Mpc | None:
        return need(_place(t, lo, hi))

    places = [mpmath.mpf(2 * i + 1) / (2 * PLACES) for i in range(PLACES)]
    last = [places[0] / 2**k for k in range(1, HALVES)]
    finite = [mpmath.isfinite(end) for end in (lo, hi)]
    places = [*(reversed(last) if any(finite) else ()), *places]
    places += [1 - t for t in last] if all(finite) else []
    values = [at(t) for t in places]
    known = [v for v in values if v is not None and v > 0]
    if len(known) < len(places):
        return False
    if _is_one_number(known):  # 1 + y - (y - x) - x: look at other places, not evenly spaced
        more = [at(mpmath.frac(i * mpmath.phi)) for i in range(1, PLACES)]
        others = [v for v in more if v is not None]
        if len(others) == len(more) and _is_one_number([*known, *others]):
            return True
    for i in range(1, len(places) - 1):
        if known[i] <= known[i - 1] and known[i] <= known[i + 1]:
            least = _least(at, places[i - 1], places[i + 1])
            if least is None or least < NOTHING * max(1, known[i]):
                return False
    return True


def _is_one_number(values: Sequence[Mpc]) -> bool:
    return bool(max(values) - min(values) <= NOTHING * max(values))


def _least(at: Callable[[Mpc], Mpc | None], a: Mpc, b: Mpc) -> Mpc | None:
    """The smallest value between two places with one dip between them."""
    smallest = first = None
    for i in range(2 * CLOSER):
        third = (b - a) / 3
        u, v = at(a + third), at(b - third)
        if u is None or v is None:
            return None
        smallest = min(u, v) if smallest is None else min(smallest, u, v)
        first = smallest if i < CLOSER else first
        a, b = (a, b - third) if u < v else (a + third, b)
    goes_to_0 = smallest is not None and first is not None and smallest < SMALLER * first
    return mpmath.mpf(0) if goes_to_0 else smallest


def _fails_at(need: _Need, end: Mpc) -> bool:
    v = need(end)
    return v is None or v < NOTHING


__all__ = [
    "Way",
    "Ways",
    "always",
    "from_edge",
    "has_values_between",
    "largest_around",
    "largest_interval",
    "needed",
    "on_interval",
    "on_one_interval",
    "one_side",
    "only_one",
    "slope_from",
    "starts_inside",
]
