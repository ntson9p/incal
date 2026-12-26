r"""Checks for the steps to the closed form of a recurrence (P5.7).

A step says what its rule says, and is checked against the recurrence it is
about, not against the way it was found:

* a formula (``rec.general``, ``rec.telescope``, ``rec.result``, …) by the
  certificate of :mod:`incal.verify.recurrences`;
* a recurrence that follows from another one (``b_n = \frac{1}{a_n}``) by putting in
  the meaning of ``b_n`` and working out every later element from the first ones,
  which are letters: both sides then are the same (:class:`_Consequence`);
* the roots of a characteristic equation by dividing them out;
* the steps inside, of an equation, a system or a sum, by their own checks.
"""

from __future__ import annotations

import random
from collections.abc import Callable, Collection, Iterable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from typing import Final

from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import add, mul, neg, num, sub
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Mul,
    Neg,
    Or,
    Pow,
    Root,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.sequences import elements
from incal.ir.subst import free_letters, substitute
from incal.verify.check import SymbolicCheck, equivalent, verify_derivation
from incal.verify.constants import ZERO, UndecidedError, UnsupportedError
from incal.verify.exponential_polynomials import Complex, read
from incal.verify.recurrences import (
    Initial,
    Recurrence,
    element_value,
    identical,
    on_powers,
    one_fraction,
    period_of,
    product,
    put_in,
    same_value,
    satisfied,
    shift,
    value_at,
    verify_formulas,
    worst,
)

_UNDECIDED: Final = (UndecidedError, UnsupportedError)
_FINE: Final = (VStatus.PASSED, VStatus.NUMERIC)


def verify_recurrence(
    d: Derivation,
    rec: Recurrence,
    conditions: tuple[Expr, ...] = (),
    symbolic: SymbolicCheck | None = None,
) -> Derivation:
    """Every step of a solution verified. ``symbolic`` is a second check for
    numbers that agree to 50 digits, as in the steps of an equation."""
    checker = _Checker(rec, conditions, symbolic)
    return replace(d, steps=checker.steps(d.steps))


def items_of(e: Expr) -> tuple[Expr, ...]:
    """The parts of ``a_{n+1} = …,\\ a_0 = 1`` or of a system."""
    if isinstance(e, (And, Or)) or (isinstance(e, Tuple) and "bare" in e.hints()):
        return e.children()
    return (e,)


def problem_in(e: Expr, outer: Recurrence) -> Recurrence:
    """The recurrences and first values that a step states."""
    eqs: list[Eq] = []
    given: list[Initial] = []
    for item in items_of(e):
        if not isinstance(item, Eq):
            raise UnsupportedError("not a recurrence")
        left = item.lhs
        place = rational_value(left.args[0]) if isinstance(left, Apply) else None
        if place is not None and isinstance(left, Apply) and elements(left) == (left,):
            given.append(Initial(left.fn, int(place), item.rhs))
        else:
            eqs.append(item)
    found = [x for eq in eqs for x in elements(eq)]
    letters = dict.fromkeys(s for x in found for s in x.args[0].free_symbols())
    if len(letters) != 1:
        raise UnsupportedError("not a recurrence")
    names = tuple(dict.fromkeys(x.fn for x in found))
    start = outer.start
    if outer.base > 1:
        start = next(j for j in range(30) if outer.base**j >= outer.start)
    if given:
        start = min(i.place for i in given)
    (n,) = letters
    return Recurrence(names, n, tuple(eqs), tuple(given), start, 1, outer.call)


# -- one recurrence from another ----------------------------------------------------------------
@dataclass
class _Consequence:
    """The elements of solutions of ``rec``, worked out from the first ones,
    which are letters."""

    rec: Recurrence
    low: int
    """The offset of the first elements: ``a_{n + low}``."""
    rules: dict[str, tuple[int, int, Expr]] = field(default_factory=dict)
    """The offset of the highest and of the lowest element of the relation for a
    sequence, and the highest one from the others."""
    known: dict[tuple[str, int], Expr] = field(default_factory=dict)

    def __post_init__(self) -> None:
        for eq in self.rec.equations:
            found = _solved(self.rec, eq)
            if found is None:
                raise UnsupportedError("a relation that is not solved for its next element")
            top, value = found
            shifts = [shift(x, self.rec.n) for x in elements(eq)]
            self.rules[top.fn] = (shift(top, self.rec.n), min(shifts), value)

    def at(self, name: str, j: int) -> Expr:
        place = (name, j)
        if place not in self.known:
            rule = self.rules.get(name)
            if rule is None:
                raise UnsupportedError("a sequence without a relation")
            top, lowest, value = rule
            by = j - top
            if lowest + by < self.low:
                self.known[place] = Sym(f"{name}#{j - self.low}")
            else:
                self.known[place] = self.put(value, by)
        return self.known[place]

    def put(self, e: Expr, by: int = 0) -> Expr:
        """``e`` for ``n + by``, with the elements worked out."""
        n = self.rec.n
        new: dict[Expr, Expr] = {
            x: self.at(x.fn, shift(x, n) + by) for x in elements(e) if x.fn in self.rules
        }
        out = substitute(e, new)
        if not by:
            return out
        # the letters for elements do not have n in them
        return substitute(substitute(e, {n: add(n, Int(by))}), _shifted_keys(new, n, by))


def _shifted_keys(new: Mapping[Expr, Expr], n: Sym, by: int) -> dict[Expr, Expr]:
    return {substitute(x, {n: add(n, Int(by))}): v for x, v in new.items()}


def _solved(rec: Recurrence, eq: Eq) -> tuple[Apply, Expr] | None:
    """The highest element of ``eq`` and its value from the others."""
    found = elements(eq)
    highest = max(shift(e, rec.n) for e in found)
    tops = [e for e in found if shift(e, rec.n) == highest]
    if len(tops) != 1:
        return None
    top = tops[0]
    for one, other in ((eq.lhs, eq.rhs), (eq.rhs, eq.lhs)):
        if one == top and other.free_of(top):
            return top, other
        if one == Pow(top, Int(2)) and other.free_of(top) and rec.positive:
            return top, Root(other, Int(2))
    u = Sym("u#")
    d, _ = one_fraction(sub(*(substitute(side, {top: u}) for side in (eq.lhs, eq.rhs))))
    written = _slope_and_rest(d, u)
    if written is not None:
        fronts, rest = written
        return top, _sum_of(_minus(r) for r in rest) if fronts == [Int(1)] else Frac(
            _sum_of(_minus(r) for r in rest), _sum_of(fronts)
        )
    none, one_, two, left = (substitute(d, {u: Int(k)}) for k in (0, 1, 2, -1))
    slope = sub(one_, none)
    letters: dict[Expr, Expr] = {
        e: Sym(f"v#{i}") for i, e in enumerate(x for x in found if x != top)
    }
    for again in (sub(two, one_), sub(none, left)):  # |u| is a line for u > 0 only
        if equivalent(substitute(slope, letters), substitute(again, letters)).status not in _FINE:
            return None
    return top, Frac(neg(none), slope)


def _minus(e: Expr) -> Expr:
    return e.arg if isinstance(e, Neg) else neg(e)


def _slope_and_rest(d: Expr, u: Sym) -> tuple[list[Expr], list[Expr]] | None:
    """What stands before ``u`` in each term with it, and the other terms, when
    ``u`` is just a factor of terms."""
    if d.free_of(u):
        return [], [d]
    if d == u:
        return [Int(1)], []
    if isinstance(d, Neg):
        inner = _slope_and_rest(d.arg, u)
        return (
            None
            if inner is None
            else ([_minus(x) for x in inner[0]], [_minus(x) for x in inner[1]])
        )
    if isinstance(d, Mul):
        kept = [f for f in d.factors if f != u]
        if len(kept) == len(d.factors) - 1 and all(f.free_of(u) for f in kept):
            return [product(*kept)], []
        return None
    if isinstance(d, Add):
        parts = [_slope_and_rest(t, u) for t in d.terms]
        if any(p is None for p in parts):
            return None
        fine = [p for p in parts if p is not None]
        return [x for a, _ in fine for x in a], [x for _, b in fine for x in b]
    return None


def follows(
    rec: Recurrence,
    new: Eq,
    meaning: Mapping[str, Expr],
    conditions: tuple[Expr, ...] = (),
    symbolic: SymbolicCheck | None = None,
) -> Verification:
    """``new`` holds for the solutions of ``rec`` when the elements of other
    sequences are what ``meaning`` says (``b_n = \\frac{1}{a_n}``)."""
    n = rec.n
    put: dict[Expr, Expr] = {
        x: substitute(meaning[x.fn], {n: x.args[0]}) for x in elements(new) if x.fn in meaning
    }
    sides = [substitute(side, put) for side in (new.lhs, new.rhs)]
    offsets = [shift(x, n) for side in sides for x in elements(side)]
    if not offsets:
        return Verification(VStatus.UNKNOWN, "no elements")
    solution = _Consequence(rec, min(offsets))
    lhs, rhs = (solution.put(side) for side in sides)
    letters = {s for e in (lhs, rhs) for s in e.free_symbols() if "#" in s.name}
    positive = any(
        isinstance(x, Root) or (isinstance(x, Apply) and x.fn in ("ln", "log"))
        for e in (lhs, rhs)
        for _, x in e.walk()
    )
    limits: tuple[Expr, ...] = ()
    if positive:
        limits += tuple(Gt(s, Int(0)) for s in sorted(letters, key=lambda s: s.name))
        lhs, rhs = _with_logs(lhs, rhs, letters)
    first = rec.start - min(offsets)
    v = identical(lhs, rhs, n, first, (*conditions, *limits), symbolic)
    return Verification(v.status, f"on every solution ({v.method})")


def _with_logs(lhs: Expr, rhs: Expr, letters: Collection[Sym]) -> tuple[Expr, Expr]:
    """The sides with a letter for the logarithm of each element, where the
    elements stand in logarithms only."""
    a, b = (logs_apart(e, letters) for e in (lhs, rhs))
    left = {s for e in (a, b) for s in e.free_symbols()}
    return (lhs, rhs) if left & set(letters) else (a, b)


def logs_apart(e: Expr, positive: Collection[Sym]) -> Expr:
    """``\\log_b(2x^3) = \\log_b 2 + 3\\log_b x`` for letters that are positive."""
    kids = tuple(logs_apart(c, positive) for c in e.children())
    out = e.rebuild(kids) if kids else e
    if isinstance(out, Apply) and out.fn in ("ln", "log"):
        *base, inside = out.args
        parts = _log_parts(inside, positive)
        if parts is not None:
            return _sum_of(mul(c, _log_of(out.fn, base, x)) for c, x in parts)
    return out


def _log_of(fn: str, base: list[Expr], x: Expr) -> Expr:
    """A letter for the logarithm of a letter."""
    if isinstance(x, Sym):
        return Sym(f"{fn}{base}#{x.name}")
    return Apply(fn, (*base, x))


def _sum_of(terms: Iterable[Expr]) -> Expr:
    kept = list(terms)
    return add(*kept) if len(kept) > 1 else kept[0] if kept else Int(0)


def _log_parts(e: Expr, positive: Collection[Sym]) -> list[tuple[Expr, Expr]] | None:
    """``e`` as a product of powers of positive numbers and letters."""
    if isinstance(e, Mul):
        parts = [_log_parts(f, positive) for f in e.factors]
        return None if None in parts else [x for p in parts if p is not None for x in p]
    if isinstance(e, Frac):
        a, b = (_log_parts(x, positive) for x in (e.num, e.den))
        return None if a is None or b is None else [*a, *((neg(c), x) for c, x in b)]
    if isinstance(e, Pow):
        inner = _log_parts(e.base, positive)
        return None if inner is None else [(mul(e.exp, c), x) for c, x in inner]
    if isinstance(e, Root):
        inner = _log_parts(e.radicand, positive)
        return None if inner is None else [(Frac(c, e.index), x) for c, x in inner]
    q = rational_value(e)
    if q is not None:
        return [] if q == 1 else [(Int(1), e)] if q > 0 else None
    return [(Int(1), e)] if isinstance(e, Sym) and e in positive else None


def same_relation(
    rec: Recurrence,
    before: Sequence[Eq],
    after: Sequence[Eq],
    conditions: tuple[Expr, ...] = (),
    symbolic: SymbolicCheck | None = None,
) -> Verification:
    """The two say the same about the sequences."""
    if len(before) == len(after) == 1:
        found = _proportional(rec, before[0], after[0], conditions, symbolic)
        if found is not None:
            return found
    one, two = (replace(rec, equations=tuple(eqs)) for eqs in (before, after))
    checks = [follows(one, eq, {}, conditions, symbolic) for eq in after]
    checks += [follows(two, eq, {}, conditions, symbolic) for eq in before]
    return worst(checks)


def _proportional(
    rec: Recurrence,
    a: Eq,
    b: Eq,
    conditions: tuple[Expr, ...],
    symbolic: SymbolicCheck | None,
) -> Verification | None:
    """The differences of the sides are the same up to a factor."""
    d1, d2 = (_from_lowest(rec, eq) for eq in (a, b))
    letters = sorted({s for d in (d1, d2) for s in d.free_symbols()}, key=lambda s: s.name)
    rng = random.Random(5)
    at = {s: Fraction(rng.randint(2, 30)) for s in letters}
    u, v = (value_at(d, at) for d in (d1, d2))
    if not isinstance(u, Fraction) or not isinstance(v, Fraction) or not u or not v:
        return None
    found = identical(d1, mul(num(u / v), d2), rec.n, rec.start, conditions, symbolic)
    return found if found.status in _FINE else None


def _from_lowest(rec: Recurrence, eq: Eq) -> Expr:
    """The difference of the sides with letters for the elements, where the
    lowest one is that at ``n``."""
    low = min(shift(x, rec.n) for x in elements(eq))
    here: dict[Expr, Expr] = {rec.n: sub(rec.n, Int(low))} if low else {}
    new: dict[Expr, Expr] = {x: Sym(f"{x.fn}#{shift(x, rec.n) - low}") for x in elements(eq)}
    return substitute(substitute(sub(eq.lhs, eq.rhs), new), here)


# -- the steps ------------------------------------------------------------------------------------
@dataclass
class _Checker:
    """The checks of the steps about one recurrence."""

    rec: Recurrence
    conditions: tuple[Expr, ...]
    symbolic: SymbolicCheck | None = None
    known: dict[str, Expr] = field(default_factory=dict)
    """Formulas that a step before has shown."""

    def steps(self, found: Iterable[Step]) -> tuple[Step, ...]:
        return tuple(self.guarded(s) for s in found)

    def guarded(self, step: Step) -> Step:
        try:
            return self.verified(step)
        except _UNDECIDED as unknown:
            reason = str(unknown)
        except (AssertionError, AttributeError, KeyError, StopIteration, ValueError):
            reason = "a step of another form"
        return step.with_verification(Verification(VStatus.UNKNOWN, reason))

    def verified(self, step: Step) -> Step:
        name = step.rule_id.removeprefix("rec.").replace("-", "_")
        check: Callable[[Step], Step | Verification] = getattr(self, f"_{name}")
        found = check(step)
        return found if isinstance(found, Step) else step.with_verification(found)

    # -- formulas
    def _model(self, *eqs: Expr) -> Recurrence:
        """The relations of a step, without first values."""
        relations = tuple(eq for e in eqs for eq in items_of(e) if isinstance(eq, Eq))
        names = tuple(dict.fromkeys(x.fn for eq in relations for x in elements(eq)))
        return replace(self.rec, names=names, equations=relations, initial=())

    def _formula(self, rec: Recurrence, said: Expr, *, open_: bool = True) -> Verification:
        """``a_n = …`` gives the solutions of ``rec``; letters that ``rec`` does not
        have, and a first element in the formula, stand for any number."""
        formulas: dict[str, Expr] = {}
        firsts: dict[Apply, Sym] = {}
        start = rec.start
        for eq in items_of(said):
            assert isinstance(eq, Eq) and isinstance(eq.lhs, Apply)
            for x in elements(eq.rhs):
                firsts.setdefault(x, Sym(f"{x.fn}#{len(firsts)}"))
                start = _place(x)
            new: dict[Expr, Expr] = dict(firsts.items())
            formulas[eq.lhs.fn] = substitute(eq.rhs, new)
        old = self._letters(rec)
        letters = tuple(firsts.values())
        more = {s for f in formulas.values() for s in free_letters(f)} - old - {*letters}
        constants = (*letters, *sorted(more, key=lambda s: s.name)) if open_ else ()
        limits = self.conditions
        if any(isinstance(x, Root) for eq in rec.equations for _, x in eq.walk()):
            limits += tuple(Ge(c, Int(0)) for c in letters)
        found = verify_formulas(
            replace(rec, start=start), formulas, constants, limits, self.symbolic
        )
        own = [
            self._same_value(element_value(self.rec, formulas[x.fn], _place(x)), letter)
            for x, letter in firsts.items()
            if x.fn in formulas
        ]
        return worst([found, *own])

    def _letters(self, rec: Recurrence) -> set[Sym]:
        found = {rec.n}
        for e in (*rec.equations, *(i.value for i in rec.initial)):
            found |= free_letters(e)
        return found

    def _general(self, s: Step) -> Verification:
        return self._formula(self._model(s.before), s.after)

    _geometric = _arithmetic = _telescope = _power = _general

    def _sum(self, s: Step) -> Verification:
        return self._formula(replace(self.rec, initial=()), s.after)

    _constant_changed = _sum

    def _result(self, s: Step) -> Verification:
        v = self._formula(self.rec, s.after)
        assert isinstance(s.after, Eq) and isinstance(s.after.lhs, Apply)
        self.known[s.after.lhs.fn] = s.after.rhs
        return v

    _back = _back_powers = _result

    def _both(self, s: Step) -> Verification:
        return self._formula(self.rec, s.after)

    def _two_powers(self, s: Step) -> Verification:
        return self._formula(problem_in(s.before, self.rec), s.after)

    def _factor(self, s: Step) -> Step:
        assert isinstance(s.before, Eq) and isinstance(s.after, Eq)
        assert isinstance(s.after.lhs, Apply)
        found = satisfied(
            self._model(s.before),
            s.before,
            {s.after.lhs.fn: s.after.rhs},
            self.conditions,
            self.symbolic,
        )
        return self._with_children(s, found)

    # -- the same formula in another form
    def _work_out(self, s: Step) -> Step:
        # \\prod_{k=0}^{n-1} (m-k) = \\frac{m!}{(m-n)!} for m \\ge n
        stated = tuple(dict.fromkeys(c for x in s.children for c in x.conditions_added))
        inner = replace(self, conditions=(*self.conditions, *stated))
        return self._with_children(s, inner._shifted_sum(s))

    def _shifted_sum(self, s: Step) -> Verification:
        assert isinstance(s.before, Eq) and isinstance(s.after, Eq)
        new: dict[Expr, Expr] = {
            x: Sym(f"{x.fn}#{_place(x)}") for e in (s.before.rhs, s.after.rhs) for x in elements(e)
        }
        places = [_place(x) for x in new if isinstance(x, Apply)]
        for i in self.rec.initial:
            new.setdefault(self.rec.element(i.name, Int(i.place)), i.value)
        first = min(places, default=self.rec.start)
        lhs, rhs = (substitute(e.rhs, new) for e in (s.before, s.after))
        if s.rule_id == "rec.shifted-sum":  # the first value is put in as well
            back: dict[Expr, Expr] = {Sym(f"{i.name}#{i.place}"): i.value for i in self.rec.initial}
            lhs, rhs = (substitute(e, back) for e in (lhs, rhs))
        return self._same(lhs, rhs, first + 1)

    _constant_factor = _shifted_sum

    def _same(self, a: Expr, b: Expr, first: int = 0) -> Verification:
        """The same for every ``n`` from ``first`` on."""
        return identical(a, b, self.rec.n, first, self.conditions, self.symbolic)

    def _same_value(self, a: Expr, b: Expr) -> Verification:
        return same_value(a, b, self.rec.n, self.conditions, self.symbolic)

    def _with_children(self, s: Step, found: Verification) -> Step:
        """The steps inside, of a sum or an equation, by their own checks."""
        letters = _unknowns(s.after)
        one = letters[0] if len(letters) == 1 else None
        many = letters if len(letters) > 1 else ()
        inner = verify_derivation(
            Derivation(s.before, s.after, s.children, 0.0),
            self.symbolic,
            unknown=one,
            unknowns=many,
        )
        return replace(s, children=inner.steps, verification=found)

    # -- one recurrence from another
    def _standard(self, s: Step) -> Verification:
        before, after = (
            [eq for eq in items_of(e) if isinstance(eq, Eq)] for e in (s.before, s.after)
        )
        return same_relation(self.rec, before, after, self.conditions, self.symbolic)

    _express = _standard

    def _name_first(self, s: Step) -> Verification:
        start = self.rec.start
        self.rec = replace(problem_in(s.after, self.rec), positive=self.rec.positive)
        places = [i.place for i in self.rec.initial]
        same = s.before in items_of(s.after) and places == [start]
        status = VStatus.PASSED if same else VStatus.UNKNOWN
        return Verification(status, "a name for the first element")

    def _substitution(self, s: Step) -> Verification:
        meaning = dict(s.bindings)
        new = problem_in(s.after, self.rec)
        checks = [
            follows(self.rec, eq, meaning, self.conditions, self.symbolic) for eq in new.equations
        ]
        values = {(i.name, i.place): i.value for i in self.rec.initial}
        for i in new.initial:
            said = element_value(self.rec, meaning[i.name], i.place)
            put: dict[Expr, Expr] = {x: values[x.fn, _place(x)] for x in elements(said)}
            checks.append(self._same_value(substitute(said, put), i.value))
        return worst(checks)

    def _inner(self, s: Step) -> Step:
        rec = problem_in(s.before, self.rec)
        inner = _Checker(rec, self.conditions, self.symbolic)
        children = inner.steps(s.children)
        found = inner._formula(rec, s.after)
        for eq in items_of(s.after):
            assert isinstance(eq, Eq) and isinstance(eq.lhs, Apply)
            self.known[eq.lhs.fn] = eq.rhs
        return replace(s, children=children, verification=found)

    def _lower(self, s: Step) -> Verification:
        """``a_{n+1} = (n+1)a_n + b_n`` with the formula for ``b_n``, which is
        what ``b_n`` means."""
        ((name, meaning),) = s.bindings
        new = problem_in(s.after, self.rec)
        said = Eq(meaning, self.known[name])
        given = {(i.name, i.place): i.value for i in self.rec.initial}
        if any(given.get((i.name, i.place)) != i.value for i in new.initial):
            return Verification(VStatus.FAILED, "another first element")
        return same_relation(self.rec, [said], new.equations, self.conditions, self.symbolic)

    def _eliminate(self, s: Step) -> Verification:
        new = problem_in(s.after, self.rec)
        checks = [follows(self.rec, eq, {}, self.conditions, self.symbolic) for eq in new.equations]
        values = {(i.name, i.place): i.value for i in self.rec.initial}
        for i in new.initial:
            if (i.name, i.place) in values:
                checks.append(self._same_value(values[i.name, i.place], i.value))
                continue
            rule = _Consequence(self.rec, 0).rules[i.name]
            top, _, value = rule
            here = substitute(value, {self.rec.n: Int(i.place - top)})
            put: dict[Expr, Expr] = {x: values[x.fn, _place(x)] for x in elements(here)}
            checks.append(self._same_value(substitute(here, put), i.value))
        if len({(i.name, i.place) for i in new.initial}) != len(new.initial):
            return Verification(VStatus.FAILED, "two values for one element")
        return worst(checks)

    def _put_other(self, s: Step) -> Verification:
        assert isinstance(s.before, Eq) and isinstance(s.after, Eq)
        assert s.before.lhs == s.after.lhs
        put = put_in(self.rec, s.before.rhs, self.known)
        new: dict[Expr, Expr] = {
            x: Sym(f"{x.fn}#") for e in (put, s.after.rhs) for x in elements(e)
        }
        lhs, rhs = (substitute(e, new) for e in (put, s.after.rhs))
        return self._same(lhs, rhs, self.rec.start + 1)

    def _other(self, s: Step) -> Verification:
        assert isinstance(s.before, Eq) and isinstance(s.after, Eq)
        assert isinstance(s.after.lhs, Apply)
        self.known[s.after.lhs.fn] = s.after.rhs
        return satisfied(self.rec, s.before, self.known, self.conditions, self.symbolic)

    def _powers(self, s: Step) -> Verification:
        (eq,) = self.rec.equations
        new = problem_in(s.after, self.rec)
        (said,) = new.equations
        b, n, m = self.rec.base, self.rec.n, new.n
        depth: dict[Expr, Expr] = {}
        for x in elements(eq):
            q = rational_value(substitute(x.args[0], {n: Int(1)}))
            assert q is not None
            j = next(j for j in range(30) if q * b**j == 1)
            depth[x] = Sym(f"t#{j}")
        own: dict[Expr, Expr] = {x: Sym(f"t#{-shift(x, m)}") for x in elements(said)}
        sides = [
            substitute(on_powers(substitute(side, depth), n, b, 1), {n: m})
            for side in (eq.lhs, eq.rhs)
        ]
        checks = [
            identical(a, substitute(c, own), m, 0, self.conditions, self.symbolic)
            for a, c in zip(sides, (said.lhs, said.rhs), strict=True)
        ]
        for one, two in zip(self.rec.initial, new.initial, strict=True):
            fine = b**two.place == one.place and one.value == two.value
            checks.append(
                Verification(VStatus.PASSED if fine else VStatus.FAILED, "the first value")
            )
        return worst(checks)

    # -- the characteristic equation
    def _split(self, s: Step) -> Verification:
        assert isinstance(s.before, Eq) and isinstance(s.after, Eq)
        old: dict[Expr, Expr] = {}
        both: dict[Expr, Expr] = {}
        new: dict[Expr, Expr] = {}
        for x in elements(s.before):
            p, h = (Sym(f"{letter}#{shift(x, self.rec.n)}") for letter in "ph")
            old[x], both[x] = p, add(p, h)
        for x in elements(s.after):
            new[x] = Sym(f"h#{shift(x, self.rec.n)}")
        one = sub(*(substitute(e, old) for e in (s.before.lhs, s.before.rhs)))
        two = sub(*(substitute(e, both) for e in (s.before.lhs, s.before.rhs)))
        plain = sub(*(substitute(e, new) for e in (s.after.lhs, s.after.rhs)))
        return self._same(sub(two, one), plain)

    def _characteristic(self, s: Step) -> Verification:
        assert isinstance(s.before, Eq) and isinstance(s.after, Eq)
        (r,) = s.after.free_symbols()
        n = self.rec.n
        rec = self._model(s.before)
        lowest = min(shift(x, n) for x in elements(s.before))
        power = Pow(r, n)
        lhs = sub(*(put_in(rec, e, {rec.names[0]: power}) for e in (s.before.lhs, s.before.rhs)))
        rhs = mul(Pow(r, add(n, Int(lowest))), sub(s.after.lhs, s.after.rhs))
        return identical(lhs, rhs, n, 0, (Gt(r, Int(0)),), self.symbolic)

    def _roots(self, s: Step) -> Step:
        assert isinstance(s.before, Eq)
        (r,) = s.before.free_symbols()
        parts = read(sub(s.before.lhs, s.before.rhs), r).parts
        size = max(int(dict(letters).get(r, Fraction(0))) for _, letters in parts)
        left = [Complex(ZERO)] * (size + 1)
        for (_, letters), c in parts.items():
            left[int(dict(letters).get(r, Fraction(0)))] = c
        for item in items_of(s.after):
            assert isinstance(item, Eq) and item.lhs == r
            root = read(item.rhs, r).number
            assert root is not None
            times = 0
            while len(left) > 1 and (divided := _divided(left, root)) is not None:
                left, times = divided, times + 1
            if not times:
                return s.with_verification(Verification(VStatus.FAILED, "not a root"))
        found = Verification(VStatus.PASSED, "all roots, with their multiplicities")
        if len(left) != 1:
            found = Verification(VStatus.FAILED, "a root is missing")
        return self._with_children(s, found)

    def _polar(self, s: Step) -> Verification:
        assert isinstance(s.after, Eq)
        return self._same(s.after.lhs, s.after.rhs)

    # -- one solution by unknown coefficients
    def _particular(self, s: Step) -> Step:
        assert isinstance(s.before, Eq) and isinstance(s.after, Eq)
        assert isinstance(s.after.lhs, Apply)
        rec, name = self._model(s.before), s.after.lhs.fn
        found = satisfied(rec, s.before, {name: s.after.rhs}, symbolic=self.symbolic)
        guess, put, compare, *rest = s.children
        assert isinstance(guess.after, Eq) and isinstance(put.after, Eq)
        form = guess.after.rhs
        letters = tuple(x for x in form.free_symbols() if x != self.rec.n)
        solution = rest[0].after if rest else compare.after
        values: dict[Expr, Expr] = {
            eq.lhs: eq.rhs for eq in items_of(solution) if isinstance(eq, Eq)
        }
        same = self._same(substitute(form, values), s.after.rhs)
        sides = [
            self._same(put_in(rec, a, {name: form}), b)
            for a, b in ((s.before.lhs, put.after.lhs), (s.before.rhs, put.after.rhs))
        ]
        children = [
            guess.with_verification(same),
            put.with_verification(worst(sides)),
            compare.with_verification(_compared(put.after, compare.after, letters, self.rec.n)),
            *(self.guarded(c) for c in rest),
        ]
        return replace(s, children=tuple(children), verification=found)

    def _solve(self, s: Step) -> Step:
        values: dict[Expr, Expr] = {
            eq.lhs: eq.rhs for eq in items_of(s.after) if isinstance(eq, Eq)
        }
        checks = [
            self._same_value(substitute(eq.lhs, values), substitute(eq.rhs, values))
            for eq in items_of(s.before)
            if isinstance(eq, Eq)
        ]
        return self._with_children(s, worst(checks))

    _write = _solve

    # -- constants
    def _constants(self, s: Step) -> Step:
        assert isinstance(s.before, Eq)
        values: dict[Expr, Expr] = {
            eq.lhs: eq.rhs for eq in items_of(s.after) if isinstance(eq, Eq)
        }
        whole = substitute(s.before.rhs, values)
        checks = [
            self._same_value(element_value(self.rec, whole, i.place), i.value)
            for i in self.rec.initial
        ]
        children = [
            c.with_verification(self._values(c, s.before.rhs))
            if c.rule_id == "rec.values"
            else self._write_step(c)
            if c.rule_id == "rec.write"
            else self.guarded(c)
            for c in s.children
        ]
        return replace(s, children=tuple(children), verification=worst(checks))

    def _values(self, s: Step, formula: Expr) -> Verification:
        checks = []
        for given, eq in zip(items_of(s.before), items_of(s.after), strict=True):
            assert isinstance(given, Eq) and isinstance(eq, Eq) and isinstance(given.lhs, Apply)
            at = element_value(self.rec, formula, int(rational_value(given.lhs.args[0]) or 0))
            checks.append(self._same(sub(at, given.rhs), sub(eq.lhs, eq.rhs)))
        return worst(checks)

    def _write_step(self, s: Step) -> Step:
        pairs = zip(items_of(s.before), items_of(s.after), strict=True)
        checks = [
            self._same_value(a.rhs, b.rhs)
            for a, b in pairs
            if isinstance(a, Eq) and isinstance(b, Eq) and a.lhs == b.lhs
        ]
        return s.with_verification(worst(checks))

    def _period(self, s: Step) -> Verification:
        found = period_of(self.rec, 60)
        again, *given = items_of(s.after)
        if found is None:
            return Verification(VStatus.UNKNOWN, "no period found")
        period, values = found
        assert isinstance(again, Eq) and isinstance(again.lhs, Apply)
        fine = (
            shift(again.lhs, self.rec.n) == period
            and again.rhs == self.rec.element(again.lhs.fn, self.rec.n)
            and [eq.rhs for eq in given if isinstance(eq, Eq)] == list(values[:period])
        )
        return Verification(
            VStatus.PASSED if fine else VStatus.FAILED, "the elements worked out until they repeat"
        )

    def _fixed_point(self, s: Step) -> Step:
        rec = self._model(s.before)
        checks = [
            satisfied(rec, eq, dict.fromkeys(rec.names, item.rhs), self.conditions, self.symbolic)
            for eq in rec.equations
            for item in items_of(s.after)
            if isinstance(item, Eq)
        ]
        return self._with_children(s, worst(checks))

    _fixed_points = _fixed_point


def _place(x: Apply) -> int:
    """``3`` for ``a_3``."""
    q = rational_value(x.args[0])
    assert q is not None
    return int(q)


def _unknowns(said: Expr) -> tuple[Sym, ...]:
    """The letters that an answer gives values for."""
    found = [eq.lhs for eq in items_of(said) if isinstance(eq, Eq)]
    return tuple(dict.fromkeys(x for x in found if isinstance(x, Sym)))


def _divided(p: list[Complex], root: Complex) -> list[Complex] | None:
    """``p`` over ``r - root``, or ``None`` when there is a remainder."""
    out: list[Complex] = []
    carry = Complex(ZERO)
    for c in reversed(p):
        carry = carry * root + c
        out.append(carry)
    return list(reversed(out[:-1])) if out[-1].is_nothing else None


def _compared(put: Eq, said: Expr, letters: tuple[Sym, ...], n: Sym) -> Verification:
    """The equations say that every coefficient of ``n^k \\rho^n`` in the
    difference of the sides is 0, and nothing more."""
    rows: list[dict[Sym | None, Complex]] = []
    groups: dict[tuple[Complex, Fraction], dict[Sym | None, Complex]] = {}
    for (rho, powers), c in read(sub(put.lhs, put.rhs), n).parts.items():
        known = dict(powers)
        k = Fraction(known.pop(n, Fraction(0)))
        letter = next(iter(known), None)
        if len(known) > 1 or (letter is not None and letter not in letters):
            raise UnsupportedError("an unknown coefficient that is not linear")
        groups.setdefault((rho, k), {})[letter] = c
    for (rho, _), row in groups.items():
        sign = rho.im.sign()
        if sign < 0:
            continue
        ways: tuple[Callable[[Complex], Complex], ...] = (lambda c: c,)
        if sign:
            ways = (lambda c: Complex(c.re), lambda c: Complex(c.im))
        rows += [_normal({s: way(c) for s, c in row.items()}) for way in ways]
    rows = [r for r in rows if r]
    stated = []
    for eq in items_of(said):
        assert isinstance(eq, Eq)
        line: dict[Sym | None, Complex] = {}
        for (_, powers), c in read(sub(eq.lhs, eq.rhs), n).parts.items():
            line[next(iter(dict(powers)), None)] = c
        stated.append(_normal(line))
    fine = all(any(_same_row(a, b) for b in stated) for a in rows) and all(
        any(_same_row(a, b) for b in rows) for a in stated
    )
    status = VStatus.PASSED if fine else VStatus.FAILED
    return Verification(status, "the coefficients on both sides")


def _normal(row: dict[Sym | None, Complex]) -> dict[Sym | None, Complex]:
    """The equation with 1 for its first coefficient."""
    kept = {s: c for s, c in row.items() if not c.is_nothing}
    if not kept:
        return {}
    first = min(kept, key=lambda s: "~" if s is None else s.name)
    head = kept[first].inverse()
    return {s: c * head for s, c in kept.items()}


def _same_row(a: dict[Sym | None, Complex], b: dict[Sym | None, Complex]) -> bool:
    return a.keys() == b.keys() and all((a[s] + -b[s]).is_nothing for s in a)


__all__ = ["follows", "problem_in", "same_relation", "verify_recurrence"]
