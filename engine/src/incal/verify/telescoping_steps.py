r"""Checks for the steps of a sum that is found by a recurrence (P5.7).

Each step is checked for what it shows, not for how it was found:

* ``zeil.certificate`` states ``\sum_j c_j F(n+j, k) = G(n, k+1) - G(n, k)`` for the ``F``
  and ``G`` in its bindings: an identity, worked out as one polynomial. Divided by
  ``F(n, k)`` it is an equation of rational functions (``zeil.divide``).
* ``zeil.add-up`` states the recurrence of the sum: it has to be the one that
  :func:`~.telescoping.relation_of` proves, up to a common factor.
* ``zeil.values`` are the sums added up.
* ``zeil.apart`` has one formula for even and one for odd ``n``: each is checked as the
  closed form of the sum for ``n = 2m`` or ``n = 2m + 1``.
* ``zeil.solve`` has the steps for the recurrence in it, with their own checks
  (:mod:`~.recurrence_steps`), and its formula has to be the sum.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Final

from incal.algebra import mpoly
from incal.algebra.hypergeometric import (
    NotProperError,
    NoValueError,
    Term,
    added,
    read_term,
    read_terms,
    together,
)
from incal.algebra.mpoly import MPoly
from incal.algebra.zeilberger import K
from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import add, mul, sub
from incal.ir.nodes import Apply, Domain, Eq, Expr, Ge, Int, Sum, Sym
from incal.ir.normal import rational_value
from incal.ir.sequences import elements
from incal.ir.subst import substitute
from incal.verify.check import SymbolicCheck, equivalent
from incal.verify.constants import UnsupportedError
from incal.verify.evaluate import exact_value
from incal.verify.recurrence_steps import items_of, problem_in, verify_recurrence
from incal.verify.recurrences import Recurrence, identical, shift, verify_formulas
from incal.verify.telescoping import (
    Question,
    closed_form_holds,
    has_values,
    is_difference,
    moving_letters,
    question,
    relation_of,
    sum_at,
)

RULE: Final = "sum.recurrence"
_PASSED: Final = VStatus.PASSED
_FORMULAS: Final = ("zeil.solve", "zeil.simple", "zeil.write", "zeil.divide-out")
"""The steps that end with a closed form."""


def is_by_recurrence(step: Step) -> bool:
    return step.rule_id == RULE


def verify_sum_step(
    step: Step, conditions: tuple[Expr, ...] = (), symbolic: SymbolicCheck | None = None
) -> Step:
    """The step from a sum to its closed form, with the steps in it. The sum may
    be a part of a larger expression."""
    where = (*conditions, *step.conditions_added)
    s, value = _changed_part(step)
    if not isinstance(s, Sum):
        return _all_unknown(step, Verification(VStatus.UNKNOWN, "a step of another form"))
    # the sequence has its own first value, also when n is larger outside
    own = {x for c in step.conditions_added for x in c.free_symbols()} & set(moving_letters(s))
    about = (*(c for c in conditions if not own & set(c.free_symbols())), *step.conditions_added)
    children = verify_sum_steps(s, step.children, about, symbolic)
    if any(closed_form_holds(s, n, value, where) for n in moving_letters(s)):
        v = Verification(_PASSED, "a recurrence for the sum")
    else:
        v = equivalent(step.before, step.after, symbolic, where)
    return replace(step, children=children, verification=v)


def _changed_part(step: Step) -> tuple[Expr, Expr]:
    """The sum and its value, inside the expression that the step shows."""
    if len(step.focus_before) == 1 and step.focus_before == step.focus_after:
        (path,) = step.focus_before
        try:
            one, two = step.before.at(path), step.after.at(path)
        except IndexError:
            return step.before, step.after
        if step.before.replace_at(path, two) == step.after:
            return one, two
    return step.before, step.after


def verify_sum_steps(
    s: Sum,
    steps: Iterable[Step],
    conditions: tuple[Expr, ...] = (),
    symbolic: SymbolicCheck | None = None,
) -> tuple[Step, ...]:
    """The steps from a sum to its recurrence, and on to the closed form."""
    for n in moving_letters(s):
        q = question(s, n, conditions)
        if q is not None:
            found = tuple(steps)
            formulas = [
                x.after.rhs for x in found if x.rule_id in _FORMULAS and isinstance(x.after, Eq)
            ]
            checker = _Checker(q, conditions, symbolic, formulas[-1] if formulas else None)
            return tuple(checker.guarded(x) for x in found)
    unknown = Verification(VStatus.UNKNOWN, "a sum of another kind")
    return tuple(_all_unknown(x, unknown) for x in steps)


@dataclass
class _Checker:
    q: Question
    conditions: tuple[Expr, ...]
    symbolic: SymbolicCheck | None
    formula: Expr | None = None
    """The closed form that the steps end with."""

    def guarded(self, step: Step) -> Step:
        try:
            return self.verified(step)
        except (NotProperError, NoValueError, UnsupportedError) as unknown:
            reason = str(unknown) or "a term of another kind"
        except (AssertionError, AttributeError, KeyError, StopIteration, ValueError):
            reason = "a step of another form"
        return _all_unknown(step, Verification(VStatus.UNKNOWN, reason))

    def verified(self, step: Step) -> Step:
        name = step.rule_id.removeprefix("zeil.").replace("-", "_")
        found: Step | Verification = getattr(self, f"_{name}")(step)
        return found if isinstance(found, Step) else step.with_verification(found)

    # -- the certificate
    def _name(self, s: Step) -> Verification:
        """``S_n = \\sum_k F(n, k)`` is what ``S`` and ``F`` stand for."""
        assert isinstance(s.after, Eq) and isinstance(s.after.rhs, Sum)
        said = self._put_in(s.after.rhs, dict(s.bindings))
        same = said == self.q.sum == s.before and self._is_element(s.after.lhs, 0)
        return _verdict(same, "names for the sum and its terms")

    def _certificate(self, s: Step) -> Step:
        assert isinstance(s.after, Eq)
        meaning = dict(s.bindings)
        k, n = self.q.letters[K], self.q.n
        left = self._terms(s.after.lhs, meaning)
        if s.after.rhs == Int(0):
            holds = not added(left)
        else:
            (g,) = {x.fn for x in _calls(s.after.rhs, meaning)}
            step = Apply(g, (n, k))
            right = sub(Apply(g, (n, add(k, Int(1)))), step)
            holds = s.after.rhs == right and is_difference(left, self._term(step, meaning))
        children = tuple(self._divided(c, meaning) for c in s.children)
        found = _verdict(holds, "an identity for all n and k")
        return replace(s, children=children, verification=found)

    def _divided(self, s: Step, meaning: Mapping[str, Expr]) -> Step:
        """Both sides of the identity divided by ``F(n, k)``."""
        assert isinstance(s.before, Eq) and isinstance(s.after, Eq)
        own = self.q.term
        minus = mpoly.constant(-1, own.size)
        ok = True
        for whole, part in zip(s.before.children(), s.after.children(), strict=True):
            left = self._terms(whole, meaning)
            right = [together(own, t).times(minus) for t in read_terms(part, self.q.letters)]
            ok = ok and not added([*left, *right])
        same = equivalent(s.after.lhs, s.after.rhs, self.symbolic)
        found = _verdict(ok and same.status is _PASSED, "both sides divided, and equal")
        return s.with_verification(found)

    def _terms(self, e: Expr, meaning: Mapping[str, Expr]) -> list[Term]:
        return list(read_terms(self._put_in(e, meaning), self.q.letters))

    def _term(self, e: Expr, meaning: Mapping[str, Expr]) -> Term:
        return read_term(self._put_in(e, meaning), self.q.letters)

    def _put_in(self, e: Expr, meaning: Mapping[str, Expr]) -> Expr:
        """``e`` with ``F(n+1, k)`` and ``G(n, k)`` replaced by what they mean."""
        n, k = self.q.n, self.q.letters[K]
        calls = _calls(e, meaning)
        if not calls:
            return e
        new: dict[Expr, Expr] = {
            x: self._put_in(
                substitute(meaning[x.fn], {n: x.args[0], k: x.args[1]}),
                {name: v for name, v in meaning.items() if name != x.fn},
            )
            for x in calls
        }
        return _replaced(e, new)

    # -- the recurrence
    def _is_element(self, e: Expr, j: int) -> bool:
        return isinstance(e, Apply) and len(e.args) == 1 and shift(e, self.q.n) == j

    def _add_up(self, s: Step) -> Verification:
        assert isinstance(s.after, Eq)
        return _verdict(self._is_relation(s.after), "the recurrence with its certificate")

    def _is_relation(self, eq: Eq) -> bool:
        """``eq`` is the proven recurrence, up to a factor: ``d_i c_j = d_j c_i``."""
        r = relation_of(self.q)
        if r is None:
            return False
        own = r.certificate.coefficients
        said, rest = self._coefficients(eq)
        if set(said) - set(range(len(own))) or not said.get(len(own) - 1):
            return False
        top = len(own) - 1
        size = len(self.q.letters)
        same = all(
            not mpoly.plus(
                mpoly.product(said.get(j, {}), own[top]), mpoly.product(own[j], said[top]), -1
            )
            for j in range(top + 1)
        )
        minus = mpoly.constant(-1, size)
        left = [t.times(own[top]) for t in rest]
        right = [t.times(said[top]).times(minus) for t in r.rest]
        return same and not added([*left, *right]) and has_values(self.q, r, eq, self.conditions)

    def _coefficients(self, eq: Eq) -> tuple[dict[int, MPoly], list[Term]]:
        """``\\sum_j d_j S_{n+j} = h`` for the equation."""
        found = elements(eq)
        letters = {x: Sym(f"s#{i}") for i, x in enumerate(found)}
        more = (*self.q.letters, *letters.values())
        new: dict[Expr, Expr] = dict(letters.items())
        size = len(self.q.letters)
        out: dict[int, MPoly] = {}
        rest: list[Term] = []
        for side, sign in ((eq.lhs, 1), (eq.rhs, -1)):
            for t in read_terms(substitute(side, new), more):
                own = [(i, m[size:]) for i, m in enumerate(t.top) if any(m[size:])]
                if not own:
                    rest.append(_narrow(t, size, -sign))
                    continue
                assert not (t.factorials or t.below or t.powers)
                for m, v in t.top.items():
                    assert sum(m[size:]) <= 1
                    if not any(m[size:]):
                        rest.append(_plain(self.q.letters, {m[:size]: -sign * v}))
                        continue
                    x = found[m[size:].index(1)]
                    p = out.setdefault(shift(x, self.q.n), {})
                    out[shift(x, self.q.n)] = mpoly.plus(p, {m[:size]: sign * v})
        return out, rest

    def _values(self, s: Step) -> Verification:
        minus = mpoly.constant(-1, len(self.q.letters))
        places: list[Fraction] = []
        for eq in items_of(s.after):
            assert isinstance(eq, Eq) and isinstance(eq.lhs, Apply)
            place = rational_value(eq.lhs.args[0])
            assert place is not None and place.denominator == 1 and place >= self.q.first
            places.append(place)
            value = read_terms(eq.rhs, self.q.letters)
            if added([*sum_at(self.q, int(place)), *(t.times(minus) for t in value)]):
                return Verification(VStatus.FAILED, f"another value at {place}")
        if len(set(places)) < len(places):
            return Verification(VStatus.FAILED, "the same value twice")
        return Verification(_PASSED, "added up")

    # -- the closed form
    def _solve(self, s: Step) -> Step:
        """The recurrence solved; its formula is the sum."""
        rec = problem_in(s.before, Recurrence((), self.q.n, (), ()))
        shown = all(self._is_relation(eq) for eq in rec.equations)
        return self._solved(s, rec) if shown else s.with_verification(_verdict(False, "it"))

    def _solved(self, s: Step, rec: Recurrence) -> Step:
        inner = verify_recurrence(
            Derivation(s.before, s.after, s.children, 0.0), rec, self.conditions, self.symbolic
        )
        start = min((i.place for i in rec.initial), default=self.q.first)
        return replace(s, children=inner.steps, verification=self._is_sum(s, start))

    def _guess(self, s: Step) -> Verification:
        """A simpler recurrence that the first values suggest. It holds for the
        sum because it holds for the formula that is shown to be the sum."""
        rec = problem_in(s.after, Recurrence((), self.q.n, (), ()))
        assert self.formula is not None
        (name,) = rec.names
        found = verify_formulas(rec, {name: self.formula}, (), self.conditions, self.symbolic)
        ok = found.status is _PASSED and self._holds(self.formula)
        return _verdict(ok, "it holds for the formula")

    def _simple(self, s: Step) -> Step:
        return self._solved(s, problem_in(s.before, Recurrence((), self.q.n, (), ())))

    def _proof(self, s: Step) -> Verification:
        """The formula put into the recurrence of the sum."""
        assert isinstance(s.before, Eq) and isinstance(s.after, Eq)
        assert self._is_relation(s.before) and self.formula is not None
        new: dict[Expr, Expr] = {
            x: substitute(self.formula, {self.q.n: x.args[0]}) for x in elements(s.before)
        }
        same = (
            identical(substitute(a, new), b, self.q.n, self.q.first, self.conditions).status
            is _PASSED
            for a, b in zip(s.before.children(), s.after.children(), strict=True)
        )
        return _verdict(all(same) and self._holds(self.formula), "the same for every n")

    # -- one formula for even and one for odd n
    def _apart(self, s: Step) -> Step:
        children = tuple(self.guarded(c) for c in s.children)
        places = set()
        for eq in items_of(s.after):
            assert isinstance(eq, Eq)
            part, odd = self._for_place(eq.lhs)
            places.add(odd)
            if not part._holds(eq.rhs):
                return replace(s, children=children, verification=_verdict(False, "it"))
        found = _verdict(places == {0, 1}, "a recurrence for even and one for odd n")
        return replace(s, children=children, verification=found)

    def _for_place(self, e: Expr) -> tuple[_Checker, int]:
        """The sum for ``n = 2m + i``, for the element ``S_{2m+i}``."""
        assert isinstance(e, Apply) and len(e.args) == 1
        (m,) = e.args[0].free_symbols()
        odd = exact_value(e.args[0], {m: Fraction(0)})
        double = mul(Int(2), m)
        assert odd in (0, 1) and e.args[0] == (add(double, Int(1)) if odd else double)
        own = substitute(self.q.sum, {self.q.n: e.args[0]})
        assert isinstance(own, Sum)
        q = question(own, m)
        assert q is not None and m.domain is Domain.INTEGER
        return _Checker(q, (), self.symbolic), int(odd)

    def _part_zero(self, s: Step) -> Verification:
        assert isinstance(s.after, Eq)
        part, _ = self._for_place(s.after.lhs)
        return _verdict(part._holds(s.after.rhs), "0 at every place")

    def _part(self, s: Step) -> Verification:
        """The recurrence for ``T_m = S_{2m}`` with its first value."""
        ((_, meaning),) = s.bindings
        part, _ = self._for_place(meaning)
        rec = problem_in(s.after, Recurrence((), part.q.n, (), ()))
        shown = all(part._is_relation(eq) for eq in rec.equations) and bool(rec.equations)
        minus = mpoly.constant(-1, len(part.q.letters))
        same = all(
            not added(
                [
                    *sum_at(part.q, i.place),
                    *(t.times(minus) for t in read_terms(i.value, part.q.letters)),
                ]
            )
            for i in rec.initial
        )
        return _verdict(shown and same, "the recurrence with its certificate")

    def _part_solve(self, s: Step) -> Step:
        ((_, meaning),) = s.bindings
        part, _ = self._for_place(meaning)
        return part._solved(s, problem_in(s.before, Recurrence((), part.q.n, (), ())))

    def _is_sum(self, s: Step, start: int = 0) -> Verification:
        assert isinstance(s.after, Eq) and self._is_element(s.after.lhs, 0)
        ok = self._holds(s.after.rhs, start)
        return _verdict(ok, "the same recurrence and the same first values")

    _write = _divide_out = _is_sum

    def _holds(self, f: Expr, start: int = 0) -> bool:
        """``f`` is the sum from ``n = start`` on."""
        where = (*self.conditions, Ge(self.q.n, Int(start)))
        return closed_form_holds(self.q.sum, self.q.n, f, where)


def _all_unknown(step: Step, unknown: Verification) -> Step:
    children = tuple(_all_unknown(c, unknown) for c in step.children)
    return replace(step, children=children, verification=unknown)


def _calls(e: Expr, meaning: Mapping[str, Expr]) -> list[Apply]:
    found = (x for _, x in e.walk() if isinstance(x, Apply) and x.fn in meaning)
    return list(dict.fromkeys(found))


def _replaced(e: Expr, new: Mapping[Expr, Expr]) -> Expr:
    if e in new:
        return new[e]
    kids = e.children()
    after = tuple(_replaced(c, new) for c in kids)
    return e if after == kids else e.rebuild(after)


def _narrow(t: Term, size: int, sign: int) -> Term:
    """``t`` without the letters for the elements, which it does not have."""

    def cut(u: tuple[int, ...]) -> tuple[int, ...]:
        return (*u[:size], u[-1])

    return Term(
        t.letters[:size],
        {m[:size]: sign * v for m, v in t.top.items()},
        tuple((cut(u), e) for u, e in t.factorials),
        tuple((cut(u), e) for u, e in t.below),
        tuple((tuple((m[:size], v) for m, v in b), cut(u)) for b, u in t.powers),
    )


def _plain(letters: tuple[Sym, ...], top: MPoly) -> Term:
    return Term(letters, top)


def _verdict(ok: bool, method: str) -> Verification:
    return Verification(_PASSED if ok else VStatus.FAILED, method)


__all__ = ["RULE", "is_by_recurrence", "verify_sum_step", "verify_sum_steps"]
