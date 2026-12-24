r"""Checks of expansions with a general term that are not series in whole powers
of ``x - a`` (ADR-0019 §6, P5.6), and of expansions that end.

``\ln(1+x) = \ln x + \sum_{n=1}^{\infty} \frac{(-1)^{n+1}}{n x^n}`` for ``x \ge 1``
is looked at in four ways that do not depend on how it was found:

* its first terms, up to the term :data:`TERMS_LOOKED_AT`, are those of the exact
  expansion of the function at the point (:mod:`incal.verify.expansions`), or
  at the other end, for a series such as ``e^{1/x}`` at 0;
* its sum, enclosed, is the value of the function at numbers all over the set;
* the set is the one for which the series converges, or the part of it on one
  side of the point, and it reaches the point;
* the terms that are shown are the first ones of the series.

The steps to the series in the new letter ``t`` are checked by
:mod:`incal.verify.taylor`, and the change of the letter as an equality.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import replace
from fractions import Fraction
from itertools import pairwise
from typing import Final

from incal.algebra.simplify import CANCEL
from incal.algebra.terms import normalize
from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import add, neg, num
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Claim,
    Const,
    ConstKind,
    Eq,
    Expr,
    Ge,
    Gt,
    In,
    Int,
    Le,
    Lt,
    Ne,
    Pow,
    Root,
    Sum,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.verify.check import equivalent
from incal.verify.constants import ZERO, UndecidedError, UnsupportedError
from incal.verify.convergence import constant_value
from incal.verify.defined import unproved
from incal.verify.expansion_check import Checker, worst
from incal.verify.expansions import Asked, Reader, Side, asked
from incal.verify.growth import MoreTermsError, compare
from incal.verify.local import NoSeriesError, TooShortError
from incal.verify.pieces import is_cut_off, one_in_each, same_on
from incal.verify.power_series import is_true, line_in, reach, read_powers, region, zeros_of
from incal.verify.real_values import undefined_part
from incal.verify.relations import same_solutions
from incal.verify.series_functions import Domain, at_number, check_equal, critical, places
from incal.verify.taylor import Question, not_zero, read_valid, same_number, verify_taylor

TERMS_LOOKED_AT: Final = 8
_CLOSE: Final = (Fraction(1, 10**6), Fraction(1, 10**9))
"""The set has to have numbers this close to the point."""
_OK: Final = (VStatus.PASSED, VStatus.NUMERIC)
_UNDECIDED: Final = (
    UndecidedError,
    UnsupportedError,
    MoreTermsError,
    TooShortError,
    NoSeriesError,
)
_NAMED: Final = ("series.letter", "series.result", "series.finite")


def verify_full(d: Derivation, q: Asked) -> tuple[Derivation, Verification]:
    """Every step of the solution, and its answer."""
    try:
        answer = _answer(d.result, q)
    except _UNDECIDED as unknown:
        answer = Verification(VStatus.UNKNOWN, str(unknown))
    return replace(d, steps=tuple(_verified(d, q, answer))), answer


def _verified(d: Derivation, q: Asked, answer: Verification) -> Iterator[Step]:
    side = _side_of(d.result, q)
    checker = Checker(q.x, (side,))
    letter: tuple[Sym, Expr] | None = None
    inner: list[Step] = []
    for step in d.steps:
        if step.rule_id.startswith("taylor."):
            inner.append(step)
            continue
        if inner:
            yield from _inner(inner, letter, q)
            inner = []
        if step.rule_id in ("series.result", "series.finite"):
            yield replace(step, verification=answer)
            continue
        try:
            after = step.after
            if step.rule_id == "series.letter":
                letter = _letter(step)
                after = substitute(after, {letter[0]: letter[1]})
            found = checker.equality(step.before, after)
        except _UNDECIDED as unknown:
            found = Verification(VStatus.UNKNOWN, str(unknown))
        yield replace(step, verification=found)
    if inner:
        yield from _inner(inner, letter, q)


def _letter(step: Step) -> tuple[Sym, Expr]:
    """``t = \\frac{1}{x}``."""
    params = dict(step.explanation.params) if step.explanation is not None else {}
    said = params.get("letter")
    if not (isinstance(said, Eq) and isinstance(said.lhs, Sym)):
        raise UnsupportedError("no new letter")
    return said.lhs, said.rhs


def _inner(steps: list[Step], letter: tuple[Sym, Expr] | None, q: Asked) -> tuple[Step, ...]:
    """The steps to the series in ``t``."""
    x = q.x if letter is None else letter[0]
    start = steps[0].before
    d = Derivation(start, steps[-1].after, tuple(steps), 0.0)
    return verify_taylor(d, Question(start, x, q.a if letter is None else Int(0)))[0].steps


def _side_of(answer: Expr, q: Asked) -> Side:
    """The side of the point on which the answer holds: the right one, if it
    holds on both."""
    valid = answer.items[-1] if isinstance(answer, Tuple) else None
    if not isinstance(valid, Claim):
        return q.sides[0]
    where, holes = read_valid(valid, q.x)
    for side in q.sides:
        if reaches(where, holes, side):
            return side
    return q.sides[0]


def reaches(where: Expr, holes: tuple[Expr, ...], side: Side) -> bool:
    """The set has numbers as close to the point as one likes."""
    for gap in _CLOSE:
        here = num(side.sign / gap) if side.infinite else add(side.a, num(side.sign * gap))
        if is_true(where, side.x, here) is not True:
            return False
        if any(is_true(Eq(side.x, h), side.x, here) is not False for h in holes):
            return False
    return True


# -- the answer ------------------------------------------------------------------------------------
def _answer(answer: Expr, q: Asked) -> Verification:
    if not isinstance(answer, Tuple) or len(answer.items) != 2:
        return Verification(VStatus.UNKNOWN, "not an answer")
    said, valid = answer.items
    if not isinstance(valid, Claim):
        return Verification(VStatus.UNKNOWN, "not an answer")
    where, holes = read_valid(valid, q.x)
    side = _side_of(answer, q)
    if not reaches(where, holes, side):
        return Verification(VStatus.FAILED, "the set does not reach the point")
    found = _holes(q, where, holes)
    if found.status is not VStatus.PASSED:
        return found
    gap = unproved(q.f, q.x, where, holes, not_zero(valid, q.x))
    if gap is not None:
        return gap
    if isinstance(said, Eq):
        return _finite(said, q, where, holes, side)
    if isinstance(said, Claim) and said.kind == "expansion" and len(said.items) == 3:
        return _series(said, q, where, holes, side)
    return Verification(VStatus.UNKNOWN, "not an answer")


def _holes(q: Asked, where: Expr, holes: tuple[Expr, ...]) -> Verification:
    """The numbers left out are those at which ``f`` has no value."""
    looked = dict.fromkeys(holes)
    for e in critical(q.f, q.x):
        looked |= dict.fromkeys(zeros_of(e, q.x) or ())
    for v in looked:
        if is_true(where, q.x, v) is not True:
            if v in holes:
                return Verification(VStatus.FAILED, "a number outside the set is left out")
            continue
        has_value = undefined_part(at_number(q.f, {q.x: v})) is None
        named = any(is_true(Eq(q.x, h), q.x, v) for h in holes)
        if has_value is named:
            return Verification(VStatus.FAILED, "the numbers without a value are others")
    return Verification(VStatus.PASSED, "the numbers without a value")


def _finite(said: Eq, q: Asked, where: Expr, holes: tuple[Expr, ...], side: Side) -> Verification:
    """``f = P`` with finitely many terms, each a single one."""
    if said.lhs == Apply(q.name, (q.x,)) and said.rhs == q.f:
        equal = Verification(VStatus.PASSED, "the function itself")
    elif said.lhs == q.f:
        equal = same_on(q.f, said.rhs, q.x, where, holes)
    else:
        return Verification(VStatus.UNKNOWN, "not about the function")
    wrong = asked(side, lambda x: _not_single(said.rhs, x))
    if wrong is not None:
        return Verification(VStatus.UNKNOWN, wrong)
    return equal


def _not_single(e: Expr, x: Reader) -> str | None:
    """Every term is one of the scale; so is ``x - a`` by itself, and there
    are none in 0."""
    if e == Int(0):
        return None
    whole = x.of(e)
    if whole.rest is None and len(whole.terms) == 1:
        return None
    for t in e.terms if isinstance(e, Add) else (e,):
        s = x.of(t)
        if s.rest is not None or len(s.terms) != 1:
            return "a term that is not a single one"
    return None


def _series(
    said: Claim, q: Asked, where: Expr, holes: tuple[Expr, ...], side: Side
) -> Verification:
    f, series, shown = said.items
    sums = [n for _, n in series.walk() if isinstance(n, Sum)]
    if f != q.f or len(sums) != 1:
        return Verification(VStatus.UNKNOWN, "not an expansion of the function")
    (s,) = sums
    if not side.infinite and not asked(side, lambda x: _falls(s, x)):
        # e^{1/x} at 0: the terms of its series are sorted for a large x - a
        side = Side(q.x, Const(ConstKind.INF), 1)
        moved: dict[Expr, Expr] = {q.x: add(q.a, q.x)}
        f, begun, shown = (substitute(e, moved) for e in (f, series, shown))
        inner = next(n for _, n in begun.walk() if isinstance(n, Sum))
    else:
        begun, inner = series, s
    first = _first_terms(f, begun, inner, side)
    if first.status not in _OK:
        return first
    form = _shown(shown, begun, inner, side)
    if form.status not in _OK:
        return form
    domain = Domain(q.x, where, holes)
    at = places(domain, s)
    more = one_in_each(q.f, q.x, where, holes)
    if more is None:
        return Verification(VStatus.UNKNOWN, "the numbers where the formula changes")
    at += [{q.x: v} for v in more if {q.x: v} not in at]
    if not at:
        return Verification(VStatus.UNKNOWN, "no numbers in the set")
    values = check_equal(q.f, series, domain, at)
    if values.status not in _OK:
        return values
    set_ = _converges(s, series, q, where, holes)
    found = worst((first, form, values, set_))
    if found.status not in _OK:
        return found
    return Verification(found.status, f"{first.method}; {values.method}; {set_.method}")


def _falls(s: Sum, x: Reader) -> bool:
    """The terms of the series get smaller close to the point."""
    _, term = _partial(s, TERMS_LOOKED_AT - 1)
    _, following = _partial(s, TERMS_LOOKED_AT)
    return compare(x.of(following).leading[1], x.of(term).leading[1]) < 0


def _partial(s: Sum, count: int) -> tuple[Expr, Expr]:
    """The first ``count`` terms, and the next one."""
    start = rational_value(s.lower)
    if start is None or start.denominator != 1:
        raise UnsupportedError("the first index")
    terms: list[Expr] = []
    n = int(start)
    while len(terms) <= count:
        value = substitute(s.expr, {s.var: Int(n)})
        terms.append(value)
        n += 1
    return add(*terms[:-1]), terms[-1]


def _first_terms(f: Expr, series: Expr, s: Sum, side: Side) -> Verification:
    """``f`` minus the first terms of the series has the size of the next
    one."""
    head, tail = _partial(s, TERMS_LOOKED_AT)
    begun = substitute(series, {s: head})
    more = substitute(series, {s: add(head, tail)})

    def question(x: Reader) -> Verification:
        gap = x.work.minus(x.of(f), x.of(begun))
        following = x.work.minus(x.of(more), x.of(begun))
        if following.rest is not None or not following.terms:
            raise MoreTermsError
        bound = following.terms[0][1]
        status = VStatus.PASSED
        for c, m in gap.terms:
            if compare(m, bound) <= 0:
                exact = same_number(c, following.terms[0][0]) if m == bound else None
                if exact is VStatus.FAILED:
                    return Verification(VStatus.FAILED, "a term of the series is wrong")
                return Verification(status, f"exact expansion up to {TERMS_LOOKED_AT} terms")
            zero = same_number(c, ZERO)
            if zero is VStatus.FAILED:
                return Verification(VStatus.FAILED, "a term of the series is wrong or missing")
            status = worst((Verification(status, ""), Verification(zero, ""))).status
        if gap.rest is None:
            return Verification(VStatus.FAILED, "the function has fewer terms")
        raise MoreTermsError

    return asked(side, question)


def _shown(shown: Expr, series: Expr, s: Sum, side: Side) -> Verification:
    """The terms written out are the first ones of the series, the largest
    first."""
    head, _ = _partial(s, TERMS_LOOKED_AT)
    begun = substitute(series, {s: head})

    def question(x: Reader) -> Verification:
        wrong = _not_single(shown, x)
        if wrong is not None:
            return Verification(VStatus.UNKNOWN, wrong)
        listed = [x.of(t).terms[0] for t in (shown.terms if isinstance(shown, Add) else (shown,))]
        whole = x.of(begun).terms
        # \\frac{\\pi}{2} - \\ln 2 is one term of the series and two that are written
        done = x.of(shown).terms
        for (c, m), (d, k) in zip(done, whole, strict=False):
            if m != k or same_number(c, d) is VStatus.FAILED:
                return Verification(VStatus.FAILED, "not the first terms of the series")
        if len(done) > len(whole):
            return Verification(VStatus.FAILED, "more terms than the series has")
        if any(compare(b[1], a[1]) > 0 for a, b in pairwise(listed)):
            return Verification(VStatus.UNKNOWN, "the terms are not sorted")
        return Verification(VStatus.PASSED, "the first terms")

    return asked(side, question)


def _converges(
    s: Sum, series: Expr, q: Asked, where: Expr, holes: tuple[Expr, ...]
) -> Verification:
    """The set is where the series converges, its part on one side, or the part
    on which the function has this value."""
    x = q.x
    changed = _in_letter(s, x, where)
    if changed is not None:
        u, own, said = changed
        found = same_solutions(own, said, u, lambda a, b, c: equivalent(a, b, None, c), ())
        return replace(found, method="the growth of the coefficients")
    whole = region(s, x)
    here = And((where, *(Ne(x, v) for v in holes))) if holes else where
    centre = Int(0) if q.sides[0].infinite else q.a
    kinds: tuple[Expr | None, ...] = (
        None,
        Gt(x, centre),
        Ge(x, centre),
        Lt(x, centre),
        Le(x, centre),
    )
    found = Verification(VStatus.UNKNOWN, "")
    for part in kinds:
        own = whole if part is None else And((whole, part))
        for said in dict.fromkeys((here, where)):
            found = same_solutions(own, said, x, lambda a, b, c: equivalent(a, b, None, c), ())
            if found.status in _OK:
                return Verification(found.status, "the growth of the coefficients")
    if is_cut_off(q.f, series, x, where, whole):
        return Verification(VStatus.NUMERIC, "the growth of the coefficients, where they agree")
    return Verification(VStatus.UNKNOWN, f"not where the series converges: {found.method}")


def _in_letter(s: Sum, x: Sym, where: Expr) -> tuple[Sym, Expr, Expr] | None:
    """Where a series in ``u = e^{-2x}`` or ``u = \\sqrt{x}`` converges and the
    set, as statements about ``u``: these are increasing or decreasing."""
    p = read_powers(s.expr, s.var)
    if p is None:
        return None
    phi = next((n for _, n in p.main.walk() if _is_monotone(n, x)), None)
    if phi is None:
        return None
    u = Sym("u" if x.name != "u" else "v")
    main = substitute(p.main, {phi: u})
    if not main.free_of(x):
        return None
    positive = isinstance(phi, Pow) and phi.base.free_of(x)
    low, high = (substitute(phi, {x: v}) for v in _TWO_NUMBERS)
    rises = _above(high, low) if positive else _above(*_values_of(phi, x))
    said = _moved(where, x, phi, rises=rises)
    strict = positive or not _has_end(where)
    domain = Gt(u, Int(0)) if strict else Ge(u, Int(0))
    found = reach(p.c, s.var).statement(main)
    own = domain if found is None else And((found, domain))
    return u, own, And((substitute(said, {phi: u}), domain))


_TWO_NUMBERS: Final = (Int(0), Int(1))


def _is_monotone(e: Expr, x: Sym) -> bool:
    """``e^{cx}``, ``\\sqrt{x-a}`` and ``(a-x)^{1/3}``."""
    if isinstance(e, Pow) and e.base.free_of(x):
        line = line_in(e.exp, x)
        return line is not None and rational_value(line[0]) not in (None, 0)
    if isinstance(e, Root):
        base = e.radicand
    elif isinstance(e, Pow) and not _is_whole(e.exp):
        base = e.base
    else:
        return False
    line = line_in(base, x) if not base.free_of(x) else None
    return line is not None and rational_value(line[0]) in (1, -1)


def _is_whole(k: Expr) -> bool:
    q = rational_value(k)
    return q is None or q.denominator == 1


def _values_of(phi: Expr, x: Sym) -> tuple[Expr, Expr]:
    """``x - a`` at two numbers, for the direction of ``\\sqrt{x-a}``."""
    base = phi.radicand if isinstance(phi, Root) else phi.base if isinstance(phi, Pow) else phi
    return substitute(base, {x: _TWO_NUMBERS[1]}), substitute(base, {x: _TWO_NUMBERS[0]})


def _above(a: Expr, b: Expr) -> bool:
    gap = constant_value(add(a, neg(b)))
    if gap is None or gap[0]:
        raise UnsupportedError("a number without a value")
    return gap[1].sign() > 0


def _has_end(where: Expr) -> bool:
    """``x \\ge 0``, or no end at all."""
    parts = where.items if isinstance(where, And) else (where,)
    return any(isinstance(p, (Le, Ge)) for p in parts)


def _moved(where: Expr, x: Sym, phi: Expr, *, rises: bool) -> Expr:
    """``e^{-2x} < 1`` for ``x > 0``."""
    if isinstance(where, In):
        return Gt(phi, Int(0))
    if isinstance(where, And):
        return And(tuple(_moved(w, x, phi, rises=rises) for w in where.items))
    if not isinstance(where, (Lt, Le, Gt, Ge)) or x not in (where.lhs, where.rhs):
        raise UnsupportedError("not a set of numbers")
    sides = [phi if e == x else substitute(phi, {x: e}) for e in (where.lhs, where.rhs)]
    sides = [e if e == phi else normalize(e, CANCEL) for e in sides]
    turned: dict[type[Expr], type[Lt] | type[Le] | type[Gt] | type[Ge]]
    turned = {Lt: Gt, Le: Ge, Gt: Lt, Ge: Le}
    kind = type(where) if rises else turned[type(where)]
    return kind(sides[0], sides[1])


__all__ = ["reaches", "verify_full"]
