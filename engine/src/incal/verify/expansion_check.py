r"""Checks of expansions near a point and at infinity (ADR-0019 §6, P5.6).

* A **statement** ``f = P + O(m)`` is measured with the exact expansions of
  :mod:`incal.verify.expansions`: every term of ``f - P`` above ``m`` is 0.
* The **steps**: a rewriting is an equality on the side of the point (its
  expansions agree, and its values); a known expansion is a statement; and
  every step that puts expansions together has to give its result from the terms
  that are written, not only from those that the verifier knows.
* The **answer** has to be a sum of single terms, the largest first, with the
  first term that is left out in the ``O``. Its error is also computed from
  values of the function close to the point, which does not use expansions at
  all.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, field, replace
from fractions import Fraction
from typing import Any, Final

import mpmath

from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import add
from incal.ir.nodes import (
    Add,
    Apply,
    Claim,
    Eq,
    Expr,
    Int,
    Mul,
    Neg,
    Sym,
    Tuple,
)
from incal.verify.check import equivalent
from incal.verify.constants import ZERO, Num, UndecidedError, UnsupportedError, of
from incal.verify.evaluate import mp_value
from incal.verify.expansions import TERMS, Asked, Reader, Side, asked, sides_of
from incal.verify.growth import (
    LAST,
    LOGARITHMS,
    Mono,
    MoreTermsError,
    N,
    compare,
    to_power,
)
from incal.verify.taylor import Question, same_number, verify_taylor

_OK: Final = (VStatus.PASSED, VStatus.NUMERIC)
_RANK: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)
_NEAR: Final = (Fraction(1, 8), Fraction(1, 200))
"""An equality that does not hold on the whole half-line is looked at this
close to the point (at infinity: beyond the inverse)."""
_DPS: Final = 50
_SMALL: Final = mpmath.mpf(10) ** -35


# -- statements ------------------------------------------------------------------------------------
def order_of(e: Expr) -> tuple[Expr, Expr | None]:
    """``P`` and ``m`` for ``P + O(m)``, also for ``c(P + O(m))``."""
    if isinstance(e, Neg):
        inner, order = order_of(e.arg)
        return Neg(inner), order
    if isinstance(e, Mul) and isinstance(e.factors[-1], Add):
        inner, order = order_of(e.factors[-1])
        if order is None:
            return e, None
        front = e.factors[:-1]
        return Mul((*front, inner)), Mul((*front, order))
    terms = e.terms if isinstance(e, Add) else (e,)
    orders = [t.args[0] for t in terms if isinstance(t, Apply) and t.fn == "O"]
    rest = [t for t in terms if not (isinstance(t, Apply) and t.fn == "O")]
    if not orders:
        return e, None
    if len(orders) > 1:
        raise UnsupportedError("more than one O")
    return (add(*rest) if len(rest) > 1 else rest[0] if rest else Int(0)), orders[0]


def worst(found: Iterable[Verification]) -> Verification:
    return min(found, key=lambda v: _RANK.index(v.status))


def up_to_order(f: Expr, rhs: Expr, side: Side, *, sharp: bool = False) -> Verification:
    """``f = P + O(m)`` on one side. With ``sharp`` the first term that is left
    out has the order ``m``."""
    shown, order = order_of(rhs)
    if order is None:
        return Verification(VStatus.UNKNOWN, "no O in the statement")

    def question(x: Reader) -> Verification:
        gap = x.work.minus(x.of(f), x.of(shown))
        bound = x.of(order).leading[1]
        status = VStatus.PASSED
        for c, m in gap.terms:
            size = compare(m, bound)
            if size <= 0:
                exact = size == 0 or not sharp
                return Verification(status if exact else VStatus.UNKNOWN, _why(exact=exact))
            zero = same_number(c, ZERO)
            if zero is VStatus.FAILED:
                return Verification(VStatus.FAILED, "a term above the order is left out or wrong")
            status = min(status, zero, key=_RANK.index)
        if gap.rest is None:
            return Verification(status if not sharp else VStatus.UNKNOWN, _why(exact=not sharp))
        if sharp or compare(gap.rest, bound) > 0:
            raise MoreTermsError
        return Verification(status, _why(exact=True))

    return asked(side, question)


def _why(*, exact: bool) -> str:
    if exact:
        return "exact expansion of the difference"
    return "the terms left out are smaller than the order that is given"


class Checker:
    """Checks statements on the sides of the point."""

    def __init__(self, x: Sym, sides: tuple[Side, ...]) -> None:
        self.x = x
        self.sides = sides

    def statement(self, e: Expr) -> Verification:
        """An equation, or a list of them."""
        if isinstance(e, Tuple):
            return worst(self.statement(i) for i in e.items)
        if not isinstance(e, Eq):
            return Verification(VStatus.UNKNOWN, "not an equation")
        if order_of(e.rhs)[1] is not None:
            return worst(up_to_order(e.lhs, e.rhs, side) for side in self.sides)
        if has_order(e.rhs):
            return worst(self._with_inner_order(e, side) for side in self.sides)
        return self.equality(e.lhs, e.rhs)

    @staticmethod
    def _with_inner_order(e: Eq, side: Side) -> Verification:
        """``\\frac{1}{\\sin x} = \\frac{1}{x} \\cdot \\frac{1}{1 - \\frac{x^2}{6} +
        O(x^4)}``: no term that is known differs."""

        def question(x: Reader) -> Verification:
            gap = x.work.minus(x.of(e.lhs), x.of(e.rhs))
            if gap.rest is None:
                return Verification(VStatus.UNKNOWN, "no O in the difference")
            status = VStatus.PASSED
            for c, _ in gap.terms:
                status = min(status, same_number(c, ZERO), key=_RANK.index)
            return Verification(status, "exact expansion of the difference")

        return asked(side, question)

    def follows(self, e: Expr, known: Iterable[Eq], said: Eq) -> Verification:
        """``said.rhs`` is what ``e`` gives when the listed expansions are put
        in for its parts, and these have enough terms for that."""
        listed = tuple(known)
        return worst(self._follows(e, listed, said, side) for side in self.sides)

    @staticmethod
    def _follows(e: Expr, known: tuple[Eq, ...], said: Eq, side: Side) -> Verification:
        shown, order = order_of(said.rhs)

        def question(x: Reader) -> Verification:
            for k in known:
                x.known[k.lhs] = x.of(k.rhs)
            found = x.of(e)
            gap = x.work.minus(found, x.of(shown))
            bound = None if order is None else x.of(order).leading[1]
            status = VStatus.PASSED
            for c, m in gap.terms:
                if bound is not None and compare(m, bound) <= 0:
                    break
                status = min(status, same_number(c, ZERO), key=_RANK.index)
            if status is VStatus.FAILED:
                return Verification(status, "the listed terms give other ones")
            if found.rest is not None and (bound is None or compare(found.rest, bound) > 0):
                if x.work.terms < TERMS[-1]:
                    raise MoreTermsError  # it may be this reader that keeps too few
                return Verification(VStatus.UNKNOWN, "the listed terms are not enough")
            return Verification(status, "the listed terms put together")

        return asked(side, question)

    # -- the answer ------------------------------------------------------------------------------
    def answer(self, said: Eq) -> Verification:
        """``f = P + O(m)`` with the first term that is left out of the order
        ``m``, by the exact expansion and by values of ``f`` close to the
        point."""
        exact = worst(up_to_order(said.lhs, said.rhs, s, sharp=True) for s in self.sides)
        if exact.status not in _OK:
            return exact
        values = worst(by_values(said.lhs, said.rhs, side) for side in self.sides)
        if values.status is VStatus.FAILED:
            return values
        status = exact.status if values.status in _OK else VStatus.NUMERIC
        return Verification(status, f"{exact.method}; {values.method}")

    def equality(self, a: Expr, b: Expr) -> Verification:
        """``a = b`` for ``x`` on the sides of the point."""
        if a == b:
            return Verification(VStatus.PASSED, "identical")
        return worst(self._equal(a, b, side) for side in self.sides)

    def _equal(self, a: Expr, b: Expr, side: Side) -> Verification:
        exact = self._same_expansion(a, b, side)
        if exact.status is VStatus.FAILED:
            return exact
        found = equivalent(a, b, None, (side.condition,))
        for size in _NEAR:
            if found.status in _OK:
                break
            found = _equal_near(a, b, side, size)
        return replace_method(found, exact)

    @staticmethod
    def _same_expansion(a: Expr, b: Expr, side: Side) -> Verification:
        try:
            reader = Reader(side, TERMS[1])
            gap = reader.work.minus(reader.of(a), reader.of(b))
        except (MoreTermsError, UndecidedError, UnsupportedError) as error:
            return Verification(VStatus.UNKNOWN, str(error))
        status = VStatus.PASSED
        for c, _ in gap.terms:
            status = min(status, same_number(c, ZERO), key=_RANK.index)
        return Verification(status, "the same expansion")


def has_order(e: Expr) -> bool:
    """``O(x^5)`` is in ``e``."""
    return any(isinstance(n, Apply) and n.fn == "O" for _, n in e.walk())


_SMALL_GAPS: Final = (3, 5, 8, 12)
_LARGE: Final = (12, 20, 30, 100, 1000, 10**6, 10**12, 10**40, 10**100)
_PLACES: Final = 2
"""The error is compared with the next term at so many numbers."""
_MOST_DIGITS: Final = 1200


def by_values(f: Expr, rhs: Expr, side: Side) -> Verification:
    """The error ``f - P``, from values of ``f`` close to the point, is the
    first term that is left out, up to the size of the following ones. The
    evaluator does not use expansions, so this is an independent check."""
    shown, _ = order_of(rhs)

    def next_terms(x: Reader) -> tuple[tuple[Num, Mono], ...]:
        gap = x.work.minus(x.of(f), x.of(shown))
        # c - d for two forms of one number is not always seen to be 0
        left = [(c, m) for c, m in gap.terms if same_number(c, ZERO) not in _OK]
        if len(left) < 2:
            raise MoreTermsError
        return tuple(left[:_FOLLOWING])

    try:
        first, *others = asked(side, next_terms)
    except (UndecidedError, UnsupportedError):
        return Verification(VStatus.UNKNOWN, "no second term")
    good, bad = 0, False
    for n in _LARGE if side.infinite else tuple(10**k for k in _SMALL_GAPS):
        with mpmath.workdps(_DPS):
            sizes = [_value_of(m, mpmath.mpf(n)) for _, m in (first, *others)]
            if None in sizes or not sizes[0]:
                continue
            values = [abs(c.value() * z) for (c, _), z in zip((first, *others), sizes, strict=True)]
            ratio = sum(values[1:]) / values[0]
            if ratio > _WIDE:
                continue
        gap = _error_at(f, shown, side, n)
        if gap is None:
            continue
        with mpmath.workdps(_DPS):
            off = abs(gap / (first[0].value() * sizes[0]) - 1)
            if off > 4 * ratio + mpmath.mpf(10) ** -10:
                # e^{-n} is not in the terms, and may be larger than they are
                # for a small n; a wrong term stays wrong
                good, bad = 0, True
                continue
        good, bad = good + 1, False
        if good == _PLACES:
            return Verification(VStatus.NUMERIC, f"the error at {good} numbers close to the point")
    if bad:
        return Verification(VStatus.FAILED, "the values of the function differ")
    return Verification(VStatus.UNKNOWN, "no values close to the point")


_WIDE: Final = 0.2
_FOLLOWING: Final = 6
"""Powers of a logarithm have about the same size, so several terms count."""


def _error_at(f: Expr, shown: Expr, side: Side, n: int) -> Any:
    """``f - P`` with enough digits after they cancel."""
    digits = _DPS
    while digits <= _MOST_DIGITS:
        with mpmath.workdps(digits):
            if side.infinite:
                at = mpmath.mpf(side.sign) * n
            else:
                centre = mp_value(side.a, {})
                if centre is None:
                    return None
                at = centre + mpmath.mpf(side.sign) / n
            u, w = (mp_value(e, {side.x: at}) for e in (f, shown))
            if u is None or w is None or mpmath.im(u) or mpmath.im(w):
                return None
            gap = mpmath.re(u) - mpmath.re(w)
            size = max(abs(mpmath.re(u)), abs(mpmath.re(w)))
            if gap and size * mpmath.mpf(10) ** (20 - digits) < abs(gap):
                return +gap
        digits *= 3
    return None


def _value_of(m: Mono, n: Any) -> Any:
    """The value of a monomial at a number ``n``."""
    small = {LOGARITHMS[0]: 1, LOGARITHMS[1]: 2, LOGARITHMS[2]: 3}
    if m in small:
        out = n
        for _ in range(small[m]):
            if out <= 0:
                return None
            out = mpmath.log(out)
        return out
    if m == LAST:
        return None
    total = mpmath.mpf(0)
    for g, c in m.log:
        v = _value_of(g, n)
        if v is None:
            return None
        total += c.value() * v
    return mpmath.exp(total)


def _equal_near(a: Expr, b: Expr, side: Side, size: Fraction) -> Verification:
    """The two sides have the same values close to the point."""
    with mpmath.workdps(_DPS):
        for v in side.near(size):
            u, w = (mp_value(e, {side.x: v}) for e in (a, b))
            if u is None or w is None or mpmath.im(u) or mpmath.im(w):
                return Verification(VStatus.UNKNOWN, "no value close to the point")
            if abs(u - w) > _SMALL * max(abs(u), 1):
                return Verification(VStatus.FAILED, f"different values at {mpmath.nstr(v, 8)}")
    return Verification(VStatus.NUMERIC, f"{_DPS}-digit evaluation close to the point")


def replace_method(found: Verification, other: Verification) -> Verification:
    if other.status not in _OK:
        return found
    return Verification(found.status, f"{other.method}; {found.method}")


# -- the steps -------------------------------------------------------------------------------------
_KNOWN: Final = ("series.known", "series.take_out", "series.formula")


@dataclass
class _Steps:
    """The steps of a solution, in their order."""

    q: Asked
    checker: Checker
    current: Expr
    """The function as it is written now."""
    known: dict[Expr, Eq] = field(default_factory=dict)
    """The expansions of its parts so far."""

    def verified(self, step: Step) -> Step:
        try:
            found = self._found(step)
        except (UndecidedError, UnsupportedError, MoreTermsError) as unknown:
            found = Verification(VStatus.UNKNOWN, str(unknown))
        return replace(step, verification=found)

    def _found(self, step: Step) -> Verification:
        rule, after = step.rule_id, step.after
        if rule == "series.combine":
            said = _statement_of(after)
            follows = self.checker.follows(self.current, self.known.values(), said)
            return worst((follows, self._said(after)))
        if rule not in _KNOWN:
            found = self.checker.equality(step.before, after)
            self.current = after
            return found
        found = self._said(after)
        if rule == "series.formula":
            found = worst((found, self._formula(step)))
        if rule != "series.take_out":
            for e in after.items if isinstance(after, Tuple) else (after,):
                if isinstance(e, Eq):
                    self.known[e.lhs] = e
        return found

    def _said(self, after: Expr) -> Verification:
        """A list of statements, or the answer."""
        if isinstance(after, Tuple) and any(isinstance(i, Claim) for i in after.items):
            after = _statement_of(after)
        return self.checker.statement(after)

    def _formula(self, step: Step) -> Verification:
        """The known expansion in ``u``, and what it gives for the ``u`` of
        the step before."""
        params = dict(step.explanation.params) if step.explanation is not None else {}
        formula, letter = params.get("formula"), params.get("u")
        if not isinstance(formula, Eq) or not isinstance(letter, Sym):
            return Verification(VStatus.UNKNOWN, "no formula")
        own = Checker(letter, sides_of(letter, Int(0), "+")).statement(formula)
        said = _statement_of(step.after)
        before = step.before
        if isinstance(before, Eq) and before.lhs in (said.lhs, params.get("part")):
            said = Eq(said.lhs, said.rhs)
            return worst((own, self.checker.follows(before.rhs, (), said)))
        part = params.get("part")
        assert isinstance(part, Expr)
        return worst((own, self.checker.follows(part, self.known.values(), said)))


def _statement_of(e: Expr) -> Eq:
    """``f = \\dots`` without ``for x > 0``."""
    said = e.items[0] if isinstance(e, Tuple) else e
    if not isinstance(said, Eq):
        raise UnsupportedError("not a statement")
    return said


def sides_in(answer: Expr, q: Asked) -> tuple[Side, ...]:
    """The sides for which the answer is given: ``for x > 0``, or both."""
    both = sides_of(q.x, q.a)
    if not isinstance(answer, Tuple):
        return both
    for claim in answer.items[1:]:
        if isinstance(claim, Claim) and claim.kind == "valid_for" and len(claim.items) == 1:
            found = tuple(s for s in both if s.condition == claim.items[0])
            if found:
                return found
    raise UnsupportedError("not a side of the point")


def verify_expansion(d: Derivation, q: Asked) -> tuple[Derivation, Verification]:
    """Every step of a solution with first terms and ``O``, and its answer."""
    try:
        sides = sides_in(d.result, q)
        checker = Checker(q.x, sides)
        run = _Steps(q, checker, d.start)
        steps = tuple(run.verified(s) for s in d.steps)
        answer = _answer(d.result, q, checker)
    except (UndecidedError, UnsupportedError, MoreTermsError) as unknown:
        return d, Verification(VStatus.UNKNOWN, str(unknown))
    return replace(d, steps=steps), answer


def verify_polynomial(d: Derivation, q: Asked) -> tuple[Derivation, Verification]:
    """A Taylor polynomial with its steps, and a last step that adds the
    ``O``."""
    own = Question(q.f, q.x, q.a, q.name, q.degree)
    inner = verify_taylor(Derivation(d.start, d.steps[-2].after, d.steps[:-1], 0.0), own)[0]
    try:
        answer = _answer(d.result, q, Checker(q.x, sides_in(d.result, q)))
    except (UndecidedError, UnsupportedError, MoreTermsError) as unknown:
        answer = Verification(VStatus.UNKNOWN, str(unknown))
    last = replace(d.steps[-1], verification=answer)
    return replace(d, steps=(*inner.steps, last)), answer


def _answer(answer: Expr, q: Asked, checker: Checker) -> Verification:
    said = _statement_of(answer)
    if said.lhs != q.f:
        return Verification(VStatus.UNKNOWN, "not about the function")
    if q.side is not None and all(s.sign != (1 if q.side == "+" else -1) for s in checker.sides):
        return Verification(VStatus.FAILED, "the other side of the point")
    for side in checker.sides:
        found = asked(side, lambda x: _in_form(said.rhs, x, q.degree))
        if found is not None:
            return Verification(VStatus.UNKNOWN, found)
    return checker.answer(said)


def _with_one_constant(e: Expr, x: Sym) -> list[Expr]:
    """The terms; ``\\frac{1}{5} + \\sin 4`` next to each other are one."""
    out: list[Expr] = []
    for t in e.terms if isinstance(e, Add) else (e,):
        if out and t.free_of(x) and out[-1].free_of(x):
            out[-1] = add(out[-1], t)
        else:
            out.append(t)
    return out


def _in_form(rhs: Expr, x: Reader, degree: int | None) -> str | None:
    """What is wrong with the form: the terms are single ones, the largest
    first, and with a degree all up to it are there."""
    if isinstance(rhs, Neg):
        rhs = rhs.arg
    if isinstance(rhs, Mul) and isinstance(rhs.factors[-1], Add):
        rhs = rhs.factors[-1]  # with a factor in front of a bracket
    shown, order = order_of(rhs)
    if order is None:
        return "no O in the answer"
    last: Mono | None = None
    for t in _with_one_constant(shown, x.side.x):
        s = x.of(t)
        if s.rest is not None or len(s.terms) != 1:
            return "a term that is not a single one"
        if last is not None and compare(s.terms[0][1], last) >= 0:
            return "the terms are not sorted"
        last = s.terms[0][1]
    end = x.of(order).leading[1]
    if last is not None and compare(end, last) >= 0:
        return "the order is not smaller than the last term"
    if degree is not None and compare(end, to_power(N, of(-degree))) >= 0:
        return "terms up to the degree are left out"
    return None


__all__ = [
    "Checker",
    "by_values",
    "has_order",
    "order_of",
    "sides_in",
    "up_to_order",
    "verify_expansion",
    "verify_polynomial",
    "worst",
]
