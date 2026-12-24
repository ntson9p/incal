r"""Checks of Taylor polynomials and Taylor series (ADR-0019 §6, P5.5).

Everything is measured with the verifier's own exact coefficients
``\frac{f^{(k)}(a)}{k!}`` (:mod:`incal.verify.local`), which are found without
differentiating:

* a **polynomial** ``T_n``, the formula with ``f^{(k)}(a)`` and the table of the
  derivatives have to give these coefficients exactly;
* a **series** with a general term has to give the first coefficients exactly
  (:data:`ENOUGH`, or more when it has gaps); it has to converge on the set in
  the answer, by the certificate of :mod:`incal.verify.power_series`; and its
  sum, enclosed, has to be the value of the function at numbers all over the
  set, at every end that belongs to it too. The set may not be too small
  either: where the series converges outside it, the function has no value or
  another one;
* the **steps** from the function to the series are equalities, checked in the
  same two ways.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, field, replace
from typing import Final

import mpmath

from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.nodes import (
    REALS,
    Add,
    And,
    Apply,
    At,
    Claim,
    Derivative,
    Eq,
    Expr,
    Frac,
    In,
    Mul,
    Ne,
    Neg,
    Or,
    Pow,
    Sum,
    Sym,
    Table,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.verify.check import equivalent, verify_derivation
from incal.verify.constants import ZERO, Num, UndecidedError, UnsupportedError
from incal.verify.convergence import constant_value
from incal.verify.defined import unproved
from incal.verify.local import Expansion, Local, NoSeriesError, TooShortError, coefficients
from incal.verify.pieces import one_in_each, same_on
from incal.verify.power_series import (
    ends_of,
    is_true,
    region,
    verify_power,
    zeros_of,
)
from incal.verify.real_values import undefined_part
from incal.verify.relations import same_solutions
from incal.verify.series_functions import Domain, at_number, check_at, check_equal, critical, places

ENOUGH: Final = 12
"""So many coefficients of a step are compared."""
IN_ANSWER: Final = 20
"""And so many of the answer: at least, and more for a series with gaps."""
MOST: Final = 48
PLACES: Final = 4
"""A step is checked at so many numbers, the answer at all of them."""
_EXTRA: Final = (2, 6, 14, 40)
_FEWER: Final = (5, 2)
"""So many coefficients of a derivative are compared when they get long."""
_LATEST: Final = 150
"""A function whose first power is above it is not compared."""
_DIGITS: Final = 40
_OK: Final = (VStatus.PASSED, VStatus.NUMERIC)
_RANK: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)
_UNDECIDED: Final = (UndecidedError, UnsupportedError, TooShortError)


@dataclass(frozen=True)
class Question:
    """What is expanded: ``f`` (called ``name``) in ``x`` about ``a``."""

    f: Expr
    x: Sym
    a: Expr
    name: str = "f"
    degree: int | None = None

    @property
    def call(self) -> Expr:
        return Apply(self.name, (self.x,))


# -- comparing coefficients ------------------------------------------------------------------------
def same_number(a: Num, b: Num) -> VStatus:
    """``a = b``: by their form, or to many digits when the forms differ."""
    gap = a + -b
    if gap == ZERO:
        return VStatus.PASSED
    try:
        return VStatus.PASSED if gap.sign() == 0 else VStatus.FAILED
    except UndecidedError:
        with mpmath.workdps(_DIGITS):
            size = max(abs(a.value()), mpmath.mpf(1))
            near = abs(gap.value()) < size * mpmath.mpf(10) ** -_DIGITS
        return VStatus.NUMERIC if near else VStatus.UNKNOWN


@dataclass
class _Numbers:
    """The coefficients of ``f``, of its derivatives and of ``T_n``, and of
    the expressions that name them."""

    q: Question
    centre: Num
    readers: dict[int, Expansion] = field(default_factory=dict)

    def reader(self, size: int) -> Expansion:
        """Reads expressions with ``f(x)``, ``f''(0)`` and ``T_3(x)`` in
        them."""
        if size not in self.readers:
            self.readers[size] = Expansion(self.q.x, self.centre, size)
        return self.readers[size]

    def of(self, e: Expr, size: int) -> Local:
        reader = self.reader(size)
        for _, n in e.walk():
            if n not in reader.known:
                own = self._named(n, reader)
                if own is not None:
                    reader.known[n] = own
        return reader.of(e)

    def _named(self, n: Expr, reader: Expansion) -> Local | None:
        q = self.q
        if n == q.call:
            return reader.of(q.f)
        if isinstance(n, Derivative) and n.expr == q.call:
            return self._derived(n.order, reader)
        if isinstance(n, At) and isinstance(n.expr, Derivative) and n.expr.expr == q.call:
            if n.point != q.a:
                raise UnsupportedError("a derivative at another number")
            return reader.number(reader.start(self._derived(n.expr.order, reader)))
        if n == Apply(q.name, (q.a,)):
            return reader.number(reader.start(reader.of(q.f)))
        degree = polynomial_degree(n, q.x)
        if degree is not None:
            own = reader.of(q.f)
            c = [own.at(k) for k in range(degree + 1)]
            if own.end <= degree and not own.is_nothing:
                raise TooShortError
            found = [x for x in (Local(k, _one(v, reader)) for k, v in enumerate(c) if v != ZERO)]
            return reader.add(*found)
        return None

    def _derived(self, k: int, reader: Expansion) -> Local:
        out = reader.of(self.q.f)
        for _ in range(k):
            out = reader.slope(out)
        return out

    def equal(self, a: Expr, b: Expr, most: int = ENOUGH) -> Verification:
        """The coefficients of ``a`` and ``b`` up to the power ``most``, or as
        many from the first one on when both begin later (``x^{300} e^x``)."""
        for extra in _EXTRA:
            try:
                u, v = self.of(a, most + extra), self.of(b, most + extra)
                if u.is_nothing and v.is_nothing:
                    return Verification(VStatus.PASSED, "both sides are 0")
                first = min(u.v, v.v)
                last = most if first <= most else first + most
                if first > _LATEST:
                    break
                if first > most:
                    u, v = self.of(a, last + extra), self.of(b, last + extra)
            except TooShortError:
                continue
            end = min(u.end, v.end)
            if end <= last and not (_has_order(a) or _has_order(b)):
                continue
            worst = VStatus.PASSED
            for k in range(first, end if _has_order(b) else last + 1):
                found = same_number(u.at(k), v.at(k))
                worst = min(worst, found, key=_RANK.index)
                if worst is VStatus.FAILED:
                    return Verification(worst, f"the coefficients of the power {k} differ")
            return Verification(worst, f"exact coefficients up to the power {last}")
        return Verification(VStatus.UNKNOWN, "no terms to compare")


def _one(c: Num, reader: Expansion) -> tuple[Num, ...]:
    return (c, *[ZERO] * (reader.size - 1))


def _has_order(e: Expr) -> bool:
    """``O(x^5)`` is in ``e``."""
    return any(isinstance(n, Apply) and n.fn == "O" for _, n in e.walk())


def polynomial_degree(e: Expr, x: Sym) -> int | None:
    """3 for ``T_3(x)``."""
    if isinstance(e, Apply) and e.fn.startswith("T_") and e.args == (x,):
        n = e.fn[2:]
        return int(n) if n.isdecimal() else None
    return None


def degree_bound(e: Expr, x: Sym) -> int | None:
    """``e`` is a polynomial in ``x`` with at most this degree."""
    if e.free_of(x) or isinstance(e, At):
        return 0
    if e == x:
        return 1
    if isinstance(e, Neg):
        return degree_bound(e.arg, x)
    if isinstance(e, Frac):
        return degree_bound(e.num, x) if e.den.free_of(x) else None
    if isinstance(e, (Add, Mul)):
        found = [degree_bound(c, x) for c in e.children()]
        if None in found:
            return None
        known = [d for d in found if d is not None]
        return max(known) if isinstance(e, Add) else sum(known)
    if isinstance(e, Pow):
        base, k = degree_bound(e.base, x), rational_value(e.exp)
        if base is None or k is None or k < 0 or k.denominator != 1:
            return None
        return base * int(k)
    return None


# -- the checks ------------------------------------------------------------------------------------
@dataclass
class _Checker:
    q: Question
    numbers: _Numbers
    inner: Domain | None = None
    """The set for the steps to the series: where the known series hold."""
    at: list[dict[Expr, Expr]] = field(default_factory=list)

    # -- statements about f, its derivatives and T_n ------------------------------------------
    def statement(self, e: Expr) -> Verification:
        """An equation, or a list of them."""
        if isinstance(e, Table):
            return _worst(self.statement(c) for c in e.children())
        if isinstance(e, Tuple):
            return _worst(self.statement(c) for c in e.items)
        if not isinstance(e, Eq):
            return Verification(VStatus.UNKNOWN, "not an equation")
        n = polynomial_degree(e.lhs, self.q.x)
        if n is not None:
            return self.polynomial(n, e.rhs)
        found = self.same_coefficients(e.lhs, e.rhs)
        if (
            found.status is VStatus.UNKNOWN
            and isinstance(e.lhs, Derivative)
            and e.lhs.expr == self.q.call
        ):
            return equivalent(Derivative(self.q.f, self.q.x, e.lhs.order), e.rhs)
        return found

    def same_coefficients(self, a: Expr, b: Expr) -> Verification:
        """As many coefficients as the length of the constants allows: all of
        them prove that two polynomials are equal."""
        left, right = degree_bound(a, self.q.x), degree_bound(b, self.q.x)
        whole = None if left is None or right is None else max(left, right)
        proof = whole is not None or _has_order(a) or _has_order(b)
        for most in (max(ENOUGH, whole or 0), *_FEWER):
            try:
                found = self.numbers.equal(a, b, most)
                exact = proof and (whole is None or most >= whole)
                return (
                    found if exact or found.status is not VStatus.PASSED else _numeric(found, a, b)
                )
            except UnsupportedError as long:
                if isinstance(long, NoSeriesError):
                    raise
        return Verification(VStatus.UNKNOWN, "constants that are too long")

    def polynomial(self, n: int, rhs: Expr) -> Verification:
        """``T_n(x) = \\ldots``: a polynomial of degree at most ``n`` with the
        coefficients of ``f``."""
        q = self.q
        most = degree_bound(rhs, q.x)
        if most is None:
            return Verification(VStatus.UNKNOWN, "not a polynomial")
        own = coefficients(q.f, q.x, q.a, n)
        found = self.numbers.of(rhs, max(most, n) + 1)
        worst = VStatus.PASSED
        for k in range(max(most, n) + 1):
            here = same_number(found.at(k), own[k] if k <= n else ZERO)
            worst = min(worst, here, key=_RANK.index)
        return Verification(worst, "the exact Taylor coefficients of the function")

    # -- equalities --------------------------------------------------------------------------
    def equality(self, a: Expr, b: Expr) -> Verification:
        """A step from the function to its series."""
        exact = self.numbers.equal(a, b)
        if exact.status not in _OK or self.inner is None:
            return exact if exact.status is not VStatus.PASSED else _numeric(exact, a, b)
        at = [p for p in self.at if _is_defined(a, p) and _is_defined(b, p)]
        if len(at) > PLACES:
            at = [at[i * (len(at) - 1) // (PLACES - 1)] for i in range(PLACES)]
        found = check_equal(a, b, self.inner, at)
        return replace(found, method=f"{exact.method}; {found.method}")

    # -- where a series holds ----------------------------------------------------------------
    def where(self, f: Expr, series: Expr, said: Expr, *, final: bool) -> Verification:
        """The series converges to ``f`` for the numbers of the set ``said``,
        and, when this is the answer, for no others."""
        x = self.q.x
        sums = [n for _, n in series.walk() if isinstance(n, Sum)]
        if not sums:
            return Verification(VStatus.UNKNOWN, "no series")
        own = [region(s, x) for s in sums]
        whole = own[0] if len(own) == 1 else And(tuple(own))
        out = [v for v in ends_of(said, x) if is_true(said, x, v) is False]
        more = [v for v in out if is_true(whole, x, v)]
        full = Or((said, *(Eq(x, v) for v in more))) if more else said
        if is_true(whole, x, self.q.a) is False:
            # \\sum x^{n-1}: |x| < 1 is solved, and 0 is left out in the answer
            full = And((full, Ne(x, self.q.a)))
        same = same_solutions(whole, full, x, lambda a, b, c: equivalent(a, b, None, c), ())
        if same.status not in _OK:
            return Verification(
                same.status, f"not the numbers for which the series converges: {same.method}"
            )
        for v in more if final else ():
            here: dict[Expr, Expr] = {x: v}
            if undefined_part(at_number(f, here)) is None and (
                check_at(f, series, [here]).status is not VStatus.FAILED
            ):
                return Verification(VStatus.UNKNOWN, "the series may hold at one more end")
        return Verification(same.status, "the growth of the coefficients")

    def answer(self, answer: Expr) -> Verification:
        """The last statement of a solution."""
        if isinstance(answer, Eq):
            return self.statement(answer)
        if not isinstance(answer, Tuple) or len(answer.items) != 2:
            return Verification(VStatus.UNKNOWN, "not an answer")
        said, valid = answer.items
        if not isinstance(valid, Claim):
            return Verification(VStatus.UNKNOWN, "not an answer")
        where, holes = read_valid(valid, self.q.x)
        found = self.holes(where, holes)
        if found.status is not VStatus.PASSED:
            return found
        gap = unproved(self.q.f, self.q.x, where, holes, not_zero(valid, self.q.x))
        if gap is not None:
            return gap
        if isinstance(said, Eq):
            return self.finite(said, where, holes)
        if isinstance(said, Claim) and said.kind == "expansion":
            return self.expansion(said, where, holes)
        return Verification(VStatus.UNKNOWN, "not an answer")

    def holes(self, where: Expr, holes: tuple[Expr, ...]) -> Verification:
        """The numbers left out are those at which ``f`` has no value."""
        q = self.q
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

    def finite(self, said: Eq, where: Expr, holes: tuple[Expr, ...]) -> Verification:
        q = self.q
        most = degree_bound(said.rhs, q.x)
        if said.lhs not in (q.f, q.call) or most is None:
            return Verification(VStatus.UNKNOWN, "not a polynomial")
        found = same_on(q.f, said.rhs, q.x, where, holes)
        exact = self.numbers.equal(q.f, said.rhs, max(most, ENOUGH))
        return _worst((found, exact))

    def expansion(self, said: Claim, where: Expr, holes: tuple[Expr, ...]) -> Verification:
        q = self.q
        if len(said.items) != 3 or said.items[0] != q.f:
            return Verification(VStatus.UNKNOWN, "not an expansion of the function")
        _, series, shown = said.items
        sums = [n for _, n in series.walk() if isinstance(n, Sum)]
        if not sums:
            return Verification(VStatus.UNKNOWN, "no series")
        exact = self.numbers.equal(q.f, series, min(MOST, IN_ANSWER * max(1, _gap(sums, self))))
        last = self.last_power(shown)
        if last is None:
            return Verification(VStatus.UNKNOWN, "the first terms are not powers")
        first = self.numbers.equal(shown, series, last)
        domain = Domain(q.x, where, holes)
        at = [p for s in sums[:1] for p in places(domain, s)]
        more = one_in_each(q.f, q.x, where, holes)
        if more is None:
            return Verification(VStatus.UNKNOWN, "the numbers where the formula changes")
        at += [{q.x: v} for v in more if {q.x: v} not in at]
        values = check_equal(q.f, series, domain, at)
        region_ = self.where(q.f, series, where, final=True)
        found = _worst((exact, first, values, region_))
        if found.status not in _OK:
            return found
        method = f"{exact.method}; {values.method}; {region_.method}"
        return Verification(found.status, method)

    def last_power(self, shown: Expr) -> int | None:
        """The highest power in ``\\frac{1}{x^2} + 1 + \\frac{x^2}{2}``, whose
        terms are single ones."""
        found = []
        for t in shown.terms if isinstance(shown, Add) else (shown,):
            own = self.numbers.of(t, ENOUGH)
            powers = [k for k in range(own.v, own.v + ENOUGH) if own.at(k) != ZERO]
            if len(powers) != 1:
                return None
            found += powers
        return max(found)


def _gap(sums: Iterable[Sum], c: _Checker) -> int:
    """2 for a series in ``x^2``: its coefficients have gaps."""
    from incal.verify.power_series import as_power, read_powers  # noqa: PLC0415

    most = 1
    for s in sums:
        p = read_powers(s.expr, s.var)
        if p is not None:
            most = max(most, as_power(p.main)[1])
    return most


def _numeric(v: Verification, a: Expr, b: Expr) -> Verification:
    """Finitely many coefficients do not prove an equality."""
    found = equivalent(a, b) if not (_has_series(a) or _has_series(b)) else None
    if found is not None and found.status in _OK:
        return found
    return replace(v, status=VStatus.NUMERIC)


def _has_series(e: Expr) -> bool:
    return any(isinstance(n, Sum) for _, n in e.walk())


def _is_defined(e: Expr, place: dict[Expr, Expr]) -> bool:
    return undefined_part(at_number(e, place)) is None


def _worst(found: Iterable[Verification]) -> Verification:
    return min(found, key=lambda v: _RANK.index(v.status))


def not_zero(c: Claim, x: Sym) -> tuple[Expr, ...]:
    """The expressions that are said to be not 0: ``for \\sin x \\ne 0``."""
    return tuple(i.lhs for i in c.items if isinstance(i, Ne) and i.lhs != x)


def read_valid(c: Claim, x: Sym) -> tuple[Expr, tuple[Expr, ...]]:
    """The set and the numbers left out: ``for -1 < x < 1, x \\ne 0``."""
    everywhere = In(x, REALS)
    if c.kind == "valid_everywhere":
        return everywhere, ()
    sets = [i for i in c.items if not isinstance(i, Ne)]
    holes = tuple(i.rhs for i in c.items if isinstance(i, Ne) and i.lhs == x)
    if len(sets) > 1:
        raise UnsupportedError("not one set")
    return (sets[0] if sets else everywhere), holes


# -- the steps -------------------------------------------------------------------------------------
_STATEMENTS: Final = (
    "taylor.formula",
    "taylor.derivatives",
    "taylor.put_in",
    "taylor.coefficients",
    "taylor.expansions",
    "taylor.parts",
    "taylor.division",
    "taylor.combine",
    "taylor.cut",
)


def verify_taylor(d: Derivation, q: Question) -> tuple[Derivation, Verification]:
    """Every step of a solution verified, and its answer against the
    function."""
    centre = constant_value(q.a)
    if centre is None or centre[0]:
        return d, Verification(VStatus.UNKNOWN, "the centre is not a number")
    checker = _Checker(q, _Numbers(q, centre[1]))
    _set_domain(checker, d)
    steps = tuple(_guarded(s, checker) for s in d.steps)
    last = steps[-1].verification if steps and steps[-1].after == d.result else None
    if last is not None and steps[-1].rule_id in ("taylor.result", "taylor.finite"):
        return replace(d, steps=steps), last
    try:
        answer = checker.answer(d.result)
    except NoSeriesError as gone:
        answer = Verification(VStatus.FAILED, f"no Taylor series: {gone.reason}")
    except _UNDECIDED as unknown:
        answer = Verification(VStatus.UNKNOWN, str(unknown))
    return replace(d, steps=steps), answer


def _set_domain(c: _Checker, d: Derivation) -> None:
    """The set in which the steps are checked, from the step that names it."""
    for s in d.steps:
        if s.rule_id not in ("taylor.where", "taylor.result", "taylor.remainder"):
            continue
        said = s.after
        if s.rule_id == "taylor.result" and isinstance(said, Tuple):
            valid = said.items[-1]
            assert isinstance(valid, Claim)
            said = read_valid(valid, c.q.x)[0]
        sums = [n for _, n in s.before.walk() if isinstance(n, Sum)]
        if sums:
            c.inner = Domain(c.q.x, said, _holes_in(d.result, c.q.x))
            c.at = places(c.inner, sums[0])
        return


def _holes_in(answer: Expr, x: Sym) -> tuple[Expr, ...]:
    """The numbers that the answer leaves out: 0 for a series with
    ``\\frac{1}{x}``."""
    valid = answer.items[-1] if isinstance(answer, Tuple) else None
    return read_valid(valid, x)[1] if isinstance(valid, Claim) else ()


def _guarded(step: Step, c: _Checker) -> Step:
    try:
        return _verified(step, c)
    except NoSeriesError as gone:
        found = Verification(VStatus.UNKNOWN, f"no Taylor series: {gone.reason}")
    except _UNDECIDED as unknown:
        found = Verification(VStatus.UNKNOWN, str(unknown))
    return replace(step, verification=found)


def _verified(step: Step, c: _Checker) -> Step:
    rule = step.rule_id
    if rule == "taylor.derivative":
        inner = verify_derivation(Derivation(step.before, step.after, step.children, 0.0))
        found = c.same_coefficients(step.before, step.after)
        if found.status is not VStatus.FAILED:
            other = equivalent(step.before, step.after)
            found = other if found.status is VStatus.UNKNOWN else _worst((found, other))
        return replace(step, children=inner.steps, verification=found)
    if rule == "taylor.remainder":
        assert isinstance(step.before, Eq)
        series = next(n for _, n in step.before.rhs.walk() if isinstance(n, Sum))
        own = verify_power(Derivation(series, step.children[-1].after, step.children, 0.0), c.q.x)
        found = c.where(step.before.lhs, step.before.rhs, step.after, final=True)
        return replace(step, children=own.steps, verification=found)
    if rule == "taylor.part":
        return _part(step, c)
    children = tuple(_guarded(s, c) for s in step.children)
    if rule in _STATEMENTS:
        found = c.statement(step.after)
    elif rule in ("taylor.where", "taylor.ends"):
        assert isinstance(step.before, Eq)
        found = c.where(step.before.lhs, step.before.rhs, step.after, final=rule == "taylor.ends")
    elif rule in ("taylor.result", "taylor.finite"):
        found = c.answer(step.after)
    else:
        found = c.equality(step.before, step.after)
    return replace(step, children=children, verification=found)


def _part(step: Step, c: _Checker) -> Step:
    """The polynomial of a part ``g`` of the function, found by its own
    steps."""
    said = step.before
    assert isinstance(said, Eq) and isinstance(said.lhs, Apply)
    own = Question(said.rhs, c.q.x, c.q.a, said.lhs.fn)
    d = Derivation(said.rhs, step.children[-1].after, step.children, 0.0)
    steps = verify_taylor(d, own)[0].steps
    found = _Checker(own, _Numbers(own, c.numbers.centre)).statement(step.after)
    return replace(step, children=steps, verification=found)


__all__ = [
    "Question",
    "degree_bound",
    "polynomial_degree",
    "read_valid",
    "same_number",
    "verify_taylor",
]
