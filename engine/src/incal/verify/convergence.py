r"""Whether a series of numbers converges: the verifier's own verdict
(ADR-0019 §6).

:func:`verdict` decides ``\sum a_n`` from the exact growth of ``a_n``,
without the test that a solution uses:

* When ``a_n`` has an expansion (:mod:`incal.verify.growth`), or one on
  each class ``n = Pm + j`` for a pattern of signs with the period ``P``:
  ``\sum |a_n|`` converges when it does on every class; otherwise
  ``\sum a_n`` converges exactly when ``a_n \to 0`` and the series of the
  blocks ``a_{Pm} + \dots + a_{Pm+P-1}`` converges, whose terms have one
  sign from some ``m`` on.
* When it is a sum of waves (``\frac{\sin n}{n}``), by
  :mod:`incal.verify.waves`.
* Otherwise by bounds, which can show absolute convergence, and divergence
  when the terms keep one sign. Such a series with absolute values in it
  (``\\frac{|\\sin n|}{n}``) behaves like the one without them.

:class:`UndecidedError` and :class:`UnsupportedError` are raised when none
of these gives an answer.
"""

from __future__ import annotations

from enum import Enum
from functools import lru_cache
from typing import Final

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.build import add, mul, neg
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Domain,
    Expr,
    Frac,
    Int,
    Limit,
    Mul,
    Neg,
    Sym,
)
from incal.ir.subst import free_letters, substitute
from incal.verify.constants import ZERO, Num, UndecidedError, UnsupportedError
from incal.verify.evaluate import mp_value
from incal.verify.growth import (
    TERMS,
    UNIT,
    Expander,
    MoreTermsError,
    OscillationError,
    answered,
    classes,
    compare,
    direction,
    limit,
    line_of,
    summable,
)
from incal.verify.limits import is_no_limit
from incal.verify.waves import bounds, turning, waves

_INF: Final = Const(ConstKind.INF)
_NO_LETTER: Final = Sym("", Domain.INTEGER)
_WAVE: Final = Sym("wave")
_APART: Final = mpmath.mpf(10) ** -8
"""Two values that differ by more than this are different."""


class Verdict(Enum):
    ABSOLUTE = "converges_absolutely"
    CONDITIONAL = "converges_conditionally"
    DIVERGENT = "diverges"


@lru_cache(maxsize=512)
def verdict(term: Expr, n: Sym) -> Verdict:
    """Whether ``\\sum term`` over the whole numbers ``n`` converges."""
    try:
        return _decided(term, n)
    except (OscillationError, UndecidedError, UnsupportedError):
        if never_settles(term, n) or _stays_away(term, n):
            return Verdict.DIVERGENT
        raise


def _stays_away(term: Expr, n: Sym) -> bool:
    """``(-1)^n \\sin n``: on the even numbers alone the terms do not tend
    to 0."""
    try:
        return any(sequence_limit(p, n) != (0, ZERO) for p in classes(term, n))
    except (OscillationError, UndecidedError, UnsupportedError):
        return False


def _decided(term: Expr, n: Sym) -> Verdict:
    parts = classes(term, n)
    try:
        return _with_few_terms(term, n, parts) or answered(n, lambda x: _verdict(x, parts))
    except OscillationError:
        pass
    except UndecidedError:
        # \\frac{(-1)^n}{\\ln n}: the terms of a pair are too close to be told
        # apart; Dirichlet's test needs no pairs
        return answered(n, lambda x: _by_waves(x, turning(term, n)))
    swinging: Exception
    try:
        return _together([answered(n, lambda x, p=p: _by_waves(x, p)) for p in parts])  # type: ignore[misc]
    except OscillationError as error:
        swinging = error
    except UndecidedError:
        # \\frac{(-1)^n \\sin^2 n}{n}: the sum diverges over the even numbers and
        # over the odd ones, and the signs belong to the waves
        return answered(n, lambda x: _by_waves(x, turning(term, n)))
    found = [answered(n, lambda x, p=p: _by_bounds(x, p)) for p in parts]  # type: ignore[misc]
    if all(v is Verdict.ABSOLUTE for v in found):
        return Verdict.ABSOLUTE
    if len(found) == 1 and found[0] is not None:
        return found[0]
    return _by_sizes(term, n, str(swinging))


def _with_few_terms(term: Expr, n: Sym, parts: list[Expr]) -> Verdict | None:
    """The first and shortest expansions, and then Dirichlet's test: many
    more terms of ``\\frac{1}{\\ln(n+1)}`` take long and do not help."""
    if len(parts) == 1:
        return None
    try:
        return _verdict(Expander(n, TERMS[0]), parts)
    except (MoreTermsError, ZeroDivisionError, OverflowError, RecursionError):
        pass
    try:
        found = answered(n, lambda x: _by_waves(x, turning(term, n)))
    except (OscillationError, UndecidedError, UnsupportedError):
        return None
    return None if found is Verdict.DIVERGENT else found


def _by_sizes(term: Expr, n: Sym, reason: str) -> Verdict:
    """``\\frac{|\\sin n|}{n}`` by ``\\frac{\\sin n}{n}``: a series with terms
    of one sign converges exactly when it does with other signs of the terms
    absolutely."""
    bare = without_sizes(term)
    low, high = answered(n, lambda x: tuple(s.sign() for s in bounds(x, term)))
    if bare == term or (low < 0 < high):
        raise UndecidedError(reason)
    found = verdict(bare, n)
    return found if found is Verdict.ABSOLUTE else Verdict.DIVERGENT


def without_sizes(e: Expr) -> Expr:
    """Another expression of the same size, without the absolute values
    around its factors."""
    if isinstance(e, Apply) and e.fn == "abs":
        return without_sizes(e.args[0])
    if isinstance(e, (Neg, Mul, Frac)):
        return e.rebuild(tuple(without_sizes(c) for c in e.children()))
    return e


def _verdict(x: Expander, parts: list[Expr]) -> Verdict:
    series = [x.of(p) for p in parts]
    if all(summable(s) for s in series):
        return Verdict.ABSOLUTE
    if any(limit(s) != (0, ZERO) for s in series):
        return Verdict.DIVERGENT
    return Verdict.CONDITIONAL if summable(x.work.add(*series)) else Verdict.DIVERGENT


def _by_waves(x: Expander, e: Expr) -> Verdict:
    w = waves(x, e)
    if w.converges_absolutely():
        return Verdict.ABSOLUTE
    return Verdict.CONDITIONAL if w.converges() else Verdict.DIVERGENT


def _together(found: list[Verdict]) -> Verdict:
    """The verdict from those on the classes: all convergent, or one
    divergent and the others convergent."""
    divergent = found.count(Verdict.DIVERGENT)
    if divergent > 1:
        raise UndecidedError("several parts diverge")
    if divergent:
        return Verdict.DIVERGENT
    return Verdict.CONDITIONAL if Verdict.CONDITIONAL in found else Verdict.ABSOLUTE


def _by_bounds(x: Expander, e: Expr) -> Verdict | None:
    low, high = bounds(x, e)
    if summable(low) and summable(high):
        return Verdict.ABSOLUTE
    if (low.sign() > 0 and not summable(low)) or (high.sign() < 0 and not summable(high)):
        return Verdict.DIVERGENT
    return None


# -- limits of sequences ------------------------------------------------------------------------
Value = tuple[int, Num] | None
"""``(0, c)`` for ``c``, ``(±1, 0)`` for ``±∞``, ``None``: no limit."""


@lru_cache(maxsize=512)
def sequence_limit(term: Expr, n: Sym) -> Value:
    """The limit of ``term`` as ``n \\to \\infty`` over the whole numbers."""
    try:
        return _limit_of_sequence(term, n)
    except (OscillationError, UndecidedError, UnsupportedError):
        if never_settles(term, n):
            return None
        raise


def _limit_of_sequence(term: Expr, n: Sym) -> Value:
    parts = classes(term, n)
    found = [_limit_on_class(p, n) for p in parts]
    first = found[0]
    if first is None or any(v is None for v in found):
        return None
    for v in found[1:]:
        assert v is not None
        if v[0] != first[0] or (v[1] - first[1]).sign():
            return None
    return first


def _limit_on_class(e: Expr, n: Sym) -> Value:
    try:
        return answered(n, lambda x: limit(x.of(e)))
    except OscillationError:
        pass
    try:
        return answered(n, lambda x: _limit_of_waves(x, e))
    except OscillationError:
        pass
    return answered(n, lambda x: _limit_between(x, e))


def never_settles(e: Expr, n: Sym) -> bool:
    """``\\sin(\\ln n)``, ``2 + \\cos\\sqrt n`` and ``e^{\\sin n}``: the angles
    ``u_n`` come close to every angle again and again, because ``u_n \\to
    \\infty`` with ``u_{n+1} - u_n \\to 0``, or because they grow by an
    algebraic number, which is no rational multiple of ``\\pi``. So ``w_n =
    \\sin u_n`` comes close to every number of ``[-1, 1]``. Then ``c_n g(w_n)
    + d_n`` with ``c_n \\to c \\ne 0`` and ``d_n \\to d`` has no limit when the
    continuous ``g`` has two values, and neither has it with ``c_n \\to
    \\pm\\infty`` when the signs of ``g(w) + \\lim \\frac{d_n}{c_n}`` differ."""
    found = [x for _, x in e.walk() if isinstance(x, Apply) and x.fn in ("sin", "cos")]
    slow = [w for w in dict.fromkeys(found) if not w.free_of(n) and _is_dense(w.args[0], n)]
    if len(slow) != 1:
        return False
    w = slow[0]
    parts = _in_wave(substitute(e, {w: _WAVE}), n)
    if parts is None:
        return False
    factor, shape, rest = parts
    values = [mp_value(shape, {_WAVE: mpmath.mpf(k)}) for k in (-1, 0, 1)]
    known = [v.real for v in values if v is not None and abs(v.imag) < _APART]
    try:
        size = _limit_of_sequence(factor, n)
        if size is None or size == (0, ZERO):
            return False
        if size[0] == 0:
            far = _limit_of_sequence(rest, n)
            return far is not None and far[0] == 0 and max(known) - min(known) > _APART
        shift = _limit_of_sequence(Frac(rest, factor), n)
        if shift is None or shift[0]:
            return False
        ends = [v + shift[1].value() for v in known]
        return bool(min(ends) < -_APART and max(ends) > _APART)
    except (OscillationError, UndecidedError, UnsupportedError, ValueError):
        return False


def _is_dense(u: Expr, n: Sym) -> bool:
    """The numbers ``u_n`` come close to every angle, modulo ``2\\pi``."""
    try:
        turn = answered(n, lambda x: line_of(x.work.split(x.of(u))[0]))
        if turn is not None:
            return all(atom.name.isdigit() for key, _ in turn.parts for atom, _ in key)
        far = _limit_of_sequence(u, n)
        if far is None or far[0] == 0:
            return False
        after = substitute(u, {n: add(n, Int(1))})
        return _limit_of_sequence(add(after, neg(u)), n) == (0, ZERO)
    except (OscillationError, UndecidedError, UnsupportedError):
        return False


def _in_wave(e: Expr, n: Sym) -> tuple[Expr, Expr, Expr] | None:
    """``(c, g, d)`` with ``e = c\\,g(w) + d``, where ``c`` and ``d`` are free
    of ``w`` and ``g`` is free of ``n``."""
    if e.free_of(n):
        return Int(1), e, Int(0)
    kids = e.children()
    moving = [c for c in kids if not c.free_of(_WAVE)]
    if len(moving) != 1 or not isinstance(e, (Neg, Add, Mul, Frac)):
        return None
    if isinstance(e, Frac) and moving[0] is e.den:
        return None
    parts = _in_wave(moving[0], n)
    if parts is None:
        return None
    factor, shape, rest = parts
    others = [c for c in kids if c is not moving[0]]
    if isinstance(e, Neg):
        return neg(factor), shape, neg(rest)
    if isinstance(e, Add):
        return factor, shape, add(rest, *others)
    if isinstance(e, Mul):
        return mul(factor, *others), shape, mul(rest, *others)
    return Frac(factor, others[0]), shape, Frac(rest, others[0])


def _limit_of_waves(x: Expander, e: Expr) -> Value:
    w = waves(x, e)
    m = w.largest()
    if m is None:
        return 0, ZERO
    amplitudes = [s for wave in w.swings() for s in wave]
    if any(not s.terms and s.rest is not None and direction(s.rest) >= 0 for s in amplitudes):
        raise MoreTermsError
    if all(not s.terms or direction(s.leading[1]) < 0 for s in amplitudes):
        return limit(w.plain)
    if direction(m) > 0:
        low, high = bounds(x, e)
        ends = limit(low)[0], limit(high)[0]
        if ends[0] > 0 or ends[1] < 0:
            return ends[0], ZERO
        plain = w.plain.leading[1] if w.plain.terms else w.plain.rest
        if plain is not None and compare(plain, m) >= 0:
            raise UndecidedError("a sequence without bound that may tend to infinity")
    return None  # without a plain part of the size m the mean is 0: both signs come back


def _limit_between(x: Expander, e: Expr) -> Value:
    low, high = (limit(s) for s in bounds(x, e))
    if low[0] == high[0] and (low[1] - high[1]).sign() == 0:
        return low
    raise UndecidedError("the bounds have different limits")


def is_far_limit(e: Expr) -> bool:
    """``\\lim_{x \\to \\pm\\infty}`` with no other letters."""
    return (
        isinstance(e, Limit)
        and isinstance(e.point, Const)
        and e.point.kind in {ConstKind.INF, ConstKind.NEG_INF}
        and free_letters(e.expr) <= {e.var}
    )


def far_limit(e: Limit) -> Value:
    """The limit of a sequence, or of an expression that has an expansion
    for large real numbers."""
    body, x = e.expr, e.var
    if e.point != _INF:
        body = substitute(body, {x: Neg(x)})
    if x.domain is Domain.INTEGER:
        return sequence_limit(body, x)
    try:
        return answered(x, lambda w: limit(w.of(body)))
    except OscillationError as error:
        raise UndecidedError(str(error)) from error


def constant_value(e: Expr) -> Value:
    """The value of an expression without letters: a number, ``±\\infty``, or
    ``None`` for the limit of a sequence that has none."""
    if isinstance(e, Neg):
        inner = constant_value(e.arg)
        return None if inner is None else (-inner[0], -inner[1])
    if isinstance(e, Const) and e.kind in {ConstKind.INF, ConstKind.NEG_INF}:
        return (1 if e.kind is ConstKind.INF else -1), ZERO
    if isinstance(e, Limit) and is_far_limit(e):
        return far_limit(e)
    s = answered(_NO_LETTER, lambda x: x.of(e))  # another letter is refused
    if s.is_zero:
        return 0, ZERO
    if len(s.terms) != 1 or s.rest is not None or s.terms[0][1] != UNIT:
        raise UnsupportedError("not a number")
    return 0, s.terms[0][0]


def sequence_check(a: Expr, b: Expr) -> Verification | None:
    """``a = b`` for expressions with limits at ``\\pm\\infty`` in them and no
    letters, by the exact growth of the parts; ``None`` when that does not
    decide it."""
    if not any(is_far_limit(n) for e in (a, b) for _, n in e.walk()):
        return None
    try:
        values = [None if is_no_limit(e) else constant_value(e) for e in (a, b)]
        if any(v is None for v in values):
            return _agree(values[0] is values[1])
        (s, c), (t, d) = (v for v in values if v is not None)
        return _agree(s == t and (c - d).sign() == 0)
    except (UndecidedError, UnsupportedError):
        return None


def _agree(same: bool) -> Verification:
    status = VStatus.PASSED if same else VStatus.FAILED
    return Verification(status, "the growth of the parts")


__all__ = [
    "UndecidedError",
    "UnsupportedError",
    "Verdict",
    "constant_value",
    "far_limit",
    "is_far_limit",
    "sequence_check",
    "sequence_limit",
    "verdict",
    "without_sizes",
]
