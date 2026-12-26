r"""The sign of an expression in letters where some conditions hold (ADR-0020 §4):
``\omega^2 - \gamma^2`` is positive for ``\omega > \gamma > 0``. The proof is exact; when it
finds nothing, that says nothing about the sign."""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, field
from fractions import Fraction

from incal.algebra.terms import Term, expand, is_positive, read_sum, sign_of, write_sum
from incal.ir.build import num, sub
from incal.ir.nodes import Add, Apply, Domain, Expr, Frac, Gt, Int, Lt, Neg, Pow, Root, Sym
from incal.ir.subst import free_letters, substitute


def never_real(e: Expr, nonzero: Sym | None = None, conditions: Iterable[Expr] = ()) -> bool:
    r"""``\sqrt{-C^2y^2 - 1}``: a square root of something that is always negative, where the
    conditions hold. ``nonzero`` is a letter that is not 0: ``\sqrt{-y^4}`` is real for ``y = 0``
    only."""
    if nonzero is None:
        return _is_never_real(e, tuple(conditions))
    size = Sym(f"{nonzero.name}#size")
    where = (*conditions, Gt(size, Int(0)))
    return all(_is_never_real(substitute(e, {nonzero: v}), where) for v in (size, Neg(size)))


def _is_never_real(e: Expr, where: tuple[Expr, ...]) -> bool:
    return any(
        isinstance(n, Root) and n.index == Int(2) and sign_where(n.radicand, where) < 0
        for _, n in e.walk()
    )


def sign_where(e: Expr, conditions: Iterable[Expr]) -> int:
    r"""The sign of ``e`` wherever the conditions hold, 0 when it is not seen: ``\omega^2 -
    \gamma^2`` with ``\omega > \gamma`` and ``\gamma > 0`` is ``s^2 + 2s\gamma`` for ``\omega =
    \gamma + s``, and both terms are positive. A condition that has no such form is left out."""
    gaps = [g for c in conditions if (g := _above_zero(c)) is not None]
    for g in gaps:
        times = _multiple(e, g)
        if times:
            return 1 if times > 0 else -1
    if (whole := _of_squares(e, gaps)) != 0:
        return whole
    letters = _in_positive_letters(gaps)
    terms = [
        _sign_of_term(t, letters.positive) for t in read_sum(expand(substitute(e, letters.values)))
    ]
    signs = {sign for sign, _ in terms}
    return signs.pop() if len(signs) == 1 and any(sure for _, sure in terms) else 0


@dataclass
class PositiveLetters:
    r"""Letters written with letters that are any positive number where some conditions hold:
    ``p = 1 + p_1`` for ``p > 1``."""

    positive: set[Expr] = field(default_factory=set)
    """The positive letters, old and new."""
    values: dict[Expr, Expr] = field(default_factory=dict)
    """``p``: ``1 + p_1``"""
    meaning: dict[Expr, Expr] = field(default_factory=dict)
    """``p_1``: ``p - 1``"""


def in_positive_letters(conditions: Iterable[Expr]) -> PositiveLetters:
    """The letters where the conditions hold. A condition without such a form is left out."""
    return _in_positive_letters([g for c in conditions if (g := _above_zero(c)) is not None])


def _in_positive_letters(gaps: Iterable[Expr]) -> PositiveLetters:
    out = PositiveLetters()
    positive, put = out.positive, out.values
    for gap in sorted(gaps, key=lambda g: len(free_letters(g))):
        g = expand(substitute(gap, put))
        if g in positive or isinstance(g, Sym):
            positive.add(g)
            continue
        found = _larger_letter(g, positive) or _letter_of(g, positive)
        if found is None:
            continue
        letter, k, rest = found
        if rest == Int(0) and k > 0:
            positive.add(letter)
            continue
        more = Sym(f"{letter.name}#more", Domain.POSITIVE)
        value = expand(Frac(sub(more, rest), num(k)))
        put.update({v: expand(substitute(w, {letter: value})) for v, w in put.items()})
        put[letter] = value
        out.meaning[more] = gap
        positive.discard(letter)
        positive.add(more)
    return out


def _of_squares(e: Expr, gaps: Iterable[Expr]) -> int:
    r"""The sign of a sum with squares in it that must not be multiplied out: ``(k -
    m\omega^2)^2 + c^2\omega^2`` is positive for ``c > 0`` and ``\omega > 0``."""
    if not isinstance(e, Add) or not any(_is_square(t) for t in e.terms):
        return 0
    known: set[Expr] = {g for g in map(expand, gaps) if isinstance(g, Sym)}
    sure = False
    for t in e.terms:
        if _is_square(t):
            continue
        signs = [_sign_of_term(s, known) for s in read_sum(expand(t))]
        if any(sign < 1 for sign, _ in signs):
            return 0
        sure = sure or any(s for _, s in signs)
    return 1 if sure else 0


def _is_square(e: Expr) -> bool:
    return isinstance(e, Pow) and isinstance(e.base, Add) and e.exp == Int(2)


def _above_zero(c: Expr) -> Expr | None:
    r"""``\omega - \gamma`` for ``\omega > \gamma``"""
    if isinstance(c, Gt):
        return sub(c.lhs, c.rhs)
    return sub(c.rhs, c.lhs) if isinstance(c, Lt) else None


def _multiple(e: Expr, g: Expr) -> Fraction | None:
    """``k`` for ``e = kg`` with a number ``k``"""
    ours, theirs = ({t.key(): t.coef for t in read_sum(expand(s))} for s in (e, g))
    if not theirs or ours.keys() != theirs.keys():
        return None
    ratios = {ours[key] / c for key, c in theirs.items()}
    return ratios.pop() if len(ratios) == 1 else None


def _larger_letter(g: Expr, positive: set[Expr]) -> tuple[Sym, Fraction, Expr] | None:
    r"""``\omega`` for ``\omega - \gamma`` with ``\gamma > 0``: written as ``\gamma + s`` it
    is still seen to be positive."""
    for t in read_sum(g):
        if t.coef <= 0 or len(t.factors) != 1:
            continue
        letter = t.factors[0][0]
        found = _letter_of(g, positive - {letter}, letter)
        if found is not None and all(_sign_of_term(s, positive)[0] < 0 for s in read_sum(found[2])):
            return found
    return None


def _letter_of(
    g: Expr, positive: set[Expr], wanted: Expr | None = None
) -> tuple[Sym, Fraction, Expr] | None:
    """``(v, k, r)`` for ``g = kv + r`` with a number ``k`` and a letter that is only there"""
    terms = read_sum(g)
    for t in terms:
        if len(t.factors) == 1 and t.factors[0][1] == 1:
            v = t.factors[0][0]
            rest = write_sum([s for s in terms if s is not t]) if len(terms) > 1 else Int(0)
            if wanted is not None and v != wanted:
                continue
            if isinstance(v, Sym) and v not in positive and rest.free_of(v):
                return v, t.coef, rest
    return None


def _is_real(e: Expr) -> bool:
    """A letter, or an unknown function ``y(x)``: they stand for real numbers."""
    return isinstance(e, Sym) or (
        isinstance(e, Apply) and e.meta is not None and "dependent" in e.meta.hints
    )


def _sign_of_term(t: Term, positive: set[Expr]) -> tuple[int, bool]:
    """The sign, and whether the term cannot be 0: ``b^2`` can be."""
    sure, sign = True, 1 if t.coef > 0 else -1 if t.coef < 0 else 0
    for base, power in t.factors:
        if base in positive or is_positive(base):
            continue
        if sign_of(base) < 0 and isinstance(power, Fraction) and power.denominator == 1:
            sign = -sign if power % 2 else sign
            continue
        if not _is_real(base) or not isinstance(power, Fraction):
            return 0, False
        if power <= 0 or power % 2:
            return 0, False
        sure = False
    return sign, sure


__all__ = ["PositiveLetters", "in_positive_letters", "never_real", "sign_where"]
