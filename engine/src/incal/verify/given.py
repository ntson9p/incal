r"""Conditions that a question gives for its letters: ``\int \frac{dx}{x^2 + a^2},\ a > 0``
(docs/04 §4.2).

A letter whose sign follows from them becomes a letter with that sign (its ``Domain``), so that
``\sqrt{a^2}`` is ``a`` and every value drawn for ``a`` is positive. What else they say is used
to decide other conditions: ``a \ne 0`` holds, and ``a < 0`` never does."""

from __future__ import annotations

from collections.abc import Iterable, Mapping, Sequence
from fractions import Fraction

from incal.ir.build import add, num, sub
from incal.ir.nodes import And, Domain, Expr, Frac, Ge, Gt, Int, Le, Lt, Ne, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters
from incal.verify.positive import PositiveLetters, in_positive_letters, sign_where

RELATIONS = (Gt, Ge, Lt, Le, Ne)
"""The relations a condition is made of."""

_STRICT: Mapping[type[Expr], type[Gt] | type[Lt]] = {Ge: Gt, Le: Lt}
_TURNED: Mapping[type[Expr], type[Gt] | type[Lt] | type[Ge] | type[Le]] = {
    Gt: Lt,
    Lt: Gt,
    Ge: Le,
    Le: Ge,
}


def one_by_one(conditions: Iterable[Expr]) -> tuple[Expr, ...]:
    """``0 < a`` and ``a < 1`` for ``0 < a < 1``"""
    return tuple(p for c in conditions for p in (c.items if isinstance(c, And) else (c,)))


def _turned(c: Expr) -> Expr:
    """``a > 0`` for ``0 < a``"""
    turned = _TURNED.get(type(c))
    if turned is None or not isinstance(c, RELATIONS) or rational_value(c.lhs) is None:
        return c
    return turned(c.rhs, c.lhs)


def _known(given: Sequence[Expr], *, inside: bool = False) -> list[Expr]:
    """The strict conditions among them, and ``a > 1`` for ``a \\ge 2``. With ``inside`` the
    edge is left out: ``a > 2``."""
    out: list[Expr] = []
    for c in map(_turned, given):
        if isinstance(c, (Gt, Lt)):
            out.append(c)
        elif isinstance(c, (Ge, Le)):
            strict = Gt if isinstance(c, Ge) else Lt
            end = rational_value(c.rhs)
            if inside:
                out.append(strict(c.lhs, c.rhs))
            elif end is not None and end and (end > 0) == isinstance(c, Ge):
                out.append(strict(c.lhs, num(end / 2)))
    return out


def sign_given(e: Expr, given: Sequence[Expr]) -> int:
    """The sign of ``e`` where the conditions hold, 0 when it is not seen."""
    return sign_where(e, _known(given))


def is_settled(c: Expr, given: Sequence[Expr]) -> bool | None:
    """``True`` when the condition follows from the given ones, ``False`` when it never holds
    together with them (at most at an edge), ``None`` when neither is seen."""
    if not isinstance(c, RELATIONS):
        return None
    gap = sub(c.lhs, c.rhs)
    sign = sign_given(gap, given)
    if isinstance(c, Ne):
        return True if sign or any(_is_same(c, g) for g in given) else None
    wanted = 1 if isinstance(c, (Gt, Ge)) else -1
    if sign == wanted or c in given:
        return True
    return False if sign_where(gap, _known(given, inside=True)) == -wanted else None


def _is_same(c: Ne, g: Expr) -> bool:
    """``n + 1 \\ne 0`` and ``n \\ne -1``"""
    if not isinstance(g, Ne):
        return False
    a, b, zero = sub(c.lhs, c.rhs), sub(g.lhs, g.rhs), Int(0)
    return all(sign_where(a, (where,)) for where in (Gt(b, zero), Lt(b, zero)))


def never_together(conditions: Sequence[Expr]) -> bool:
    """The conditions are seen to exclude each other: ``a > 0`` and ``a < 0``."""
    return any(is_settled(c, [d for d in conditions if d is not c]) is False for c in conditions)


def inside(given: Sequence[Expr]) -> tuple[Expr, ...]:
    """``c < 0`` for ``c \\le 0``: the conditions without the places at their edge."""
    return tuple(_STRICT[type(c)](c.lhs, c.rhs) if isinstance(c, (Ge, Le)) else c for c in given)


def signs(given: Sequence[Expr]) -> dict[Sym, Sym]:
    """The letters whose sign is known, as letters with that sign."""
    out: dict[Sym, Sym] = {}
    letters = {s for c in given for s in free_letters(c) if s.domain is Domain.REAL}
    for s in sorted(letters, key=lambda s: s.name):
        sign = sign_given(s, given)
        if sign:
            out[s] = Sym(s.name, Domain.POSITIVE if sign > 0 else Domain.NEGATIVE)
    return out


def with_signs(e: Expr, known: Mapping[Sym, Sym]) -> Expr:
    """``e`` with these letters, also where a letter is the variable of an integral."""
    if isinstance(e, Sym):
        return known.get(e, e)
    parts = e.children()
    new = tuple(with_signs(p, known) for p in parts)
    return e if all(a is b for a, b in zip(parts, new, strict=True)) else e.rebuild(new)


def in_new_letters(given: Sequence[Expr], leave: Iterable[Sym] = ()) -> PositiveLetters:
    r"""The letters where the conditions hold, written with letters that are any positive number:
    ``p = 1 + p_1`` for ``p > 1``, and ``a = \\frac{1}{1 + a_1}`` for ``0 < a < 1``. An engine that
    can only be told ``p_1 > 0`` then knows all of it. Conditions on the letters to ``leave`` are
    left out."""
    out = set(leave)
    known = _known([c for c in given if not free_letters(c) & out], inside=True)
    between = _between(known)
    letters = in_positive_letters([c for c in known if not free_letters(c) & set(between)])
    for s, (low, high) in between.items():
        more = Sym(f"{s.name}#more", Domain.POSITIVE)
        width = num(high - low)
        part = Frac(width, add(Int(1), more))
        letters.values[s] = add(num(low), part) if low else part
        letters.meaning[more] = sub(Frac(width, sub(s, num(low)) if low else s), Int(1))
        letters.positive.add(more)
    return letters


def _between(known: Sequence[Expr]) -> dict[Sym, tuple[Fraction, Fraction]]:
    """The letters with a number below and a number above them, and in no other condition."""
    ends: dict[Sym, tuple[list[Fraction], list[Fraction]]] = {}
    for c in known:
        if isinstance(c, (Gt, Lt)):
            end = rational_value(c.rhs)
            if isinstance(c.lhs, Sym) and end is not None:
                ends.setdefault(c.lhs, ([], []))[isinstance(c, Lt)].append(end)
    found = {s: (max(low), min(high)) for s, (low, high) in ends.items() if low and high}
    return {
        s: (low, high)
        for s, (low, high) in found.items()
        if low < high and all(c.free_of(s) or _is_end(c, s) for c in known)
    }


def _is_end(c: Expr, s: Sym) -> bool:
    return isinstance(c, (Gt, Lt)) and c.lhs == s and rational_value(c.rhs) is not None


def edges(given: Sequence[Expr]) -> tuple[Ne, ...]:
    """``c \\ne 0`` for ``c \\le 0``: what :func:`inside` leaves out."""
    return tuple(Ne(c.lhs, c.rhs) for c in map(_turned, given) if isinstance(c, (Ge, Le)))


__all__ = [
    "RELATIONS",
    "edges",
    "in_new_letters",
    "inside",
    "is_settled",
    "never_together",
    "one_by_one",
    "sign_given",
    "signs",
    "with_signs",
]
