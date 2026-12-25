r"""Random places on both sides of 0.

``|t| = t`` holds at every place with ``t > 0``. A check that looks at a few random places can by
chance see only such places (6 of them about once in 20 times), and a wrong sign for ``t < 0`` is
not found. So after its usual places a check looks on until each ``u`` of an ``|u|`` or a
``\sqrt{u^2}``, and each letter, had both signs, or until it seems to have only one.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from typing import Any, Final

import mpmath

from incal.ir.nodes import Apply, Domain, Expr, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.verify.evaluate import mp_value

EXTRA_DRAWS: Final = 24
"""Random places that are drawn after the usual ones."""
EXTRA_PLACES: Final = 6
"""How many of them are looked at: only those with a new sign are."""

type Mpc = Any


def insides(exprs: Iterable[Expr], letters: Iterable[Sym]) -> tuple[Expr, ...]:
    """The ``u`` of each ``|u|`` and ``\\sqrt{u^2}`` that has a value when the letters have one."""
    known = set(letters)
    found: dict[Expr, None] = {}
    for e in exprs:
        for _, n in e.walk():
            if isinstance(n, Apply) and n.fn == "abs":
                found[n.args[0]] = None
            elif isinstance(n, Root) or (isinstance(n, Pow) and _is_root(n)):
                under = n.radicand if isinstance(n, Root) else n.base
                found |= {p.base: None for _, p in under.walk() if _is_even(p)}  # type: ignore[attr-defined]
    return tuple(u for u in found if u.free_symbols() and set(u.free_symbols()) <= known)


def _is_root(n: Pow) -> bool:
    q = rational_value(n.exp)
    return q is not None and q.denominator % 2 == 0


def _is_even(n: Expr) -> bool:
    if not isinstance(n, Pow):
        return False
    q = rational_value(n.exp)
    return q is not None and q.denominator == 1 and q % 2 == 0


class BothSides:
    """The signs that some expressions had at the places looked at."""

    def __init__(self, exprs: Iterable[Expr], letters: Iterable[Sym] = ()) -> None:
        moving = [s for s in letters if s.domain in {Domain.REAL, Domain.COMPLEX}]
        self.parts = tuple(dict.fromkeys((*exprs, *moving)))
        self.seen: set[tuple[int, int]] = set()
        self.draws = 0
        self.places = 0

    def is_enough(self) -> bool:
        """Nothing is missing after the usual places, or it was looked for long enough."""
        self.draws += 1
        both = len(self.seen) == 2 * len(self.parts)
        return both or self.draws > EXTRA_DRAWS or self.places == EXTRA_PLACES

    def is_new(self, env: Mapping[Sym, Mpc]) -> bool:
        """The place has a sign that was not seen."""
        found = not self._signs(env) <= self.seen
        self.places += found
        return found

    def add(self, env: Mapping[Sym, Mpc]) -> None:
        self.seen |= self._signs(env)

    def _signs(self, env: Mapping[Sym, Mpc]) -> set[tuple[int, int]]:
        out = set()
        for i, u in enumerate(self.parts):
            v = env.get(u) if isinstance(u, Sym) else mp_value(u, dict(env))
            if v is not None and mpmath.im(v) == 0 and mpmath.re(v) != 0:
                out.add((i, 1 if mpmath.re(v) > 0 else -1))
        return out


__all__ = ["BothSides", "insides"]
