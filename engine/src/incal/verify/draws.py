r"""Random numbers for the letters of a problem, with both signs for every letter.

``\sqrt{a^2} = a`` and the region ``|z| > a`` for ``a^n`` are right for every ``a > 0``. A check
with a few random numbers must not depend on luck to find the wrong ones: the second row of
numbers has the opposite signs of the first, and rows 3 and 4 the other pairs of signs. A sign
that the conditions of the problem rule out (``a > 0``) is not used, also where a step has only
some of the letters: ``b > 0`` for ``0 < a < b``.
"""

from __future__ import annotations

import random
from collections.abc import Callable, Sequence
from fractions import Fraction
from typing import Final

from incal.ir.nodes import Domain, Expr, Sym
from incal.ir.subst import free_letters
from incal.verify.check import conditions_hold

TRIES: Final = 200


class Draws:
    """Rows of numbers, one after the other"""

    def __init__(
        self, conditions: Sequence[Expr], rng: random.Random, *, whole: bool = False
    ) -> None:
        """``whole``: a letter for a whole number has the sign that ``size`` gives it."""
        self.whole = whole
        self.conditions = tuple(conditions)
        self.rng = rng
        self.rows = 0
        self.signs: dict[Sym, int] = {}

    def row(
        self, letters: Sequence[Sym], size: Callable[[Sym], Fraction]
    ) -> dict[Sym, Fraction] | None:
        """``size``: a positive number for a letter. ``None``: no numbers were found for which
        the conditions hold."""
        asked, letters = letters, self._with_others(letters)
        names = set(letters)
        said = tuple(c for c in self.conditions if free_letters(c) <= names)
        bound = {s for c in said for s in free_letters(c)}  # membership only
        real = [s for s in letters if not (self.whole and s.domain is Domain.INTEGER)]
        for s in real:
            if s not in self.signs:
                self.signs[s] = self.rng.choice((1, -1))
        turn = -1 if self.rows % 2 else 1
        other = -1 if self.rows % 4 > 1 else 1
        wanted = {s: self.signs[s] * turn * (other if i % 2 else 1) for i, s in enumerate(real)}
        self.rows += 1
        for i in range(TRIES):
            point = {s: size(s) for s in letters}
            for s in real:
                free = 2 * i >= TRIES and s in bound
                point[s] *= self.rng.choice((1, -1)) if free else wanted[s]
            if not said or conditions_hold(said, point):
                return {s: point[s] for s in asked}
        return None

    def _with_others(self, letters: Sequence[Sym]) -> list[Sym]:
        """These letters, and the ones that a condition ties to them"""
        out = list(letters)
        grew = bool(out)
        while grew:
            grew = False
            for c in self.conditions:
                own = free_letters(c)
                more = sorted(own - set(out), key=lambda s: s.name)
                if more and own & set(out):
                    out += more
                    grew = True
        return out


def rows_for(letters: Sequence[Sym]) -> int:
    """How many rows show all pairs of signs"""
    return 4 if len([s for s in letters if s.domain is not Domain.INTEGER]) > 1 else 2
