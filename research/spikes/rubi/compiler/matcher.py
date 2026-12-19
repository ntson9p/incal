"""Mathematica-style pattern matching on kernel expressions.

Supports what Rubi's rule left sides use: named blanks (``a_``), head tests
(``x_Symbol``), optional patterns with Rubi's defaults (``a_.``: 0 in a sum,
1 in a product and as an exponent), repeated names (``m_ … m_`` must agree),
``Plus``/``Times`` as flat and orderless (a trailing blank takes the rest of
the factors, ``u_*…``), conditions inside patterns and alternatives.
Matching is lazy (a generator of bindings) so that a rule's condition can
reject a match and the matcher backtracks, as Mathematica does.
"""

from __future__ import annotations

import itertools
from collections.abc import Callable, Iterator
from fractions import Fraction

from kernel import ONE, ZERO, is_int, plus, times
from mma import Ex

Bindings = dict[str, object]
Check = Callable[[object, Bindings], bool]

_AC = {"Plus", "Times"}


def _head_ok(e: object, h: object) -> bool:
    if h == "Symbol":
        return isinstance(e, str)
    if h == "Integer":
        return is_int(e)
    if h == "Rational":
        return isinstance(e, Fraction) and e.denominator != 1
    if isinstance(e, Ex):
        return e.h == h
    return False


def _is_optional(p: object) -> bool:
    return isinstance(p, Ex) and p.h == "Optional"


def _free_blank(p: object, b: Bindings) -> bool:
    """A named blank without head test whose name is not bound yet."""
    if _is_optional(p):
        p = p.args[0]  # type: ignore[union-attr]
    return (
        isinstance(p, Ex)
        and p.h == "Pattern"
        and isinstance(p.args[1], Ex)
        and p.args[1].h == "Blank"
        and not p.args[1].args
        and p.args[0] not in b
    )


def _bound_name(p: object, b: Bindings) -> bool:
    if _is_optional(p):
        p = p.args[0]  # type: ignore[union-attr]
    return isinstance(p, Ex) and p.h == "Pattern" and p.args[0] in b


class Matcher:
    def __init__(self, check: Check) -> None:
        self.check = check

    def match(self, p: object, e: object, b: Bindings) -> Iterator[Bindings]:
        if not isinstance(p, Ex):
            if p == e:
                yield b
            return
        h = p.h
        if h == "Pattern":
            name, sub = p.args
            if name in b:
                if b[name] == e:
                    yield b
                return
            for b2 in self.match(sub, e, b):
                nb = dict(b2)
                nb[name] = e  # type: ignore[index]
                yield nb
            return
        if h == "Blank":
            if not p.args or _head_ok(e, p.args[0]):
                yield b
            return
        if h in ("BlankSequence", "BlankNullSequence"):
            yield b
            return
        if h == "Optional":
            yield from self.match(p.args[0], e, b)
            return
        if h == "Condition":
            for b2 in self.match(p.args[0], e, b):
                if self.check(p.args[1], b2):
                    yield b2
            return
        if h == "PatternTest":
            for b2 in self.match(p.args[0], e, b):
                if self.check(Ex(p.args[1], (e,)), b2):
                    yield b2
            return
        if h == "Alternatives":
            for alt in p.args:
                yield from self.match(alt, e, b)
            return
        if h in _AC:
            yield from self._ac(h, p.args, e, b)  # type: ignore[arg-type]
            return
        if h == "Power":
            bp, xp = p.args
            if isinstance(e, Ex) and e.h == "Power":
                for b2 in self.match(bp, e.args[0], b):
                    yield from self.match(xp, e.args[1], b2)
            if _is_optional(xp):
                for b2 in self.match(bp, e, b):
                    yield from self._default(xp, ONE, b2)
            return
        if not isinstance(e, Ex) or len(e.args) != len(p.args):
            return
        for b2 in self.match(p.h, e.h, b):
            yield from self._seq(p.args, e.args, 0, b2)

    def _seq(self, ps: tuple[object, ...], es: tuple[object, ...], i: int, b: Bindings) -> Iterator[Bindings]:
        if i == len(ps):
            yield b
            return
        for b2 in self.match(ps[i], es[i], b):
            yield from self._seq(ps, es, i + 1, b2)

    def _default(self, p: object, value: object, b: Bindings) -> Iterator[Bindings]:
        assert isinstance(p, Ex) and p.h == "Optional"
        if len(p.args) == 2:
            value = p.args[1]
        yield from self.match(p.args[0], value, b)

    def _ac(self, h: str, pats: tuple[object, ...], e: object, b: Bindings) -> Iterator[Bindings]:
        elems = list(e.args) if isinstance(e, Ex) and e.h == h else [e]
        # bound names and structural patterns first, free blanks last
        ordered = sorted(
            range(len(pats)),
            key=lambda i: (2 if _free_blank(pats[i], b) else 0 if _bound_name(pats[i], b) else 1, i),
        )
        ps = [pats[i] for i in ordered]
        default = ZERO if h == "Plus" else ONE
        build = plus if h == "Plus" else times
        n_free = sum(1 for p in ps if _free_blank(p, b))

        def rec(i: int, avail: tuple[int, ...], b: Bindings) -> Iterator[Bindings]:
            if i == len(ps):
                if not avail:
                    yield b
                return
            p = ps[i]
            last = i == len(ps) - 1
            if last and _free_blank(p, b):
                if avail:
                    value = build(*(elems[j] for j in avail)) if len(avail) > 1 else elems[avail[0]]
                    yield from self.match(p, value, b)
                elif _is_optional(p):
                    yield from self._default(p, default, b)
                return
            for k, j in enumerate(avail):
                rest = avail[:k] + avail[k + 1 :]
                for b2 in self.match(p, elems[j], b):
                    yield from rec(i + 1, rest, b2)
            if _free_blank(p, b) and len(avail) > 1:
                # Flat: a blank may take several factors/terms
                need = sum(1 for q in ps[i + 1 :] if not _is_optional(q))
                for size in range(2, len(avail) - need + 1):
                    for combo in itertools.combinations(avail, size):
                        rest = tuple(j for j in avail if j not in combo)
                        value = build(*(elems[j] for j in combo))
                        for b2 in self.match(p, value, b):
                            yield from rec(i + 1, rest, b2)
            if _is_optional(p):
                for b2 in self._default(p, default, b):
                    yield from rec(i + 1, avail, b2)

        del n_free
        yield from rec(0, tuple(range(len(elems))), b)
