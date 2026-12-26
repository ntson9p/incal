r"""Sequences written with square brackets, ``x[n-1]``, as in signal theory (ADR-0022 §2).

They are read in Z transforms, and in an equation where the same letter stands before two
different brackets with a counting letter: ``y[n] - \frac12 y[n-1] = u[n]``."""

from __future__ import annotations

from dataclasses import replace
from typing import Final

from incal.parse import vocab
from incal.parse.differentials import walk
from incal.parse.errors import Span
from incal.parse.raw import (
    RAtom,
    Raw,
    RGroup,
    RLetter,
    RNum,
    RPow,
    RProduct,
    RRel,
    RSum,
    RSystem,
    RTransform,
    RTuple,
    children,
    map_children,
    strip,
)

DISCRETE: Final = ("z_transform", "inverse_z_transform")
COUNTING: Final = ("n", "k", "m", "j")


def is_about_sequences(raw: Raw, task: str) -> bool:
    """A Z transform, or an equation for a sequence with square brackets"""
    if task in DISCRETE:
        return True
    found = [r for r in walk(raw) if isinstance(r, RTransform)]
    if found:
        return any(r.kind in DISCRETE for r in found)
    return task in ("", "auto", "solve") and is_signal_equation(raw)


def is_signal_equation(root: Raw) -> bool:
    """``y[n+1] = 2y[n]``: one letter before two different brackets"""
    top = strip(root)
    rows = top.rows if isinstance(top, RSystem) else (top,)
    if isinstance(top, RTuple) and top.bracket is None:
        rows = top.items
    equations = [r for r in map(strip, rows) if isinstance(r, RRel) and r.rel == "="]
    seen: dict[tuple[str, str], set[str]] = {}
    for eq in equations:
        for name, group in _bracketed(eq):
            letters = {x.name for x in walk(group) if isinstance(x, RLetter)}
            if len(letters) == 1 and name not in letters:
                (n,) = letters
                if n in COUNTING:
                    seen.setdefault((name, n), set()).add(_shape(group.inner))
    return any(len(shapes) > 1 for shapes in seen.values())


def _bracketed(raw: Raw) -> list[tuple[str, RGroup]]:
    out: list[tuple[str, RGroup]] = []
    for r in walk(raw):
        if isinstance(r, RProduct):
            for i, g in enumerate(r.factors[1:]):
                name, group = _name(r.factors[i]), _group(g)
                if r.ops[i] == "juxt" and name and group is not None:
                    out.append((name, group))
    return out


def _shape(raw: Raw) -> str:
    """The same text for the same index, wherever it stands"""
    inner = strip(raw)
    if isinstance(inner, RSum):
        rest = (f"{sign}{_shape(x)}" for sign, _, x in inner.rest)
        return "".join((_shape(inner.first), *rest))
    if isinstance(inner, RNum):
        return inner.text
    if isinstance(inner, RLetter):
        return inner.name
    return f"{type(inner).__name__}({','.join(_shape(c) for c in children(inner))})"


def with_signals(raw: Raw, found: dict[Span, str]) -> Raw:
    """``x[n-1]`` is a value of the sequence ``x``, like ``x(n-1)``; ``found``:
    the places of these brackets and the letters of the sequences."""
    out = map_children(raw, lambda kid: with_signals(kid, found))
    if isinstance(out, RProduct):
        factors = list(out.factors)
        for i, g in enumerate(factors[1:]):
            name = _name(factors[i])
            group = _group(g)
            if out.ops[i] == "juxt" and name and group is not None:
                round_ = replace(group, bracket="(")
                factors[i + 1] = replace(g, base=round_) if isinstance(g, RPow) else round_
                found[group.span] = name
        out = replace(out, factors=tuple(factors))
    return out


def _group(raw: Raw) -> RGroup | None:
    """The brackets in ``y[n]`` and ``y[n]^2``"""
    inner = raw.base if isinstance(raw, RPow) else raw
    return inner if isinstance(inner, RGroup) and inner.bracket == "[" else None


def _name(raw: Raw) -> str | None:
    if isinstance(raw, RLetter):
        return raw.name if raw.name not in ("d", "e", "i") else None
    return raw.name if isinstance(raw, RAtom) and raw.name in vocab.GREEK else None


__all__ = ["DISCRETE", "is_about_sequences", "is_signal_equation", "with_signals"]
