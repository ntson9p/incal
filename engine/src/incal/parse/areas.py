r"""Unknown functions under an integral (ADR-0021 §7).

In ``y(t) = t + \int_0^t y(\tau)\sin(t - \tau)\,d\tau`` the letter ``y`` is a function: an
equation has an integral from 0 to a letter, and ``y`` stands before brackets with the
variable of the integral, or with ``t - \tau``, in them. Everywhere else ``y(\tau)`` is a
product (docs/04 §2)."""

from __future__ import annotations

from typing import Final

from incal.parse import vocab
from incal.parse.differentials import rows_of, walk
from incal.parse.errors import Span
from incal.parse.raw import (
    RAtom,
    Raw,
    RGroup,
    RIntegral,
    RLetter,
    RNum,
    RPow,
    RProduct,
    RRel,
    strip,
)

UNKNOWN: Final = frozenset(
    {*vocab.FUNCTION_LETTERS, *"xyzwXYZW", "phi", "varphi", "psi", "i", "v", "q", "I", "Q", "V"}
)
"""Letters that are functions before ``(\\tau)``. ``u`` is the unit step function."""
MOVED: Final = UNKNOWN - {"i", "v", "q", "I", "Q", "V"}
"""Letters that are functions before ``(t - \\tau)`` too; ``k(t - \\tau)`` is a product."""


def functions_inside(root: Raw) -> dict[str, tuple[str, Span]]:
    """Each unknown function under an integral of an equation: its variable, and where."""
    out: dict[str, tuple[str, Span]] = {}
    for row in rows_of(root):
        if not (isinstance(row, RRel) and row.rel == "="):
            continue
        for area in walk(row):
            if not isinstance(area, RIntegral):
                continue
            upper = end_of(area)
            if upper is None:
                continue
            for name, where in _called(area.body, area.var.name, upper):
                out.setdefault(name, (upper, where))
    return out


def end_of(area: RIntegral) -> str | None:
    """``t`` for ``\\int_0^t``"""
    if area.lower is None or area.upper is None:
        return None
    lower, upper = strip(area.lower), strip(area.upper)
    if not (isinstance(lower, RNum) and lower.text == "0"):
        return None
    name = _name(upper)
    return None if name == area.var.name else name


def _called(body: Raw, v: str, t: str) -> list[tuple[str, Span]]:
    out: list[tuple[str, Span]] = []
    for raw in walk(body):
        if not isinstance(raw, RProduct):
            continue
        for i, (f, g) in enumerate(zip(raw.factors, raw.factors[1:], strict=False)):
            group = g.base if isinstance(g, RPow) else g
            name = _name(f)
            if raw.ops[i] != "juxt" or not isinstance(group, RGroup) or name in (None, v, t):
                continue
            assert name is not None
            if is_place(name, group.inner, v, t):
                out.append((name, (f.span[0], group.span[1])))
    return out


def is_place(name: str, arg: Raw, v: str, t: str) -> bool:
    """``(\\tau)`` or ``(t - \\tau)`` after the letter of a function"""
    if _name(strip(arg)) == v:
        return name in UNKNOWN
    letters = {r.name for r in walk(arg) if isinstance(r, (RLetter, RAtom))}
    return letters == {v, t} and name in MOVED


def _name(raw: Raw) -> str | None:
    if (
        isinstance(raw, RLetter)
        and raw.name not in ("d", "e")
        and (raw.function or raw.name != "i")
    ):
        return raw.name
    return raw.name if isinstance(raw, RAtom) and raw.name in vocab.GREEK else None


__all__ = ["end_of", "functions_inside", "is_place"]
