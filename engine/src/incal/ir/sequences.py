r"""Elements of a sequence, ``a_{n+1}`` or ``T(n-1)`` (ADR-0019 §3).

An element is the value of a function of whole numbers: ``Apply("a", (n +
1,))``, with a hint that says how it is written. Two elements are equal when
their names and indices are, however they are written.
"""

from __future__ import annotations

from typing import Final

from incal.ir.nodes import Apply, Expr, Meta
from incal.ir.transforms import BRACKETS

SUBSCRIPT: Final = "element"
"""Written ``a_{n}``."""
CALL: Final = "element_call"
"""Written ``T(n)``."""


def element(name: str, index: Expr, *, call: bool = False, square: bool = False) -> Apply:
    """``a_{index}``, ``a(index)`` with ``call``, or ``a[index]`` with ``square`` too."""
    hints = (CALL, BRACKETS) if square else (CALL if call else SUBSCRIPT,)
    return Apply(name, (index,), Meta(hints=hints))


def is_element(e: Expr) -> bool:
    """``e`` is an element of a sequence."""
    if not isinstance(e, Apply) or e.is_known:
        return False
    hints = e.hints()
    return SUBSCRIPT in hints or CALL in hints


def is_subscript(e: Expr) -> bool:
    """An element that is written with a subscript."""
    return isinstance(e, Apply) and not e.is_known and SUBSCRIPT in e.hints()


def elements(e: Expr) -> tuple[Apply, ...]:
    """The elements in ``e``, each once, in written order."""
    found = (n for _, n in e.walk() if isinstance(n, Apply) and is_element(n))
    return tuple(dict.fromkeys(found))


__all__ = ["CALL", "SUBSCRIPT", "element", "elements", "is_element", "is_subscript"]
