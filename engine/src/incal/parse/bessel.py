r"""``J_0(3t)``, ``J_n(x)``: the Bessel function of the first kind (ADR-0022 §9).

``J`` with an index before brackets is the function, and not a letter times the brackets. It is
the letter when it stands somewhere else without brackets (``J_1\omega + J_2``, moments of
inertia), and when it is a function or a sequence of the problem.
"""

from __future__ import annotations

from incal.parse.differentials import walk
from incal.parse.raw import Raw, RGroup, RIndexed, RLetter, RPow, RPrime, RProduct
from incal.parse.switches import name_and_index

LETTER = "J"


def order_of(raw: Raw) -> Raw | None:
    """The index of ``J_0``, ``J_n``, ``J_{\\nu}`` or ``J_{n+1}``"""
    if not isinstance(raw, (RLetter, RIndexed)):
        return None
    name, index = name_and_index(raw)
    return index if name == LETTER else None


def is_letter_somewhere(root: Raw) -> bool:
    """Some ``J_k`` stands without brackets after it."""
    called = set()  # identities; membership only
    for raw in walk(root):
        if isinstance(raw, RProduct):
            for i, (f, g) in enumerate(zip(raw.factors, raw.factors[1:], strict=False)):
                core = g.base if isinstance(g, (RPow, RPrime)) else g
                if raw.ops[i] == "juxt" and isinstance(core, RGroup) and core.bracket == "(":
                    called.add(id(f.base if isinstance(f, (RPow, RPrime)) else f))
    return any(order_of(r) is not None and id(r) not in called for r in walk(root))


__all__ = ["is_letter_somewhere", "order_of"]
