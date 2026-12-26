r"""Names around transforms (ADR-0021): the letters of ``\mathcal{L}\{f(t)\}(s)`` that
need not be written, and the notations of the unit step function.

The parser and the printers share these rules, so that what is printed without a
letter is read back with the same one.
"""

from __future__ import annotations

from collections.abc import Iterable
from typing import Final

from incal.ir.nodes import Apply, Expr, Int, Meta, Sym, Transform
from incal.ir.subst import free_letters

TIMES: Final = ("t", "x", "tau", "u", "z")
"""The variable of a function that is transformed: the first of these letters in it."""
FREQUENCIES: Final = ("s", "p", "z", "omega", "w", "x")
"""The variable of a transform, in the same way."""


def default_variable(kind: str, letters: Iterable[str]) -> str:
    r"""The variable of the function inside ``\mathcal{L}\{…\}`` or ``\mathcal{L}^{-1}\{…\}``
    with these letters: ``t`` or ``s`` when nothing else fits."""
    known = set(letters)  # membership only
    order = TIMES if kind == "laplace" else FREQUENCIES
    return next((n for n in order if n in known), order[0])


def default_target(kind: str, letters: Iterable[str]) -> str:
    r"""The variable of the result: ``s`` after ``\mathcal{L}``, ``t`` after
    ``\mathcal{L}^{-1}``, or another letter when this one is taken."""
    known = set(letters)  # membership only
    order: tuple[str, ...] = FREQUENCIES if kind == "laplace" else TIMES
    return next(n for n in (*order, "q") if n not in known)


def transform(kind: str, expr: Expr, var: Sym, target: Expr) -> Transform:
    r"""``\mathcal{L}\{expr\}(target)``"""
    return Transform(kind, expr, var, target)


def shown_letters(e: Transform) -> tuple[bool, bool]:
    """Whether the variable and the target have to be written. A target that is not the
    usual letter, because the function has that one in it, is written too."""
    inside = {s.name for s in free_letters(e.expr)} | {
        n.fn for _, n in e.expr.walk() if isinstance(n, Apply) and not n.is_known
    }
    variable = default_variable(e.kind, inside)
    target = default_target(e.kind, inside | {variable})
    usual = default_target(e.kind, ())
    return e.var != Sym(variable), e.target != Sym(target) or target != usual


def usual_letter_taken(e: Transform) -> bool:
    r"""``s`` is a number in ``\mathcal{L}\{st\}``, so the transform is a function of ``p``."""
    usual = Sym(default_target(e.kind, ()))
    return e.target != usual and usual in free_letters(e.expr)


STEPS: Final[dict[str, str]] = {
    "u": "u",
    "H": "H",
    "U": "U",
    "theta": "\\theta",
    "script": "\\mathcal{U}",
}
"""The unit step function by its hint, ``step-u`` and so on."""
_PREFIX: Final = "step-"
INDEX: Final = "step-index"
"""Written with the place as an index, ``u_{2}(t)``."""


def step(arg: Expr, style: tuple[str, ...] = ()) -> Apply:
    """The unit step function at ``arg``, written in this style (``u(t - 2)``)."""
    return Apply("step", (arg,), Meta(hints=style) if style else None)


def impulse(arg: Expr, order: int = 0) -> Apply:
    """``δ(arg)``, or its derivative of this order."""
    return Apply("impulse", (arg, Int(order)) if order else (arg,))


def style_of(e: Expr) -> tuple[str, ...]:
    """How the first step function in ``e`` is written."""
    for _, n in e.walk():
        if isinstance(n, Apply) and n.fn == "step":
            return tuple(h for h in n.hints() if h.startswith(_PREFIX))
    return ()


def step_name(e: Apply) -> str:
    """The name of a step function, a key of :data:`STEPS`."""
    names = (h.removeprefix(_PREFIX) for h in e.hints())
    return next((n for n in names if n in STEPS), "u")


__all__ = [
    "FREQUENCIES",
    "INDEX",
    "STEPS",
    "TIMES",
    "default_target",
    "default_variable",
    "impulse",
    "shown_letters",
    "step",
    "step_name",
    "style_of",
    "transform",
    "usual_letter_taken",
]
