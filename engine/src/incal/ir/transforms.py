r"""Names around transforms (ADR-0021, ADR-0022): the letters of
``\mathcal{L}\{f(t)\}(s)`` that need not be written, the definitions of the Fourier
transform, and the notations of the unit step function.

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

SCRIPTS: Final[dict[str, str]] = {"laplace": "L", "fourier": "F", "z_transform": "Z", "mellin": "M"}
"""The letter of each family: ``\\mathcal{F}``."""
_INVERSE: Final = "inverse_"
FOURIER: Final = ("fourier", "fourier_unitary", "fourier_frequency")
"""The definitions of the Fourier transform (:class:`~incal.ir.nodes.Transform`)."""
_LETTERS: Final[dict[str, tuple[tuple[str, ...], tuple[str, ...]]]] = {
    "laplace": (TIMES, FREQUENCIES),
    "fourier": (
        ("t", "x", "tau", "u", "y"),
        ("omega", "w", "xi", "k", "nu", "f", "s", "p", "q"),
    ),
    "fourier_frequency": (
        ("t", "x", "tau", "u", "y"),
        ("xi", "f", "nu", "s", "k", "omega", "w", "p", "q"),
    ),
    "z_transform": (("n", "k", "m", "j", "t"), ("z", "w", "s", "p")),
    "mellin": (("x", "t", "u", "y", "r"), ("s", "z", "p", "w")),
}
"""The letters of the function and of its transform, the usual one first."""
_PLACES: Final = ("k", "xi", "p", "q")
"""Letters of a Fourier transform whose function depends on ``x``, not on ``t``."""


def is_inverse(kind: str) -> bool:
    return kind.startswith(_INVERSE)


def forward_kind(kind: str) -> str:
    """``fourier`` for ``inverse_fourier`` and for ``fourier``"""
    return kind.removeprefix(_INVERSE)


def opposite(kind: str) -> str:
    """``inverse_laplace`` for ``laplace``, and the other way round"""
    return forward_kind(kind) if is_inverse(kind) else _INVERSE + kind


def family(kind: str) -> str:
    """``fourier`` for all kinds of Fourier transforms; a key of :data:`SCRIPTS`"""
    name = forward_kind(kind)
    return "fourier" if name in FOURIER else name


def _letters_of(kind: str) -> tuple[tuple[str, ...], tuple[str, ...]]:
    """The letters inside and those of the result."""
    name = forward_kind(kind)
    inner, outer = _LETTERS[name] if name in _LETTERS else _LETTERS[family(kind)]
    return (outer, inner) if is_inverse(kind) else (inner, outer)


def default_variable(kind: str, letters: Iterable[str]) -> str:
    r"""The variable of the function inside ``\mathcal{L}\{…\}`` or ``\mathcal{L}^{-1}\{…\}``
    with these letters: ``t`` or ``s`` when nothing else fits."""
    known = set(letters)  # membership only
    order = _letters_of(kind)[0]
    return next((n for n in order if n in known), order[0])


def default_target(kind: str, letters: Iterable[str]) -> str:
    r"""The variable of the result: ``s`` after ``\mathcal{L}``, ``t`` after
    ``\mathcal{L}^{-1}``, or another letter when this one is taken; ``x`` for a function of
    ``k`` after ``\mathcal{F}^{-1}``."""
    known = set(letters)  # membership only
    order = _letters_of(kind)[1]
    if is_inverse(kind) and family(kind) == "fourier" and default_variable(kind, known) in _PLACES:
        order = ("x", *(n for n in order if n != "x"))
    more = (f"{order[0]}_{k}" for k in range(1, len(known) + 2))  # every letter is taken
    return next(n for n in (*order, "q", "v", "b", *more) if n not in known)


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
    usual = default_target(e.kind, (variable,))
    said = e.target.name if isinstance(e.target, Sym) else None
    return e.var.name != variable, said != target or target != usual


def usual_letter_taken(e: Transform) -> bool:
    r"""``s`` is a number in ``\mathcal{L}\{st\}``, so the transform is a function of ``p``."""
    usual = Sym(default_target(e.kind, (e.var.name,)))
    return usual not in (e.target, e.var) and usual in free_letters(e.expr)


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
BRACKETS: Final = "square-brackets"
"""``x[n]``, ``u[n]`` and ``\\delta[n]``: signals that depend on a whole number."""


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
    "BRACKETS",
    "FOURIER",
    "FREQUENCIES",
    "INDEX",
    "SCRIPTS",
    "STEPS",
    "TIMES",
    "default_target",
    "default_variable",
    "family",
    "forward_kind",
    "impulse",
    "is_inverse",
    "opposite",
    "shown_letters",
    "step",
    "step_name",
    "style_of",
    "transform",
    "usual_letter_taken",
]
