"""The raw presentation tree built by the Pratt parser (docs/04 §1, step 3).

It records what was *written*: juxtaposition and explicit ``\\cdot`` stay
distinguishable (``RProduct.ops``), brackets stay as ``RGroup``, letters are
not yet constants. :mod:`incal.parse.interpret` turns it into IR.
"""

from __future__ import annotations

from dataclasses import dataclass

from incal.parse.errors import Span


@dataclass(frozen=True, slots=True)
class RNum:
    """A number as written (``"12"``, ``"2.50"``)."""

    text: str
    span: Span


@dataclass(frozen=True, slots=True)
class RLetter:
    """One Latin letter."""

    name: str
    span: Span


@dataclass(frozen=True, slots=True)
class RAtom:
    """A command that is an operand by itself: Greek letters, ``\\pi``, ``\\infty``."""

    name: str
    span: Span


@dataclass(frozen=True, slots=True)
class RGroup:
    """A bracketed group ``( )``, ``[ ]`` or ``{ }``; creates no IR node."""

    inner: Raw
    span: Span


@dataclass(frozen=True, slots=True)
class RNeg:
    """Unary minus."""

    arg: Raw
    span: Span


@dataclass(frozen=True, slots=True)
class RSum:
    """``first ± term ± term …``; ``rest`` holds ``(sign, sign span, term)``."""

    first: Raw
    rest: tuple[tuple[str, Span, Raw], ...]
    span: Span


@dataclass(frozen=True, slots=True)
class RProduct:
    """Factors with the operator between each pair: ``"juxt"`` (written side
    by side), ``"cdot"`` or ``"times"``."""

    factors: tuple[Raw, ...]
    ops: tuple[str, ...]
    span: Span


@dataclass(frozen=True, slots=True)
class RPow:
    """``base^exp``."""

    base: Raw
    exp: Raw
    span: Span


@dataclass(frozen=True, slots=True)
class RFrac:
    """``\\frac{num}{den}`` (not a derivative operator)."""

    num: Raw
    den: Raw
    span: Span


@dataclass(frozen=True, slots=True)
class RRoot:
    """``\\sqrt[index]{radicand}``; ``index`` is None for ``\\sqrt{}``."""

    radicand: Raw
    index: Raw | None
    span: Span


@dataclass(frozen=True, slots=True)
class RCall:
    """A function name with its scripts and argument: ``\\log_{sub}^{sup} arg``.

    ``parenthesized``: the argument was a bracket group right after the name
    (``\\sin(x+1)``), as opposed to a run of factors (``\\sin 2x``).
    """

    name: str
    name_span: Span
    sub: Raw | None
    sup: Raw | None
    arg: Raw
    parenthesized: bool
    span: Span


@dataclass(frozen=True, slots=True)
class RDeriv:
    """``\\frac{d^order}{d var^order}`` applied to ``operand``."""

    var: RLetter | RAtom
    order: int
    operand: Raw
    span: Span


@dataclass(frozen=True, slots=True)
class RAbs:
    """``|inner|`` or ``\\left| inner \\right|``."""

    inner: Raw
    span: Span


@dataclass(frozen=True, slots=True)
class RRel:
    """``lhs = rhs``; ``op`` is the span of the ``=``."""

    lhs: Raw
    rhs: Raw
    op: Span
    span: Span


type Raw = (
    RNum
    | RLetter
    | RAtom
    | RGroup
    | RNeg
    | RSum
    | RProduct
    | RPow
    | RFrac
    | RRoot
    | RCall
    | RDeriv
    | RAbs
    | RRel
)


def strip(raw: Raw) -> Raw:
    """``raw`` without enclosing groups."""
    while isinstance(raw, RGroup):
        raw = raw.inner
    return raw
