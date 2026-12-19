"""Result types of :func:`incal.parse.parse_latex` (docs/04 §3)."""

from __future__ import annotations

from dataclasses import dataclass, field

from incal.ir.nodes import Expr
from incal.parse.errors import Span


@dataclass(frozen=True)
class Assumption:
    """A non-obvious reading the parser chose (docs/04 §2, §3).

    ``id`` names the ambiguity rule (``"const-e"``), ``message_key`` the
    Fluent message that explains it, ``chosen`` the reading that was taken
    (``"constant"``), ``params`` the message arguments in a fixed order.
    ``span`` is where the reading applies in the input (not part of equality,
    like the spans of IR nodes); ``alternatives`` are the other readings a
    client can choose with ``parse_latex(source, overrides={id: reading})``.
    """

    id: str
    message_key: str
    chosen: str
    params: tuple[tuple[str, str], ...] = ()
    span: Span | None = field(default=None, compare=False)
    alternatives: tuple[str, ...] = ()


@dataclass(frozen=True)
class ParseResult:
    """The IR of the input and the assumptions made to build it, each listed
    once, ordered by where they start in the input."""

    expr: Expr
    assumptions: tuple[Assumption, ...]
