"""Result types of :func:`incal.parse.parse_latex` (docs/04 §3)."""

from __future__ import annotations

from dataclasses import dataclass

from incal.ir.nodes import Expr


@dataclass(frozen=True)
class Assumption:
    """A non-obvious reading the parser chose (docs/04 §2, §3).

    ``id`` names the ambiguity rule (``"const-e"``), ``message_key`` the
    Fluent message that explains it, ``chosen`` the reading that was taken
    (``"constant"``), ``params`` the message arguments in a fixed order.
    """

    id: str
    message_key: str
    chosen: str
    params: tuple[tuple[str, str], ...] = ()


@dataclass(frozen=True)
class ParseResult:
    """The IR of the input and the assumptions made to build it, each listed
    once, in the order they were first made (left to right)."""

    expr: Expr
    assumptions: tuple[Assumption, ...]
