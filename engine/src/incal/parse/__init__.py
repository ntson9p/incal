"""LaTeX → IR: the input side of incal (docs/04-latex-input.md, ADR-0005).

Pipeline (docs/04 §1)::

    scan        source → tokens, each with its span in the original string
    normalize   drop/rewrite presentation-only LaTeX; tokens keep their spans
                (the source map for error positions)
    Pratt parse tokens → raw tree with explicit juxtaposition
    interpret   raw tree → IR, recording an Assumption for each non-obvious
                reading (docs/04 §2)

Phase 0 subset: numbers, single Latin letters, lowercase Greek, ``e``/``i``
(as constants, with assumptions), ``\\pi``, ``\\infty``; ``+ - \\cdot
\\times``, juxtaposition, ``^``, ``\\frac``, ``\\sqrt``, brackets, ``|x|``;
the elementary functions (``\\sin`` … ``\\ln \\exp \\log``,
``\\operatorname{…}``); ``\\frac{d}{dx}`` operators; one ``=``.

Never uses ``eval``/``sympify``/``parse_expr``; does not import SymPy.
Any string either parses or raises :class:`ParseError`; input size and
nesting are bounded.
"""

from __future__ import annotations

from incal.parse.errors import ParseError, Span
from incal.parse.interpret import interpret
from incal.parse.normalize import normalize
from incal.parse.pratt import MAX_DEPTH, Parser
from incal.parse.result import Assumption, ParseResult
from incal.parse.tokens import scan

MAX_LENGTH = 4096
"""Longest accepted input, in characters."""


def parse_latex(source: str) -> ParseResult:
    """Parse a LaTeX math string into IR plus the assumptions made.

    Raises :class:`ParseError` (with ``key``, ``message`` and a ``span`` into
    ``source``) for anything outside the supported subset.
    """
    if len(source) > MAX_LENGTH:
        raise ParseError(
            f"The input is too long ({len(source)} characters; the limit is {MAX_LENGTH}).",
            (MAX_LENGTH, len(source)),
            "parse-too-long",
        )
    try:
        tokens = normalize(scan(source))
        raw = Parser(tokens, source).parse()
        expr, assumptions = interpret(raw)
    except RecursionError:  # backstop; MAX_DEPTH normally triggers first
        raise ParseError(
            "The expression is nested too deeply.", (0, len(source)), "parse-too-deep"
        ) from None
    return ParseResult(expr, assumptions)


__all__ = [
    "MAX_DEPTH",
    "MAX_LENGTH",
    "Assumption",
    "ParseError",
    "ParseResult",
    "Span",
    "parse_latex",
]
