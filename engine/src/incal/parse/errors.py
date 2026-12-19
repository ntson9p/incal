"""Parse errors (docs/04-latex-input.md §5).

Every error carries a friendly English ``message``, a stable ``key`` (for
clients, tests and localization) and a ``span`` of offsets into the
*original* input string, so a client can underline the offending part.

Keys used by the Phase 0 parser:

=================================== ==================================================
key                                 example input
=================================== ==================================================
``parse-empty``                     ``""``, ``"\\,"``
``parse-too-long``                  more than 4096 characters
``parse-too-deep``                  more than 200 nested sub-expressions
``parse-trailing-operator``         ``x -``
``parse-missing-operand``           ``+x``, ``x + = 1``, ``(x+)``
``parse-unexpected-end``            (defensive default; not reachable today)
``parse-unclosed-bracket``          ``(x+1``, ``|x``
``parse-unmatched-bracket``         ``x+1)``
``parse-mismatched-bracket``        ``(x]``
``parse-empty-group``               ``()``, ``||``
``parse-misplaced-relation``        ``(x=1)``
``parse-chained-relation``          ``a=b=c``
``parse-adjacent-numbers``          ``2 3``, ``1\\,000``
``parse-missing-argument``          ``\\sqrt``, ``\\sin``, ``\\frac{1}``
``parse-unclosed-argument``         ``\\frac{1}{``
``parse-empty-argument``            ``\\frac{}{2}``, ``x^{}``
``parse-argument-needs-braces``     ``\\sqrt(x)``, ``\\frac123``
``parse-missing-script``            ``x^``
``parse-script-needs-braces``       ``x^23``, ``x^-1``
``parse-double-script``             ``x^2^3``
``parse-unsupported-subscript``     ``x_1``, ``\\sin_2 x``
``parse-unknown-command``           ``\\foo``, ``\\sinx``
``parse-unknown-function``          ``\\operatorname{foo}``
``parse-unsupported-name``          ``\\mathrm{abc}``
``parse-unsupported``               ``\\int``, ``x!``, ``a/b`` (later phases)
``parse-unexpected-character``      ``@``, a lone ``.``
``parse-unexpected-token``          (defensive default; not reachable today)
``parse-lone-backslash``            ``x\\``
``parse-bad-delimiter``             ``\\left x``
``parse-inverse-function``          ``\\ln^{-1} x``
``parse-leibniz-unsupported``       ``\\frac{dy}{dx}``
``parse-derivative-form``           ``\\frac{d}{dxdy}``
``parse-derivative-order``          ``\\frac{d^2}{dx}``
``parse-derivative-variable``       ``\\frac{d}{d\\pi}``
``parse-derivative-missing-operand`` ``\\frac{d}{dx}``
=================================== ==================================================
"""

from __future__ import annotations

Span = tuple[int, int]
"""``(start, end)`` offsets into the original input string."""


class ParseError(ValueError):
    """The input is not (yet) understood. ``span`` points into the original
    string; ``key`` is a stable identifier of the kind of error."""

    def __init__(self, message: str, span: Span, key: str) -> None:
        super().__init__(message)
        self.message = message
        self.span = span
        self.key = key

    def __str__(self) -> str:
        return self.message

    def __repr__(self) -> str:
        return f"ParseError({self.message!r}, {self.span!r}, {self.key!r})"
