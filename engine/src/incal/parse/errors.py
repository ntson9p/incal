"""Parse errors (docs/04-latex-input.md §5).

Every error carries a friendly English ``message``, a stable ``key`` (for
clients, tests and localization) and a ``span`` of offsets into the
*original* input string, so a client can underline the offending part.

Keys used by the parser (Phase 0 and Phase 1):

======================================= ======================================================
key                                     example input
======================================= ======================================================
``parse-empty``                         ``""``, ``"\\,"``
``parse-too-long``                      more than 4096 characters
``parse-too-deep``                      more than 64 nested sub-expressions
``parse-number-too-long``               a number with more than 100 digits
``parse-bad-override``                  ``overrides={"foo": "x"}``, ``{"log-base-10": "foo"}``
``parse-trailing-operator``             ``x -``, ``x^2,``
``parse-missing-operand``               ``+x``, ``x + = 1``, ``(x+)``, ``|_{x=1}``
``parse-unexpected-end``                (defensive default; not reachable today)
``parse-unclosed-bracket``              ``(x+1``, ``|x``, ``|x|_{x=1}``
``parse-unmatched-bracket``             ``x+1)``
``parse-mismatched-bracket``            ``(x]``
``parse-empty-group``                   ``()``, ``||``
``parse-misplaced-relation``            ``(x=1)``
``parse-chained-relation``              ``a=b=c``, ``1<x>2``, ``1<x<2<3``
``parse-misplaced-comma``               ``\\sqrt{1,2}``
``parse-misplaced-list``                ``(1,2)+1``
``parse-misplaced-separator``           ``(x; y)``, ``f(x \\mid y)``
``parse-adjacent-numbers``              ``2 3``, ``1\\,000``
``parse-missing-argument``              ``\\sqrt``, ``\\sin``, ``\\frac{1}``
``parse-unclosed-argument``             ``\\frac{1}{``
``parse-empty-argument``                ``\\frac{}{2}``, ``x^{}``
``parse-argument-needs-braces``         ``\\sqrt(x)``, ``\\frac123``
``parse-missing-script``                ``x^``
``parse-script-needs-braces``           ``x^23``, ``x^-1``
``parse-double-script``                 ``x^2^3``
``parse-unsupported-subscript``         ``(x)_1``, ``\\sin_2 x``
``parse-unknown-command``               ``\\foo``, ``\\sinx``
``parse-unknown-function``              ``\\operatorname{foo}``
``parse-unsupported-name``              ``\\mathrm{abc}``
``parse-unsupported``                   later phases: ``n!!``, ``\\cdots``,
                                        ``\\begin{cases}``, ``f^{-1}(x)``, ``[1,2]``,
                                        ``\\lim_{(x,y)\\to(0,0)}``, ``x\\Big|_0^1``
``parse-unexpected-character``          ``@``, a lone ``.``
``parse-unexpected-token``              (defensive default; not reachable today)
``parse-lone-backslash``                ``x\\``
``parse-bad-delimiter``                 ``\\left x``
``parse-inverse-function``              ``\\ln^{-1} x``
``parse-function-arity``                ``\\sin(1,2)``, ``\\Pi(x)``, ``\\operatorname{F}(x, m)``
``parse-polylog-order``                 ``\\operatorname{Li}(x)`` (no order)
``parse-leibniz-unsupported``           ``\\frac{\\partial f}{\\partial x}``
``parse-derivative-form``               ``\\frac{d}{dxdy}x``, ``\\frac{dx^2+1}{dx}``
``parse-derivative-order``              ``\\frac{d^2}{dx}``
``parse-derivative-variable``           ``\\frac{d}{d\\pi}``
``parse-derivative-missing-operand``    ``\\frac{d}{dx}``
``parse-partial-form``                  ``\\partial(x^2)``, ``\\partial_{2} x``
``parse-dependent-conflict``            ``\\frac{dy}{dx}+\\frac{dy}{dt}``
``parse-prime-variable``                ``(ab)'``
``parse-prime-after-power``             ``x^2'``
``parse-eval-point``                    ``x^2\\Big|_{2}``
``parse-integral-missing-differential`` ``\\int x``
``parse-integral-empty``                ``\\int``, ``\\int_0^1``
``parse-integral-bounds``               ``\\int_0 x\\,dx``
``parse-region-integral``               ``\\iint_D f\\,dA``
``parse-limit-missing-subscript``       ``\\lim x``
``parse-limit-subscript``               ``\\lim_{x} x``, ``\\lim_x x``
``parse-limit-missing-operand``         ``\\lim_{x\\to 0}``
``parse-sum-subscript``                 ``\\sum k``, ``\\sum_{k} k``
``parse-sum-bounds``                    ``\\sum_{k=1} k`` (no upper bound), or two of them
``parse-sum-missing-operand``           ``\\sum_{k=1}^{n}``
``parse-sum-scope``                     ``\\sum_{k=1}^{n} k^2 + k``
``parse-factorial-scope``               ``2^n!``, ``\\sin(n)!``
``parse-misplaced-arrow``               ``x\\to 1``
======================================= ======================================================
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
