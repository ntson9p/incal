"""LaTeX → IR: the input side of incal (docs/04-latex-input.md, ADR-0005).

Pipeline (docs/04 §1)::

    scan        source → tokens, each with its span in the original string
    normalize   drop/rewrite presentation-only LaTeX; tokens keep their spans
                (the source map for error positions)
    Pratt parse tokens → raw tree with explicit juxtaposition
    interpret   raw tree → IR, recording an Assumption for each non-obvious
                reading (docs/04 §2)

Supported (Phase 1): numbers, single Latin letters, lowercase Greek,
``e``/``i`` (constants unless bound), ``\\pi``, ``\\infty``; ``+ - \\cdot
\\times / \\div``, juxtaposition, ``^``, primes, ``\\frac``, ``\\sqrt``,
brackets, ``|x|``; the elementary functions (``\\sin`` … ``\\ln \\exp \\log``,
``\\operatorname{…}``, see :mod:`incal.parse.vocab`); function calls
``f(x)``; derivatives (``\\frac{d}{dx}``, ``\\frac{dy}{dx}``, ``y'``,
``\\frac{\\partial}{\\partial x}``, ``(…)'``); evaluation bars
``\\left. … \\right|_{x=a}``; integrals ``\\int … dx``; limits
``\\lim_{x\\to a}``; one ``=``; comma lists and points ``(a, b)``.
Phase 4 adds the relations ``< \\le > \\ge \\ne`` and chains of two, and
systems (:mod:`incal.parse.system`): ``\\begin{cases}`` and the like, one
relation per line.
Phase 5 adds sums, sequences and differential equations: values such as
``y(0) = 1``, ``M\\,dx + N\\,dy = 0``, ``dy/dx``, ``\\dot{x}``, ``y^{(4)}``
(ADR-0020 §3, :mod:`incal.parse.differentials`).

Never uses ``eval``/``sympify``/``parse_expr``; does not import SymPy.
Any string either parses or raises :class:`ParseError`; input size and
nesting are bounded.
"""

from __future__ import annotations

from collections.abc import Mapping

from incal.ir.nodes import TRANSFORMS
from incal.ir.transforms import is_inverse
from incal.parse.differentials import has_differentials, is_form, rows_of
from incal.parse.errors import ParseError, Span
from incal.parse.interpret import (
    ABS_BARS,
    COMMA_LIST,
    DIFFERENTIAL_FORM,
    check_overrides,
    interpret,
)
from incal.parse.normalize import normalize
from incal.parse.pratt import MAX_DEPTH, MAX_DIGITS, Parser
from incal.parse.raw import Raw, RSystem, RTuple
from incal.parse.realparts import with_real_parts
from incal.parse.result import Assumption, ParseResult
from incal.parse.shapes import with_shapes
from incal.parse.system import system_rows
from incal.parse.tokens import Kind, Token, scan

MAX_LENGTH = 4096
"""Longest accepted input, in characters."""


def parse_latex(
    source: str, overrides: Mapping[str, str] | None = None, *, task: str = ""
) -> ParseResult:
    """Parse a LaTeX math string into IR plus the assumptions made.

    ``overrides`` maps an assumption id to one of its alternatives
    (``{"log-base-10": "natural"}``; docs/04 §3): the parser then takes that
    reading, and lists it as the assumption made. Unknown ids or readings
    raise ``parse-bad-override``. ``task``: a transform that the client asked
    for (``laplace``, ``inverse_laplace``): letters such as ``u`` in ``u(t-2)`` are
    then read as in ``\\mathcal{L}\\{u(t-2)\\}`` (ADR-0021 §3).

    Raises :class:`ParseError` (with ``key``, ``message`` and a ``span`` into
    ``source``) for anything outside the supported subset.
    """
    if len(source) > MAX_LENGTH:
        raise ParseError(
            f"The input is too long ({len(source)} characters; the limit is {MAX_LENGTH}).",
            (MAX_LENGTH, len(source)),
            "parse-too-long",
        )
    chosen = check_overrides(overrides, source)
    try:
        decimal = chosen.get(COMMA_LIST.id) == "decimal"
        scanned = with_real_parts(scan(source, decimal_comma=decimal), task)
        tokens = with_shapes(normalize(scanned), task)
        raw, extra = _with_differentials(tokens, source, chosen, convolves=_convolves(task))
        if decimal:
            numbers = [t for t in tokens if t.kind is Kind.NUM]
            extra.extend(
                _comma(source, t.span, "decimal") for t in numbers if "," in _text(source, t.span)
            )
        expr, assumptions = interpret(raw, source=source, overrides=chosen, extra=extra, task=task)
    except RecursionError:  # backstop; MAX_DEPTH normally triggers first
        raise ParseError(
            "The expression is nested too deeply.", (0, len(source)), "parse-too-deep"
        ) from None
    return ParseResult(expr, assumptions)


def _with_differentials(
    tokens: list[Token], source: str, overrides: Mapping[str, str], *, convolves: bool = False
) -> tuple[Raw, list[Assumption]]:
    """The raw tree, with ``dx`` and ``dy`` read as differentials when the input
    is a differential equation such as ``M\\,dx + N\\,dy = 0`` (ADR-0020 §3), else
    as products."""
    if all(t.kind is not Kind.LETTER or t.text != "d" for t in tokens):
        return _read(tokens, source, overrides, convolves=convolves)
    try:
        raw, extra = _read(tokens, source, overrides, convolves=convolves)
    except ParseError:
        return _read(tokens, source, overrides, differentials=False, convolves=convolves)
    if not has_differentials(raw):
        return raw, extra
    whole = (0, len(source))
    if is_form(raw) and overrides.get(DIFFERENTIAL_FORM.id) != "product":
        return raw, [*extra, DIFFERENTIAL_FORM.make((), whole)]
    stated = [DIFFERENTIAL_FORM.make((), whole, chosen="product")] if is_form(raw) else []
    raw, extra = _read(tokens, source, overrides, differentials=False, convolves=convolves)
    return raw, [*extra, *stated]


def _convolves(task: str) -> bool:
    """``f(t) * g(t)`` is a convolution in the function that is transformed."""
    return task in TRANSFORMS and not is_inverse(task) and task != "mellin"


def _read(
    tokens: list[Token],
    source: str,
    overrides: Mapping[str, str],
    *,
    differentials: bool = True,
    convolves: bool = False,
) -> tuple[Raw, list[Assumption]]:
    """The raw tree and the assumptions the parser made (``abs-bars``,
    ``comma-list``).

    ``|a|b|c|`` has two readings; the first bar that could close or open is
    tried both ways. If only one reading parses it is taken without an
    assumption; if both do, ``abs-bars`` records the choice.
    """
    system = system_rows(tokens, source)
    if system is not None:
        rows, span, rest = system
        raws: list[Raw] = []
        found: list[Assumption] = []
        for row in rows:
            raw_row, extra_row = _read(row, source, overrides, differentials=differentials)
            raws.append(raw_row)
            found.extend(extra_row)
        if not rest:
            return RSystem(tuple(raws), span), found
        after, extra_rest = _read(rest, source, overrides, differentials=differentials)
        items = (*raws, *rows_of(after))  # as if there were commas between the lines
        return RTuple(items, None, (span[0], after.span[1])), [*found, *extra_rest]

    def reader(flip_bar: int | None = None) -> Parser:
        return Parser(
            tokens,
            source,
            flip_bar=flip_bar,
            differentials=differentials,
            convolves=convolves,
        )

    parser = reader()
    try:
        raw = parser.parse()
    except ParseError:
        if not parser.ambiguous_bars:
            raise
        try:  # the only reading that parses
            return reader(parser.ambiguous_bars[0]).parse(), []
        except ParseError:
            pass
        raise
    extra = [_comma(source, span, "list") for span in parser.list_commas]
    if parser.ambiguous_bars:
        bar = parser.ambiguous_bars[0]
        try:
            nested = reader(bar).parse()
        except ParseError:
            return raw, extra
        where = (tokens[bar].start, tokens[bar].end)
        if overrides.get(ABS_BARS.id) == "nested":
            extra.append(ABS_BARS.make((), where, chosen="nested"))
            return nested, extra
        extra.append(ABS_BARS.make((), where))
    return raw, extra


def _text(source: str, span: Span) -> str:
    return source[span[0] : span[1]]


def _comma(source: str, span: Span, chosen: str) -> Assumption:
    """``comma-list`` for ``1,5`` at ``span``."""
    written = _text(source, span)
    params = (("list", written), ("decimal", written.replace(",", ".")))
    return COMMA_LIST.make(params, span, chosen=chosen)


__all__ = [
    "MAX_DEPTH",
    "MAX_DIGITS",
    "MAX_LENGTH",
    "Assumption",
    "ParseError",
    "ParseResult",
    "Span",
    "parse_latex",
]
