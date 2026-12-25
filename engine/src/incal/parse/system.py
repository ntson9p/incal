r"""Systems of equations as written in LaTeX (ADR-0017 §6, P4.7).

A system is the whole input: one environment whose lines are separated by
``\\``::

    \begin{cases} x + y = 5 \\ x - y = 1 \end{cases}
    \left\{ \begin{array}{l} x + y = 5 \\ x - y = 1 \end{array} \right.
    \begin{aligned} x + y &= 5 \\ x - y &= 1 \end{aligned}

with ``cases``, ``dcases``, ``rcases``, ``array`` (its column
specification is skipped), ``aligned``, ``align``, ``gathered``,
``gather`` and ``eqnarray`` (a ``*`` after the name is allowed), with or
without a brace ``\left\{`` / ``\{`` before it and ``\right.`` after it.
A ``&`` that stands next to a relation sign (``x + y &= 5``,
``x & = & 5``) or at either end of a line only aligns, and is dropped.
Anywhere else it starts a second column, as in a piecewise function, and
is an error. A line may end with ``,``, ``;`` or ``.``; an empty line (a
final ``\\``) is skipped, and so is a spacing ``\\[2pt]`` after a line.
Starting values, conditions and the unknown may follow after a comma, as
in ``\end{cases},\ x(0) = 1``.

Equations separated by commas (``x + y = 5, x - y = 1``) need nothing
here: the parser reads them as a list.
"""

from __future__ import annotations

from collections.abc import Sequence

from incal.parse import vocab
from incal.parse.errors import ParseError, Span
from incal.parse.tokens import Kind, Token

SYSTEM_ENVIRONMENTS = frozenset(
    {"cases", "dcases", "rcases", "array", "aligned", "align", "gathered", "gather", "eqnarray"}
)
"""Environments read as a system, one equation per line."""

MAX_ROWS = 12
"""The most lines a system may have."""

_DIMENSION_UNITS = frozenset({"pt", "ex", "em", "mm", "cm", "in", "mu", "bp", "pc"})


def system_rows(
    tokens: Sequence[Token], source: str
) -> tuple[list[list[Token]], Span, list[Token]] | None:
    """The lines of a system written as an environment (each ending with an
    ``EOF`` token at the end of the line), the span of the whole
    environment and what follows it after a comma or a space such as ``\\quad``
    (``x(0) = 1,\\ y(0) = 2``), or ``None`` when the input is not a system. A malformed
    system raises :class:`ParseError`."""
    i = 0
    opener = tokens[0].is_cmd("{", "lbrace")
    if opener:
        i = 1
    if not tokens[i].is_cmd("begin"):
        return None
    name, i = _name(tokens, i + 1)
    if name is None or name.rstrip("*") not in SYSTEM_ENVIRONMENTS:
        return None
    base = name.rstrip("*")
    begin = tokens[0]
    if base == "array":
        i = _skip_group(tokens, i, "{", "}", begin)
    elif base in ("aligned", "gathered") and tokens[i].is_char("["):
        i = _skip_group(tokens, i, "[", "]", begin)
    end = _find_end(tokens, i, name, source, begin)
    after, last = _end_of(tokens, end)
    if tokens[after].is_cmd("rdot") or (opener and tokens[after].is_cmd("}", "rbrace")):
        last, after = tokens[after].end, after + 1
    t, rest = tokens[after], list(tokens[after:])
    if t.is_char(",;"):
        rest = rest[1:]
    elif t.kind is not Kind.EOF and not t.space:
        raise ParseError(
            "After the `\\end` of a system, write a comma before its values or conditions, "
            "as in `\\end{cases},\\ x(0)=1`.",
            t.span,
            "parse-system-form",
        )
    rows = _rows(tokens[i:end], source)
    return rows, (begin.start, last), rest if rest[0].kind is not Kind.EOF else []


def _name(tokens: Sequence[Token], i: int) -> tuple[str | None, int]:
    """``{name}`` or ``{name*}`` at ``i``: the name and the index after ``}``."""
    if not tokens[i].is_char("{"):
        return None, i
    j = i + 1
    while tokens[j].kind is Kind.LETTER:
        j += 1
    if j == i + 1:
        return None, i
    name = "".join(t.text for t in tokens[i + 1 : j])
    if tokens[j].is_char("*"):
        name += "*"
        j += 1
    if not tokens[j].is_char("}"):
        return None, i
    return name, j + 1


def _skip_group(tokens: Sequence[Token], i: int, open_: str, close: str, begin: Token) -> int:
    """The index after a group ``{…}`` or ``[…]`` at ``i`` (the column
    specification of ``array``, the position of ``aligned``)."""
    if not tokens[i].is_char(open_):
        raise ParseError(
            "`\\begin{array}` needs its columns, as in `\\begin{array}{l}`.",
            begin.span,
            "parse-system-form",
        )
    depth, j = 0, i
    while tokens[j].kind is not Kind.EOF:
        if tokens[j].is_char(open_):
            depth += 1
        elif tokens[j].is_char(close):
            depth -= 1
            if depth == 0:
                return j + 1
        j += 1
    raise ParseError(f"`{open_}` is never closed.", tokens[i].span, "parse-system-form")


def _find_end(tokens: Sequence[Token], i: int, name: str, source: str, begin: Token) -> int:
    """The index of the ``\\end`` that closes the environment."""
    j = i
    while tokens[j].kind is not Kind.EOF:
        t = tokens[j]
        if t.is_cmd("begin"):
            inner, _ = _name(tokens, j + 1)
            raise ParseError(
                f"`\\begin{{{inner or ''}}}` inside a system is not supported.",
                t.span,
                "parse-system-form",
            )
        if t.is_cmd("end"):
            found, _ = _name(tokens, j + 1)
            if found != name:
                raise ParseError(
                    f"`\\begin{{{name}}}` is closed by `\\end{{{found or ''}}}`.",
                    t.span,
                    "parse-system-form",
                )
            return j
        j += 1
    raise ParseError(
        f"`\\begin{{{name}}}` has no `\\end{{{name}}}`.",
        (begin.start, len(source)),
        "parse-system-form",
    )


def _end_of(tokens: Sequence[Token], end: int) -> tuple[int, int]:
    """The index after ``\\end{name}`` at ``end``, and its end offset."""
    _, after = _name(tokens, end + 1)
    return after, tokens[after - 1].end


def _rows(body: Sequence[Token], source: str) -> list[list[Token]]:
    """Split the tokens between ``\\begin`` and ``\\end`` into lines."""
    rows: list[list[Token]] = []
    current: list[Token] = []
    j = 0
    while j < len(body):
        t = body[j]
        if t.is_cmd("\\"):
            rows.append(current)
            current = []
            j = _skip_dimension(body, j + 1)
            continue
        current.append(t)
        j += 1
    rows.append(current)
    lines = [_line(row, source) for row in rows]
    kept = [line for line in lines if line is not None]
    if not kept:
        raise ParseError("The system has no equations.", (0, len(source)), "parse-system-form")
    if len(kept) > MAX_ROWS:
        raise ParseError(
            f"A system has at most {MAX_ROWS} lines.", (0, len(source)), "parse-system-form"
        )
    return kept


def _skip_dimension(body: Sequence[Token], j: int) -> int:
    """After ``\\\\``: skip a spacing such as ``[2pt]`` or ``[1.5ex]``."""
    if j + 3 < len(body) and body[j].is_char("["):
        number, unit = body[j + 1], body[j + 2 : j + 4]
        units = "".join(t.text for t in unit)
        if (
            number.kind is Kind.NUM
            and all(t.kind is Kind.LETTER for t in unit)
            and units in _DIMENSION_UNITS
            and j + 4 < len(body)
            and body[j + 4].is_char("]")
        ):
            return j + 5
    return j


def _line(row: list[Token], source: str) -> list[Token] | None:
    """One line without its alignment marks and final punctuation, ending
    with ``EOF``; ``None`` for an empty line."""
    while row and row[-1].is_char(",;."):
        row = row[:-1]
    for k, t in enumerate(row):
        if t.is_char("&") and not _aligns(row, k):
            raise ParseError(
                "Each line of a system is one equation; a `&` may only stand next to "
                "its relation sign (`x + y &= 5`). Piecewise functions are not supported yet.",
                t.span,
                "parse-system-cell",
            )
    kept = [t for t in row if not t.is_char("&")]
    if not kept:
        return None
    end = kept[-1].end
    return [*kept, Token(Kind.EOF, "", end, end)]


def _aligns(row: Sequence[Token], k: int) -> bool:
    """The ``&`` at ``k`` stands at an end of the line or next to a
    relation sign (other ``&`` between them do not count)."""
    before = [t for t in row[:k] if not t.is_char("&")]
    after = [t for t in row[k + 1 :] if not t.is_char("&")]
    if not before or not after:
        return True
    return _is_relation(before[-1]) or _is_relation(after[0])


def _is_relation(t: Token) -> bool:
    return (t.kind in (Kind.CHAR, Kind.CMD)) and t.text in vocab.RELATIONS


__all__ = ["MAX_ROWS", "SYSTEM_ENVIRONMENTS", "system_rows"]
