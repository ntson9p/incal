"""Lexer: LaTeX source → tokens (docs/04 §1, step 2).

Every token records the ``(start, end)`` offsets of the characters it came
from in the *original* string; normalization keeps (or widens) those spans,
so they are the source map used for error positions.

Only ASCII digits and letters form numbers and variables; a handful of
Unicode math characters (``−``, ``×``, ``·``, ``π``, ``∫``, ``∂``, ``→``,
``′``, Greek letters, …) are mapped to their LaTeX commands here.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum

from incal.parse.errors import ParseError, Span


class Kind(Enum):
    """Token kinds."""

    NUM = "number"  # ``12``, ``2.50``
    LETTER = "letter"  # one ASCII letter
    CMD = "command"  # ``\\frac`` → ``frac``; ``\\,`` → ``,``
    FN = "function"  # a function name (``\\sin``, ``\\operatorname{arccot}``)
    TEXT = "text"  # ``\\text{about }`` → ``about `` (the braces' content as written)
    CHAR = "character"  # any other single character: ``+ - = ^ _ ( ) [ ] { } |`` …
    EOF = "end of input"


@dataclass(frozen=True, slots=True)
class Token:
    """A token and its span in the original string.

    ``space``: a spacing command such as ``\\,`` stood right before it
    (set by normalization; it ends an unbracketed function argument).
    ``function``: the letter is an unknown function (``i`` in ``\\frac{di}{dt}``,
    set by normalization), not the imaginary unit.
    """

    kind: Kind
    text: str
    start: int
    end: int
    space: bool = field(default=False, compare=False)
    function: bool = field(default=False, compare=False)

    @property
    def span(self) -> Span:
        """``(start, end)`` in the original string."""
        return (self.start, self.end)

    def is_char(self, chars: str) -> bool:
        """True for a ``CHAR`` token that is one of ``chars``."""
        return self.kind is Kind.CHAR and self.text in chars

    def is_cmd(self, *names: str) -> bool:
        """True for a ``CMD`` token named one of ``names``."""
        return self.kind is Kind.CMD and self.text in names


_GREEK_UNICODE = {
    "α": "alpha",
    "β": "beta",
    "γ": "gamma",
    "δ": "delta",
    "ε": "epsilon",
    "ζ": "zeta",
    "η": "eta",
    "θ": "theta",
    "ι": "iota",
    "κ": "kappa",
    "λ": "lambda",
    "μ": "mu",
    "ν": "nu",
    "ξ": "xi",
    "ρ": "rho",
    "σ": "sigma",
    "τ": "tau",
    "υ": "upsilon",
    "φ": "phi",
    "χ": "chi",
    "ψ": "psi",
    "ω": "omega",
}

UNICODE: dict[str, tuple[Kind, str]] = {
    "\u2212": (Kind.CHAR, "-"),  # − minus sign
    "×": (Kind.CMD, "times"),
    "·": (Kind.CMD, "cdot"),  # U+00B7 middle dot
    "⋅": (Kind.CMD, "cdot"),  # U+22C5 dot operator
    "π": (Kind.CMD, "pi"),
    "∞": (Kind.CMD, "infty"),
    "√": (Kind.CMD, "sqrt"),
    "÷": (Kind.CMD, "div"),
    "≤": (Kind.CMD, "le"),
    "≥": (Kind.CMD, "ge"),
    "≠": (Kind.CMD, "neq"),
    "∫": (Kind.CMD, "int"),
    "∬": (Kind.CMD, "iint"),
    "∭": (Kind.CMD, "iiint"),
    "∮": (Kind.CMD, "oint"),
    "∂": (Kind.CMD, "partial"),
    "→": (Kind.CMD, "to"),
    "∑": (Kind.CMD, "sum"),
    "∏": (Kind.CMD, "prod"),
    "′": (Kind.CHAR, "'"),
    **{ch: (Kind.CMD, name) for ch, name in _GREEK_UNICODE.items()},
}
"""Unicode characters read as LaTeX (docs/04 §1, normalization)."""

PRIMES: dict[str, int] = {"″": 2, "‴": 3}
"""Unicode double and triple primes: that many ``'`` tokens."""


def is_digit(c: str) -> bool:
    """ASCII digit (``str.isdigit`` also accepts ``²`` and other scripts)."""
    return "0" <= c <= "9"


def is_letter(c: str) -> bool:
    """ASCII letter (``str.isalpha`` also accepts ``é``, ``π``, …)."""
    return "a" <= c <= "z" or "A" <= c <= "Z"


def scan(source: str, *, decimal_comma: bool = False) -> list[Token]:
    """Split ``source`` into tokens; the list always ends with an ``EOF``.

    ``decimal_comma``: a comma between digits is a decimal comma (``1,5``
    → the number ``1.5``), the ``comma-list`` override.
    """
    tokens: list[Token] = []
    separators = ".," if decimal_comma else "."
    i, n = 0, len(source)
    while i < n:
        c = source[i]
        if c.isspace():
            i += 1
        elif is_digit(c):
            j = _digits_end(source, i)
            if j + 1 < n and source[j] in separators and is_digit(source[j + 1]):
                j = _digits_end(source, j + 1)
            tokens.append(Token(Kind.NUM, source[i:j].replace(",", "."), i, j))
            i = j
        elif is_letter(c):
            tokens.append(Token(Kind.LETTER, c, i, i + 1))
            i += 1
        elif c == "\\":
            i = _command(source, i, tokens)
        elif c in PRIMES:
            tokens.extend(Token(Kind.CHAR, "'", i, i + 1) for _ in range(PRIMES[c]))
            i += 1
        else:
            kind, text = UNICODE.get(c, (Kind.CHAR, c))
            tokens.append(Token(kind, text, i, i + 1))
            i += 1
    tokens.append(Token(Kind.EOF, "", n, n))
    return tokens


def _digits_end(source: str, i: int) -> int:
    while i < len(source) and is_digit(source[i]):
        i += 1
    return i


def _command(source: str, i: int, tokens: list[Token]) -> int:
    """Read ``\\name`` (letters) or ``\\c`` (one other character) at ``i``."""
    j = i + 1
    if j >= len(source):
        raise ParseError(
            "A `\\` must be followed by a command name, as in `\\frac`.",
            (i, j),
            "parse-lone-backslash",
        )
    if is_letter(source[j]):
        while j < len(source) and is_letter(source[j]):
            j += 1
        if source[i + 1 : j] in ("text", "mbox", "textrm"):
            end = _text_end(source, j)
            if end is not None:
                start = source.index("{", j) + 1
                tokens.append(Token(Kind.TEXT, source[start : end - 1], i, end))
                return end
        tokens.append(Token(Kind.CMD, source[i + 1 : j], i, j))
        return j
    tokens.append(Token(Kind.CMD, source[j], i, j + 1))
    return j + 1


def _text_end(source: str, j: int) -> int | None:
    """The end of ``{…}`` after ``\\text`` (``j`` just after the name), or
    None: no braces, a nested brace or no closing brace (the command is then
    read as a command, and reported as unsupported)."""
    k = j
    while k < len(source) and source[k].isspace():
        k += 1
    if k >= len(source) or source[k] != "{":
        return None
    close = source.find("}", k + 1)
    if close < 0 or "{" in source[k + 1 : close]:
        return None
    return close + 1
