"""Normalization (docs/04 §1, step 1): drop or rewrite presentation-only
LaTeX so the parser sees one spelling per construct.

It works on tokens rather than characters: a rewritten token takes the span
of everything it replaces (``\\left(`` → ``(`` with the span of
``\\left(``), so error positions still refer to the original string.

* spacing (``\\,`` ``\\;`` ``\\quad`` ``~`` …), ``\\displaystyle``,
  ``\\limits`` and font commands (``\\mathbf``) are dropped; the token after
  ``\\,`` ``\\;`` ``\\:`` ``\\ `` or ``\\quad`` is marked ``space`` (it ends an
  unbracketed function argument);
* ``\\dfrac``/``\\tfrac`` → ``\\frac``;
* ``\\left``/``\\right``/``\\bigl``… + delimiter → the plain delimiter;
  bars become ``\\lvert``/``\\rvert`` so the parser knows their side;
  ``\\left.`` / ``\\right.`` become the markers ``ldot`` / ``rdot`` (an
  evaluation bar ``\\left. … \\right|_{x=a}`` needs them);
* ``^{\\prime}``, ``^\\prime``, ``^{\\prime\\prime}`` → ``'`` tokens;
* ``\\to``, ``\\rightarrow``, ``\\longrightarrow`` → ``\\to``;
* ``\\htmlClass{…}{X}``, ``\\textcolor{…}{X}`` → ``{X}``; ``\\color{…}`` → nothing;
* ``\\mathrm{d}``/``\\operatorname{d}``/``\\differentialD`` → ``d``;
  ``\\mathrm{e}``/``\\mathrm{i}`` → the constants (no assumption needed);
  ``\\operatorname{name}`` → a function token for a known name;
* function commands (``\\sin``, ``\\log``, …) → function tokens, other
  spellings (``\\operatorname{arcsinh}``) → the IR name (``arsinh``).
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import replace

from incal.parse import vocab
from incal.parse.errors import ParseError
from incal.parse.tokens import Kind, Token


def normalize(tokens: Sequence[Token]) -> list[Token]:
    """The normalized token list (still ending with ``EOF``)."""
    out: list[Token] = []
    i = 0
    space = False  # an argument-breaking space was dropped before the next token
    while tokens[i].kind is not Kind.EOF:
        t = tokens[i]
        before = len(out)
        if t.kind is Kind.CMD:
            if t.text in vocab.ARGUMENT_BREAKS:
                space = True
            i = _command(tokens, i, out)
        elif t.is_char("^") and _is_prime(tokens, i + 1):
            i = _primes(tokens, i, out)
        else:
            if not t.is_char("~"):
                out.append(t)
            i += 1
        if space and len(out) > before:
            out[before] = replace(out[before], space=True)
            space = False
    out.append(tokens[i])
    return out


def _is_prime(tokens: Sequence[Token], i: int) -> bool:
    """``\\prime`` or ``{\\prime…}`` (primes only) starts at ``i``."""
    if tokens[i].is_cmd("prime"):
        return True
    if not tokens[i].is_char("{"):
        return False
    j = i + 1
    while tokens[j].is_cmd("prime"):
        j += 1
    return j > i + 1 and tokens[j].is_char("}")


def _primes(tokens: Sequence[Token], i: int, out: list[Token]) -> int:
    """``^\\prime`` / ``^{\\prime\\prime}`` at ``i`` → ``'`` tokens spanning the
    whole superscript; returns the index after it."""
    start = tokens[i].start
    if tokens[i + 1].is_cmd("prime"):
        out.append(Token(Kind.CHAR, "'", start, tokens[i + 1].end))
        return i + 2
    j = i + 2
    while tokens[j].is_cmd("prime"):
        j += 1
    end = tokens[j].end  # the closing brace
    out.extend(Token(Kind.CHAR, "'", start, end) for _ in range(j - i - 2))
    return j + 1


def _command(tokens: Sequence[Token], i: int, out: list[Token]) -> int:
    """Normalize the command at ``i``; return the index of the next token."""
    t = tokens[i]
    name = t.text
    if name in vocab.SPACING or name in vocab.DROPPED:
        return i + 1
    if name in vocab.FRAC_ALIASES:
        out.append(Token(Kind.CMD, "frac", t.start, t.end))
        return i + 1
    if name in vocab.DELIMITER_SIDE:
        return _delimiter(tokens, i, out)
    if name in vocab.ANNOTATIONS:
        return _skip_group(tokens, i)
    if name in vocab.NAMED:
        return _named(tokens, i, out)
    if name == "differentialD":
        out.append(Token(Kind.LETTER, "d", t.start, t.end))
    elif name in vocab.FUNCTIONS:
        out.append(Token(Kind.FN, vocab.FUNCTION_ALIASES.get(name, name), t.start, t.end))
    elif name in vocab.ARROWS:
        out.append(Token(Kind.CMD, "to", t.start, t.end))
    elif name in vocab.BRACKET_COMMANDS:
        out.append(Token(Kind.CHAR, vocab.BRACKET_COMMANDS[name], t.start, t.end))
    else:
        out.append(t)
    return i + 1


def _delimiter(tokens: Sequence[Token], i: int, out: list[Token]) -> int:
    """``\\left(`` → ``(``; ``\\left|`` → ``\\lvert``; ``\\left.`` → nothing."""
    cmd, d = tokens[i], tokens[i + 1]
    side = vocab.DELIMITER_SIDE[cmd.text]
    if d.is_char("()[]"):
        out.append(Token(Kind.CHAR, d.text, cmd.start, d.end))
    elif d.is_char("|") or d.is_cmd("vert", "lvert", "rvert"):
        if side == "plain":
            out.append(Token(Kind.CHAR, "|", cmd.start, d.end))
        else:
            bar = "lvert" if side == "open" else "rvert"
            out.append(Token(Kind.CMD, bar, cmd.start, d.end))
    elif d.is_char("."):  # the empty delimiter; \left. … \right| is an evaluation bar
        if side != "plain" and cmd.text in ("left", "right"):
            marker = "ldot" if side == "open" else "rdot"
            out.append(Token(Kind.CMD, marker, cmd.start, d.end))
    elif d.is_cmd("lbrack", "rbrack"):
        out.append(Token(Kind.CHAR, vocab.BRACKET_COMMANDS[d.text], cmd.start, d.end))
    elif d.is_cmd("{", "}", "|", "langle", "rangle", "lfloor", "rfloor", "lceil", "rceil"):
        out.append(Token(Kind.CMD, d.text, cmd.start, d.end))  # rejected by the parser
    else:
        raise ParseError(
            f"`\\{cmd.text}` must be followed by a bracket, for example `\\{cmd.text}(`.",
            cmd.span,
            "parse-bad-delimiter",
        )
    return i + 2


def _group_end(tokens: Sequence[Token], i: int) -> int:
    """Index of the ``}`` matching the ``{`` at ``i + 1`` (``i`` is the
    command that owns the group)."""
    cmd = tokens[i]
    if not tokens[i + 1].is_char("{"):
        raise ParseError(
            f"`\\{cmd.text}` needs a group `{{…}}` after it.",
            cmd.span,
            "parse-missing-argument",
        )
    depth = 0
    j = i + 1
    while tokens[j].kind is not Kind.EOF:
        if tokens[j].is_char("{"):
            depth += 1
        elif tokens[j].is_char("}"):
            depth -= 1
            if depth == 0:
                return j
        j += 1
    raise ParseError(
        f"The group `{{` after `\\{cmd.text}` is never closed.",
        tokens[i + 1].span,
        "parse-unclosed-argument",
    )


def _skip_group(tokens: Sequence[Token], i: int) -> int:
    """Drop an annotation command and its first group."""
    return _group_end(tokens, i) + 1


def _named(tokens: Sequence[Token], i: int, out: list[Token]) -> int:
    """``\\mathrm{…}`` / ``\\operatorname{…}``."""
    cmd = tokens[i]
    nxt = tokens[i + 1]
    if nxt.kind is Kind.LETTER:  # \mathrm d
        out.append(_name_token(cmd, nxt.text, nxt.end))
        return i + 2
    if nxt.is_char("{"):
        end = _group_end(tokens, i)
        inner = tokens[i + 2 : end]
        if inner and all(tok.kind is Kind.LETTER for tok in inner):
            name = "".join(tok.text for tok in inner)
            out.append(_name_token(cmd, name, tokens[end].end))
            return end + 1
    if cmd.text == "mathrm":
        return i + 1  # a font change: drop the command, keep what follows
    raise ParseError(
        "`\\operatorname` needs a function name in braces, for example `\\operatorname{arccot}`.",
        cmd.span,
        "parse-missing-argument",
    )


def _name_token(cmd: Token, name: str, end: int) -> Token:
    if name == "e":
        return Token(Kind.CMD, "exponentialE", cmd.start, end)
    if name == "i":
        return Token(Kind.CMD, "imaginaryI", cmd.start, end)
    if len(name) == 1:
        return Token(Kind.LETTER, name, cmd.start, end)
    if name in vocab.FUNCTIONS:
        return Token(Kind.FN, vocab.FUNCTION_ALIASES.get(name, name), cmd.start, end)
    if cmd.text == "operatorname":
        raise ParseError(f"Unknown function `{name}`.", (cmd.start, end), "parse-unknown-function")
    raise ParseError(
        f"Multi-letter names such as `{name}` are not supported yet.",
        (cmd.start, end),
        "parse-unsupported-name",
    )
