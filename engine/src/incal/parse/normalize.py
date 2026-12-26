"""Normalization (docs/04 §1, step 1): drop or rewrite presentation-only
LaTeX so the parser sees one spelling per construct.

It works on tokens rather than characters: a rewritten token takes the span
of everything it replaces (``\\left(`` → ``(`` with the span of
``\\left(``), so error positions still refer to the original string.

* spacing (``\\,`` ``\\;`` ``\\quad`` ``~`` …), ``\\displaystyle``,
  ``\\limits`` and font commands (``\\mathbf``) are dropped; the token after
  ``\\,`` ``\\;`` ``\\:`` ``\\ `` or ``\\quad`` is marked ``space`` (it ends an
  unbracketed function argument);
* ``\\dfrac``/``\\tfrac`` → ``\\frac``; ``\\dbinom``/``\\tbinom`` → ``\\binom``;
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
  spellings (``\\operatorname{arcsinh}``) → the IR name (``arsinh``);
  ``\\operatorname{F}``, ``\\operatorname{E}``, ``\\operatorname{K}`` and
  ``\\Pi`` → the elliptic integrals;
* ``{}_2F_1`` (also ``{}_{2}F_{1}``) → one function token for Gauss's
  hypergeometric function, and ``E`` before ``_`` → the exponential
  integral ``E_n`` (its subscript is the order), when brackets follow;
* a letter and an index that make one name, such as ``T_a`` → one letter
  token (:mod:`incal.parse.indices`).
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import replace
from itertools import pairwise

from incal.parse import vocab
from incal.parse.errors import ParseError
from incal.parse.indices import join_names
from incal.parse.tokens import Kind, Token


def normalize(tokens: Sequence[Token]) -> list[Token]:
    """The normalized token list (still ending with ``EOF``)."""
    tokens = join_names(tokens)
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
    return _transforms(_currents(_special_names(out)))


def _transforms(tokens: list[Token]) -> list[Token]:
    """``L\\{…\\}`` → the command of ``\\mathcal{L}\\{…\\}``, and so on; the braces ``\\{ \\}``
    after it → ``{ }``, which group (elsewhere they would be a set)."""
    out = list(tokens)
    for k, t in enumerate(out):
        letter = t.kind is Kind.LETTER and t.text in vocab.SCRIPT_TRANSFORMS
        if not (letter or (t.kind is Kind.CMD and t.text in vocab.TRANSFORM_COMMANDS)):
            continue
        j = _after_scripts(out, k + 1)
        if out[j].is_cmd("{"):
            end = _closing_brace(out, j)
            out[j] = replace(out[j], kind=Kind.CHAR)
            if end is not None:
                out[end] = replace(out[end], kind=Kind.CHAR)
            if letter:
                name = vocab.SCRIPT_TRANSFORMS[t.text]
                out[k] = Token(Kind.CMD, name, t.start, t.end, t.space)
    return out


def _after_scripts(tokens: list[Token], j: int) -> int:
    """The index after ``^{-1}`` and ``_{t}`` from ``j`` on."""
    while tokens[j].is_char("^_"):
        j += 1
        if not tokens[j].is_char("{"):
            j += tokens[j].kind is not Kind.EOF
            continue
        depth = 0
        while tokens[j].kind is not Kind.EOF:
            depth += tokens[j].is_char("{") - tokens[j].is_char("}")
            j += 1
            if depth == 0:
                break
    return j


def _closing_brace(tokens: list[Token], i: int) -> int | None:
    """The ``\\}`` that closes the ``\\{`` at ``i``."""
    depth = 0
    for j in range(i, len(tokens)):
        depth += tokens[j].is_cmd("{") - tokens[j].is_cmd("}")
        if depth == 0:
            return j
    return None


def _special_names(tokens: list[Token]) -> list[Token]:
    """``{}_2F_1`` → the function token ``hyp2f1``; ``E`` before ``_`` → the
    function token ``expint`` (``E_n(x)``), when brackets follow each time: in
    ``E_0\\sin(\\omega t)`` it is a letter."""
    orders = [i for i, t in enumerate(tokens) if _is_order(tokens, i)]
    called = all(_after_index(tokens, i + 1).is_char("(") for i in orders)
    out: list[Token] = []
    i = 0
    while i < len(tokens):
        t = tokens[i]
        end = _hypergeometric_end(tokens, i)
        if end is not None:
            out.append(Token(Kind.FN, "hyp2f1", t.start, tokens[end - 1].end, t.space))
            i = end
            continue
        if called and _is_order(tokens, i):
            out.append(Token(Kind.FN, "expint", t.start, t.end, t.space))
        else:
            out.append(t)
        i += 1
    return out


def _currents(tokens: list[Token]) -> list[Token]:
    """``i`` is a function when its derivative stands in the input: ``\\frac{di}{dt}``,
    ``\\frac{d^2i}{dt^2}``, ``di/dt``, ``i'`` or ``\\dot{i}``, a current, or when it stands
    under an integral of an equation, ``\\int_0^t i(\\tau)\\,d\\tau``."""
    here = [k for k, t in enumerate(tokens) if t.kind is Kind.LETTER and t.text == "i"]
    if not any(_is_derived(tokens, k) or _is_integrated(tokens, k) for k in here):
        return tokens
    return [replace(t, function=True) if k in here else t for k, t in enumerate(tokens)]


def _is_derived(tokens: list[Token], k: int) -> bool:
    after = tokens[k + 1]
    if after.is_char("'"):
        return True
    j = k - 1
    opened = j >= 0 and tokens[j].is_char("{")
    if tokens[j - opened].is_cmd(*vocab.DOTS) and j - opened >= 0:
        return True
    while j > 0 and (tokens[j].is_char("^{}") or tokens[j].kind is Kind.NUM):  # d^2i, d^{2}i
        j -= 1
    behind = tokens[k + 2] if after.is_char("}") else after
    split = behind.is_char("{/")
    return split and j >= 0 and tokens[j].kind is Kind.LETTER and tokens[j].text == "d"


def _is_integrated(tokens: list[Token], k: int) -> bool:
    """``i(\\tau)`` between ``\\int`` and ``d\\tau`` in an equation"""
    if len(tokens) < k + 4 or not tokens[k + 1].is_char("(") or not tokens[k + 3].is_char(")"):
        return False
    v = tokens[k + 2]
    rest = tokens[k + 4 :]
    ends = any(
        d.kind is Kind.LETTER and d.text == "d" and (t.kind, t.text) == (v.kind, v.text)
        for d, t in pairwise(rest)
    )
    return ends and any(t.is_cmd("int") for t in tokens[:k]) and any(t.is_char("=") for t in tokens)


def _is_order(tokens: list[Token], i: int) -> bool:
    return tokens[i].kind is Kind.LETTER and tokens[i].text == "E" and tokens[i + 1].is_char("_")


def _after_index(tokens: list[Token], i: int) -> Token:
    """The token after the subscript whose ``_`` is at ``i``."""
    depth = 0
    for j in range(i + 1, len(tokens) - 1):
        depth += tokens[j].is_char("{") - tokens[j].is_char("}")
        if depth <= 0:
            return tokens[j + 1]
    return tokens[-1]


def _hypergeometric_end(tokens: list[Token], i: int) -> int | None:
    """The index after ``{}_2F_1`` / ``{}_{2}F_{1}`` starting at ``i``, or None."""
    if not (tokens[i].is_char("{") and tokens[i + 1].is_char("}")):
        return None
    j = i + 2
    for digit in ("2", "1"):
        if not tokens[j].is_char("_"):
            return None
        j += 1
        braced = tokens[j].is_char("{")
        j += braced
        if not (tokens[j].kind is Kind.NUM and tokens[j].text == digit):
            return None
        j += 1
        if braced:
            if not tokens[j].is_char("}"):
                return None
            j += 1
        if digit == "2":
            if not (tokens[j].kind is Kind.LETTER and tokens[j].text == "F"):
                return None
            j += 1
    return j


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
    if name in vocab.BINOMIALS:
        out.append(Token(Kind.CMD, "binom", t.start, t.end))
        return i + 1
    if name in vocab.DELIMITER_SIDE:
        return _delimiter(tokens, i, out)
    if name in vocab.ANNOTATIONS:
        return _skip_group(tokens, i)
    if name in vocab.NAMED:
        return _named(tokens, i, out)
    if name in vocab.SCRIPT_LETTERS:
        return _script_letter(tokens, i, out)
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


def _script_letter(tokens: Sequence[Token], i: int, out: list[Token]) -> int:
    """``\\mathcal{L}`` → the command ``laplace``, ``\\mathcal{F}`` → ``fourier``, …;
    ``\\mathcal{U}`` → the letter of
    the unit step function; other letters are rejected by the parser."""
    cmd = tokens[i]
    braced = tokens[i + 1].is_char("{")
    letter = tokens[i + 1 + braced]
    if letter.kind is not Kind.LETTER or (braced and not tokens[i + 3].is_char("}")):
        out.append(cmd)
        return i + 1
    after = i + 2 + 2 * braced
    end = tokens[after - 1].end
    if letter.text in vocab.SCRIPT_TRANSFORMS:
        out.append(Token(Kind.CMD, vocab.SCRIPT_TRANSFORMS[letter.text], cmd.start, end))
    elif letter.text == "U":
        out.append(Token(Kind.LETTER, vocab.SCRIPT_U, cmd.start, end))
    elif letter.text in vocab.LATER_TRANSFORMS:
        raise ParseError(
            f"{vocab.LATER_TRANSFORMS[letter.text]} transforms come in a later version; "
            "`\\mathcal{L}\\{f(t)\\}` is the Laplace transform.",
            (cmd.start, end),
            "parse-unsupported",
        )
    else:
        out.append(cmd)
        return i + 1
    return after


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
    elif d.is_cmd("lbrace", "rbrace"):  # \left\lbrace: a brace, as \left\{
        out.append(Token(Kind.CMD, "{" if d.text == "lbrace" else "}", cmd.start, d.end))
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
    if cmd.text == "operatorname" and name in vocab.OPERATOR_LETTERS:
        return Token(Kind.FN, vocab.OPERATOR_LETTERS[name], cmd.start, end)
    if len(name) == 1 or name in ("Heaviside", "UnitStep", "DiracDelta"):
        return Token(Kind.LETTER, name, cmd.start, end)
    if name in vocab.FUNCTIONS or name == "zeta":  # \zeta alone is a letter
        return Token(Kind.FN, vocab.FUNCTION_ALIASES.get(name, name), cmd.start, end)
    if cmd.text == "operatorname":
        raise ParseError(f"Unknown function `{name}`.", (cmd.start, end), "parse-unknown-function")
    raise ParseError(
        f"Multi-letter names such as `{name}` are not supported yet.",
        (cmd.start, end),
        "parse-unsupported-name",
    )
