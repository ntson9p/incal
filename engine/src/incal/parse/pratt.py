"""Pratt parser: normalized tokens → raw tree (docs/04 §1, step 3).

Binding powers, weakest first::

    =            10   one relation (Phase 0)
    + -          20   binary, n-ary RSum
    unary -      25   operand binds products: -2x → -(2x)
    \\cdot \\times 30   explicit product
    juxtaposition 35  implicit product: 2x y → one RProduct
    ^ _          40   scripts (one token or a {group})

Function arguments and derivative operands are parsed at the product level
(``\\cdot``, ``+``, ``-`` and relations end them); in a function argument a
new function name also ends it (docs/04 §2). Products and sums are built
n-ary in the loop, so long chains never make deep trees.

The parser is single-use: ``Parser(tokens, source).parse()``.
"""

from __future__ import annotations

from collections.abc import Sequence

from incal.parse import vocab
from incal.parse.errors import ParseError, Span
from incal.parse.raw import (
    RAbs,
    RAtom,
    Raw,
    RCall,
    RDeriv,
    RFrac,
    RGroup,
    RLetter,
    RNeg,
    RNum,
    RPow,
    RProduct,
    RRel,
    RRoot,
    RSum,
    strip,
)
from incal.parse.tokens import Kind, Token

BP_REL = 10
BP_ADD = 20
BP_NEG = 25
BP_MUL = 30
BP_JUXT = 35
BP_POW = 40

MAX_DEPTH = 200
"""Maximum nesting of sub-expressions (brackets, arguments, exponents, unary
minus, function arguments)."""

_CLOSER = {"(": ")", "[": "]", "{": "}"}
_INFIX_CHARS = "+=^_"
_OPERATOR_CHARS = "+-=^_"

type _Error = tuple[str, str]
"""``(key, message)`` overriding a default error."""


def _is_closer(t: Token) -> bool:
    return t.is_char(")]}") or t.is_cmd("rvert")


def _is_infix(t: Token) -> bool:
    """An operator that cannot start an operand (``-`` can: unary minus)."""
    return t.is_char(_INFIX_CHARS) or t.is_cmd(*vocab.MULTIPLY)


def _is_operator(t: Token) -> bool:
    return t.is_char(_OPERATOR_CHARS) or t.is_cmd(*vocab.MULTIPLY)


def _span(a: Raw | Token, b: Raw | Token) -> Span:
    return (a.span[0], b.span[1])


class Parser:
    """Recursive Pratt parser over a normalized token list."""

    def __init__(self, tokens: Sequence[Token], source: str) -> None:
        self._toks = tokens
        self._src = source
        self._pos = 0
        self._prev: Token | None = None
        self._depth = 0
        self._delims: list[str] = []  # open brackets/bars, innermost last

    # -- token stream ----------------------------------------------------
    def _peek(self) -> Token:
        return self._toks[self._pos]

    def _advance(self) -> Token:
        t = self._toks[self._pos]
        if t.kind is not Kind.EOF:
            self._pos += 1
        self._prev = t
        return t

    def _show(self, t: Token | Span) -> str:
        """The original spelling of a token or span, for messages."""
        start, end = t.span if isinstance(t, Token) else t
        return self._src[start:end]

    # -- entry -----------------------------------------------------------
    def parse(self) -> Raw:
        """Parse the whole input."""
        if self._peek().kind is Kind.EOF:
            raise ParseError(
                "The input is empty; type an expression such as `x^2+1`.",
                (0, len(self._src)),
                "parse-empty",
            )
        tree = self._expr(0)
        t = self._peek()
        if t.kind is not Kind.EOF:
            raise self._stray(t)
        return tree

    def _expr(self, rbp: int, *, fn_arg: bool = False) -> Raw:
        """Parse while the next operator binds tighter than ``rbp``.

        Products and sums are collected in lists and frozen once, so long
        chains cost linear time. Invariant: after a product or sum operator
        the right operand has consumed every tighter operator, so ``^`` only
        ever follows a single operand and nothing extends a product after
        ``+``.
        """
        self._depth += 1
        if self._depth > MAX_DEPTH + 1:  # the top level is not nesting
            raise ParseError(
                f"The expression is nested too deeply (more than {MAX_DEPTH} levels).",
                self._peek().span,
                "parse-too-deep",
            )
        factors: list[Raw] = [self._nud()]
        ops: list[str] = []
        first: Raw | None = None  # first term of a sum in progress
        rest: list[tuple[str, Span, Raw]] = []
        while True:
            t = self._peek()
            lbp = self._lbp(t, fn_arg=fn_arg)
            if lbp <= rbp:
                break
            if lbp == BP_JUXT:
                last = factors[-1]
                if t.kind is Kind.NUM and isinstance(last, RNum):
                    raise ParseError(
                        f"Two numbers stand side by side (`{last.text}` and `{t.text}`). "
                        "Write them as one number, or put `\\cdot` between them for a product.",
                        _span(last, t),
                        "parse-adjacent-numbers",
                    )
                _extend(factors, ops, "juxt", self._expr(BP_JUXT, fn_arg=fn_arg))
            elif lbp == BP_MUL:
                _extend(factors, ops, self._advance().text, self._expr(BP_MUL))
            elif lbp == BP_POW:
                factors[-1] = self._script(factors[-1])  # len(factors) == 1, see above
            elif lbp == BP_ADD:
                if first is None:
                    first = _freeze_product(factors, ops)
                op = self._advance()
                rest.append((op.text, op.span, self._expr(BP_ADD)))
            else:
                lhs = (
                    _freeze_sum(first, rest) if first is not None else _freeze_product(factors, ops)
                )
                factors, ops, first, rest = [self._relate(lhs)], [], None, []
        self._depth -= 1
        return _freeze_sum(first, rest) if first is not None else _freeze_product(factors, ops)

    # -- operands (nud) --------------------------------------------------
    def _nud(self) -> Raw:
        t = self._peek()
        if t.kind is Kind.NUM:
            self._advance()
            return RNum(t.text, t.span)
        if t.kind is Kind.LETTER:
            self._advance()
            return RLetter(t.text, t.span)
        if t.kind is Kind.FN:
            return self._function()
        if t.kind is Kind.CMD:
            if t.text in vocab.ATOMS:
                self._advance()
                return RAtom(t.text, t.span)
            if t.text == "frac":
                return self._frac()
            if t.text == "sqrt":
                return self._sqrt()
            if t.text == "lvert":
                return self._abs(explicit=True)
        elif t.kind is Kind.CHAR:
            if t.text in _CLOSER:
                return self._group(self._advance())
            if t.text == "|":
                return self._abs(explicit=False)
            if t.text == "-":
                op = self._advance()
                arg = self._expr(BP_NEG)
                return RNeg(arg, _span(op, arg))
        raise self._no_operand(t)

    def _starts_operand(self, t: Token) -> bool:
        if t.kind in (Kind.NUM, Kind.LETTER, Kind.FN):
            return True
        if t.kind is Kind.CMD:
            return t.text in vocab.ATOMS or t.text in vocab.FACTOR_COMMANDS
        return t.is_char("([{|")

    def _single_token_arg(self) -> Raw | None:
        """A one-token macro argument (``x^2``, ``\\frac12``, ``\\sqrt x``) or None."""
        t = self._peek()
        if t.kind is Kind.NUM and len(t.text) == 1:
            self._advance()
            return RNum(t.text, t.span)
        if t.kind is Kind.LETTER:
            self._advance()
            return RLetter(t.text, t.span)
        if t.kind is Kind.CMD and t.text in vocab.ATOMS:
            self._advance()
            return RAtom(t.text, t.span)
        return None

    def _group(self, open_tok: Token, errors: tuple[_Error, _Error] | None = None) -> RGroup:
        """The rest of a group whose opening bracket was just consumed.
        ``errors`` overrides the (empty, unclosed) messages for arguments."""
        empty, unclosed = errors if errors is not None else (None, None)
        closer = _CLOSER[open_tok.text]
        self._delims.append(open_tok.text)
        t = self._peek()
        if t.is_char(closer):
            key, msg = empty or (
                "parse-empty-group",
                f"The brackets `{self._show(open_tok)}{self._show(t)}` are empty.",
            )
            raise ParseError(msg, _span(open_tok, t), key)
        if t.kind is not Kind.EOF:
            inner = self._expr(0)  # a relation inside is rejected later unless at the top
            t = self._peek()
            if t.is_char(closer):
                self._advance()
                self._delims.pop()
                return RGroup(inner, _span(open_tok, t))
        if t.kind is Kind.EOF:
            key, msg = unclosed or (
                "parse-unclosed-bracket",
                f"This `{self._show(open_tok)}` is never closed.",
            )
            raise ParseError(msg, open_tok.span, key)
        raise self._bad_close(open_tok, closer, t)

    def _abs(self, *, explicit: bool) -> RAbs:
        """``|x|`` or ``\\lvert x \\rvert`` (from ``\\left| x \\right|``)."""
        open_tok = self._advance()
        self._delims.append("lvert" if explicit else "|")

        def closes(t: Token) -> bool:
            return t.is_cmd("rvert") if explicit else t.is_char("|")

        t = self._peek()
        if closes(t):
            raise ParseError(
                f"The bars `{self._show(_span(open_tok, t))}` are empty.",
                _span(open_tok, t),
                "parse-empty-group",
            )
        if t.kind is not Kind.EOF:
            inner = self._expr(0)  # a relation inside is rejected later unless at the top
            t = self._peek()
            if closes(t):
                self._advance()
                self._delims.pop()
                return RAbs(inner, _span(open_tok, t))
        if t.kind is Kind.EOF:
            raise ParseError(
                f"This `{self._show(open_tok)}` is never closed.",
                open_tok.span,
                "parse-unclosed-bracket",
            )
        raise self._bad_close(open_tok, "\\right|" if explicit else "|", t)

    def _arg_errors(self, cmd: Token, ordinal: str) -> tuple[_Error, _Error]:
        """Messages for an empty / unclosed ``{group}`` argument of ``cmd``."""
        name = self._show(cmd)
        needs = "two groups `{…}{…}`" if cmd.text == "frac" else "a group `{…}`"
        which = f"the {ordinal} one" if ordinal else "it"
        return (
            ("parse-empty-argument", f"`{name}` has an empty group `{{}}`."),
            ("parse-unclosed-argument", f"`{name}` needs {needs}; {which} is not closed."),
        )

    def _macro_arg(self, cmd: Token, ordinal: str) -> Raw:
        """A one-token argument of ``\\frac`` / ``\\sqrt`` (``\\frac1x``, ``\\sqrt2``);
        ``{group}`` arguments are parsed by the caller."""
        single = self._single_token_arg()
        if single is not None:
            return single
        name = self._show(cmd)
        is_frac = cmd.text == "frac"
        t = self._peek()
        if t.kind is Kind.EOF or _is_closer(t):
            needs = "two groups `{…}{…}`" if is_frac else "a group `{…}`"
            which = f"the {ordinal} one" if ordinal else "it"
            raise ParseError(
                f"`{name}` needs {needs}; {which} is missing.", cmd.span, "parse-missing-argument"
            )
        example = f"{name}{{…}}{{…}}" if is_frac else f"{name}{{…}}"
        raise ParseError(
            f"Put the argument of `{name}` in braces: `{example}`.",
            t.span,
            "parse-argument-needs-braces",
        )

    def _frac(self) -> Raw:
        cmd = self._advance()
        t = self._peek()
        num: Raw
        den: Raw
        if t.kind is Kind.NUM and len(t.text) == 2:  # \frac12
            self._advance()
            num = RNum(t.text[0], (t.start, t.start + 1))
            den = RNum(t.text[1], (t.start + 1, t.end))
        else:
            if t.is_char("{"):
                num = self._group(self._advance(), self._arg_errors(cmd, "first"))
            else:
                num = self._macro_arg(cmd, "first")
            if self._peek().is_char("{"):
                den = self._group(self._advance(), self._arg_errors(cmd, "second"))
            else:
                den = self._macro_arg(cmd, "second")
        operator = derivative_operator(num, den, _span(cmd, den))
        if operator is None:
            return RFrac(num, den, _span(cmd, den))
        var, order = operator
        return self._derivative(var, order, _span(cmd, den))

    def _derivative(self, var: RLetter | RAtom, order: int, op_span: Span) -> RDeriv:
        """The operand of ``\\frac{d}{dx}``: the following product of factors
        (``\\frac{d}{dx}x^2``, ``\\frac{d}{dx}(3x^2+5x-7)``, ``\\frac{d}{dx}x\\sin x``)."""
        t = self._peek()
        operand: Raw
        if t.is_char("-"):
            minus = self._advance()
            inner = self._expr(BP_MUL)
            operand = RNeg(inner, _span(minus, inner))
        elif self._starts_operand(t):
            operand = self._expr(BP_MUL)
        elif t.kind is Kind.EOF or _is_closer(t) or _is_infix(t):
            raise ParseError(
                f"`{self._show(op_span)}` needs something to differentiate after it, "
                "for example `\\frac{d}{dx}x^2`.",
                op_span,
                "parse-derivative-missing-operand",
            )
        else:
            raise self._reject(t)
        return RDeriv(var, order, operand, (op_span[0], operand.span[1]))

    def _sqrt(self) -> RRoot:
        cmd = self._advance()
        name = self._show(cmd)
        index: Raw | None = None
        radicand: Raw
        if self._peek().is_char("["):
            index = self._group(
                self._advance(),
                (
                    ("parse-empty-argument", f"The root index `[]` of `{name}` is empty."),
                    ("parse-unclosed-argument", f"The root index `[` of `{name}` is never closed."),
                ),
            )
        if self._peek().is_char("{"):
            radicand = self._group(self._advance(), self._arg_errors(cmd, ""))
        else:
            radicand = self._macro_arg(cmd, "")
        return RRoot(radicand, index, _span(cmd, radicand))

    def _function(self) -> RCall:
        """``\\sin x``, ``\\sin^2 x``, ``\\log_2 8``, ``\\sin(x+1)``."""
        fn = self._advance()
        sub: Raw | None = None
        sup: Raw | None = None
        while True:
            t = self._peek()
            if t.is_char("^") or t.is_char("_"):
                is_sup = t.text == "^"
                if not is_sup and fn.text != "log":
                    raise ParseError(
                        f"`{self._show(fn)}` does not take a subscript; only `\\log_b` does.",
                        t.span,
                        "parse-unsupported-subscript",
                    )
                if (sup if is_sup else sub) is not None:
                    raise self._double_script(t)
                op = self._advance()
                if self._peek().is_char("{"):  # inline: keeps the stack shallow
                    script: Raw = self._group(self._advance(), self._script_errors(op))
                else:
                    script = self._script_arg(op)
                if is_sup:
                    sup = script
                else:
                    sub = script
            else:
                break
        t = self._peek()
        if t.is_char("(["):
            arg: Raw = self._group(self._advance())
            parenthesized = True
        else:
            arg = self._fn_argument(fn)
            parenthesized = False
        return RCall(fn.text, fn.span, sub, sup, arg, parenthesized, _span(fn, arg))

    def _fn_argument(self, fn: Token) -> Raw:
        """An unbracketed function argument: the following product of factors,
        ended by ``+ - = \\cdot``, a closing bracket or a new function name."""
        t = self._peek()
        if t.is_char("-"):
            minus = self._advance()
            inner = self._expr(BP_MUL, fn_arg=True)
            return RNeg(inner, _span(minus, inner))
        if self._starts_operand(t):
            return self._expr(BP_MUL, fn_arg=True)
        if t.kind is Kind.EOF or _is_closer(t) or _is_infix(t):
            name = self._show(fn)
            raise ParseError(
                f"`{name}` needs an argument, for example `{name} x`.",
                fn.span,
                "parse-missing-argument",
            )
        raise self._reject(t)

    # -- operators (led) -------------------------------------------------
    def _lbp(self, t: Token, *, fn_arg: bool) -> int:
        """Left binding power of ``t`` as an operator; 0 ends the expression."""
        k = t.kind
        if k is Kind.EOF:
            return 0
        if k is Kind.NUM or k is Kind.LETTER:
            return BP_JUXT
        if k is Kind.FN:
            return 0 if fn_arg else BP_JUXT
        if k is Kind.CHAR:
            c = t.text
            if c in "^_":
                return BP_POW
            if c in "+-":
                return BP_ADD
            if c == "=":
                return BP_REL
            if c in ")]}":
                return 0
            if c in "([{":
                return BP_JUXT
            if c == "|":  # closes an open |…|, else opens one
                return 0 if self._delims and self._delims[-1] == "|" else BP_JUXT
            raise self._reject(t)
        if t.text in vocab.MULTIPLY:
            return BP_MUL
        if t.text == "rvert":
            return 0
        if t.text in vocab.ATOMS or t.text in vocab.FACTOR_COMMANDS:
            return BP_JUXT
        raise self._reject(t)

    def _relate(self, left: Raw) -> RRel:
        op = self._advance()
        if isinstance(left, RRel):
            raise ParseError(
                "Only one `=` is supported for now; write each equation separately.",
                op.span,
                "parse-chained-relation",
            )
        right = self._expr(BP_REL)
        return RRel(left, right, op.span, _span(left, right))

    def _script(self, base: Raw) -> RPow:
        op = self._advance()
        if op.text == "_":
            raise ParseError(
                "Subscripts such as `x_1` are not supported yet; only `\\log_b` takes a subscript.",
                op.span,
                "parse-unsupported-subscript",
            )
        if isinstance(base, RPow):
            raise self._double_script(op)
        if self._peek().is_char("{"):  # inline: keeps the stack shallow
            exp: Raw = self._group(self._advance(), self._script_errors(op))
        else:
            exp = self._script_arg(op)
        return RPow(base, exp, _span(base, exp))

    def _script_errors(self, op: Token) -> tuple[_Error, _Error]:
        """Messages for an empty / unclosed ``{group}`` after ``^`` or ``_``."""
        what = "exponent" if op.text == "^" else "subscript"
        return (
            ("parse-empty-argument", f"The {what} `{{}}` is empty."),
            ("parse-unclosed-argument", f"The {what} group `{{` is never closed."),
        )

    def _script_arg(self, op: Token) -> Raw:
        """A one-token argument of ``^`` or ``_`` (just consumed as ``op``);
        callers parse a ``{group}`` themselves, which keeps the stack shallow."""
        is_sup = op.text == "^"
        t = self._peek()
        single = self._single_token_arg()
        if single is not None:
            return single
        if t.kind is not Kind.NUM and (t.kind is Kind.EOF or _is_closer(t) or _is_infix(t)):
            example = "x^{2}" if is_sup else "\\log_{2} x"
            raise ParseError(
                f"`{op.text}` needs something after it, for example `{example}`.",
                op.span,
                "parse-missing-script",
            )
        what, example = (
            ("an exponent", "`x^{23}` or `x^{-1}`") if is_sup else ("a subscript", "`\\log_{10} x`")
        )
        raise ParseError(
            f"Put {what} longer than one character in braces, for example {example}.",
            _span(op, t),
            "parse-script-needs-braces",
        )

    # -- errors ----------------------------------------------------------
    def _double_script(self, op: Token) -> ParseError:
        return ParseError(
            f"Two `{op.text}` in a row are ambiguous; use braces, as in `x^{{2^{{3}}}}`.",
            op.span,
            "parse-double-script",
        )

    def _no_operand(self, t: Token) -> ParseError:
        """``t`` cannot start an operand where one is required."""
        prev = self._prev
        after_operator = prev is not None and _is_operator(prev)
        if t.kind is Kind.EOF:
            if prev is not None and after_operator:
                return ParseError(
                    f"The expression ends after `{self._show(prev)}`; "
                    "something is missing after it.",
                    prev.span,
                    "parse-trailing-operator",
                )
            # every construct checks for the end itself; kept as a safe default
            return ParseError(  # pragma: no cover
                "The expression ends too early.", t.span, "parse-unexpected-end"
            )
        if _is_infix(t):
            if prev is not None and after_operator:
                return ParseError(
                    f"Something is missing between `{self._show(prev)}` and `{self._show(t)}`.",
                    _span(prev, t),
                    "parse-missing-operand",
                )
            return ParseError(
                f"Something is missing before `{self._show(t)}`.", t.span, "parse-missing-operand"
            )
        if _is_closer(t) and prev is not None and after_operator:
            return ParseError(
                f"Something is missing after `{self._show(prev)}`.",
                prev.span,
                "parse-missing-operand",
            )
        return self._stray(t)

    def _stray(self, t: Token) -> ParseError:
        """``t`` is left over where an operator or the end was expected."""
        if _is_closer(t):
            return ParseError(
                f"This `{self._show(t)}` has no matching opening bracket.",
                t.span,
                "parse-unmatched-bracket",
            )
        return self._reject(t)

    def _bad_close(self, open_tok: Token, closer: str, t: Token) -> ParseError:
        """A group opened by ``open_tok`` stopped at ``t``, a closing bracket
        of another kind (the only tokens that stop a group besides the end)."""
        return ParseError(
            f"`{self._show(open_tok)}` is closed by `{self._show(t)}`; expected `{closer}`.",
            t.span,
            "parse-mismatched-bracket",
        )

    def _reject(self, t: Token) -> ParseError:
        """A token outside the grammar."""
        if t.kind is Kind.CMD:
            shown = self._show(t)
            if t.text in vocab.UNSUPPORTED:
                hint = vocab.UNSUPPORTED[t.text]
                return ParseError(
                    f"`{shown}` is not supported yet.{' ' + hint if hint else ''}",
                    t.span,
                    "parse-unsupported",
                )
            message = f"Unknown command `{shown}`."
            suggestion = vocab.split_suggestion(t.text)
            if suggestion is not None:
                message += f" Did you mean `\\{suggestion}`?"
            return ParseError(message, t.span, "parse-unknown-command")
        if t.kind is Kind.CHAR:
            key, message = vocab.CHAR_ERRORS.get(
                t.text,
                ("parse-unexpected-character", f"The character `{t.text}` is not allowed here."),
            )
            return ParseError(message, t.span, key)
        # numbers, letters and functions always parse; kept as a safe default
        return ParseError(  # pragma: no cover
            f"Unexpected `{self._show(t)}`.", t.span, "parse-unexpected-token"
        )


def _extend(factors: list[Raw], ops: list[str], op: str, right: Raw) -> None:
    """Append ``right`` to a product in progress (n-ary, written order)."""
    ops.append(op)
    if isinstance(right, RProduct):  # 2 \\cdot 3x: one product 2·3·x
        factors.extend(right.factors)
        ops.extend(right.ops)
    else:
        factors.append(right)


def _freeze_product(factors: list[Raw], ops: list[str]) -> Raw:
    if len(factors) == 1:
        return factors[0]
    return RProduct(tuple(factors), tuple(ops), _span(factors[0], factors[-1]))


def _freeze_sum(first: Raw, rest: list[tuple[str, Span, Raw]]) -> RSum:
    return RSum(first, tuple(rest), _span(first, rest[-1][2]))


# -- derivative operators ----------------------------------------------------
def _is_d(raw: Raw) -> bool:
    return isinstance(raw, RLetter) and raw.name == "d"


def _d_order(raw: Raw) -> int | None:
    """``d`` → 1, ``d^k`` → k (0 if k is not a whole number), else None."""
    raw = strip(raw)
    if _is_d(raw):
        return 1
    if isinstance(raw, RPow) and _is_d(strip(raw.base)):
        return _whole(raw.exp)
    return None


def _whole(raw: Raw) -> int:
    raw = strip(raw)
    return int(raw.text) if isinstance(raw, RNum) and "." not in raw.text else 0


def _d_denominator(raw: Raw) -> tuple[RLetter | RAtom, int] | None:
    """``dx`` → (x, 1), ``dx^k`` → (x, k), else None."""
    raw = strip(raw)
    if not isinstance(raw, RProduct) or raw.ops != ("juxt",) or not _is_d(strip(raw.factors[0])):
        return None
    var = strip(raw.factors[1])
    order = 1
    if isinstance(var, RPow):
        order = _whole(var.exp)
        var = strip(var.base)
    if isinstance(var, (RLetter, RAtom)):
        return var, order
    return None


def derivative_operator(num: Raw, den: Raw, whole: Span) -> tuple[RLetter | RAtom, int] | None:
    """If ``\\frac{num}{den}`` is a derivative operator (``\\frac{d}{dx}``,
    ``\\frac{d^2}{dx^2}``), its variable and order; None for an ordinary
    fraction. Raises for derivative-like forms Phase 0 does not read."""
    top = _d_order(num)
    bottom = _d_denominator(den)
    n = strip(num)
    if top is None:
        if bottom is not None and isinstance(n, RProduct) and _d_order(n.factors[0]) is not None:
            raise ParseError(
                "Derivatives written as `\\frac{dy}{dx}` are not supported yet. To "
                "differentiate an expression, write it after `\\frac{d}{dx}`, for example "
                "`\\frac{d}{dx}(x^2)`.",
                whole,
                "parse-leibniz-unsupported",
            )
        return None
    if bottom is None:
        d = strip(den)
        if isinstance(d, RProduct) and _is_d(strip(d.factors[0])):
            raise ParseError(
                "Write a derivative as `\\frac{d}{dx}` or `\\frac{d^2}{dx^2}` followed by "
                "the expression.",
                den.span,
                "parse-derivative-form",
            )
        return None
    var, low = bottom
    if top < 1 or top != low:
        raise ParseError(
            "The order of a derivative must be the same positive whole number above and "
            "below, as in `\\frac{d^2}{dx^2}`.",
            whole,
            "parse-derivative-order",
        )
    if isinstance(var, RAtom) and var.name not in vocab.GREEK:
        raise ParseError(
            "A derivative needs a variable below the line, as in `\\frac{d}{dx}`.",
            var.span,
            "parse-derivative-variable",
        )
    return var, top
