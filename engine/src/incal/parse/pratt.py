"""Pratt parser: normalized tokens → raw tree (docs/04 §1, step 3).

Binding powers, weakest first::

    ,             -   list separator: at the top level and inside ( )
    =             10  one relation
    |_{x=a}       15  evaluation bar: applies to everything before it
    + -           20  binary, n-ary RSum
    unary -       25  operand binds products: -2x → -(2x)
    \\cdot \\times / \\div 30  explicit product and division (left-associative)
    juxtaposition 35  implicit product: 2x y → one RProduct
    ^ _ '         40  scripts (one token or a {group}) and primes

Function arguments, derivative operands and limit bodies are parsed at the
product level (``\\cdot``, ``/``, ``+``, ``-``, relations and commas end
them); in a function argument a new function name or a spacing command
(``\\sin x\\, e^x``) also ends it (docs/04 §2). Products and sums are built
n-ary in the loop, so long chains never make deep trees.

Integrals (docs/04 §2, "last differential"): inside an integral a ``d``
followed by a variable is a differential when it stands where a factor could
follow. In a run of differentials (``dy\\,dx``) the last *n* close the *n*
integrals open at that bracket level, innermost first; earlier ones are
products (``d`` used as a variable). A differential in the numerator of a
fraction (``\\int \\frac{x\\,dx}{x^2+1}``) closes the integral too.

The parser is single-use: ``Parser(tokens, source).parse()``. It also
reports two facts the caller turns into assumptions: ``ambiguous_bars``
(token indices of ``|`` that could close or open, docs/04 §2) and
``list_commas`` (``1,5`` read as a list).
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, replace
from typing import Final

from incal.ir.transforms import is_inverse, opposite
from incal.parse import vocab
from incal.parse.differentials import differential_places, numbered_order
from incal.parse.errors import ParseError, Span
from incal.parse.raw import (
    RAbs,
    RAt,
    RAtom,
    Raw,
    RBig,
    RBinom,
    RCall,
    RConvolution,
    RDeriv,
    RDifferential,
    RFactorial,
    RFrac,
    RGroup,
    RIndexed,
    RIntegral,
    RInterval,
    RJoined,
    RLetter,
    RLimit,
    RNeg,
    RNum,
    RPieces,
    RPow,
    RPrime,
    RProduct,
    RRel,
    RRoot,
    RSum,
    RText,
    RTransform,
    RTuple,
    children,
    strip,
)
from incal.parse.system import (
    MAX_ROWS,
    environment_name,
    has_pieces,
    skip_columns,
    skip_dimension,
)
from incal.parse.tokens import Kind, Token

BP_REL = 10
BP_EVAL = 15
BP_ADD = 20
BP_NEG = 25
BP_STAR = 27
BP_MUL = 30
BP_JUXT = 35
BP_POW = 40

PIECES: Final = ("cases", "dcases", "array")
"""Environments of a function in pieces."""

MAX_DEPTH = 64
"""Maximum nesting of sub-expressions (brackets, arguments, exponents, unary
minus, function arguments). Textbook problems nest about 10 deep; the
solvers recurse several frames per level, and their work grows quickly with
the depth (docs/04 §5.1)."""

MAX_DIGITS = 100
"""Most digits in one number as written (``2.50`` has 3). Longer numbers do
not occur in calculus problems, and their powers and products would make
the exact arithmetic of the solvers slow."""

_CLOSER = {"(": ")", "[": "]", "{": "}"}
_INFIX_CHARS = "+=^_,'/!"
_OPERATOR_CHARS = "+-=^_,/"
_OP_NAMES = {"/": "slash"}
_TRANSFORM_FORMS: Final[dict[str, tuple[str, str, str, str]]] = {
    "laplace": ("Laplace", "L", "f(t)", "F(s)"),
    "fourier": ("Fourier", "F", "f(t)", "F(\\omega)"),
    "z_transform": ("Z", "Z", "x[n]", "X(z)"),
    "mellin": ("Mellin", "M", "f(x)", "F(s)"),
}

_TWO_GROUPS = ("frac", "binom")
"""Commands that take two groups ``{…}{…}``."""

type _Error = tuple[str, str]
"""``(key, message)`` overriding a default error."""
type _Var = RLetter | RAtom
type _Differential = tuple[_Var, Span]
"""The variable of a differential ``dx`` and the span of ``dx``."""


def _is_closer(t: Token) -> bool:
    return t.is_char(")]}") or t.is_cmd("rvert", "rdot")


PIECE: Final = "cases"
"""Inside a value or a condition of a function in pieces."""


def _ends_piece(t: Token) -> bool:
    """``&``, ``\\\\``, ``\\end`` and words end a value and a condition."""
    return t.is_char("&.;") or t.is_cmd("\\", "end") or t.kind is Kind.TEXT


def _is_infix(t: Token) -> bool:
    """An operator that cannot start an operand (``-`` can: unary minus)."""
    return t.is_char(_INFIX_CHARS) or t.is_cmd(*vocab.MULTIPLY)


def _is_operator(t: Token) -> bool:
    return t.is_char(_OPERATOR_CHARS) or t.is_cmd(*vocab.MULTIPLY)


def _is_variable_token(t: Token) -> bool:
    """A token that can be a variable: a Latin letter or a Greek letter."""
    return t.kind is Kind.LETTER or (t.kind is Kind.CMD and t.text in vocab.GREEK)


def _variable_size(tokens: Sequence[Token], i: int) -> int:
    """Tokens taken by a variable at ``i``: ``x`` (1) or ``{x}`` (3, as left
    by ``\\htmlClass{…}{x}``); 0 if there is none."""
    if i >= len(tokens):
        return 0
    if _is_variable_token(tokens[i]):
        return 1
    if (
        tokens[i].is_char("{")
        and i + 2 < len(tokens)
        and _is_variable_token(tokens[i + 1])
        and tokens[i + 2].is_char("}")
    ):
        return 3
    return 0


def _is_index(raw: Raw) -> bool:
    """A letter that can be the index of a sum."""
    return isinstance(raw, RLetter) or (isinstance(raw, RAtom) and raw.name in vocab.GREEK)


_ASCENDING = ("<", "<=")
_DESCENDING = (">", ">=")


def _check_chain(first: RRel, rel: str, op: Span) -> None:
    """A second relation after ``first`` must continue an inequality chain
    in the same direction (``a < x \\le b`` or ``a > x \\ge b``). Elements of
    a sequence can share a value: ``F_1 = F_2 = 1`` (ADR-0019 §3)."""
    if first.rel == rel == "=" and _are_elements(first):
        return
    if first.rel in ("=", "~=", "===") or rel in ("=", "~=", "==="):
        raise ParseError(
            "Only one `=` is supported for now; write each equation separately.",
            op,
            "parse-chained-relation",
        )
    if isinstance(first.lhs, RRel):
        raise ParseError(
            "At most two inequalities can be chained, as in `-1 < x \\le 2`.",
            op,
            "parse-chained-relation",
        )
    same = (first.rel in _ASCENDING and rel in _ASCENDING) or (
        first.rel in _DESCENDING and rel in _DESCENDING
    )
    if not same:
        raise ParseError(
            "A chain of inequalities must point one way: use `<` and `\\le` "
            "(as in `-1 < x \\le 2`) or `>` and `\\ge`.",
            op,
            "parse-chained-relation",
        )


def _are_elements(chain: Raw) -> bool:
    """``F_1 = F_2``, ``T(1) = T(2)``: only elements with a number as index."""
    if isinstance(chain, RRel):
        return chain.rel == "=" and _are_elements(chain.lhs) and _are_elements(chain.rhs)
    if isinstance(chain, RLetter):
        return "_" in chain.name
    if not (isinstance(chain, RProduct) and len(chain.factors) == 2):
        return False
    letter, index = chain.factors
    if isinstance(letter, RPrime) or numbered_order(letter) is not None:  # y(0) = y'(0) = 1
        letter = letter.base if isinstance(letter, (RPrime, RPow)) else letter
    return isinstance(letter, RLetter) and isinstance(strip(index), RNum)


def _span(a: Raw | Token, b: Raw | Token) -> Span:
    return (a.span[0], b.span[1])


class _Level:
    """Parser state of one bracket level: integrals whose differential may
    still come at this level, and whether this is a limit point (where
    ``0^+`` marks a side, not a power) or the right side of an equation in
    a list (``x=0^+`` before a comma or the end)."""

    __slots__ = ("integrals", "limit_point", "list_point")

    def __init__(self, *, limit_point: bool = False) -> None:
        self.integrals = 0
        self.limit_point = limit_point
        self.list_point = False


class Parser:
    """Recursive Pratt parser over a normalized token list.

    ``flip_bar``: the token index of an ambiguous ``|`` to read as opening a
    nested bar instead of closing (the alternative reading of ``|a|b|c|``).
    ``convolves``: ``*`` is a convolution, in the function of a transform.
    ``differentials``: read ``dx`` and ``dy`` in ``M\\,dx + N\\,dy = 0`` as
    differentials, not as products (ADR-0020 §3).
    """

    def __init__(
        self,
        tokens: Sequence[Token],
        source: str,
        *,
        flip_bar: int | None = None,
        differentials: bool = True,
        convolves: bool = False,
    ) -> None:
        self._toks = tokens
        self._src = source
        self._pos = 0
        self._prev: Token | None = None
        self._depth = 0
        self._delims: list[str] = []  # open brackets/bars, innermost last
        self._levels: list[_Level] = [_Level()]
        self._pending: _Differential | None = None  # closed by a fraction's numerator
        self._pending_level = 0
        self._found: _Differential | None = None  # read inside a numerator
        self._flip_bar = flip_bar
        self._convolves = convolves
        """Inside ``\\mathcal{L}\\{…\\}``: ``*`` is a convolution."""
        self._runs = _differential_runs(tokens)
        self._braces = _brace_pairs(tokens)
        sizes = {i: _differential_size(tokens, i) for i, run in enumerate(self._runs) if run}
        found = differential_places(tokens, sizes, self._braces) if differentials else ()
        self._forms = frozenset(found)
        self.ambiguous_bars: list[int] = []
        self.list_commas: list[Span] = []

    # -- token stream ----------------------------------------------------
    def _peek(self) -> Token:
        return self._toks[self._pos]

    def _tok(self, i: int) -> Token:
        """The token at ``i``, or the final ``EOF`` beyond the end."""
        return self._toks[min(i, len(self._toks) - 1)]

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

    def _push(self, delim: str, level: _Level | None = None) -> None:
        self._delims.append(delim)
        self._levels.append(level if level is not None else _Level())

    def _pop(self) -> None:
        self._delims.pop()
        self._levels.pop()

    # -- entry -----------------------------------------------------------
    def parse(self) -> Raw:
        """Parse the whole input; a top-level comma list is a bare RTuple."""
        if self._peek().kind is Kind.EOF:
            raise ParseError(
                "The input is empty; type an expression such as `x^2+1`.",
                (0, len(self._src)),
                "parse-empty",
            )
        tree = self._expr(0)
        items = _range_apart(tree)
        if self._at_link() or len(items) > 1:
            while self._at_link():
                item = self._next_item()
                if item is not None:
                    items.append(item)
            if len(items) > 1:
                tree = RTuple(tuple(items), None, _span(items[0], items[-1]))
        t = self._peek()
        if t.kind is not Kind.EOF:
            raise self._stray(t)
        return tree

    def _at_link(self) -> bool:
        """A comma, or a word that links a condition: ``\\text{ for } 0 \\le t < 2``"""
        t = self._peek()
        return t.is_char(",") or (t.kind is Kind.TEXT and _links(t))

    def _next_item(self) -> Raw | None:
        """The item after a comma or a word; None for ``\\text{ for all } t``."""
        if self._peek().is_char(","):
            self._note_comma(self._pos)
            self._advance()
        words, start = "", self._peek()
        if start.kind is Kind.TEXT and _links(start):
            words = _words(self._advance())
        if self._at_interval():
            return self._interval()
        item = self._expr(0)
        if words in vocab.PERIOD_WORDS:
            where = _span(start, item)
            return RRel(RLetter(vocab.PERIOD, start.span), item, start.span, where)
        return None if words in ("for all", "for every") and isinstance(item, RLetter) else item

    def _at_interval(self) -> bool:
        """``[a, b]``, ``[a, b)`` or ``(a, b]`` is next; ``(a, b)`` is a point"""
        first = self._peek()
        if not first.is_char("(["):
            return False
        depth = commas = 0
        for t in self._toks[self._pos :]:
            depth += t.is_char("([{") - t.is_char(")]}")
            commas += depth == 1 and t.is_char(",")
            if depth == 0:
                return commas == 1 and (first.is_char("[") or t.is_char("]"))
        return False

    def _interval(self) -> RInterval:
        """The interval at the next bracket: ``[a, b)``"""
        first = self._advance()
        self._push(first.text)
        lo = self._expr(0)
        if not self._peek().is_char(","):
            raise self._bad_interval(first, self._peek())
        self._advance()
        hi = self._expr(0)
        last = self._advance()
        if not last.is_char(")]"):
            raise self._bad_interval(first, last)
        self._pop()
        return RInterval(lo, hi, first.is_char("("), last.is_char(")"), _span(first, last))

    @staticmethod
    def _bad_interval(first: Token, last: Token) -> ParseError:
        return ParseError(
            "Write an interval such as `[0, \\pi]` or `(-1, 1)`.",
            _span(first, last),
            "parse-interval",
        )

    def _member(self, left: Raw, op: Token) -> RRel:
        """``x \\in [a, b)`` as ``a \\le x < b``."""
        if isinstance(left, RRel) or not self._peek().is_char("(["):
            raise self._bad_interval(op, self._peek())
        i = self._interval()
        below, above = ("<" if i.left_open else "<="), ("<" if i.right_open else "<=")
        ends = [_is_infinite(i.lo), _is_infinite(i.hi)]
        whole = _span(left, i)
        if all(ends):
            raise self._bad_interval(op, op)
        if ends[1]:
            return RRel(left, i.lo, op.span, whole, ">" if i.left_open else ">=")
        if ends[0]:
            return RRel(left, i.hi, op.span, whole, above)
        return RRel(RRel(i.lo, left, op.span, whole, below), i.hi, op.span, whole, above)

    def _note_comma(self, i: int) -> None:
        """Record ``1,5`` (digits right before and after a top-level comma;
        a point ``(1,5)`` is not recorded)."""
        comma, before, after = self._toks[i], self._toks[i - 1], self._toks[i + 1]
        if (
            before.kind is Kind.NUM
            and after.kind is Kind.NUM
            and "." not in before.text + after.text
            and before.end == comma.start
            and comma.end == after.start
        ):
            self.list_commas.append((before.start, after.end))

    def _expr(self, rbp: int, *, fn_arg: bool = False) -> Raw:
        """Parse while the next operator binds tighter than ``rbp``.

        Products and sums are collected in lists and frozen once, so long
        chains cost linear time. Invariant: after a product or sum operator
        the right operand has consumed every tighter operator, so ``^`` and
        ``'`` only ever follow a single operand and nothing extends a product
        after ``+``.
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
                after = self._expr(BP_JUXT, fn_arg=fn_arg)
                if not _is_argument(last, after):  # (f * g)(t) is f * g
                    _extend(factors, ops, "juxt", after)
            elif lbp == BP_MUL:
                op = self._advance().text
                _extend(factors, ops, _OP_NAMES.get(op, op), self._expr(BP_MUL))
            elif lbp == BP_STAR:
                self._advance()
                left, right = _freeze_product(factors, ops), self._expr(BP_STAR)
                factors, ops = [RConvolution(left, right, _span(left, right))], []
            elif lbp == BP_POW:  # len(factors) == 1, see above
                if t.is_char("'"):
                    factors[-1] = self._prime(factors[-1])
                elif t.is_char("!"):
                    factors[-1] = self._factorial(factors[-1])
                else:
                    factors[-1] = self._script(factors[-1])
            elif lbp == BP_ADD:
                if first is None:
                    first = _freeze_product(factors, ops)
                sign = self._advance()
                rest.append((sign.text, sign.span, self._expr(BP_ADD)))
            else:
                lhs = (
                    _freeze_sum(first, rest) if first is not None else _freeze_product(factors, ops)
                )
                if lbp == BP_EVAL:
                    factors = [self._at(lhs, self._advance(), lhs.span[0])]
                else:
                    factors = [self._relate(lhs)]
                ops, first, rest = [], None, []
        self._depth -= 1
        return _freeze_sum(first, rest) if first is not None else _freeze_product(factors, ops)

    # -- operands (nud) --------------------------------------------------
    def _nud(self) -> Raw:
        t = self._peek()
        if t.kind is Kind.NUM:
            self._advance()
            digits = sum(c.isdigit() for c in t.text)
            if digits > MAX_DIGITS:
                raise ParseError(
                    f"A number is too long ({digits} digits; the limit is {MAX_DIGITS}).",
                    t.span,
                    "parse-number-too-long",
                )
            return RNum(t.text, t.span)
        if t.kind is Kind.LETTER:
            if self._at_differential():
                size = _differential_size(self._toks, self._pos)
                span = (t.start, self._tok(self._pos + size - 1).end)
                raise ParseError(
                    f"Something is missing before the differential `{self._show(span)}`.",
                    span,
                    "parse-missing-operand",
                )
            if self._pos in self._forms:
                return RDifferential(*self._differential())
            slashed = self._slashed_derivative()
            if slashed is not None:
                return slashed
            self._advance()
            return RLetter(t.text, t.span, t.function)
        if t.kind is Kind.FN:
            return self._function()
        if t.kind is Kind.TEXT:
            return self._phrase()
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
            if t.text == "ldot":
                return self._ldot()
            if t.text in vocab.INTEGRALS:
                return self._integral()
            if t.text == "lim":
                return self._limit()
            if t.text == "partial":
                return self._partial()
            if t.text in vocab.BIG_OPERATORS:
                return self._big_operator()
            if t.text == "binom":
                return self._binom()
            if t.text in vocab.DOTS:
                return self._dots()
            if t.text in vocab.TRANSFORM_COMMANDS:
                return self._transform()
            if t.text == "begin" or (t.text == "{" and self._tok(self._pos + 1).is_cmd("begin")):
                return self._pieces()
        elif t.kind is Kind.CHAR:
            if t.text in _CLOSER:
                return self._group(self._advance(), tuples=t.text == "(")
            if t.text == "|":
                if self._tok(self._pos + 1).is_char("_"):
                    raise ParseError(
                        f"Something is missing before the evaluation bar `{self._show(t)}`.",
                        t.span,
                        "parse-missing-operand",
                    )
                return self._abs(explicit=False)
            if t.text == "-":
                op = self._advance()
                arg = self._expr(BP_NEG)
                return RNeg(arg, _span(op, arg))
            if t.text == "+" and self._tok(self._pos + 1).is_cmd("infty"):
                self._advance()  # +\infty, as in \int_0^{+\infty}: the plus says nothing
                return self._nud()
        raise self._no_operand(t)

    # -- transforms and functions in pieces (ADR-0021) --------------------
    def _transform(self) -> RTransform:
        """``\\mathcal{L}\\{f(t)\\}``, ``\\mathcal{L}^{-1}\\{F(s)\\}``, with the variable
        ``_{t}`` and the argument ``(s)`` if they are written."""
        head = self._advance()
        kind, var = vocab.TRANSFORM_COMMANDS[head.text], None
        while self._peek().is_char("^_"):
            op = self._advance()
            script = strip(self._script_group(op))
            if op.text == "^":
                if not (isinstance(script, RNeg) and script.arg == RNum("1", script.arg.span)):
                    raise self._bad_transform(head, _span(op, script))
                kind = opposite(kind) if not is_inverse(kind) else kind
            elif isinstance(script, RLetter) or (
                isinstance(script, RAtom) and script.name in vocab.GREEK
            ):
                var = script
            else:
                raise self._bad_transform(head, _span(op, script))
        if not self._peek().is_char("([{"):
            raise self._bad_transform(head, head.span)
        before, self._convolves = self._convolves, not is_inverse(kind) and kind != "mellin"
        body = self._group(self._advance())
        self._convolves = before
        target = None
        if self._peek().is_char("(") and not self._peek().space:
            target = self._group(self._advance())
        return RTransform(kind, var, body, target, _span(head, target or body))

    def _bad_transform(self, head: Token, span: Span) -> ParseError:
        kind = vocab.TRANSFORM_COMMANDS[head.text]
        name, script, f, image = _TRANSFORM_FORMS[kind]
        return ParseError(
            f"`{self._show(head)}` is the {name} transform: write "
            f"`\\mathcal{{{script}}}\\{{{f}\\}}`, or `\\mathcal{{{script}}}^{{-1}}\\{{{image}\\}}` "
            "for the inverse transform.",
            span,
            "parse-transform-form",
        )

    def _pieces(self) -> RPieces:
        """``\\begin{cases} t & 0 \\le t < 2 \\\\ 0 & \\text{otherwise} \\end{cases}``."""
        first = self._peek()
        braced = first.is_cmd("{")
        begin = self._tok(self._pos + braced)
        name, i = environment_name(self._toks, self._pos + braced + 1)
        if name not in PIECES or not has_pieces(self._toks, i):
            raise self._reject(begin)
        self._pos = skip_columns(self._toks, i, "{", "}", begin) if name == "array" else i
        values: list[Raw] = []
        conditions: list[Raw | None] = []
        while not self._peek().is_cmd("end"):
            if self._peek().is_cmd("\\"):  # an empty line
                self._pos = skip_dimension(self._toks, self._pos + 1)
                continue
            self._push(PIECE)
            values.append(self._expr(0))
            conditions.append(self._condition())
            self._pop()
            if len(values) > MAX_ROWS:
                raise self._bad_piece(first, f"A function has at most {MAX_ROWS} pieces.")
            if not self._peek().is_cmd("\\", "end"):
                raise self._bad_piece(self._peek())
        closed, after = environment_name(self._toks, self._pos + 1)
        if closed != name:
            raise self._bad_piece(self._peek())
        self._pos = after
        if self._peek().is_cmd("rdot") or (braced and self._peek().is_cmd("}")):
            self._pos += 1
        self._prev = self._toks[self._pos - 1]
        return RPieces(tuple(values), tuple(conditions), _span(first, self._prev))

    def _condition(self) -> Raw | None:
        """``& 0 \\le t < 2``, ``\\text{if } t \\ge 2``; None for ``\\text{otherwise}``."""
        while self._peek().is_char("&,"):
            self._advance()
        while self._peek().kind is Kind.TEXT:
            words = _words(self._advance())
            if words.startswith(vocab.OTHERWISE):
                while not (self._peek().is_cmd("\\", "end") or self._peek().kind is Kind.EOF):
                    self._advance()  # \text{for all other } t
                return None
            if words and words not in vocab.CONDITION_WORDS:
                raise self._bad_piece(self._prev or self._peek())
        items = [self._expr(0)]
        word = ""
        while (t := self._peek()).kind is Kind.TEXT and (found := _words(t)) in ("and", "or"):
            if word and found != word:
                raise self._bad_piece(t)
            word = found
            self._advance()
            items.append(self._expr(0))
        while self._peek().is_char(",.;"):
            self._advance()
        if len(items) == 1:
            return items[0]
        return RJoined(word, tuple(items), _span(items[0], items[-1]))

    def _bad_piece(self, t: Token, why: str = "") -> ParseError:
        why = why or "Each line of a function in pieces is a value and a condition."
        return ParseError(
            f"{why} Write it as `\\begin{{cases}} t & t<2 \\\\ 0 & t\\ge 2 \\end{{cases}}`.",
            t.span,
            "parse-piece-form",
        )

    def _starts_operand(self, i: int) -> bool:
        """The token at ``i`` can start an operand (an evaluation bar cannot)."""
        t = self._tok(i)
        if t.kind in (Kind.NUM, Kind.LETTER, Kind.FN):
            return True
        if t.kind is Kind.CMD:
            return t.text in vocab.ATOMS or t.text in vocab.FACTOR_COMMANDS
        if t.is_char("|"):
            return not self._tok(i + 1).is_char("_")
        return t.is_char("([{")

    def _ends_operand(self, t: Token) -> bool:
        """``t`` cannot start the operand an operator needs: report it as missing."""
        return (
            t.kind is Kind.EOF
            or _is_closer(t)
            or _is_infix(t)
            or (t.is_char("|") and self._tok(self._pos + 1).is_char("_"))
        )

    def _single_token_arg(self) -> Raw | None:
        """A one-token macro argument (``x^2``, ``\\frac12``, ``\\sqrt x``) or None."""
        t = self._peek()
        if t.kind is Kind.NUM and len(t.text) == 1:
            self._advance()
            return RNum(t.text, t.span)
        if t.kind is Kind.LETTER:
            self._advance()
            return RLetter(t.text, t.span, t.function)
        if t.kind is Kind.CMD and t.text in vocab.ATOMS:
            self._advance()
            return RAtom(t.text, t.span)
        return None

    def _group(
        self,
        open_tok: Token,
        errors: tuple[_Error, _Error] | None = None,
        *,
        tuples: bool = False,
        transparent: bool = False,
    ) -> Raw:
        """The rest of a group whose opening bracket was just consumed.

        ``errors`` overrides the (empty, unclosed) messages for arguments.
        ``tuples``: ``(a, b)`` is a tuple (otherwise a comma is an error).
        ``transparent``: the numerator of a fraction inside an integral; a
        differential in it (``\\frac{x\\,dx}{…}``, ``\\frac{dx}{x}``) is read
        and left in ``self._found``.
        """
        empty, unclosed = errors if errors is not None else (None, None)
        closer = _CLOSER[open_tok.text]
        # A transparent group shares the level of the integral around it.
        self._push(open_tok.text, self._levels[-1] if transparent else None)
        found: _Differential | None = None
        inner: Raw | None = None
        t = self._peek()
        if transparent and self._at_differential():
            found = self._differential()
            inner = RNum("1", found[1])
        elif t.is_char(closer):
            key, msg = empty or (
                "parse-empty-group",
                f"The brackets `{self._show(open_tok)}{self._show(t)}` are empty.",
            )
            raise ParseError(msg, _span(open_tok, t), key)
        elif t.kind is not Kind.EOF:
            inner = self._expr(0)  # a relation inside is rejected later unless at the top
            if transparent and self._at_differential():
                found = self._differential()
        t = self._peek()
        if inner is not None:
            if t.is_char(",") or _is_separator(t):
                if not tuples:
                    raise self._misplaced_comma(t, open_tok) if t.is_char(",") else self._reject(t)
                return self._tuple(open_tok, inner)
            if t.is_char(closer):
                self._advance()
                self._pop()
                self._found = found
                return RGroup(inner, _span(open_tok, t), open_tok.text)
        if t.kind is Kind.EOF:
            key, msg = unclosed or (
                "parse-unclosed-bracket",
                f"This `{self._show(open_tok)}` is never closed.",
            )
            raise ParseError(msg, open_tok.span, key)
        raise self._bad_close(open_tok, closer, t)

    def _tuple(self, open_tok: Token, first: Raw) -> RTuple:
        """``(a, b, …)``: the comma after ``first`` is next (or ``;`` or
        ``\\mid``, recorded for the special functions)."""
        items = [first]
        seps: list[str] = []
        while self._peek().is_char(",") or _is_separator(self._peek()):
            seps.append(vocab.SEPARATORS[self._advance().text])
            items.append(self._expr(0))
        t = self._peek()
        if t.is_char(")"):
            self._advance()
            self._pop()
            return RTuple(tuple(items), "(", _span(open_tok, t), tuple(seps))
        if t.kind is Kind.EOF:
            raise ParseError(
                f"This `{self._show(open_tok)}` is never closed.",
                open_tok.span,
                "parse-unclosed-bracket",
            )
        raise self._bad_close(open_tok, ")", t)

    def _abs(self, *, explicit: bool) -> RAbs:
        """``|x|`` or ``\\lvert x \\rvert`` (from ``\\left| x \\right|``)."""
        open_tok = self._advance()
        self._push("lvert" if explicit else "|")

        def closes(t: Token) -> bool:
            return t.is_cmd("rvert") if explicit else t.is_char("|")

        t = self._peek()
        nested = not explicit and t.is_char("|") and self._starts_operand(self._pos + 1)
        if closes(t) and not nested:  # ||x|-1|: a bar where an operand is expected opens
            raise ParseError(
                f"The bars `{self._show(_span(open_tok, t))}` are empty.",
                _span(open_tok, t),
                "parse-empty-group",
            )
        hint = ""
        if t.kind is not Kind.EOF:
            inner = self._expr(0)  # a relation inside is rejected later unless at the top
            t = self._peek()
            if closes(t):
                self._advance()
                self._pop()
                return RAbs(inner, _span(open_tok, t))
            if t.is_char(","):
                raise self._misplaced_comma(t, open_tok)
            if isinstance(inner, RAt) and not explicit:  # |x|_{x=1}
                hint = (
                    " A `|` right before `_{x=…}` is an evaluation bar; for the value of an "
                    "absolute value write `\\left|x\\right|\\Big|_{x=1}`."
                )
        if t.kind is Kind.EOF:
            raise ParseError(
                f"This `{self._show(open_tok)}` is never closed.{hint}",
                open_tok.span,
                "parse-unclosed-bracket",
            )
        raise self._bad_close(open_tok, "\\right|" if explicit else "|", t)

    def _ldot(self) -> Raw:
        """``\\left. … \\right.`` (a group) or ``\\left. … \\right|_{x=a}`` (an
        evaluation bar)."""
        open_tok = self._advance()
        self._push("ldot")
        t = self._peek()
        if t.is_cmd("rdot", "rvert"):
            raise ParseError(
                f"`{self._show(_span(open_tok, t))}` encloses nothing.",
                _span(open_tok, t),
                "parse-empty-group",
            )
        if t.kind is not Kind.EOF:
            inner = self._expr(0)
            t = self._peek()
            if t.is_cmd("rdot"):
                self._advance()
                self._pop()
                return RGroup(inner, _span(open_tok, t), "ldot")
            if t.is_cmd("rvert"):
                self._advance()
                self._pop()
                return self._at(inner, t, open_tok.start)
            if t.is_char(","):
                raise self._misplaced_comma(t, open_tok)
        if t.kind is Kind.EOF:
            raise ParseError(
                f"This `{self._show(open_tok)}` is never closed.",
                open_tok.span,
                "parse-unclosed-bracket",
            )
        raise self._bad_close(open_tok, "\\right|", t)

    def _at(self, body: Raw, bar: Token, start: int) -> RAt:
        """The point of an evaluation bar ``bar`` (just consumed): ``_{x=a}``."""
        t = self._peek()
        if not t.is_char("_"):
            raise ParseError(
                "An evaluation bar needs the point after it, as in `\\right|_{x=2}`.",
                bar.span,
                "parse-eval-point",
            )
        op = self._advance()
        sub = self._script_group(op)
        if self._peek().is_char("^") and not self._is_side_marker(self._pos):
            raise ParseError(
                "Evaluating between two bounds, as in `\\Big|_{0}^{1}`, comes in a later "
                "version (Phase 2).",
                _span(bar, self._peek()),
                "parse-unsupported",
            )
        rel = strip(sub)
        var = strip(rel.lhs) if isinstance(rel, RRel) and rel.rel == "=" else None
        if (
            not isinstance(rel, RRel)
            or var is None
            or not (
                isinstance(var, RLetter) or (isinstance(var, RAtom) and var.name in vocab.GREEK)
            )
        ):
            raise ParseError(
                "Write the point after the bar as `x=2`, as in `\\Big|_{x=2}`.",
                sub.span,
                "parse-eval-point",
            )
        assert isinstance(var, (RLetter, RAtom))
        return RAt(body, var, rel.rhs, (start, sub.span[1]))

    def _arg_errors(self, cmd: Token, ordinal: str) -> tuple[_Error, _Error]:
        """Messages for an empty / unclosed ``{group}`` argument of ``cmd``."""
        name = self._show(cmd)
        needs = "two groups `{…}{…}`" if cmd.text in _TWO_GROUPS else "a group `{…}`"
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
        is_frac = cmd.text in _TWO_GROUPS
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
        found: _Differential | None = None
        if t.kind is Kind.NUM and len(t.text) == 2:  # \frac12
            self._advance()
            num = RNum(t.text[0], (t.start, t.start + 1))
            den = RNum(t.text[1], (t.start + 1, t.end))
        else:
            if t.is_char("{"):
                transparent = self._levels[-1].integrals > 0 and not self._leibniz_ahead(self._pos)
                num = self._group(
                    self._advance(), self._arg_errors(cmd, "first"), transparent=transparent
                )
                found, self._found = self._found, None
            else:
                num = self._macro_arg(cmd, "first")
            if self._peek().is_char("{"):
                den = self._group(self._advance(), self._arg_errors(cmd, "second"))
            else:
                den = self._macro_arg(cmd, "second")
        whole = _span(cmd, den)
        if found is None:
            form = leibniz(num, den, whole)
            if form is not None:
                if form.operand is None:
                    return self._derivative(form.steps, whole, partial=form.partial)
                return _nest(form.steps, form.operand, whole, form.partial, in_numerator=True)
        else:  # the numerator closed the innermost integral of this level
            self._pending, self._pending_level = found, len(self._levels)
        return RFrac(num, den, whole)

    def _slashed_derivative(self) -> RDeriv | None:
        """``dy/dx``, ``d^2y/dx^2`` written with a slash, outside an integral."""
        above = self._marked(self._pos, script_first=True)
        if above is None or self._levels[-1].integrals:
            return None
        y, order, i = above
        if not self._tok(i).is_char("/"):
            return None
        below = self._marked(i + 1, script_first=False)
        if below is None or below[1] != order or order < 1:
            return None
        x, _, end = below
        if x.text == y.text:
            return None
        start = self._peek()
        self._prev = self._tok(end - 1)
        self._pos = end
        return RDeriv(_letter_of(x), order, _letter_of(y), _span(start, self._prev), False, True)

    def _marked(self, i: int, *, script_first: bool) -> tuple[Token, int, int] | None:
        """The letter, the order and the end of ``d^2y`` (``script_first``) or
        ``dx^2`` at the token ``i``."""
        d = self._tok(i)
        if not (d.kind is Kind.LETTER and d.text == "d"):
            return None
        order = 1
        i += 1
        if script_first:
            order, i = self._whole_script(i)
        letter = self._tok(i)
        if not _is_variable_token(letter) or letter.text == "d":
            return None
        i += 1
        if not script_first:
            order, i = self._whole_script(i)
        return letter, order, i

    def _whole_script(self, i: int) -> tuple[int, int]:
        """The number in ``^2`` or ``^{2}`` at the token ``i`` and where it ends;
        1 without one."""
        if not self._tok(i).is_char("^"):
            return 1, i
        braced = self._tok(i + 1).is_char("{")
        n = self._tok(i + 1 + braced)
        if not (n.kind is Kind.NUM and n.text.isdigit() and 1 <= len(n.text) <= 1 + braced):
            return 0, i
        if braced and not self._tok(i + 3).is_char("}"):
            return 0, i
        return int(n.text), i + 2 + 2 * braced

    def _dots(self) -> RPrime:
        """``\\dot{x}``, ``\\ddot{x}``: derivatives with respect to ``t``."""
        cmd = self._advance()
        if self._peek().is_char("{"):
            arg = self._group(self._advance(), self._arg_errors(cmd, ""))
        else:
            arg = self._macro_arg(cmd, "")
        letter = strip(arg)
        if not isinstance(letter, (RLetter, RAtom)) or _single_variable(letter) is None:
            raise ParseError(
                f"Dots stand over one letter, as in `\\{cmd.text}{{x}}`; they are derivatives "
                "with respect to `t`.",
                _span(cmd, arg),
                "parse-derivative-form",
            )
        return RPrime(letter, vocab.DOTS[cmd.text], _span(cmd, arg), dots=True)

    def _leibniz_ahead(self, i: int) -> bool:
        """The ``{`` at ``i`` opens a numerator whose denominator starts with
        ``d`` or ``\\partial`` (``\\frac{dy}{dx}``): no differential inside."""
        close = self._braces.get(i)
        if close is None or not self._tok(close + 1).is_char("{"):
            return False
        first = self._tok(close + 2)
        return (first.kind is Kind.LETTER and first.text == "d") or first.is_cmd("partial")

    def _operand(self, op_span: Span, key: str, message: str) -> Raw:
        """The operand of an operator such as ``\\frac{d}{dx}`` or
        ``\\lim_{x\\to 0}``: the following product of factors, with the
        divisions in it (``\\lim_{x\\to 0}\\sin x/x``); ``\\cdot``, ``+``,
        ``-``, ``=`` and ``,`` end it."""
        t = self._peek()
        if t.is_char("-"):
            minus = self._advance()
            inner = self._quotient()
            return RNeg(inner, _span(minus, inner))
        if self._starts_operand(self._pos):
            return self._quotient()
        if self._ends_operand(t):
            raise ParseError(message, op_span, key)
        raise self._reject(t)

    def _quotient(self) -> Raw:
        """A product of factors and the ``/`` or ``\\div`` divisions after it."""
        first = self._expr(BP_MUL)
        if not (self._peek().is_char("/") or self._peek().is_cmd("div")):
            return first
        factors: list[Raw] = list(first.factors) if isinstance(first, RProduct) else [first]
        ops: list[str] = list(first.ops) if isinstance(first, RProduct) else []
        while self._peek().is_char("/") or self._peek().is_cmd("div"):
            op = self._advance().text
            _extend(factors, ops, _OP_NAMES.get(op, op), self._expr(BP_MUL))
        return _freeze_product(factors, ops)

    def _derivative(
        self, steps: tuple[tuple[_Var, int], ...], op_span: Span, *, partial: bool
    ) -> Raw:
        """The operand of ``\\frac{d}{dx}`` / ``\\frac{\\partial}{\\partial x}``:
        the following product of factors (``\\frac{d}{dx}x^2``,
        ``\\frac{d}{dx}(3x^2+5x-7)``, ``\\frac{d}{dx}x\\sin x``)."""
        operand = self._operand(
            op_span,
            "parse-derivative-missing-operand",
            f"`{self._show(op_span)}` needs something to differentiate after it, "
            "for example `\\frac{d}{dx}x^2`.",
        )
        return _nest(steps, operand, (op_span[0], operand.span[1]), partial, in_numerator=False)

    def _partial(self) -> Raw:
        """``\\partial_x f`` / ``\\partial_x^2 f``; a bare ``\\partial`` is a marker
        for a Leibniz fraction (``\\frac{\\partial}{\\partial x}``)."""
        cmd = self._advance()
        if not self._peek().is_char("_"):
            return RAtom("partial", cmd.span)
        sub = self._script_group(self._advance())
        var = strip(sub)
        if not (isinstance(var, RLetter) or (isinstance(var, RAtom) and var.name in vocab.GREEK)):
            raise ParseError(
                "`\\partial_x` takes one variable, as in `\\partial_x(x^2y)`.",
                sub.span,
                "parse-partial-form",
            )
        order, end = 1, sub.span[1]
        if self._peek().is_char("^"):
            exp = self._script_group(self._advance())
            order, end = _whole(exp), exp.span[1]
            if order < 1:
                raise ParseError(
                    "The order of a derivative must be a positive whole number, as in "
                    "`\\partial_x^2`.",
                    (cmd.start, end),
                    "parse-derivative-order",
                )
        return self._derivative(((var, order),), (cmd.start, end), partial=True)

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
                if not is_sup and fn.text not in vocab.SUBSCRIPTED:
                    raise ParseError(
                        f"`{self._show(fn)}` does not take a subscript; only `\\log_b` and "
                        "`\\operatorname{Li}_s` do.",
                        t.span,
                        "parse-unsupported-subscript",
                    )
                if (sup if is_sup else sub) is not None:
                    raise self._double_script(t)
                script = self._script_group(self._advance())
                if is_sup:
                    sup = script
                else:
                    sub = script
            else:
                break
        t = self._peek()
        if t.is_char("(["):
            arg: Raw = self._group(self._advance(), tuples=t.text == "(")
            parenthesized = True
        else:
            arg = self._fn_argument(fn)
            parenthesized = False
        return RCall(fn.text, fn.span, sub, sup, arg, parenthesized, _span(fn, arg))

    def _fn_argument(self, fn: Token) -> Raw:
        """An unbracketed function argument: the following product of factors,
        ended by ``+ - = \\cdot /``, a closing bracket, a new function name or
        a spacing command such as ``\\,``."""
        t = self._peek()
        if t.is_char("-"):
            minus = self._advance()
            inner = self._expr(BP_MUL, fn_arg=True)
            return RNeg(inner, _span(minus, inner))
        if self._starts_operand(self._pos):
            return self._expr(BP_MUL, fn_arg=True)
        if self._ends_operand(t):
            name = self._show(fn)
            raise ParseError(
                f"`{name}` needs an argument, for example `{name} x`.",
                fn.span,
                "parse-missing-argument",
            )
        raise self._reject(t)

    # -- integrals and limits --------------------------------------------
    def _integral(self) -> Raw:
        """``\\int f\\,dx``, ``\\int_a^b f\\,dx``, ``\\int \\frac{dx}{x}``,
        ``\\int dx``, ``\\iint f\\,dx\\,dy`` (see the module docstring)."""
        cmd = self._advance()
        count = vocab.INTEGRALS[cmd.text]
        lower: Raw | None = None
        upper: Raw | None = None
        head_end = cmd.end
        while self._peek().is_char("^_"):
            op = self._advance()
            script = self._script_group(op)
            head_end = script.span[1]
            if count > 1:
                raise ParseError(
                    "Region integrals need the region. Write the iterated integral, for "
                    "example `\\int_0^1\\int_0^x xy\\,dy\\,dx`.",
                    (cmd.start, head_end),
                    "parse-region-integral",
                )
            if (upper if op.text == "^" else lower) is not None:
                raise self._double_script(op)
            if op.text == "^":
                upper = script
            else:
                lower = script
        head = (cmd.start, head_end)
        if (lower is None) != (upper is None):
            raise ParseError(
                "A definite integral needs both bounds, as in `\\int_{0}^{1} x\\,dx`.",
                head,
                "parse-integral-bounds",
            )
        level = self._levels[-1]
        level.integrals += count
        body: Raw | None = None
        if not self._at_differential():
            if not self._starts_operand(self._pos) and not self._peek().is_char("-"):
                raise ParseError(
                    "This integral is empty; write what to integrate, for example "
                    "`\\int x^2\\,dx`.",
                    head,
                    "parse-integral-empty",
                )
            body = self._expr(BP_REL)
        differentials: list[_Differential] = []
        for _ in range(count):
            if self._pending is not None:
                differentials.append(self._pending)
                self._pending = None
            elif self._at_differential():
                differentials.append(self._differential())
            else:
                raise self._missing_differential(cmd, head, body, count)
            level.integrals -= 1
        if body is None:  # \int dx, \int dx\, f(x)
            if count == 1 and self._starts_operand(self._pos) and not self._at_differential():
                body = self._expr(BP_MUL)
            else:
                body = RNum("1", differentials[0][1])
        node = body
        for var, where in differentials:
            end = max(where[1], body.span[1])
            node = RIntegral(node, var, lower, upper, where, (cmd.start, end))
        return node

    def _missing_differential(
        self, cmd: Token, head: Span, body: Raw | None, count: int
    ) -> ParseError:
        end = self._prev.end if self._prev is not None else head[1]
        if count > 1 or isinstance(body, RIntegral):
            return ParseError(
                "Each integral sign needs its own differential, innermost first, as in "
                "`\\int\\int f\\,dy\\,dx`.",
                (cmd.start, end),
                "parse-integral-missing-differential",
            )
        var = _guess_variable(body)
        written = self._src[cmd.start : end]
        return ParseError(
            f"This integral has no differential. Did you mean `{written}\\,d{var}`?",
            (cmd.start, end),
            "parse-integral-missing-differential",
        )

    def _is_differential(self, i: int) -> bool:
        """The ``d`` at ``i`` closes an open integral (the last-differential rule)."""
        open_here = self._levels[-1].integrals
        run = self._runs[i]
        return open_here > 0 and 0 < run <= open_here

    def _at_differential(self) -> bool:
        return self._is_differential(self._pos)

    def _differential(self) -> _Differential:
        d = self._advance()
        var, end = self._variable()
        return var, (d.start, end)

    def _variable(self) -> tuple[_Var, int]:
        """The variable at the current position (``x`` or ``{x}``, see
        :func:`_variable_size`) and where it ends."""
        braced = self._peek().is_char("{")
        if braced:
            self._advance()
        v = self._advance()
        end = self._advance().end if braced else v.end
        var: _Var = (
            RLetter(v.text, v.span, v.function) if v.kind is Kind.LETTER else RAtom(v.text, v.span)
        )
        return var, end

    def _limit(self) -> RLimit:
        """``\\lim_{x\\to a} f``, ``\\lim_{x\\to 0^+} f``, ``\\lim_{x\\to\\infty} f``."""
        cmd = self._advance()
        if not self._peek().is_char("_"):
            raise ParseError(
                "Which variable and point? For example `\\lim_{x\\to 0}`.",
                cmd.span,
                "parse-limit-missing-subscript",
            )
        self._advance()
        open_tok = self._peek()
        if not open_tok.is_char("{"):
            raise ParseError(
                "Write the variable and the point of a limit in braces, as in `\\lim_{x\\to 0}`.",
                _span(cmd, open_tok),
                "parse-limit-subscript",
            )
        open_index = self._pos
        self._advance()
        self._push("{", _Level(limit_point=True))
        v = self._peek()
        if v.is_char("("):
            close = self._braces.get(open_index, open_index)
            raise ParseError(
                "Limits in several variables, such as `(x,y)\\to(0,0)`, come in a later "
                "version (Phase 6).",
                (open_tok.start, self._tok(close).end),
                "parse-unsupported",
            )
        if not _variable_size(self._toks, self._pos):
            raise ParseError(
                "A limit needs a variable before `\\to`, as in `\\lim_{x\\to 0}`.",
                open_tok.span if v.kind is Kind.EOF else v.span,
                "parse-limit-subscript",
            )
        var, var_end = self._variable()
        arrow = self._peek()
        if not arrow.is_cmd("to"):
            raise ParseError(
                "Write a limit as `\\lim_{x\\to 0}`: the variable, `\\to` and the point.",
                (v.start, var_end),
                "parse-limit-subscript",
            )
        self._advance()
        if self._peek().is_char("+"):  # x \to +\infty
            self._advance()
        if self._peek().is_char("}") or self._peek().kind is Kind.EOF:
            raise ParseError(
                "The limit needs a point after `\\to`, as in `\\lim_{x\\to 0}`.",
                arrow.span,
                "parse-limit-subscript",
            )
        point = self._expr(0)
        side = self._side()
        t = self._peek()
        if t.is_char(","):
            raise ParseError(
                "Limits in several variables come in a later version (Phase 6).",
                t.span,
                "parse-unsupported",
            )
        if not t.is_char("}"):
            if t.kind is Kind.EOF:
                raise ParseError(
                    "The subscript group `{` of `\\lim` is never closed.",
                    open_tok.span,
                    "parse-unclosed-argument",
                )
            raise self._bad_close(open_tok, "}", t)
        self._advance()
        self._pop()
        op_span = _span(cmd, t)
        body = self._operand(
            op_span,
            "parse-limit-missing-operand",
            f"`{self._show(op_span)}` needs an expression after it, for example "
            "`\\lim_{x\\to 0}\\frac{\\sin x}{x}`.",
        )
        return RLimit(var, point, side, body, _span(cmd, body))

    # -- sums, products, factorials (ADR-0019 §3) -----------------------
    def _big_operator(self) -> RBig:
        """``\\sum_{k=1}^{n} k^2``, ``\\prod_{k=1}^{n} \\frac{k+1}{k}``,
        ``\\sum_{n \\ge 1} \\frac{1}{n^2}``: the index with its bounds, then
        the product after it, ``\\cdot`` and ``/`` included."""
        cmd = self._advance()
        name = self._show(cmd)
        lower: Raw | None = None
        upper: Raw | None = None
        head = cmd.span
        while self._peek().is_char("^_"):
            op = self._advance()
            if (upper if op.text == "^" else lower) is not None:
                raise self._double_script(op)
            t = self._peek()
            if t.kind is Kind.NUM and len(t.text) > 1:  # ^10 is ^{1} 0 in LaTeX
                raise ParseError(
                    f"Put a bound longer than one character in braces, as in "
                    f"`{op.text}{{{t.text}}}`.",
                    _span(op, t),
                    "parse-script-needs-braces",
                )
            script = self._script_group(op)
            head = (cmd.start, script.span[1])
            if op.text == "^":
                upper = script
            else:
                lower = script
        example = f"`{name}_{{k=1}}^{{n}}`"
        if lower is None:
            raise ParseError(
                f"`{name}` needs its index and where it starts, as in {example}.",
                head,
                "parse-sum-subscript",
            )
        var, start, end = self._index(lower, name, example)
        if end is not None and upper is not None:
            raise ParseError(
                f"This `{name}` has two upper bounds; write it as {example}.",
                head,
                "parse-sum-bounds",
            )
        relation = strip(lower)
        assert isinstance(relation, RRel)
        if upper is None and end is None and relation.rel == "=":
            raise ParseError(
                f"`{name}` needs an upper bound, as in {example} or `{name}_{{n=1}}^{{\\infty}}`.",
                head,
                "parse-sum-bounds",
            )
        t = self._peek()
        if not self._starts_operand(self._pos) and not t.is_char("-"):
            if self._ends_operand(t):
                raise ParseError(
                    f"`{self._show(head)}` needs an expression after it, for example "
                    f"{example[:-1]} k^2`.",
                    head,
                    "parse-sum-missing-operand",
                )
            raise self._reject(t)
        body = self._expr(BP_ADD)
        return RBig(cmd.text, var, start, end or upper, body, head, (cmd.start, body.span[1]))

    def _index(self, sub: Raw, name: str, example: str) -> tuple[_Var, Raw, Raw | None]:
        """The index, its first value and (``1 \\le k \\le n``) its last from
        the subscript of a sum: ``k=1``, ``n \\ge 1`` or ``1 \\le k \\le n``."""
        rel = strip(sub)
        if isinstance(rel, RRel):
            lhs, first = strip(rel.lhs), rel.lhs
            if rel.rel in ("=", ">=") and _is_index(lhs):
                assert isinstance(lhs, (RLetter, RAtom))
                return lhs, rel.rhs, None
            if isinstance(first, RRel) and (first.rel, rel.rel) == ("<=", "<="):
                middle = strip(first.rhs)
                if _is_index(middle):
                    assert isinstance(middle, (RLetter, RAtom))
                    return middle, first.lhs, rel.rhs
        raise ParseError(
            f"Write the index of `{name}` with its first value, as in {example}.",
            sub.span,
            "parse-sum-subscript",
        )

    def _factorial(self, base: Raw) -> RFactorial:
        """``n!``: binds before a power (``n!^2`` is ``(n!)^2``)."""
        mark = self._advance()
        if isinstance(base, RFactorial):
            raise ParseError(
                "The double factorial `n!!` is not supported; for the factorial of a "
                "factorial write `(n!)!`.",
                _span(base, mark),
                "parse-unsupported",
            )
        if isinstance(base, RPow):
            written = self._show(base.span)
            exponent = self._show(strip(base.exp).span)
            inner = f"{self._show(base.base.span)}^{{{exponent}!}}"
            raise ParseError(
                f"It is not clear what `!` belongs to in `{written}!`: write "
                f"`{inner}` or `({written})!`.",
                _span(base, mark),
                "parse-factorial-scope",
            )
        if isinstance(base, RCall):  # \sin(n)!
            written = self._show(base.span)
            raise ParseError(
                f"It is not clear what `!` belongs to in `{written}!`: put its argument or "
                f"the whole function in brackets, as in `({written})!`.",
                _span(base, mark),
                "parse-factorial-scope",
            )
        return RFactorial(base, _span(base, mark))

    def _binom(self) -> RBinom:
        """``\\binom{n}{k}`` (one-token arguments as in ``\\binom n k``)."""
        cmd = self._advance()
        parts: list[Raw] = []
        for ordinal in ("first", "second"):
            if self._peek().is_char("{"):
                parts.append(self._group(self._advance(), self._arg_errors(cmd, ordinal)))
            else:
                parts.append(self._macro_arg(cmd, ordinal))
        return RBinom(parts[0], parts[1], _span(cmd, parts[1]))

    def _side(self) -> str | None:
        """A one-sided limit marker after the point: ``^+``, ``^{-}``, ``+``."""
        t = self._peek()
        if t.is_char("^"):
            self._advance()
            if self._peek().is_char("{"):
                self._advance()
                sign = self._advance()
                self._advance()  # "}", checked by _is_side_marker
            else:
                sign = self._advance()
            return sign.text
        if t.is_char("+-"):
            return self._advance().text
        return None

    def _is_side_marker(self, i: int) -> bool:
        """At a limit point, ``^+}`` / ``^{+}}`` (and ``-``) mark the side;
        in ``x=0^+`` the same before a comma or the end."""
        level = self._levels[-1]
        if not (level.limit_point or level.list_point):
            return False
        nxt = self._tok(i + 1)
        if nxt.is_char("+-"):
            last = self._tok(i + 2)
        elif nxt.is_char("{") and self._tok(i + 2).is_char("+-") and self._tok(i + 3).is_char("}"):
            last = self._tok(i + 4)
        else:
            return False
        if level.limit_point:
            return last.is_char("}")
        return last.is_char(",") or last.kind is Kind.EOF

    # -- operators (led) -------------------------------------------------
    def _lbp(self, t: Token, *, fn_arg: bool) -> int:
        """Left binding power of ``t`` (the next token) as an operator; 0 ends
        the expression."""
        if self._pending is not None and self._pending_level == len(self._levels):
            return 0  # an integral was closed: end its integrand
        k = t.kind
        if k is Kind.EOF:
            return 0
        lbp = BP_JUXT
        if self._delims and self._delims[-1] == PIECE and _ends_piece(t):
            return 0
        if k is Kind.TEXT:
            if not self._delims and _links(t):
                return 0
            raise self._misplaced_phrase(t)
        if k is Kind.LETTER:
            if self._is_differential(self._pos) or (fn_arg and self._pos in self._forms):
                return 0
        elif k is Kind.FN:
            if fn_arg:
                return 0
        elif k is Kind.CHAR:
            c = t.text
            if c == "^":
                return 0 if self._is_side_marker(self._pos) else BP_POW
            if c in "_'!":
                return BP_POW
            if c in "+-":
                limit_side = self._levels[-1].limit_point and self._tok(self._pos + 1).is_char("}")
                return 0 if limit_side else BP_ADD
            if c in "=<>":
                return BP_REL
            if c in ")]},":
                return 0
            if c == "/":
                return BP_MUL
            if c == "*" and self._convolves:
                return 0 if fn_arg else BP_STAR
            if c == ";" and self._delims and self._delims[-1] == "(":
                return 0  # \\Pi(n; \\varphi \\mid m): an argument separator
            if c == "|":
                lbp = self._bar_lbp()
                if lbp != BP_JUXT:
                    return lbp
            elif c not in "([{":
                raise self._reject(t)
        elif k is Kind.CMD:
            if t.text == "ast" and self._convolves:
                return 0 if fn_arg else BP_STAR
            if t.text in vocab.MULTIPLY:
                return BP_MUL
            if t.text in vocab.RELATIONS or t.text == "in":
                return BP_REL
            if t.text == "rvert":
                closes = self._delims and self._delims[-1] in ("lvert", "ldot")
                return BP_EVAL if not closes and self._tok(self._pos + 1).is_char("_") else 0
            if t.text == "rdot":
                return 0
            if t.text == "mid" and self._delims and self._delims[-1] == "(":
                return 0  # F(\\varphi \\mid m)
            if t.text not in vocab.ATOMS and t.text not in vocab.FACTOR_COMMANDS:
                raise self._reject(t)
        if fn_arg and t.space:
            return 0  # \sin x\, e^x: a space ends the argument
        return lbp

    def _bar_lbp(self) -> int:
        """A plain ``|`` where an operator could stand: ``|_{x=a}`` is an
        evaluation bar; with a plain bar open it closes (or, if an operand
        follows, could open a nested bar: recorded as ambiguous); otherwise it
        opens a new bar (juxtaposition)."""
        i = self._pos
        if self._tok(i + 1).is_char("_"):
            return BP_EVAL
        if self._delims and self._delims[-1] == "|":
            if self._starts_operand(i + 1) or self._tok(i + 1).is_char("-"):
                if i == self._flip_bar:
                    return BP_JUXT
                if i not in self.ambiguous_bars:
                    self.ambiguous_bars.append(i)
            return 0
        return BP_JUXT

    def _phrase(self) -> RText:
        """``\\text{about } y = -1``: a phrase the parser reads and the
        relation after it, up to the next comma (ADR-0018 §2)."""
        t = self._advance()
        phrase = vocab.PHRASES.get(" ".join(t.text.split()).lower())
        if phrase is None:
            raise self._unsupported_text(t)
        if self._depth > 1 or self._delims:
            raise self._misplaced_phrase(t)
        if self._ends_operand(self._peek()):
            raise ParseError(
                f"Something is missing after `{self._show(t)}`: write a line such as "
                "`\\text{about } y = -1`.",
                t.span,
                "parse-missing-operand",
            )
        body = self._expr(0)
        return RText(phrase, body, _span(t, body))

    def _unsupported_text(self, t: Token) -> ParseError:
        return ParseError(
            f"`{self._show(t)}` is not supported: the only words the input reads are "
            "`\\text{about }` before an axis, as in `y=x^2,\\ y=x,\\ \\text{about } y=-1`, and "
            "`\\text{ for }`, `\\text{ where }`, `\\text{ with }` and such before a condition.",
            t.span,
            "parse-unsupported-text",
        )

    def _misplaced_phrase(self, t: Token) -> ParseError:
        if " ".join(t.text.split()).lower() not in vocab.PHRASES:
            return self._unsupported_text(t)
        return ParseError(
            f"`{self._show(t)}` starts an item of a list: write it after a comma, as in "
            "`y=x^2,\\ y=x,\\ \\text{about } y=-1`.",
            t.span,
            "parse-misplaced-text",
        )

    def _relate(self, left: Raw) -> RRel:
        """``left`` followed by a relation sign and its right side; a second
        inequality in the same direction makes a chain (``-1 < x \\le 2``)."""
        op = self._advance()
        if op.is_cmd("in"):
            return self._member(left, op)
        rel = vocab.RELATIONS[op.text]
        span = op.span
        after = self._peek()
        if op.is_char("<>") and after.is_char("=") and after.start == op.end:
            self._advance()  # <= and >= typed as two characters
            rel, span = rel + "=", (op.start, after.end)
        if isinstance(left, RRel):
            _check_chain(left, rel, span)
        level = self._levels[-1]
        level.list_point = rel == "=" and not self._delims and not isinstance(left, RRel)
        right = self._expr(BP_REL)
        side = None
        if level.list_point and self._is_side_marker(self._pos):
            side = self._side()
        level.list_point = False
        assert self._prev is not None
        end = right if side is None else self._prev
        return RRel(left, right, span, _span(left, end), rel, side)

    def _prime(self, base: Raw) -> RPrime:
        """``base'``, ``base''``: all the primes that follow."""
        last = self._advance()
        order = 1
        while self._peek().is_char("'"):
            last = self._advance()
            order += 1
        if isinstance(base, RPow):
            raise ParseError(
                "A prime after a power is ambiguous: write `(x^{2})'` for the derivative "
                "of the power or `(y')^{2}` for the power of the derivative.",
                _span(base, last),
                "parse-prime-after-power",
            )
        if isinstance(base, RPrime):  # pragma: no cover - primes are read together
            return RPrime(base.base, base.order + order, _span(base, last))
        return RPrime(base, order, _span(base, last))

    def _script(self, base: Raw) -> RPow | RLetter | RIndexed:
        op = self._advance()
        if op.text == "_":
            indexed = self._indexed(base, op)
            if indexed is not None:
                return indexed
            raise self._bad_subscript(op)
        if isinstance(base, RPow):
            raise self._double_script(op)
        exp = self._script_group(op)
        return RPow(base, exp, _span(base, exp))

    @staticmethod
    def _bad_subscript(op: Token) -> ParseError:
        return ParseError(
            "A subscript stands after one letter: a number (`x_0`, `x_{12}`) or the index of a "
            "sequence (`a_n`, `a_{n+1}`); `\\log_b` also takes a subscript.",
            op.span,
            "parse-unsupported-subscript",
        )

    def _indexed(self, base: Raw, op: Token) -> RLetter | RIndexed | None:
        """``x_0``, ``\\omega_0``, ``x_{12}``: a letter with a whole-number index (just after
        the ``_`` in ``op``), one letter named ``x_0`` (ADR-0017 §9: the
        start of an iteration); ``a_n``, ``a_{n+1}``: an element of a sequence
        (ADR-0019 §3); ``None`` for another subscript."""
        if not isinstance(base, (RLetter, RAtom)) or "_" in base.name:
            return None
        greek = isinstance(base, RAtom)
        if greek and base.name not in vocab.GREEK:  # \pi_0
            return None
        name = f"\\{base.name}" if greek else base.name
        t = self._peek()
        if t.kind is Kind.NUM and t.text.isdigit() and t.start == op.end:
            if len(t.text) > 1:  # x_12 is x_{1} 2 in LaTeX
                raise ParseError(
                    f"Put an index longer than one digit in braces: `{name}_{{{t.text}}}`.",
                    _span(op, t),
                    "parse-script-needs-braces",
                )
            self._advance()
            return RLetter(f"{base.name}_{t.text}", (base.span[0], t.end))
        number, close = self._tok(self._pos + 1), self._tok(self._pos + 2)
        braced = t.is_char("{") and close.is_char("}")
        if braced and number.kind is Kind.NUM and number.text.isdigit():
            self._pos += 3
            return RLetter(f"{base.name}_{number.text}", (base.span[0], close.end))
        if greek:  # a sequence has a Latin name
            return None
        index = strip(self._script_group(op))
        if isinstance(index, (RTuple, RRel)):  # a_{i,j}
            raise self._bad_subscript(op)
        return RIndexed(base.name, index, _span(base, self._prev or op))

    def _script_group(self, op: Token) -> Raw:
        """The argument of ``^`` or ``_`` (just consumed as ``op``): a ``{group}``
        or one token."""
        if self._peek().is_char("{"):  # inline: keeps the stack shallow
            return self._group(self._advance(), self._script_errors(op))
        return self._script_arg(op)

    def _script_errors(self, op: Token) -> tuple[_Error, _Error]:
        """Messages for an empty / unclosed ``{group}`` after ``^`` or ``_``."""
        what = "exponent" if op.text == "^" else "subscript"
        return (
            ("parse-empty-argument", f"The {what} `{{}}` is empty."),
            ("parse-unclosed-argument", f"The {what} group `{{` is never closed."),
        )

    def _script_arg(self, op: Token) -> Raw:
        """A one-token argument of ``^`` or ``_`` (just consumed as ``op``)."""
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

    def _misplaced_comma(self, comma: Token, open_tok: Token) -> ParseError:
        if open_tok.is_char("["):
            return ParseError(
                "Intervals such as `[1, 2]` come in a later version (Phase 4).",
                comma.span,
                "parse-unsupported",
            )
        return ParseError(
            "A comma can only separate the items of a list, as in `x^2,\\ x=1`, or of a "
            "point, as in `(1, 2)`.",
            comma.span,
            "parse-misplaced-comma",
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
            if t.text == "to":
                return ParseError(
                    f"`{shown}` is only used in limits, as in `\\lim_{{x\\to 0}}`.",
                    t.span,
                    "parse-misplaced-arrow",
                )
            if t.text in ("begin", "end") and t is self._peek():
                env = self._environment(self._pos)
                if env is not None:
                    name, end = env
                    hint = vocab.ENVIRONMENTS.get(name, vocab.UNSUPPORTED[t.text])
                    return ParseError(
                        f"`{self._show((t.start, end))}` is not supported yet. {hint}",
                        (t.start, end),
                        "parse-unsupported",
                    )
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

    def _environment(self, i: int) -> tuple[str, int] | None:
        """``\\begin{name}`` at ``i``: the name and the end offset of ``}``."""
        if not self._tok(i + 1).is_char("{"):
            return None
        j = i + 2
        while self._tok(j).kind is Kind.LETTER:
            j += 1
        if j == i + 2 or not self._tok(j).is_char("}"):
            return None
        name = "".join(self._tok(k).text for k in range(i + 2, j))
        return name, self._tok(j).end


def _words(t: Token) -> str:
    """The words of ``\\text{…}``, without spaces and punctuation around them."""
    return " ".join(t.text.split()).lower().strip(" ,.:;")


def _links(t: Token) -> bool:
    """Words that begin the next item of a list."""
    words = _words(t)
    return words in vocab.LINK_WORDS or words in vocab.PERIOD_WORDS


def _range_apart(tree: Raw) -> list[Raw]:
    """``f(x) = x \\quad (-\\pi < x < \\pi)``: the function and its range"""
    side = tree.rhs if isinstance(tree, RRel) and tree.rel == "=" else tree
    if not isinstance(side, RProduct) or side.ops[-1] != "juxt":
        return [tree]
    *front, last = side.factors
    if not (isinstance(last, RGroup) and isinstance(last.inner, RRel)) or last.inner.rel == "=":
        return [tree]
    body = _freeze_product(front, list(side.ops[:-1]))
    if isinstance(tree, RRel):
        body = replace(tree, rhs=body, span=(tree.span[0], body.span[1]))
    return [body, last.inner]


def _is_infinite(raw: Raw) -> bool:
    """``\\infty``, ``-\\infty``"""
    inner = raw.arg if isinstance(raw, RNeg) else raw
    return isinstance(inner, RAtom) and inner.name == "infty"


def _is_argument(f: Raw, group: Raw) -> bool:
    """``(t)`` after ``(f * g)``"""
    return (
        isinstance(f, RGroup)
        and isinstance(strip(f), RConvolution)
        and isinstance(group, RGroup)
        and isinstance(strip(group), RLetter)
    )


def _is_separator(t: Token) -> bool:
    """``;`` or ``\\mid`` (argument separators of the special functions)."""
    return t.is_char(";") or t.is_cmd("mid")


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


def _nest(
    steps: tuple[tuple[_Var, int], ...],
    operand: Raw,
    span: Span,
    partial: bool,
    *,
    in_numerator: bool,
) -> RDeriv:
    """Derivative nodes for ``steps`` (outermost first) around ``operand``:
    ``\\partial^2/\\partial x\\partial y`` is ∂/∂x(∂/∂y ·)."""
    node: Raw = operand
    for var, order in reversed(steps):
        node = RDeriv(var, order, node, span, partial, in_numerator)
    assert isinstance(node, RDeriv)
    return node


def _letter_of(t: Token) -> _Var:
    return RLetter(t.text, t.span, t.function) if t.kind is Kind.LETTER else RAtom(t.text, t.span)


# -- token scans ---------------------------------------------------------------
def _differential_size(tokens: Sequence[Token], i: int) -> int:
    """Tokens taken by ``d`` and a variable (``dx``, ``d{x}``) that carries no
    script or prime, starting at ``i``; 0 if there is no such differential."""
    d = tokens[i]
    if d.kind is not Kind.LETTER or d.text != "d":
        return 0
    size = _variable_size(tokens, i + 1)
    if not size or tokens[i + 1 + size // 2].text == "d" or i + 1 + size >= len(tokens):
        return 0
    return 0 if tokens[i + 1 + size].is_char("^_'") else 1 + size


def _differential_runs(tokens: Sequence[Token]) -> list[int]:
    """For each token, the number of differentials ``d var`` written in a row
    from there (0 if it does not start one)."""
    runs = [0] * len(tokens)
    for i in range(len(tokens) - 1, -1, -1):
        size = _differential_size(tokens, i)
        if size:
            runs[i] = 1 + runs[i + size]
    return runs


def _brace_pairs(tokens: Sequence[Token]) -> dict[int, int]:
    """Index of the matching ``}`` for each ``{``."""
    pairs: dict[int, int] = {}
    stack: list[int] = []
    for i, t in enumerate(tokens):
        if t.is_char("{"):
            stack.append(i)
        elif t.is_char("}") and stack:
            pairs[stack.pop()] = i
    return pairs


def _guess_variable(body: Raw | None) -> str:
    """The variable to suggest for ``\\int body``: ``x``, else ``t``, else the
    only letter, else ``x``."""
    names: list[str] = []
    stack: list[Raw] = [body] if body is not None else []
    while stack:
        raw = stack.pop()
        name = _single_variable(raw)
        if name is not None:
            if name not in names:
                names.append(name)
        else:
            stack.extend(children(raw))
    if "x" in names or not names:
        return "x"
    if "t" in names:
        return "t"
    if len(names) == 1:
        return names[0] if len(names[0]) == 1 else f"\\{names[0]}"
    return "x"


# -- derivative operators ----------------------------------------------------
@dataclass(frozen=True, slots=True)
class Leibniz:
    """A fraction read as a derivative: ``steps`` are ``(variable, order)``
    outermost first; ``operand`` is the numerator's expression, or None for an
    operator applied to what follows (``\\frac{d}{dx}``)."""

    partial: bool
    steps: tuple[tuple[_Var, int], ...]
    operand: Raw | None


def _marker(raw: Raw) -> bool | None:
    """``d`` → False, ``\\partial`` → True, anything else None."""
    raw = strip(raw)
    if isinstance(raw, RLetter) and raw.name == "d":
        return False
    if isinstance(raw, RAtom) and raw.name == "partial":
        return True
    return None


def _marker_order(raw: Raw) -> tuple[bool, int] | None:
    """``d`` → (False, 1), ``\\partial^k`` → (True, k) (k 0 if not a whole
    number), else None."""
    raw = strip(raw)
    kind = _marker(raw)
    if kind is not None:
        return kind, 1
    if isinstance(raw, RPow):
        kind = _marker(raw.base)
        if kind is not None:
            return kind, _whole(raw.exp)
    return None


def _whole(raw: Raw) -> int:
    raw = strip(raw)
    return int(raw.text) if isinstance(raw, RNum) and "." not in raw.text else 0


def _numerator(raw: Raw) -> tuple[bool, int, Raw | None] | None:
    """``d``, ``d^2``, ``\\partial`` (operators) or ``d y``, ``d^2 y``,
    ``\\partial (x^2y)`` (with an operand): kind, order and operand."""
    n = strip(raw)
    head = _marker_order(n)
    if head is not None:
        return (*head, None)
    if isinstance(n, RProduct) and n.ops[0] == "juxt":
        head = _marker_order(n.factors[0])
        if head is not None:
            rest = n.factors[1:]
            operand = (
                rest[0] if len(rest) == 1 else RProduct(rest, n.ops[1:], _span(rest[0], rest[-1]))
            )
            return (*head, operand)
    return None


def _denominator(raw: Raw) -> tuple[bool, list[tuple[_Var, int]]] | None:
    """``dx``, ``dx^2``, ``\\partial x\\partial y``, ``\\partial x^2\\partial y``:
    kind and ``(variable, order)`` in written order; consecutive equal
    variables merge. None if ``raw`` is not of that form."""
    d = strip(raw)
    if not isinstance(d, RProduct) or len(d.factors) % 2 or any(op != "juxt" for op in d.ops):
        return None
    kind: bool | None = None
    steps: list[tuple[_Var, int]] = []
    for i in range(0, len(d.factors), 2):
        mark = _marker(d.factors[i])
        if mark is None or (kind is not None and mark != kind):
            return None
        kind = mark
        var, order = strip(d.factors[i + 1]), 1
        if isinstance(var, RPow):
            order, var = _whole(var.exp), strip(var.base)
        if not isinstance(var, (RLetter, RAtom)):
            return None
        if steps and steps[-1][0].name == var.name:
            steps[-1] = (steps[-1][0], steps[-1][1] + order)
        else:
            steps.append((var, order))
    assert kind is not None
    return kind, steps


def _leads_with_marker(raw: Raw) -> bool:
    """The leftmost factor of a sum or difference is ``d``/``\\partial``."""
    while True:
        raw = strip(raw)
        if isinstance(raw, RSum):
            raw = raw.first
        elif isinstance(raw, RNeg):
            raw = raw.arg
        elif isinstance(raw, RProduct):
            raw = raw.factors[0]
        else:
            return _marker_order(raw) is not None


def _single_variable(raw: Raw) -> str | None:
    """The name if ``raw`` is one letter that could be a function name."""
    raw = strip(raw)
    if isinstance(raw, RLetter) and (raw.function or raw.name not in ("d", "e", "i")):
        return raw.name
    if isinstance(raw, RAtom) and raw.name in vocab.GREEK:
        return raw.name
    return None


_FORM_MESSAGE = (
    "Write a derivative as `\\frac{d}{dx}` or `\\frac{d^2}{dx^2}` followed by the expression."
)


def leibniz(num: Raw, den: Raw, whole: Span) -> Leibniz | None:
    """If ``\\frac{num}{den}`` is a derivative (``\\frac{d}{dx}``,
    ``\\frac{d^2y}{dx^2}``, ``\\frac{\\partial^2}{\\partial x\\partial y}``), its
    reading; None for an ordinary fraction. Raises for derivative-like forms
    that are malformed."""
    top = _numerator(num)
    bottom = _denominator(den)
    if top is None:
        if bottom is not None and _leads_with_marker(num):
            raise ParseError(
                "Put the expression to differentiate in brackets, as in "
                "`\\frac{d}{dx}(x^2+1)` or `\\frac{d(x^2+1)}{dx}`.",
                whole,
                "parse-derivative-form",
            )
        return None
    partial, order, operand = top
    if bottom is None:
        d = strip(den)
        if isinstance(d, RProduct) and _marker(d.factors[0]) is not None:
            raise ParseError(_FORM_MESSAGE, den.span, "parse-derivative-form")
        return None
    low_partial, steps = bottom
    if low_partial != partial or (not partial and len(steps) > 1):
        raise ParseError(_FORM_MESSAGE, den.span, "parse-derivative-form")
    if order < 1 or any(k < 1 for _, k in steps) or order != sum(k for _, k in steps):
        raise ParseError(
            "The order of a derivative must be the same positive whole number above and "
            "below, as in `\\frac{d^2}{dx^2}`.",
            whole,
            "parse-derivative-order",
        )
    for var, _ in steps:
        if isinstance(var, RAtom) and var.name not in vocab.GREEK:
            raise ParseError(
                "A derivative needs a variable below the line, as in `\\frac{d}{dx}`.",
                var.span,
                "parse-derivative-variable",
            )
    if partial and operand is not None:
        name = _single_variable(operand)
        if name is not None and all(var.name != name for var, _ in steps):
            raise ParseError(
                "Partial derivatives of a function given only by its name, such as "
                "`\\frac{\\partial f}{\\partial x}`, come in a later version (Phase 6). "
                "Write the function out, as in `\\frac{\\partial}{\\partial x}(x^2y)`.",
                whole,
                "parse-leibniz-unsupported",
            )
    return Leibniz(partial, tuple(steps), operand)
