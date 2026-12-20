"""Our own grammar for the 1-D output of the engines (docs/13 §3.2, ADR-0012).

Engine output is **never** handed to ``sympify``/``eval``: it can echo
symbol names, and an engine can print anything. It is read in two stages:

1. :func:`parse` — a small tokenizer and Pratt parser for the linear syntax
   the three engines share (``+ - * / ^``, calls ``f(a, b)``, lists
   ``[a, b]``, Maxima's subscripted calls ``li[2](x)``, noun quotes
   ``'integrate(…)`` and postfix ``n!``), producing a neutral syntax tree
   (:class:`Node`). Anything outside that grammar is a :class:`ReadError`
   with reason ``unreadable``.
2. :class:`Reader` — turns the syntax tree into ``incal.ir`` through an
   explicit per-engine **normalization table** (:class:`Dialect`): which
   names are constants, which calls are functions and how they map to IR,
   which names mean "unevaluated", and which are known but have no IR form
   (``unsupported``). An unknown name is never guessed.

Precedences follow the engines' own parsers (Maxima: ``-x^2 = -(x^2)``,
``-x*y = (-x)*y``, ``a^-b*c = (a^(-b))*c``, ``^`` right-associative,
postfix ``!`` binds tighter than ``^``).
"""

from __future__ import annotations

import re
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field

from incal.ir.build import ONE, E
from incal.ir.nodes import (
    ARITIES,
    Add,
    Apply,
    Expr,
    Frac,
    Int,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.oracle.engine import NoAnswerReason

MAX_TEXT = 200_000
"""Longer answers are not read (they are useless to a student anyway)."""
MAX_DEPTH = 400
"""Nesting limit of the parser (guards Python's recursion limit)."""


class ReadError(Exception):
    """The output cannot be turned into IR; ``reason`` is a
    :data:`~incal.oracle.engine.NoAnswerReason`."""

    def __init__(self, reason: NoAnswerReason, detail: str) -> None:
        super().__init__(detail)
        self.reason: NoAnswerReason = reason
        self.detail = detail


# -- syntax tree ------------------------------------------------------------------
@dataclass(frozen=True, slots=True)
class Node:
    """A node of the neutral syntax tree."""


@dataclass(frozen=True, slots=True)
class Num(Node):
    """A number literal as written: ``12``, ``3.25``, ``1.0e-5``, ``2.0b0``."""

    text: str

    @property
    def is_integer(self) -> bool:
        """True for a plain digit string."""
        return self.text.isdigit()


@dataclass(frozen=True, slots=True)
class Name(Node):
    """An identifier: ``x``, ``%pi``, ``euler_gamma``."""

    name: str


@dataclass(frozen=True, slots=True)
class Str(Node):
    """A string literal (``"failed"``)."""

    text: str


@dataclass(frozen=True, slots=True)
class Call(Node):
    """``fn(args…)``, or Maxima's subscripted ``fn[subscripts…](args…)``."""

    fn: str
    args: tuple[Node, ...]
    subscripts: tuple[Node, ...] = ()


@dataclass(frozen=True, slots=True)
class Index(Node):
    """A subscripted name without a call: ``a[1]``."""

    name: str
    subscripts: tuple[Node, ...]


@dataclass(frozen=True, slots=True)
class Unary(Node):
    """Prefix ``-``, ``+`` or the noun quote ``'``."""

    op: str
    arg: Node


@dataclass(frozen=True, slots=True)
class Postfix(Node):
    """Postfix ``!`` (factorial) or ``!!``."""

    op: str
    arg: Node


@dataclass(frozen=True, slots=True)
class Binary(Node):
    """``left op right`` for ``+ - * / ^``, comparisons and FriCAS's ``::``."""

    op: str
    left: Node
    right: Node


@dataclass(frozen=True, slots=True)
class ListNode(Node):
    """``[a, b, …]``."""

    items: tuple[Node, ...]


# -- tokenizer ----------------------------------------------------------------------
_TOKEN = re.compile(
    r"""
    (?P<ws>\s+)
  | (?P<num>(?:\d+\.?\d*|\.\d+)(?:[eEbB][+-]?\d+)?)
  | (?P<name>[A-Za-z_%][A-Za-z0-9_%]*)
  | (?P<str>"(?:[^"\\]|\\.)*")
  | (?P<op>\*\*|::|<=|>=|!=|!!|[-+*/^()\[\],!'=<>#])
    """,
    re.VERBOSE,
)


@dataclass(frozen=True, slots=True)
class Token:
    """One token: ``kind`` is ``num``, ``name``, ``str``, ``op`` or ``end``."""

    kind: str
    text: str
    pos: int


def tokenize(text: str) -> list[Token]:
    """Split ``text`` into tokens; an unknown character is a ReadError."""
    if len(text) > MAX_TEXT:
        raise ReadError("unreadable", f"the answer is too long ({len(text)} characters)")
    out: list[Token] = []
    pos = 0
    while pos < len(text):
        m = _TOKEN.match(text, pos)
        if m is None:
            raise ReadError("unreadable", f"unexpected character {text[pos]!r} at {pos}")
        kind = m.lastgroup
        assert kind is not None
        if kind != "ws":
            tok = m.group()
            out.append(Token(kind, "^" if tok == "**" else tok, pos))
        pos = m.end()
    out.append(Token("end", "", len(text)))
    return out


# -- Pratt parser -----------------------------------------------------------------------
_INFIX: dict[str, tuple[int, int]] = {
    # op: (left binding power, right binding power)
    "=": (5, 6),
    "#": (5, 6),
    "!=": (5, 6),
    "<": (5, 6),
    ">": (5, 6),
    "<=": (5, 6),
    ">=": (5, 6),
    "+": (10, 11),
    "-": (10, 11),
    "*": (20, 21),
    "/": (20, 21),
    "^": (30, 29),  # right-associative
    "::": (50, 51),
}
_PREFIX_BP = 25
"""Prefix ``-``: tighter than ``*``, looser than ``^``."""
_POSTFIX_BP = 40


class _Parser:
    def __init__(self, text: str) -> None:
        self.tokens = tokenize(text)
        self.i = 0
        self.depth = 0

    @property
    def tok(self) -> Token:
        return self.tokens[self.i]

    def advance(self) -> Token:
        tok = self.tokens[self.i]
        self.i += 1
        return tok

    def expect(self, text: str) -> None:
        if self.tok.text != text or self.tok.kind != "op":
            self.fail(f"expected {text!r}")
        self.advance()

    def fail(self, what: str) -> ReadError:
        tok = self.tok
        found = "the end" if tok.kind == "end" else repr(tok.text)
        raise ReadError("unreadable", f"{what} at {tok.pos}, found {found}")

    def expression(self, rbp: int = 0) -> Node:
        self.depth += 1
        if self.depth > MAX_DEPTH:
            raise ReadError("unreadable", "the answer is nested too deeply")
        left = self.nud(self.advance())
        while True:
            tok = self.tok
            if tok.kind != "op":
                break
            if tok.text in ("!", "!!") and rbp < _POSTFIX_BP:
                self.advance()
                left = Postfix(tok.text, left)
                continue
            bp = _INFIX.get(tok.text)
            if bp is None or bp[0] <= rbp:
                break
            self.advance()
            left = Binary(tok.text, left, self.expression(bp[1]))
        self.depth -= 1
        return left

    def nud(self, tok: Token) -> Node:
        if tok.kind == "num":
            return Num(tok.text)
        if tok.kind == "str":
            return Str(tok.text[1:-1])
        if tok.kind == "name":
            return self.name(tok.text)
        if tok.kind == "op":
            if tok.text in ("-", "+"):
                return Unary(tok.text, self.expression(_PREFIX_BP))
            if tok.text == "'":
                return Unary("'", self.expression(_POSTFIX_BP))
            if tok.text == "(":
                inner = self.expression()
                self.expect(")")
                return inner
            if tok.text == "[":
                return ListNode(self.items("]"))
        self.i -= 1
        raise self.fail("expected an expression")

    def name(self, name: str) -> Node:
        if self.tok.text == "[" and self.tok.kind == "op":
            self.advance()
            subscripts = self.items("]")
            if self.tok.text == "(" and self.tok.kind == "op":
                self.advance()
                return Call(name, self.items(")"), subscripts)
            return Index(name, subscripts)
        if self.tok.text == "(" and self.tok.kind == "op":
            self.advance()
            return Call(name, self.items(")"))
        return Name(name)

    def items(self, close: str) -> tuple[Node, ...]:
        out: list[Node] = []
        if self.tok.text == close and self.tok.kind == "op":
            self.advance()
            return ()
        while True:
            out.append(self.expression())
            if self.tok.text == "," and self.tok.kind == "op":
                self.advance()
                continue
            self.expect(close)
            return tuple(out)


def parse(text: str) -> Node:
    """Parse one expression of engine output (the whole text)."""
    p = _Parser(text.strip())
    if p.tok.kind == "end":
        raise ReadError("unreadable", "empty output")
    node = p.expression()
    if p.tok.kind != "end":
        raise p.fail("unexpected text after the expression")
    return node


# -- syntax tree → IR --------------------------------------------------------------------
Handler = Callable[["Reader", tuple[Node, ...]], Expr]
"""Builds IR from the (unconverted) arguments of a call."""


@dataclass(frozen=True)
class Dialect:
    """The normalization table of one engine.

    * ``constants``: names that are constants (``%pi`` → π);
    * ``calls``: function names and how their arguments become IR;
    * ``subscripted``: Maxima-style ``name[s](args)`` calls;
    * ``unevaluated``: names that mean the engine gave up (``'integrate``,
      ``integral``); a call to one makes the whole answer "unevaluated";
    * ``unsupported``: names the engine uses that have no IR form, with an
      explanation (``%gamma``: Euler's constant);
    * ``real_odd_roots``: ``a^(1/q)`` with odd ``q`` is the real root
      (Maxima's ``domain: real``, FriCAS's algebraic roots) rather than the
      principal complex one (Giac).
    """

    engine: str
    constants: Mapping[str, Expr]
    calls: Mapping[str, Handler]
    subscripted: Mapping[str, Handler] = field(default_factory=dict)
    unevaluated: frozenset[str] = frozenset()
    unsupported: Mapping[str, str] = field(default_factory=dict)
    real_odd_roots: bool = False


class Reader:
    """Reads one engine's output into IR with a :class:`Dialect` and the
    engine names of the problem's symbols."""

    def __init__(self, dialect: Dialect, symbols: Mapping[str, Sym]) -> None:
        self.dialect = dialect
        self.symbols = symbols

    def read(self, text: str) -> Expr:
        """Parse and convert ``text``."""
        return self.convert(parse(text))

    def convert(self, node: Node) -> Expr:
        """Convert a syntax tree (raises :class:`ReadError`)."""
        d = self.dialect
        if isinstance(node, Num):
            if not node.is_integer:
                raise ReadError("unsupported", f"an inexact number {node.text} in the answer")
            return Int(int(node.text))
        if isinstance(node, Name):
            return self.name(node.name)
        if isinstance(node, Call):
            if node.subscripts:
                self.check_name(node.fn)
                handler = d.subscripted.get(node.fn)
                if handler is None:
                    raise ReadError(
                        "unsupported", f"{d.engine} function {node.fn}[…] has no IR form"
                    )
                return handler(self, (*node.subscripts, *node.args))
            self.check_name(node.fn)
            call = d.calls.get(node.fn)
            if call is None:
                raise ReadError("unsupported", f"unknown {d.engine} function {node.fn}")
            return call(self, node.args)
        if isinstance(node, Unary):
            if node.op == "'":
                raise ReadError("unevaluated", f"{d.engine} returned a noun form (unevaluated)")
            arg = self.convert(node.arg)
            return Neg(arg) if node.op == "-" else arg
        if isinstance(node, Binary):
            return self.binary(node)
        if isinstance(node, Postfix):
            raise ReadError("unsupported", "factorials have no IR form yet")
        if isinstance(node, Index):
            self.check_name(node.name)
            raise ReadError("unsupported", f"subscripted name {node.name}[…]")
        if isinstance(node, ListNode):
            raise ReadError("unsupported", f"{d.engine} answered with a list")
        if isinstance(node, Str):
            raise ReadError("unevaluated", f"{d.engine} answered {node.text!r}")
        raise ReadError("unreadable", f"unexpected {type(node).__name__}")  # pragma: no cover

    def check_name(self, name: str) -> None:
        """Raise for names that mean "unevaluated" or have no IR form."""
        d = self.dialect
        if name in d.unevaluated:
            raise ReadError("unevaluated", f"{d.engine} returned {name}(…) unevaluated")
        if name in d.unsupported:
            raise ReadError("unsupported", f"{name}: {d.unsupported[name]}")

    def name(self, name: str) -> Expr:
        """A bare name: a problem symbol or a constant."""
        sym = self.symbols.get(name)
        if sym is not None:
            return sym
        self.check_name(name)
        const = self.dialect.constants.get(name)
        if const is not None:
            return const
        raise ReadError("unsupported", f"unknown name {name!r} in the {self.dialect.engine} answer")

    def binary(self, node: Binary) -> Expr:
        op = node.op
        if op == "^":
            return self.power(self.convert(node.left), node.right)
        if op in ("+", "-"):
            return self.sum(node)
        if op == "*":
            return self.product(node)
        if op == "/":
            return Frac(self.convert(node.left), self.convert(node.right))
        if op == "::":
            raise ReadError("unevaluated", f"{self.dialect.engine} returned a typed expression")
        raise ReadError("unsupported", f"a relation {op!r} in the answer")

    def sum(self, node: Binary) -> Expr:
        """A chain ``a + b - c …`` as one flat ``Add``."""
        chain: list[tuple[str, Node]] = []
        left: Node = node
        while isinstance(left, Binary) and left.op in ("+", "-"):
            chain.append((left.op, left.right))
            left = left.left
        terms = [*_terms(self.convert(left))]
        for op, operand in reversed(chain):
            term = self.convert(operand)
            if op == "-":
                terms.append(Neg(term))
            else:
                terms.extend(_terms(term))
        return Add(tuple(terms))

    def product(self, node: Binary) -> Expr:
        """A chain ``a * b * c`` as one flat ``Mul``; a leading ``(-1)*``
        (FriCAS) becomes a minus sign."""
        operands: list[Node] = []
        left: Node = node
        while isinstance(left, Binary) and left.op == "*":
            operands.append(left.right)
            left = left.left
        operands.append(left)
        factors: list[Expr] = []
        for operand in reversed(operands):
            factors.extend(_factors(self.convert(operand)))
        if factors[0] == Neg(ONE):
            rest = factors[1:]
            return Neg(rest[0] if len(rest) == 1 else Mul(tuple(rest)))
        return Mul(tuple(factors))

    def power(self, base: Expr, exponent: Node) -> Expr:
        """``base ^ exponent``, with rational exponents ``p/q`` as roots
        where that is what the engine means (see :class:`Dialect`)."""
        ratio = _small_ratio(exponent)
        if ratio is not None:
            p, q = ratio
            if q == 2 or (q % 2 == 1 and self.dialect.real_odd_roots):
                root = Root(base, Int(q))
                return root if p == 1 else Pow(root, _signed(p))
        return Pow(base, self.convert(exponent))

    def args(self, nodes: tuple[Node, ...], n: int, fn: str) -> tuple[Expr, ...]:
        """Convert exactly ``n`` arguments of ``fn``."""
        if len(nodes) != n:
            raise ReadError(
                "unsupported",
                f"{self.dialect.engine} {fn} with {len(nodes)} argument(s) has no IR form",
            )
        return tuple(self.convert(a) for a in nodes)

    def integer(self, node: Node) -> int | None:
        """The value of an integer literal (possibly negated), or None."""
        if isinstance(node, Num) and node.is_integer:
            return int(node.text)
        if isinstance(node, Unary) and node.op == "-":
            inner = self.integer(node.arg)
            return None if inner is None else -inner
        return None


def _small_ratio(node: Node) -> tuple[int, int] | None:
    """``p/q`` with integer literals and ``q > 1`` (``-p/q`` and ``(-p)/q``
    too), or None."""
    sign = 1
    while isinstance(node, Unary) and node.op == "-":
        sign, node = -sign, node.arg
    if not (isinstance(node, Binary) and node.op == "/"):
        return None
    num, den = node.left, node.right
    if isinstance(num, Unary) and num.op == "-":
        sign, num = -sign, num.arg
    if not (isinstance(num, Num) and num.is_integer and isinstance(den, Num) and den.is_integer):
        return None
    p, q = int(num.text), int(den.text)
    if q <= 1 or p == 0:
        return None
    return sign * p, q


def _signed(p: int) -> Expr:
    return Int(p) if p >= 0 else Neg(Int(-p))


def _terms(e: Expr) -> tuple[Expr, ...]:
    return e.terms if isinstance(e, Add) else (e,)


def _factors(e: Expr) -> tuple[Expr, ...]:
    return e.factors if isinstance(e, Mul) else (e,)


# -- handlers used by the dialects ----------------------------------------------------------
def unary(fn: str) -> Handler:
    """A one-argument function with the IR name ``fn``."""

    def build(r: Reader, nodes: tuple[Node, ...]) -> Expr:
        (arg,) = r.args(nodes, 1, fn)
        return Apply(fn, (arg,))

    return build


def via(fn: Callable[..., Expr], arity: int, name: str) -> Handler:
    """A function of ``arity`` arguments built by ``fn(*args)``."""

    def build(r: Reader, nodes: tuple[Node, ...]) -> Expr:
        return fn(*r.args(nodes, arity, name))

    return build


def special(fn: str, name: str, arities: tuple[int, ...] | None = None) -> Handler:
    """A special function with the IR name ``fn`` whose arguments come in
    the IR's order (``elliptic_f(φ, m)``, ``ExpIntegralE[n, x]``); the
    argument counts default to the IR's (:data:`~incal.ir.nodes.ARITIES`)."""
    counts = arities if arities is not None else ARITIES[fn]

    def build(r: Reader, nodes: tuple[Node, ...]) -> Expr:
        if len(nodes) not in counts:
            raise ReadError(
                "unsupported",
                f"{r.dialect.engine} {name} with {len(nodes)} argument(s) has no IR form",
            )
        return Apply(fn, tuple(r.convert(a) for a in nodes))

    return build


def gamma_handler(name: str) -> Handler:
    """``Gamma(z)``, and ``Gamma(a, x)``: the upper incomplete gamma
    function ``Γ(a, x) = ∫_x^∞ t^{a−1} e^{−t} dt`` (FriCAS, Giac and
    Mathematica use one name for both)."""

    def build(r: Reader, nodes: tuple[Node, ...]) -> Expr:
        if len(nodes) == 1:
            return Apply("Gamma", (r.convert(nodes[0]),))
        a, x = r.args(nodes, 2, name)
        return Apply("uppergamma", (a, x))

    return build


def hypergeometric_handler(name: str) -> Handler:
    """``name([a, b], [c], z)``: the Gauss function ``₂F₁(a, b; c; z)``
    (Maxima's ``hypergeometric``, FriCAS's ``hypergeometricF``); other
    ``pFq`` have no IR form."""

    def build(r: Reader, nodes: tuple[Node, ...]) -> Expr:
        top, bottom = nodes[:2] if len(nodes) == 3 else (None, None)
        if (
            isinstance(top, ListNode)
            and isinstance(bottom, ListNode)
            and (len(top.items), len(bottom.items)) == (2, 1)
        ):
            a, b, c, z = (r.convert(item) for item in (*top.items, *bottom.items, nodes[2]))
            return Apply("hyp2f1", (a, b, c, z))
        raise ReadError("unsupported", f"{r.dialect.engine} {name}: only 2F1 has an IR form")

    return build


def _exp(r: Reader, nodes: tuple[Node, ...]) -> Expr:
    (u,) = r.args(nodes, 1, "exp")
    return E if u == ONE else Pow(E, u)


def sign_handler(r: Reader, nodes: tuple[Node, ...]) -> Expr:
    """``sign(u) = u/|u|`` wherever ``u ≠ 0`` (as in the SymPy adapter)."""
    (u,) = r.args(nodes, 1, "sign")
    return Frac(u, Apply("abs", (u,)))


def root_handler(name: str) -> Handler:
    """``name(a, n)`` with an integer literal ``n ≥ 2``: the real root
    ``\\sqrt[n]{a}`` (Giac's ``surd``, FriCAS's ``nthRoot``)."""

    def build(r: Reader, nodes: tuple[Node, ...]) -> Expr:
        if len(nodes) != 2:
            raise ReadError("unsupported", f"{name} with {len(nodes)} argument(s)")
        n = r.integer(nodes[1])
        if n is None or n < 2:
            raise ReadError("unsupported", f"{name} with an index that is not an integer ≥ 2")
        return Root(r.convert(nodes[0]), Int(n))

    return build


def reciprocal(fn: str, name: str) -> Handler:
    """``acoth u = artanh(1/u)``, ``asech u = arcosh(1/u)``, ``acsch u =
    arsinh(1/u)``: the principal-value definitions (DLMF 4.37)."""

    def build(r: Reader, nodes: tuple[Node, ...]) -> Expr:
        (u,) = r.args(nodes, 1, name)
        return Apply(fn, (Frac(ONE, u),))

    return build


COMMON_CALLS: dict[str, Handler] = {
    **{f: unary(f) for f in ("sin", "cos", "tan", "cot", "sec", "csc")},
    **{f: unary(f) for f in ("sinh", "cosh", "tanh", "coth", "sech", "csch")},
    "asin": unary("arcsin"),
    "acos": unary("arccos"),
    "atan": unary("arctan"),
    "acot": unary("arccot"),
    "asec": unary("arcsec"),
    "acsc": unary("arccsc"),
    "asinh": unary("arsinh"),
    "acosh": unary("arcosh"),
    "atanh": unary("artanh"),
    "acoth": reciprocal("artanh", "acoth"),
    "asech": reciprocal("arcosh", "asech"),
    "acsch": reciprocal("arsinh", "acsch"),
    "exp": _exp,
    "sqrt": via(lambda u: Root(u, Int(2)), 1, "sqrt"),
    "abs": unary("abs"),
    "erf": unary("erf"),
    "erfc": unary("erfc"),
}
"""Output names that mean the same in Giac, Maxima and FriCAS. ``exp(1)``
is e and ``exp(u)`` is ``e^u`` (as the SymPy adapter writes it), so
answers from every engine are measured alike."""


__all__ = [
    "COMMON_CALLS",
    "Binary",
    "Call",
    "Dialect",
    "Handler",
    "Index",
    "ListNode",
    "Name",
    "Node",
    "Num",
    "Postfix",
    "ReadError",
    "Reader",
    "Str",
    "Token",
    "Unary",
    "gamma_handler",
    "hypergeometric_handler",
    "parse",
    "reciprocal",
    "root_handler",
    "sign_handler",
    "special",
    "tokenize",
    "unary",
    "via",
]
