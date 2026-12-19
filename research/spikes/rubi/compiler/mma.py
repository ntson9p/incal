"""A reader for Mathematica InputForm as used in Rubi's rule files.

Spike code (docs/06 §2.1, "Rubi provider spike", candidate C: our own
compiler). The text is never evaluated by Python: it is tokenized and parsed
by a small Pratt parser into a FullForm-like tree (:class:`Ex`):

* atoms: ``Fraction`` (exact numbers), ``str`` (symbols), :class:`Str`
  (string literals);
* compound: ``Ex(head, args)``, e.g. ``a_.*x_`` is
  ``Times[Optional[Pattern[a, Blank[]]], Pattern[x, Blank[]]]``.

Operators: ``;  =  :=  &  ->  :>  /;  |  ||  &&  !  == != < > <= >= === =!=
+ -  \\[Star]  * /  ^  [[ ]]  f[...]  {...}`` and the pattern tokens
``a_  a_.  a_Head  a__  a___  _``. A newline ends a statement when brackets
are balanced and the statement is complete (as in Mathematica).
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from fractions import Fraction
from typing import Union

Atom = Union[Fraction, str, "Str"]


@dataclass(frozen=True, slots=True)
class Str:
    """A string literal."""

    text: str


class Ex:
    """A compound expression ``head[args…]`` (immutable, hashable)."""

    __slots__ = ("args", "h", "_hash")

    def __init__(self, h: object, args: tuple[object, ...]) -> None:
        self.h = h
        self.args = args
        self._hash = hash((h, args))

    def __hash__(self) -> int:
        return self._hash

    def __eq__(self, other: object) -> bool:
        return (
            self is other
            or isinstance(other, Ex)
            and self._hash == other._hash
            and self.h == other.h
            and self.args == other.args
        )

    def __repr__(self) -> str:
        return fullform(self)


def E(h: object, *args: object) -> Ex:
    return Ex(h, tuple(args))


def fullform(e: object) -> str:
    if isinstance(e, Ex):
        return f"{fullform(e.h)}[{', '.join(fullform(a) for a in e.args)}]"
    if isinstance(e, Fraction):
        return str(e.numerator) if e.denominator == 1 else f"{e.numerator}/{e.denominator}"
    if isinstance(e, Str):
        return repr(e.text)
    return str(e)


class ParseError(ValueError):
    pass


# -- tokens ----------------------------------------------------------------------
_TOKEN = re.compile(
    r"""
    (?P<ws>[ \t\r]+)
  | (?P<nl>\n)
  | (?P<str>"(?:[^"\\]|\\.)*")
  | (?P<num>\d+(?:\.\d*)?)
  | (?P<pat>(?:[A-Za-z$][A-Za-z0-9$]*)?_{1,3}(?:\.(?!\d)|[A-Za-z][A-Za-z0-9]*)?)
  | (?P<name>[A-Za-z$][A-Za-z0-9$`]*)
  | (?P<named>\\\[[A-Za-z]+\])
  | (?P<op>\[\[|:=|:>|->|/;|/\.|//|===|=!=|==|!=|<=|>=|&&|\|\||\^|[-+*/^=<>!&|;,\[\]{}()#@:.?'])
    """,
    re.VERBOSE,
)


@dataclass(frozen=True, slots=True)
class Tok:
    kind: str
    text: str


def strip_comments(text: str) -> str:
    """Remove (nested) ``(* … *)`` comments, keeping newlines."""
    out: list[str] = []
    depth = 0
    i = 0
    n = len(text)
    while i < n:
        if text.startswith("(*", i):
            depth += 1
            i += 2
            continue
        if depth and text.startswith("*)", i):
            depth -= 1
            i += 2
            continue
        if depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def tokenize(text: str) -> list[Tok]:
    toks: list[Tok] = []
    depth = 0
    pos = 0
    while pos < len(text):
        m = _TOKEN.match(text, pos)
        if m is None:
            raise ParseError(f"bad character {text[pos]!r} at {pos}: {text[max(0, pos - 30):pos + 30]!r}")
        pos = m.end()
        kind = m.lastgroup
        assert kind is not None
        t = m.group()
        if kind == "ws":
            continue
        if kind == "nl":
            if depth == 0:
                toks.append(Tok("nl", "\n"))
            continue
        if kind == "named":
            name = t[2:-1]
            if name == "Star":
                toks.append(Tok("op", "Star"))
                continue
            toks.append(Tok("name", name))
            continue
        if kind == "op":
            if t in ("[", "{", "(", "[["):
                depth += 2 if t == "[[" else 1
            elif t in ("]", "}", ")"):
                depth -= 1
        toks.append(Tok(kind, t))
    toks.append(Tok("end", ""))
    return toks


# -- parser -------------------------------------------------------------------------
# binary operators: text -> (precedence, right_assoc, head)
_BINARY: dict[str, tuple[int, bool, str]] = {
    ";": (10, False, "CompoundExpression"),
    "=": (40, True, "Set"),
    ":=": (40, True, "SetDelayed"),
    "/.": (110, False, "ReplaceAll"),
    "->": (120, True, "Rule"),
    ":>": (120, True, "RuleDelayed"),
    "/;": (130, False, "Condition"),
    "|": (160, False, "Alternatives"),
    "||": (205, False, "Or"),
    "&&": (215, False, "And"),
    "==": (290, False, "Equal"),
    "!=": (290, False, "Unequal"),
    "<": (290, False, "Less"),
    ">": (290, False, "Greater"),
    "<=": (290, False, "LessEqual"),
    ">=": (290, False, "GreaterEqual"),
    "===": (290, False, "SameQ"),
    "=!=": (290, False, "UnsameQ"),
    "+": (310, False, "Plus"),
    "-": (310, False, "Subtract"),
    "Star": (390, False, "Star"),
    "*": (400, False, "Times"),
    "/": (400, False, "Divide"),
    "^": (590, True, "Power"),
}
_FLAT = {"Plus", "Times", "And", "Or", "CompoundExpression", "Alternatives"}
_MINUS_PREC = 480
_NOT_PREC = 230


class _Parser:
    def __init__(self, toks: list[Tok]) -> None:
        self.toks = toks
        self.i = 0

    def peek(self) -> Tok:
        return self.toks[self.i]

    def next(self) -> Tok:
        t = self.toks[self.i]
        self.i += 1
        return t

    def skip_nl(self) -> None:
        while self.peek().kind == "nl":
            self.i += 1

    def expect(self, text: str) -> None:
        self.skip_nl()
        t = self.next()
        if t.text != text:
            raise ParseError(f"expected {text!r}, got {t.text!r} near token {self.i}")

    def statements(self) -> list[object]:
        out: list[object] = []
        while True:
            self.skip_nl()
            if self.peek().kind == "end":
                return out
            out.append(self.expr(0))
            t = self.peek()
            if t.kind not in ("nl", "end") and t.text != ";":
                raise ParseError(f"unexpected {t.text!r} after statement")
            if t.text == ";":
                self.i += 1

    def expr(self, min_prec: int) -> object:
        left = self.prefix()
        while True:
            t = self.peek()
            if t.kind == "op" and t.text == "[":
                # call: head[args]
                self.i += 1
                left = Ex(left, tuple(self.args("]")))
                continue
            if t.kind == "op" and t.text == "[[":
                self.i += 1
                idx = self.args("]")
                self.expect("]")
                left = Ex("Part", (left, *idx))
                continue
            if t.kind == "op" and t.text == "!":
                self.i += 1
                left = E("Factorial", left)
                continue
            if t.kind == "op" and t.text == "'":
                self.i += 1
                left = Ex(E("Derivative", Fraction(1)), (left,))
                continue
            if min_prec <= 400 and (
                t.kind in ("name", "num", "pat") or (t.kind == "op" and t.text in ("(", "{"))
            ):
                # juxtaposition: implicit multiplication
                rhs = self.expr(401)
                left = _combine("Times", left, rhs)
                continue
            if t.kind == "op" and t.text == "&" and min_prec <= 90:
                self.i += 1
                left = E("Function", left)
                continue
            if t.kind != "op" or t.text not in _BINARY:
                return left
            prec, right, head = _BINARY[t.text]
            if prec < min_prec or (prec == min_prec and not right):
                return left
            if t.text == ";" and min_prec > 10:
                return left
            self.i += 1
            self.skip_nl()
            if t.text == ";" and (self.peek().kind == "end" or self.peek().text in ("]", ")", "}", ",")):
                left = E("CompoundExpression", left, "Null")
                continue
            rhs = self.expr(prec if right else prec + 1)
            left = _combine(head, left, rhs)

    def prefix(self) -> object:
        self.skip_nl()
        t = self.next()
        if t.kind == "num":
            if "." in t.text:
                return E("Real", Str(t.text))
            return Fraction(int(t.text))
        if t.kind == "str":
            return Str(t.text[1:-1])
        if t.kind == "name":
            return t.text
        if t.kind == "pat":
            return _pattern(t.text)
        if t.kind == "op":
            if t.text == "(":
                e = self.expr(0)
                self.expect(")")
                return e
            if t.text == "{":
                return Ex("List", tuple(self.args("}")))
            if t.text == "-":
                arg = self.expr(_MINUS_PREC)
                if isinstance(arg, Fraction):
                    return -arg
                return E("Times", Fraction(-1), arg)
            if t.text == "+":
                return self.expr(_MINUS_PREC)
            if t.text == "!":
                return E("Not", self.expr(_NOT_PREC))
            if t.text == "#":
                return E("Slot", Fraction(1))
        raise ParseError(f"unexpected token {t.text!r}")

    def args(self, close: str) -> list[object]:
        out: list[object] = []
        self.skip_nl()
        if self.peek().text == close:
            self.i += 1
            return out
        while True:
            out.append(self.expr(0))
            self.skip_nl()
            t = self.next()
            if t.text == close:
                return out
            if t.text != ",":
                raise ParseError(f"expected ',' or {close!r}, got {t.text!r}")


def _combine(head: str, left: object, right: object) -> object:
    if head == "Subtract":
        if isinstance(right, Fraction):
            neg: object = -right
        else:
            neg = E("Times", Fraction(-1), right)
        return _combine("Plus", left, neg)
    if head == "Divide":
        return _combine("Times", left, E("Power", right, Fraction(-1)))
    if head in _FLAT and isinstance(left, Ex) and left.h == head:
        return Ex(head, (*left.args, right))
    return Ex(head, (left, right))


def _pattern(text: str) -> Ex:
    m = re.fullmatch(r"([A-Za-z$][A-Za-z0-9$]*)?(_{1,3})(\.|[A-Za-z][A-Za-z0-9]*)?", text)
    assert m is not None
    name, blanks, tail = m.groups()
    blank_head = {1: "Blank", 2: "BlankSequence", 3: "BlankNullSequence"}[len(blanks)]
    blank = E(blank_head, tail) if tail and tail != "." else E(blank_head)
    p: Ex = E("Pattern", name, blank) if name else blank
    if tail == ".":
        p = E("Optional", p)
    return p


def parse(text: str) -> list[object]:
    """The statements of a Mathematica source text."""
    return _Parser(tokenize(strip_comments(text))).statements()


def parse_one(text: str) -> object:
    st = parse(text)
    if len(st) != 1:
        raise ParseError(f"expected one statement, got {len(st)}")
    return st[0]
