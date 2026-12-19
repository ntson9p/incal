"""Interpretation: raw tree → IR (docs/04 §1, step 4).

Each ambiguity row of docs/04 §2 that Phase 0 implements is one
:class:`AssumptionRule` below plus the branch that applies it; add later rows
the same way. Every reading that is not obvious records an
:class:`~incal.parse.result.Assumption` (listed once, in first-use order).

Every IR node gets ``Meta(span=…)`` pointing into the original string.
"""

from __future__ import annotations

from dataclasses import dataclass

from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Dec,
    Derivative,
    Eq,
    Expr,
    Frac,
    Int,
    Meta,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.parse import vocab
from incal.parse.errors import ParseError
from incal.parse.raw import (
    RAbs,
    RAtom,
    Raw,
    RCall,
    RDeriv,
    RFrac,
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
from incal.parse.result import Assumption


@dataclass(frozen=True, slots=True)
class AssumptionRule:
    """One row of the ambiguity table: the reading taken by default and the
    alternative a client can offer (docs/04 §3)."""

    id: str
    message_key: str
    chosen: str
    alternative: str

    def make(self, params: tuple[tuple[str, str], ...] = ()) -> Assumption:
        """The assumption record for one use of this rule."""
        return Assumption(self.id, self.message_key, self.chosen, params)


# -- docs/04 §2 rows implemented in Phase 0 ------------------------------------
CONST_E = AssumptionRule("const-e", "assume-const-e", "constant", "variable")
"""``e`` is Euler's number."""
CONST_I = AssumptionRule("const-i", "assume-const-i", "constant", "variable")
"""``i`` is the imaginary unit."""
LOG_BASE_10 = AssumptionRule("log-base-10", "assume-log-base-10", "base-10", "natural")
"""``\\log x`` is the base-10 logarithm."""
FN_ARG_PRODUCT = AssumptionRule("fn-arg-product", "assume-fn-arg-product", "argument", "factor")
"""``\\sin x y`` is ``\\sin(xy)``, not ``y \\sin x``."""
INVERSE_TRIG = AssumptionRule(
    "inverse-trig-notation", "assume-inverse-trig-notation", "inverse", "reciprocal"
)
"""``\\sin^{-1} x`` is ``\\arcsin x``, not ``\\frac{1}{\\sin x}``."""

RULES: tuple[AssumptionRule, ...] = (CONST_E, CONST_I, LOG_BASE_10, FN_ARG_PRODUCT, INVERSE_TRIG)

LETTER_CONSTANTS: dict[str, tuple[ConstKind, AssumptionRule]] = {
    "e": (ConstKind.E, CONST_E),
    "i": (ConstKind.I, CONST_I),
}
"""Letters read as constants unless bound (binding is Phase 1)."""

ATOM_CONSTANTS: dict[str, ConstKind] = {
    "pi": ConstKind.PI,
    "infty": ConstKind.INF,
    "exponentialE": ConstKind.E,
    "imaginaryI": ConstKind.I,
}


def interpret(raw: Raw) -> tuple[Expr, tuple[Assumption, ...]]:
    """The IR of ``raw`` and the assumptions made."""
    it = _Interpreter()
    root = strip(raw)
    if isinstance(root, RRel):  # one relation, at the top (Phase 0)
        expr: Expr = Eq(it.ir(root.lhs), it.ir(root.rhs), Meta(span=root.span))
    else:
        expr = it.ir(root)
    return expr, tuple(it.assumptions)


class _Interpreter:
    def __init__(self) -> None:
        self.assumptions: list[Assumption] = []

    def assume(self, rule: AssumptionRule, params: tuple[tuple[str, str], ...] = ()) -> None:
        record = rule.make(params)
        if record not in self.assumptions:
            self.assumptions.append(record)

    def ir(self, raw: Raw) -> Expr:
        raw = strip(raw)  # brackets group; they create no node
        meta = Meta(span=raw.span)
        if isinstance(raw, RNum):
            if "." in raw.text:
                return Dec(raw.text, meta)
            return Int(int(raw.text), meta)
        if isinstance(raw, RLetter):
            reading = LETTER_CONSTANTS.get(raw.name)
            if reading is None:
                return Sym(raw.name, meta=meta)
            kind, rule = reading
            self.assume(rule)
            return Const(kind, meta)
        if isinstance(raw, RAtom):
            const = ATOM_CONSTANTS.get(raw.name)
            return Const(const, meta) if const is not None else Sym(raw.name, meta=meta)
        if isinstance(raw, RNeg):
            return Neg(self.ir(raw.arg), meta)
        if isinstance(raw, RSum):
            terms = [self.ir(raw.first)]
            for sign, sign_span, term in raw.rest:
                t = self.ir(term)
                terms.append(Neg(t, Meta(span=(sign_span[0], term.span[1]))) if sign == "-" else t)
            return Add(tuple(terms), meta)
        if isinstance(raw, RProduct):
            return Mul(tuple(self.ir(f) for f in raw.factors), meta)
        if isinstance(raw, RPow):
            return Pow(self.ir(raw.base), self.ir(raw.exp), meta)
        if isinstance(raw, RFrac):
            return Frac(self.ir(raw.num), self.ir(raw.den), meta)
        if isinstance(raw, RRoot):
            index = self.ir(raw.index) if raw.index is not None else Int(2)
            return Root(self.ir(raw.radicand), index, meta)
        if isinstance(raw, RCall):
            return self._call(raw)
        if isinstance(raw, RDeriv):
            var = Sym(raw.var.name, meta=Meta(span=raw.var.span))
            return Derivative(self.ir(raw.operand), var, raw.order, meta)
        if isinstance(raw, RAbs):
            return Apply("abs", (self.ir(raw.inner),), meta)
        if isinstance(raw, RRel):
            raise ParseError(
                "An `=` can only stand at the top level, not inside brackets or arguments.",
                raw.op,
                "parse-misplaced-relation",
            )
        raise AssertionError(f"unexpected raw node {raw!r}")  # pragma: no cover - groups stripped

    def _call(self, raw: RCall) -> Expr:
        """``\\sin x``, ``\\sin^2 x``, ``\\sin^{-1} x``, ``\\log x``, ``\\log_b x``."""
        name = raw.name
        inverse = raw.sup is not None and _is_minus_one(raw.sup)
        if inverse:
            target = vocab.INVERSE_NOTATION.get(name)
            if target is None:
                raise ParseError(
                    f"`^{{-1}}` after `{name}` is ambiguous; write `\\frac{{1}}{{…}}` for the "
                    "reciprocal.",
                    raw.name_span,
                    "parse-inverse-function",
                )
            self.assume(INVERSE_TRIG, (("fn", name), ("inverse", target)))
            name = target
        base: Expr | None = None
        if name == "log":
            if raw.sub is None:
                self.assume(LOG_BASE_10)
                base = Int(10, Meta(span=raw.name_span))
            else:
                base = self.ir(raw.sub)
        elif name == "lg":
            name = "log"
            base = Int(10, Meta(span=raw.name_span))
        exponent = None if raw.sup is None or inverse else self.ir(raw.sup)  # source order
        if not raw.parenthesized and _is_juxtaposed_product(raw.arg):
            self.assume(FN_ARG_PRODUCT, (("fn", raw.name),))
        arg = self.ir(raw.arg)
        call = Apply(name, (arg,) if base is None else (base, arg), Meta(span=raw.span))
        if exponent is None:
            return call
        return Pow(call, exponent, Meta(hints=("fn_power",), span=raw.span))


def _is_minus_one(raw: Raw) -> bool:
    raw = strip(raw)
    if not isinstance(raw, RNeg):
        return False
    one = strip(raw.arg)
    return isinstance(one, RNum) and one.text == "1"


def _is_juxtaposed_product(arg: Raw) -> bool:
    """``\\sin x y``: an unbracketed argument with two or more non-number
    factors (``\\sin 2x`` is not ambiguous)."""
    if isinstance(arg, RNeg):
        arg = arg.arg
    if not isinstance(arg, RProduct):
        return False
    return sum(1 for f in arg.factors if not isinstance(f, RNum)) >= 2
