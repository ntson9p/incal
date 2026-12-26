"""Interpretation: raw tree → IR (docs/04 §1, step 4).

Each ambiguity row of docs/04 §2 is one :class:`AssumptionRule` below plus
the branch that applies it. Every reading that is not obvious records an
:class:`~incal.parse.result.Assumption` with its span and the alternative
readings; an override ``{rule id: alternative}`` makes the interpreter take
that alternative instead (docs/04 §3). Assumptions are listed once, ordered
by where they start in the input.

Before building IR, a survey of the raw tree finds

* the **dependent variables** (docs/04 §4.1): a letter ``y`` written as
  ``\\frac{dy}{dx}``, ``y'`` or ``y'(x)`` is the function ``y(x)``
  (``Apply("y", (x,))`` with the ``dependent`` hint) everywhere in the input;
  its variable is the one below the line (``\\frac{dy}{dt}``) or in the call
  (``y'(t)``), else ``x``, else ``t``;
* the **bound variables** (of ``\\frac{d}{dx}``, integrals, limits and
  evaluation bars): a bound ``e`` or ``i`` is a variable, not a constant.

Every IR node gets ``Meta(span=…)`` pointing into the original string.
"""

from __future__ import annotations

from collections.abc import Collection, Iterable, Mapping
from dataclasses import dataclass, field, replace
from itertools import pairwise
from typing import Final

from incal.ir.fourier import SERIES_TASKS
from incal.ir.nodes import (
    ARITIES,
    TRANSFORMS,
    Add,
    And,
    Apply,
    Approx,
    At,
    Claim,
    Const,
    ConstKind,
    Dec,
    Derivative,
    Domain,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Integral,
    Interval,
    Le,
    Limit,
    Lt,
    Meta,
    Mul,
    Ne,
    Neg,
    Or,
    Piecewise,
    Pow,
    Product,
    Root,
    Sum,
    Sym,
    Transform,
    Tuple,
)
from incal.ir.sequences import CALL, SUBSCRIPT
from incal.ir.subst import substitute
from incal.ir.transforms import (
    BRACKETS,
    INDEX,
    default_target,
    default_variable,
    family,
    is_inverse,
)
from incal.parse import vocab
from incal.parse.areas import end_of, functions_inside, is_place
from incal.parse.bessel import is_letter_somewhere, order_of
from incal.parse.differentials import (
    MAX_DOTS,
    TIME,
    form_letters,
    has_derivative,
    has_differentials,
    numbered_order,
    rows_of,
    value_call,
    walk,
)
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
    RSwitch,
    RSystem,
    RText,
    RTransform,
    RTuple,
    children,
    strip,
)
from incal.parse.result import Assumption
from incal.parse.signals import is_about_sequences, with_signals
from incal.parse.switches import (
    SHOWN,
    SWITCH_NAMES,
    bare_letters,
    unknown_letters,
    with_switches,
)

type Params = tuple[tuple[str, str], ...]
type _Factor = tuple[Expr, Span]
"""A factor in IR and its span in the input (brackets included)."""
type _Item = tuple[str, Expr, Span]
"""A factor with the operator written before it (``"juxt"``, ``"slash"``, …)."""

_RELATION_NODES: dict[
    str, type[Eq] | type[Approx] | type[Lt] | type[Le] | type[Gt] | type[Ge] | type[Ne]
] = {
    "=": Eq,
    "~=": Approx,
    "<": Lt,
    "<=": Le,
    ">": Gt,
    ">=": Ge,
    "!=": Ne,
}
"""The IR node of each relation the parser reads."""


@dataclass(frozen=True, slots=True)
class AssumptionRule:
    """One row of the ambiguity table: the reading taken by default and the
    alternatives a client can offer (docs/04 §3).

    The message of an alternative reading is the attribute ``.reading`` of
    the rule's message (``assume-const-e.variable``). ``open_choice``: the
    readings are names from the input (``prime-variable``: the variable), the
    message is the same for all of them.
    """

    id: str
    message_key: str
    chosen: str
    alternatives: tuple[str, ...]
    open_choice: bool = False

    def message_key_for(self, reading: str) -> str:
        """The message key that explains ``reading``."""
        if self.open_choice or reading == self.chosen:
            return self.message_key
        return f"{self.message_key}.{reading}"

    def message_keys(self) -> tuple[str, ...]:
        """Every message key this rule can produce."""
        return tuple(dict.fromkeys(self.message_key_for(r) for r in self.readings()))

    def readings(self) -> tuple[str, ...]:
        """The default reading and its alternatives."""
        return (self.chosen, *self.alternatives)

    def make(
        self,
        params: Params = (),
        span: Span | None = None,
        *,
        chosen: str | None = None,
        alternatives: tuple[str, ...] | None = None,
    ) -> Assumption:
        """The assumption record for one use of this rule (``chosen``: the
        reading taken, by default the rule's default)."""
        reading = self.chosen if chosen is None else chosen
        if alternatives is None:
            alternatives = tuple(r for r in self.readings() if r != reading)
        return Assumption(
            self.id, self.message_key_for(reading), reading, params, span, alternatives
        )


# -- docs/04 §2 rows (Phase 0) ---------------------------------------------------
CONST_E = AssumptionRule("const-e", "assume-const-e", "constant", ("variable",))
"""``e`` is Euler's number (unless bound, as in ``\\int … de``)."""
CONST_I = AssumptionRule("const-i", "assume-const-i", "constant", ("variable",))
"""``i`` is the imaginary unit (unless bound)."""
CONST_J = AssumptionRule("const-j", "assume-const-j", "constant", ("variable",))
"""``j`` in a Fourier or Z transform is the imaginary unit, as in
``\\frac{1}{2 + j\\omega}`` (ADR-0022)."""
LOG_BASE_10 = AssumptionRule("log-base-10", "assume-log-base-10", "base-10", ("natural",))
"""``\\log x`` is the base-10 logarithm."""
FN_ARG_PRODUCT = AssumptionRule("fn-arg-product", "assume-fn-arg-product", "argument", ("factor",))
"""``\\sin x y`` is ``\\sin(xy)``, not ``y \\sin x``."""
INVERSE_TRIG = AssumptionRule(
    "inverse-trig-notation", "assume-inverse-trig-notation", "inverse", ("reciprocal",)
)
"""``\\sin^{-1} x`` is ``\\arcsin x``, not ``\\frac{1}{\\sin x}``."""

RULES: tuple[AssumptionRule, ...] = (CONST_E, CONST_I, LOG_BASE_10, FN_ARG_PRODUCT, INVERSE_TRIG)
"""Rules whose messages are in ``locales/en/parse.ftl``."""

# -- docs/04 §2 rows (Phase 1) ---------------------------------------------------
FN_CALL = AssumptionRule("fn-call", "assume-fn-call", "call", ("product",))
"""``f(x+1)`` is the function ``f`` applied to ``x+1`` (letters ``f g h F G``
and dependent variables), not ``f·(x+1)``."""
FN_POWER = AssumptionRule("fn-power", "assume-fn-power", "power", ())
"""``f^2(x)`` is ``(f(x))^2``, not ``f(f(x))``."""
SLASH_SCOPE = AssumptionRule("slash-scope", "assume-slash-scope", "factor", ("product",))
"""``1/2x`` is ``\\frac{1}{2}x``: ``/`` divides by the factor right after it,
not by the whole product ``2x``."""
MIXED_NUMBER = AssumptionRule("mixed-number", "assume-mixed-number", "product", ("mixed",))
"""``2\\frac{1}{2}`` is ``2·\\frac12`` (calculus mode), not the mixed number
``2+\\frac12``."""
PRIME_VARIABLE = AssumptionRule(
    "prime-variable", "assume-prime-variable", "x", (), open_choice=True
)
"""A prime differentiates with respect to ``x``, else ``t``, else the only
variable; the readings are variable names."""
COMMA_LIST = AssumptionRule("comma-list", "assume-comma-list", "list", ("decimal",))
"""``1,5`` is a list of two numbers (``en``), not the decimal ``1.5``."""
ABS_BARS = AssumptionRule("abs-bars", "assume-abs-bars", "separate", ("nested",))
"""``|a|b|c|`` is ``|a|·b·|c|``, not ``|a·|b|·c|``."""
DIFFERENTIAL = AssumptionRule("differential", "assume-differential", "differential", ())
"""``d`` followed by a variable at the end of an integral is the differential,
although ``d`` is also used as a variable."""
SEQUENCE = AssumptionRule("sequence", "assume-sequence", "whole", ("real",))
"""``n`` in ``\\lim_{n \\to \\infty}`` takes whole values: a limit of a sequence."""

SEQUENCE_CALL = AssumptionRule("sequence-call", "assume-sequence-call", "sequence", ("product",))
"""``T(n) = 2T(n-1) + 1``: ``T(n)`` is an element of the sequence ``T``, not
``T`` times ``n`` (ADR-0019 §3)."""

_SQUARE_CALL: Final = replace(SEQUENCE_CALL, message_key="assume-sequence-call-square")
"""``y[n]``, as in signal theory"""

DIFFERENTIAL_FORM = AssumptionRule(
    "differential-form", "assume-differential-form", "equation", ("product",)
)
"""``x\\,dy - y\\,dx = 0`` is a differential equation for ``y(x)``: ``dx`` and
``dy`` are differentials, not products (ADR-0020 §3)."""
DERIVATIVE_ORDER = AssumptionRule(
    "derivative-order", "assume-derivative-order", "derivative", ("power",)
)
"""``y^{(4)}`` in an equation is the fourth derivative, not a power."""
VALUE_PRODUCT = AssumptionRule("value-product", "assume-value-product", "product", ("call",))
"""``y(x - 1)`` in a differential equation written with a bare ``y``: a product,
not the value of ``y`` at ``x - 1``. So is ``h(L - x)`` beside ``hx``."""
UNIT_STEP = AssumptionRule("unit-step", "assume-unit-step", "step", ("product",))
"""``u(t - 2)`` in a transform or a differential equation is the unit step function
(ADR-0021 §3)."""
UNIT_IMPULSE = AssumptionRule("unit-impulse", "assume-unit-impulse", "impulse", ("product",))
"""``\\delta(t - 2)`` there is the unit impulse."""
TRANSFORM_FUNCTION = AssumptionRule(
    "transform-function", "assume-transform-function", "call", ("product",)
)
"""``y(t)`` in ``\\mathcal{L}\\{y(t)\\}`` and ``Y(s)`` in ``\\mathcal{L}^{-1}\\{Y(s)\\}`` are
functions."""
BESSEL = AssumptionRule("bessel", "assume-bessel", "function", ("product",))
"""``J_0(x)`` is the Bessel function of the first kind, not ``J_0`` times ``x``."""
RULES_V1: tuple[AssumptionRule, ...] = (
    FN_CALL,
    FN_POWER,
    SLASH_SCOPE,
    MIXED_NUMBER,
    PRIME_VARIABLE,
    COMMA_LIST,
    ABS_BARS,
    DIFFERENTIAL,
    SEQUENCE,
    SEQUENCE_CALL,
    DIFFERENTIAL_FORM,
    DERIVATIVE_ORDER,
    VALUE_PRODUCT,
    UNIT_STEP,
    UNIT_IMPULSE,
    TRANSFORM_FUNCTION,
    CONST_J,
    BESSEL,
)
"""The rules of later phases."""

ALL_RULES: tuple[AssumptionRule, ...] = RULES + RULES_V1
RULES_BY_ID: dict[str, AssumptionRule] = {rule.id: rule for rule in ALL_RULES}

LETTER_CONSTANTS: dict[str, tuple[ConstKind, AssumptionRule]] = {
    "e": (ConstKind.E, CONST_E),
    "i": (ConstKind.I, CONST_I),
}
"""Letters read as constants unless bound or overridden."""

ATOM_CONSTANTS: dict[str, ConstKind] = {
    "pi": ConstKind.PI,
    "infty": ConstKind.INF,
    "exponentialE": ConstKind.E,
    "imaginaryI": ConstKind.I,
}


def check_overrides(overrides: Mapping[str, str] | None, source: str) -> dict[str, str]:
    """Validate ``{assumption id: reading}``; raises ``parse-bad-override``.

    An id that names a known rule which does not occur in the input is
    accepted and has no effect.
    """
    out: dict[str, str] = {}
    whole = (0, len(source))
    for key, value in sorted((overrides or {}).items(), key=lambda kv: str(kv[0])):
        rule = RULES_BY_ID.get(key) if isinstance(key, str) else None
        if rule is None:
            known = ", ".join(f"`{r.id}`" for r in ALL_RULES)
            raise ParseError(
                f"Unknown assumption `{key}` in the overrides; the known ones are {known}.",
                whole,
                "parse-bad-override",
            )
        valid = (
            _is_variable_name(value)
            if rule.open_choice
            else isinstance(value, str) and value in rule.readings()
        )
        if not valid:
            options = (
                "a variable name such as `t`"
                if rule.open_choice
                else " or ".join(f"`{r}`" for r in rule.readings())
            )
            raise ParseError(
                f"`{value}` is not a reading of `{key}`; choose {options}.",
                whole,
                "parse-bad-override",
            )
        out[key] = value
    return out


def _is_variable_name(value: object) -> bool:
    if not isinstance(value, str):
        return False
    return (len(value) == 1 and "a" <= value.lower() <= "z") or value in vocab.GREEK


def interpret(
    raw: Raw,
    *,
    source: str = "",
    overrides: Mapping[str, str] | None = None,
    extra: Iterable[Assumption] = (),
    task: str = "",
) -> tuple[Expr, tuple[Assumption, ...]]:
    """The IR of ``raw`` and the assumptions made (``extra``: assumptions the
    parser made, such as ``abs-bars``). ``overrides`` must be checked with
    :func:`check_overrides`. ``task``: a transform that the client asked for, in which
    ``u(t)`` is the unit step function (ADR-0021 §3)."""
    chosen = dict(overrides or {})
    of_sequences = is_about_sequences(raw, task)
    if of_sequences and task not in TRANSFORMS and not _has_transforms(raw):
        task = "z_transform"  # y[n+1] = 2y[n] is read as under this task
    raw, switches = with_switches(raw, chosen, task)
    signals: dict[Span, str] = {}
    if of_sequences:
        raw = with_signals(raw, signals)
    _check_index_scope(raw)
    it = _Interpreter(raw, source, chosen, task)
    called = _called_sequences(raw, every=True) if of_sequences else {}
    it.discrete = list(dict.fromkeys([*signals.values(), *called]))
    it.square = set(signals)
    it.of_signals = of_sequences
    for r in switches:
        rule = UNIT_STEP if r.kind == "step" else UNIT_IMPULSE
        if of_sequences:  # \delta[0] = 1
            rule = replace(rule, message_key=f"{rule.message_key}-number")
        name = (("fn", SHOWN.get(r.letter, r.letter)),)
        it.assume(rule, name, r.span, chosen="product" if r.product else None)
    expr = it.top(raw)
    it.finish(expr)
    return expr, ordered([*extra, *it.assumptions])


_OF_Z: Final = "inverse_z_transform"


def ordered(assumptions: Iterable[Assumption]) -> tuple[Assumption, ...]:
    """Each assumption once (spans do not count), ordered by where it first
    starts in the input."""
    ranked = sorted(assumptions, key=lambda a: a.span[0] if a.span is not None else 0)
    return tuple(dict.fromkeys(ranked))


# -- survey ------------------------------------------------------------------------
@dataclass
class _Survey:
    """Facts about the whole input, gathered before building IR."""

    names: list[str] = field(default_factory=list)  # variables, first appearance
    bound: list[str] = field(default_factory=list)
    declared: dict[str, list[tuple[str, Span]]] = field(default_factory=dict)
    primed: dict[str, Span] = field(default_factory=dict)
    differentials: list[tuple[str, Span]] = field(default_factory=list)
    partial: list[str] = field(default_factory=list)  # names in partial derivatives
    whole: list[str] = field(default_factory=list)  # whole numbers (ADR-0019 §3)
    sequences: dict[str, Span] = field(default_factory=dict)  # n in \\lim_{n \\to \\infty}
    calculus: list[str] = field(default_factory=list)  # variables of \\int, d/dx
    indexed: list[str] = field(default_factory=list)  # a in a_{n+1}
    indices: list[str] = field(default_factory=list)  # n in a_{n+1}
    values: dict[str, list[tuple[str, Span]]] = field(default_factory=dict)  # y'(a) = 1
    numbered: dict[str, tuple[int, Span]] = field(default_factory=dict)  # y^{(4)}
    alone: list[str] = field(default_factory=list)  # y' without brackets after it
    powers: list[str] = field(default_factory=list)  # y^{(4)} without brackets after it
    explicit: list[str] = field(default_factory=list)  # y(x), y'(x)
    bare: list[str] = field(default_factory=list)  # y without brackets after it
    factors: list[str] = field(default_factory=list)  # h in hx, without brackets after it


def _letter_name(raw: Raw) -> str | None:
    """The name of a letter that can be a function (not ``d``, ``e``, and ``i`` only next
    to its derivative), written without brackets."""
    if isinstance(raw, RLetter) and (raw.function or raw.name not in ("d", "e", "i")):
        return raw.name
    if isinstance(raw, RAtom) and raw.name in vocab.GREEK:
        return raw.name
    return None


def _numbered_prime(raw: Raw, letters: Collection[str] = vocab.FUNCTION_LETTERS) -> RPrime | None:
    """``f^{(4)}``: four primes, for the function letters before a bracket and for
    the unknown functions of a differential equation (``letters``)."""
    order = numbered_order(raw)
    if order is None or not isinstance(raw, RPow) or _letter_name(raw.base) not in letters:
        return None
    return RPrime(raw.base, order, raw.span)


def _call_core(raw: Raw) -> tuple[RGroup | RTuple, list[RPow | RPrime]] | None:
    """``(…)``, ``(…)^2``, ``(…)'``: the bracket group and the powers and
    primes around it (outermost first), or None."""
    wraps: list[RPow | RPrime] = []
    while isinstance(raw, (RPow, RPrime)):
        wraps.append(raw)
        raw = raw.base
    if isinstance(raw, (RGroup, RTuple)) and raw.bracket == "(":
        return raw, wraps
    return None


def _survey(root: Raw) -> _Survey:
    s = _Survey()

    def name(n: str) -> None:
        if n not in s.names:
            s.names.append(n)

    def bind(var: RLetter | RAtom) -> None:
        if var.name not in s.bound:
            s.bound.append(var.name)

    sides = _value_sides(root)
    called: set[int] = set()  # the letters and primes before brackets; membership only
    stack: list[tuple[Raw, bool]] = [(root, False)]
    while stack:
        raw, in_partial = stack.pop()
        if isinstance(raw, RLetter) or (isinstance(raw, RAtom) and raw.name in vocab.GREEK):
            name(raw.name)
            if in_partial and raw.name not in s.partial:
                s.partial.append(raw.name)
            if id(raw) not in called:
                s.bare.append(raw.name)
        elif isinstance(raw, RIndexed):
            s.indexed.append(raw.name)
            s.indices.extend(_letters(raw.index))
        elif isinstance(raw, RDeriv):
            bind(raw.var)
            s.calculus.append(raw.var.name)
            dependent = _letter_name(strip(raw.operand))
            if raw.in_numerator and not raw.partial and dependent not in (None, raw.var.name):
                assert dependent is not None
                s.declared.setdefault(dependent, []).append((raw.var.name, raw.span))
        elif isinstance(raw, RPrime):
            letter = _letter_name(raw.base)
            if letter is not None and letter not in s.primed:
                s.primed[letter] = raw.span
            if letter is not None and raw.dots:
                s.declared.setdefault(letter, []).append((TIME, raw.span))
            if letter is not None and id(raw) not in called:
                s.alone.append(letter)
        elif isinstance(raw, RPow) and (order := numbered_order(raw)) is not None:
            letter = _letter_name(raw.base)
            if letter is not None and order > s.numbered.get(letter, (0, raw.span))[0]:
                s.numbered[letter] = (order, raw.span)
            if letter is not None and id(raw) not in called:
                s.powers.append(letter)
        elif isinstance(raw, RProduct):
            before = {
                i
                for i, g in enumerate(raw.factors[1:])
                if raw.ops[i] == "juxt" and _call_core(g) is not None
            }
            lone = [_letter_name(f) for i, f in enumerate(raw.factors) if i not in before]
            s.factors.extend(letter for letter in lone if letter is not None)
            for i, (f, g) in enumerate(zip(raw.factors, raw.factors[1:], strict=False)):
                core = _call_core(g)
                if raw.ops[i] != "juxt" or core is None:
                    continue
                group = core[0]
                arg = _letter_name(strip(group.inner)) if isinstance(group, RGroup) else None
                called.add(id(f))
                if arg is not None and (plain := _letter_name(f)) is not None:  # y(t)
                    s.explicit.append(plain)
                primes = f if isinstance(f, RPrime) else _numbered_prime(f)
                letter = _letter_name(primes.base) if primes is not None else None
                if primes is None or letter is None:
                    continue
                s.primed.setdefault(letter, f.span)
                if arg is None:
                    continue
                s.explicit.append(letter)
                called.add(id(primes.base))
                where = (arg, (f.span[0], group.span[1]))
                if id(raw) not in sides:  # y'(t): y is a function of t
                    s.declared.setdefault(letter, []).append(where)
                elif "_" not in arg or letter in vocab.FUNCTION_LETTERS:
                    s.values.setdefault(letter, []).append(where)
        elif isinstance(raw, (RIntegral, RLimit, RAt)):
            bind(raw.var)
            if isinstance(raw, RIntegral):
                s.differentials.append((raw.var.name, raw.differential))
            if not isinstance(raw, RLimit):
                s.calculus.append(raw.var.name)
            elif raw.var.name in SEQUENCE_LETTERS and _is_infinity(raw.point):
                s.sequences.setdefault(raw.var.name, raw.span)
        elif isinstance(raw, RBig):
            bind(raw.var)
            s.whole.append(raw.var.name)
            for bound in (raw.lower, raw.upper):
                s.whole.extend(_letters(bound))
            if raw.op == "prod":  # \\prod (n - k) is \\frac{n!}{(n-m)!}
                s.whole.extend(name for name in _letters(raw.body) if name in COUNTING)
        elif isinstance(raw, (RFactorial, RBinom)):
            s.whole.extend(_letters(raw))
        inside = in_partial or (isinstance(raw, RDeriv) and raw.partial)
        stack.extend((kid, inside) for kid in reversed(children(raw)))
    return s


def _value_sides(root: Raw) -> frozenset[int]:
    """The sides ``y'(a)`` of the equations in a list, such as ``y'(a) = 1``:
    they need not name the variable of ``y``."""
    rows = rows_of(root)
    if len(rows) < 2:
        return frozenset()
    out: list[int] = []
    for row in rows:
        relation: Raw = row
        while isinstance(relation, RRel) and relation.rel == "=":
            out += [id(strip(s)) for s in (relation.lhs, relation.rhs) if value_call(s)]
            relation = relation.lhs
    return frozenset(out)


def _is_infinity(raw: Raw) -> bool:
    raw = strip(raw)
    return isinstance(raw, RAtom) and raw.name == "infty"


COUNTING: Final = frozenset("ijklmn")
"""Letters that stand for whole numbers in a product."""
SEQUENCE_LETTERS: Final = COUNTING | {"N"}
"""Letters that stand for whole numbers in ``\\lim_{n \\to \\infty}``."""


def _has_transforms(raw: Raw) -> bool:
    return any(isinstance(r, RTransform) for r in walk(raw))


def _called_sequences(root: Raw, *, every: bool = False) -> dict[str, list[str]]:
    """The letters that stand for sequences written as functions, each with
    the letters of its indices: ``T`` in ``T(n) = 2T(n-1) + 1``. Such a letter
    stands before brackets with a counting letter in them, on both sides of
    ``=``; or with two different brackets on one side, unless it is a letter
    to solve for (``x(n+1) - x(n-1) = 4``) and not ``every`` letter is meant."""
    top = strip(root)
    rows = top.rows if isinstance(top, RSystem) else (top,)
    if isinstance(top, RTuple) and top.bracket is None:
        rows = top.items
    left: dict[str, list[tuple[str, Raw]]] = {}
    right: dict[str, list[tuple[str, Raw]]] = {}
    for row in rows:
        relation = strip(row)
        if isinstance(relation, RRel) and relation.rel == "=":
            for side, found in ((relation.lhs, left), (relation.rhs, right)):
                for name, n, index in _counting_calls(side):
                    found.setdefault(name, []).append((n, index))
    out: dict[str, list[str]] = {}
    for name in dict.fromkeys((*left, *right)):
        one, two = left.get(name, []), right.get(name, [])
        different = len({_written(index) for _, index in (*one, *two)}) > 1
        if different and (every or (one and two) or name not in _SOLVED_FOR):
            out[name] = [n for n, _ in (*one, *two)]
    return out


_SOLVED_FOR: Final = ("x", "y", "z", "w", "t")
"""Letters that an equation is solved for (ADR-0017 §8)."""


def _counting_calls(side: Raw) -> list[tuple[str, str, Raw]]:
    """``(T, n, n-1)`` for each ``T(n-1)`` in ``side``."""
    out: list[tuple[str, str, Raw]] = []
    stack = [side]
    while stack:
        raw = stack.pop()
        if isinstance(raw, RProduct):
            for i, (f, g) in enumerate(zip(raw.factors, raw.factors[1:], strict=False)):
                core, name = _call_core(g), _letter_name(f)
                if raw.ops[i] != "juxt" or core is None or name is None or "_" in name:
                    continue
                index = core[0]
                names = set(_letters(index))
                if isinstance(index, RGroup) and len(names) == 1 and name not in names:
                    (n,) = names
                    if n in SEQUENCE_LETTERS and n != "i":
                        out.append((name, n, index))
        stack.extend(reversed(children(raw)))
    return out


def _written(raw: Raw) -> str:
    """``raw`` without its places in the input, to compare it."""
    if isinstance(raw, (RNum, RLetter, RAtom)):
        return raw.text if isinstance(raw, RNum) else raw.name
    inner = " ".join(_written(c) for c in children(raw))
    signs = "".join(sign for sign, _, _ in raw.rest) if isinstance(raw, RSum) else ""
    return f"({type(raw).__name__}{signs} {inner})"


FUNCTION_NAMES: Final = ("x", "y", "z", "w", "X", "Y", "Z", "W")
"""Letters of functions in a transform beside ``f g h F G``."""
_WITH_J: Final = ("fourier", "z_transform")
"""Families of transforms in which ``j`` is the imaginary unit"""
BARE_FUNCTIONS: Final = ("f", "g", "h", "F", "G", "H")
"""``\\mathcal{L}\\{f\\}``: letters that are functions when the variable is not written."""


def _variable_of(raw: RTransform) -> str:
    """The variable of the function inside a transform."""
    if raw.var is not None:
        return raw.var.name
    unknown = unknown_letters(raw.body)
    return default_variable(raw.kind, [n for n in _letters(raw.body) if n not in unknown])


def _transform_variables(root: Raw, *, inverse: bool = False) -> list[str]:
    """The variables of the transforms in the input, or of the inverse ones"""
    found = (r for r in walk(root) if isinstance(r, RTransform) and is_inverse(r.kind) == inverse)
    return [_variable_of(r) for r in found]


def _whole_variables(root: Raw, task: str) -> list[str]:
    """``n`` in ``\\mathcal{Z}\\{x[n]\\}`` and after ``\\mathcal{Z}^{-1}``: whole numbers."""
    out: list[str] = []
    for r in walk(root):
        if isinstance(r, RTransform) and family(r.kind) == "z_transform":
            name = _variable_of(r)
            if is_inverse(r.kind):
                target = None if r.target is None else _letter_name(strip(r.target))
                name = target or default_target(r.kind, [*_letters(r.body), name])
            out.append(name)
    if task in TRANSFORMS and family(task) == "z_transform" and not out:
        letters = _letters(_defined(root))
        name = default_variable(task, letters)
        out.append(default_target(task, [*letters, name]) if is_inverse(task) else name)
    if out:  # u[n-k], \delta[n-k], x[n-k]
        out += [name for r in walk(root) if isinstance(r, RSwitch) for name in _letters(r.arg)]
        out += _letters_of_places(root, out)
    return out


def _letters_of_places(root: Raw, counting: Collection[str]) -> list[str]:
    """``k`` in ``x[n-k]`` and ``x(n-k)``"""
    out: list[str] = []
    for r in walk(root):
        if not isinstance(r, RProduct):
            continue
        for f, g in pairwise(r.factors):
            core = _call_core(g)
            if core is None or _letter_name(f) not in (*FUNCTION_NAMES, *BARE_FUNCTIONS):
                continue
            inside = _letters(core[0])
            if any(n in counting for n in inside):
                out += inside
    return out


def _defined(root: Raw) -> Raw:
    """The right side of ``F(s) = …``, or the whole input."""
    top = rows_of(root)[0]
    if isinstance(top, RRel) and top.rel == "=" and value_call(top.lhs) is not None:
        return top.rhs
    return root


def _letters(raw: Raw | None) -> list[str]:
    """The names of the variables in ``raw``, in written order."""
    out: list[str] = []
    stack = [raw] if raw is not None else []
    while stack:
        node = stack.pop()
        if isinstance(node, RLetter) or (isinstance(node, RAtom) and node.name in vocab.GREEK):
            out.append(node.name)
        stack.extend(reversed(children(node)))
    return out


def _check_index_scope(root: Raw) -> None:
    """The index of a sum has no meaning outside the sum: in
    ``\\sum_{k=1}^{n} k^2 + k`` the last ``k`` was meant to be summed or is
    another letter, so the input is refused (ADR-0019 §3)."""
    top = strip(root)
    items = top.items if isinstance(top, RTuple) and top.bracket is None else (top,)
    for item in items:
        found = _escaped_index(item)
        if found is not None:
            big, letter = found
            name, index = f"\\{big.op}", _tex(letter.name)
            if big.head[0] <= letter.span[0] < big.head[1]:
                raise ParseError(
                    f"`{index}` is the index of `{name}`, so it cannot stand in its bounds: "
                    "use another letter there.",
                    letter.span,
                    "parse-sum-scope",
                )
            raise ParseError(
                f"`{index}` is the index of `{name}`, but it also stands outside: `{name}` "
                "covers only the product after it, up to a `+`, a `-` or a sign such as `=`. "
                f"Put everything that `{name}` covers in brackets, as in "
                f"`{name}_{{k=1}}^{{n}} (k^2+k)`, or use another letter outside.",
                letter.span,
                "parse-sum-scope",
            )


def _escaped_index(root: Raw) -> tuple[RBig, RLetter | RAtom] | None:
    """The first letter outside a sum that is the sum's index, with the sum."""
    operators: list[RBig] = []
    free: dict[str, RLetter | RAtom] = {}
    stack: list[tuple[Raw, frozenset[str]]] = [(root, frozenset())]
    while stack:
        raw, inside = stack.pop()
        if isinstance(raw, RBig):
            operators.append(raw)
            bounds = [b for b in (raw.lower, raw.upper) if b is not None]
            stack.append((raw.body, inside | {raw.var.name}))
            stack.extend((b, inside) for b in reversed(bounds))
            continue
        if isinstance(raw, (RLetter, RAtom)) and raw.name not in inside:
            free.setdefault(raw.name, raw)
        stack.extend((kid, inside) for kid in reversed(children(raw)))
    return next(((big, free[big.var.name]) for big in operators if big.var.name in free), None)


def _repeats(expr: Expr, name: str) -> bool:
    """A sine, a cosine or a power with a sign may run through values that
    whole ``n`` do not take (``\\sin(n\\pi)``), or be defined only for whole
    ``n`` (``(-1)^n``)."""
    for _, e in expr.walk():
        if isinstance(e, Apply) and e.fn in WAVES and _has(e.args[0], name):
            return True
        if isinstance(e, Pow) and _has(e.exp, name):
            parts = [e.base] if not isinstance(e.base, Frac) else [e.base.num, e.base.den]
            if any(isinstance(n, Neg) for part in parts for _, n in part.walk()):
                return True
    return False


WAVES: Final = frozenset({"sin", "cos", "tan", "cot", "sec", "csc"})


def _has(e: Expr, name: str) -> bool:
    return any(s.name == name for s in e.free_symbols())


def _tex(name: str) -> str:
    letter, _, index = name.partition("_")
    if index:
        return f"{_tex(letter)}_{{{index}}}"
    return name if len(name) == 1 else f"\\{name}"


# -- interpreter -----------------------------------------------------------------
class _Interpreter:
    def __init__(self, raw: Raw, source: str, overrides: dict[str, str], task: str = "") -> None:
        self.inside: list[str] = []  # the variables of the transforms around a place
        self.kinds: list[str] = []  # and their kinds
        self.transforms = _transform_variables(raw)
        self.inverses = _transform_variables(raw, inverse=True)
        if task in TRANSFORMS and not self.transforms:
            self.inside.append(default_variable(task, _letters(_defined(raw))))
        self.source = source
        self.task = task
        kinds = [r.kind for r in walk(raw) if isinstance(r, RTransform)] or [task]
        self.signals = any(k in TRANSFORMS and family(k) in _WITH_J for k in kinds)
        self.overrides = overrides
        self.assumptions: list[Assumption] = []
        self.survey = _survey(raw)
        self.damping = bool(bare_letters(raw, ("zeta",)))  # ζ is a letter
        self.has_j = not is_letter_somewhere(raw)  # J_0(x) is a Bessel function
        self.sequences = self._sequences()
        self.called = self._called(raw)
        self.whole = {  # membership only
            *self.survey.whole,
            *self.sequences,
            *self.survey.indices,
            *(n for names in self.called.values() for n in names),
            *_whole_variables(raw, task),
        }
        self.discrete: list[str] = []  # x in \\mathcal{Z}\\{x[n]\\}
        self.of_signals = False  # a problem about sequences
        self.square: set[Span] = set()  # the places of its brackets; membership only
        self.transformed: set[str] = set()  # x in \\mathcal{F}\\{x(t)\\}; membership only
        self.functions: list[str] = []  # f in \\mathcal{L}\\{f\\}
        self.d_variable = False  # d read as a variable somewhere
        rows = rows_of(raw)
        self.listed = len(rows) > 1
        self.equations = [r for r in rows if isinstance(r, RRel) and r.rel == "="]
        self.form = form_letters(raw) if has_differentials(raw) else None
        self.numbered = self._numbered()
        under = functions_inside(raw)  # y(\\tau) under \\int_0^t
        self.unknown = {n: found for n, found in under.items() if n not in vocab.FUNCTION_LETTERS}
        self.areas: list[tuple[str, str]] = []  # \\tau and t of the integrals around a place
        self.deps = self._dependents()
        self.differential = bool(self.deps) and (
            bool(self.numbered or self.unknown) or any(has_derivative(r) for r in self.equations)
        )  # a differential equation, or an equation with a function under an integral
        in_transform = bool(self.transforms) or task in TRANSFORMS
        self.has_values = self.listed and (  # y(0) = 1 is a value of y
            self.differential or (in_transform and bool(self.deps) and has_derivative(rows[0]))
        )

    def assume(
        self,
        rule: AssumptionRule,
        params: Params = (),
        span: Span | None = None,
        *,
        chosen: str | None = None,
        alternatives: tuple[str, ...] | None = None,
    ) -> None:
        self.assumptions.append(rule.make(params, span, chosen=chosen, alternatives=alternatives))

    def override(self, rule: AssumptionRule, reading: str) -> bool:
        """True if the client chose ``reading`` for ``rule``."""
        return self.overrides.get(rule.id) == reading

    # -- dependent variables -----------------------------------------------
    def _dependents(self) -> dict[str, str]:
        """Each letter written as a function (``\\frac{dy}{dx}``, ``y'``,
        ``f'(x)``) and its variable."""
        s = self.survey
        if self.form is not None:
            names, var = self.form
            for name in names:
                s.declared.setdefault(name, []).append((var, (0, len(self.source))))
        for letter, found in self.unknown.items():
            s.declared.setdefault(letter, []).append(found)
        for letter in self.numbered:
            s.primed.setdefault(letter, s.numbered[letter][1])
        letters = [n for n in s.names if n in s.declared or n in s.primed]
        deps: dict[str, str] = {}
        for letter in letters:
            declared = s.declared.get(letter, [])
            alone = letter in s.alone or (letter in self.numbered and letter in s.powers)
            if not declared and not alone:
                declared = s.values.get(letter, [])
            if declared:
                var = declared[0][0]
                for other, where in declared[1:]:
                    if other != var and letter not in vocab.FUNCTION_LETTERS:
                        raise ParseError(
                            f"`{_tex(letter)}` is differentiated with respect to both "
                            f"`{_tex(var)}` and `{_tex(other)}`; use one variable.",
                            where,
                            "parse-dependent-conflict",
                        )
            else:
                var = self._prime_variable(letter, letters, s.primed[letter])
            deps[letter] = var
        for letter, var in deps.items():
            if letter in vocab.FUNCTION_LETTERS:
                continue  # f'(t) and f'(x) may both occur
            where = s.declared[letter][0][1] if letter in s.declared else s.primed[letter]
            if var == letter or var in deps:
                raise ParseError(
                    f"`{_tex(letter)}` cannot depend on `{_tex(var)}`, which is itself "
                    "differentiated here.",
                    where,
                    "parse-dependent-conflict",
                )
            if letter in s.partial:
                raise ParseError(
                    f"`{_tex(letter)}` is a function here (its derivative appears) and a "
                    "variable of a partial derivative; write one kind of derivative.",
                    where,
                    "parse-dependent-conflict",
                )
            if letter in s.bound:
                raise ParseError(
                    f"`{_tex(letter)}` is used both as a function (its derivative appears) "
                    "and as a variable of differentiation, integration, a limit or a bar.",
                    where,
                    "parse-dependent-conflict",
                )
        return deps

    def _numbered(self) -> list[str]:
        """The letters whose power ``y^{(4)}`` is the fourth derivative: those with
        another derivative in the input, and ``y`` in an equation from the third
        order on (assumption ``derivative-order``)."""
        out = []
        s = self.survey
        for letter, (order, span) in s.numbered.items():
            alone = letter not in s.primed and letter not in s.declared
            if alone and not (letter == "y" and order >= 3 and self.equations):
                continue
            power = self.override(DERIVATIVE_ORDER, "power")
            if alone or power:
                chosen = "power" if power else None
                self.assume(DERIVATIVE_ORDER, (("fn", letter),), span, chosen=chosen)
            if not power:
                out.append(letter)
        return out

    def _prime_variable(self, letter: str, dependent: list[str], where: Span) -> str:
        """The variable of ``y'`` when nothing names it: ``x`` if it occurs,
        else ``t`` if it occurs, else ``x`` (``t`` for ``x'`` and ``x_1'``); the variable of
        the transform ``\\mathcal{L}\\{y''\\}``. Records ``prime-variable`` when both ``x`` and
        ``t`` occur."""
        around = self.transforms or self.inverses or self.inside[: not self.equations]
        around = [n for n in around if n not in dependent]
        if around:
            return around[0]
        others = [n for n in self.survey.names if n not in dependent and self._is_variable(n)]
        present: list[str] = [c for c in ("x", "t") if c in others]
        if not present:
            return "t" if any(_usual_variable(n) == "t" for n in dependent) else "x"
        var = present[0]
        if len(present) > 1:
            var = self._chosen_variable(present, where) or var
            alternatives = tuple(c for c in present if c != var)
            self.assume(
                PRIME_VARIABLE, (("var", var),), where, chosen=var, alternatives=alternatives
            )
        return var

    def _is_variable(self, name: str) -> bool:
        """``name`` stands for a variable (``e``/``i`` only when bound or
        overridden)."""
        if name in LETTER_CONSTANTS:
            return self._constant_is_variable(name)
        return True

    def _constant_is_variable(self, letter: str) -> bool:
        _, rule = LETTER_CONSTANTS[letter]
        bound = letter in self.survey.bound or letter in self.survey.indices
        return bound or self.override(rule, "variable")

    # -- structure ---------------------------------------------------------
    def top(self, raw: Raw) -> Expr:
        """The whole input: a system, a bare list, an equation, a point or an
        expression."""
        root = strip(raw)
        if isinstance(root, RSystem):
            return self._system(root)
        if isinstance(root, RTuple) and root.bracket is None:
            items = [e for item in root.items for e in self._items_of(item)]
            return Tuple(tuple(items), Meta(hints=("bare",), span=root.span))
        return self._item(root)

    def _items_of(self, raw: Raw) -> tuple[Expr, ...]:
        """One item of a list, or the equations that ``F_1 = F_2 = 1`` stands
        for."""
        item = self._item(raw)
        return item.items if isinstance(item, And) and item.hints() == ("system",) else (item,)

    def _system(self, raw: RSystem) -> Expr:
        """``\\begin{cases} … \\end{cases}``: ``and`` of its lines, each a
        relation (one line alone is that relation)."""
        items: list[Expr] = []
        for row in raw.rows:
            r = strip(row)
            if not isinstance(r, RRel):
                raise ParseError(
                    "Each line of a system must be an equation or an inequality, "
                    "such as `x + y = 5`.",
                    r.span,
                    "parse-system-row",
                )
            items.extend(self._items_of(r))
        if len(items) == 1:
            return items[0]
        return And(tuple(items), Meta(hints=("system",), span=raw.span))

    def _item(self, raw: Raw) -> Expr:
        r = strip(raw)
        if isinstance(r, RRel):  # one relation, at the top or as a list item
            return self._relation(r)
        if isinstance(r, RText):
            return Claim(r.phrase, (self._item(r.body),), Meta(span=r.span))
        if isinstance(r, RTuple):
            return self._point(r)
        if isinstance(r, RInterval):
            return self._interval(r)
        return self.ir(r)

    def _interval(self, r: RInterval) -> Interval:
        """``[-\\pi, \\pi]`` after the function of a Fourier series"""
        if self.task not in SERIES_TASKS:
            raise ParseError(
                "Write the interval with its variable, as in `-1 \\le x \\le 2` or "
                "`x \\in [-1, 2]`.",
                r.span,
                "parse-unsupported",
            )
        return Interval(self.ir(r.lo), self.ir(r.hi), r.left_open, r.right_open, Meta(span=r.span))

    def _relation(self, r: RRel) -> Expr:
        """``a rel b``; a chain ``a < x \\le b`` is ``a < x and x \\le b``;
        ``a \\equiv b`` is the claim ``identity`` (ADR-0018 §2), and
        ``x = 0^+`` the claim ``from_right`` (ADR-0019 §3)."""
        if r.rel == "===":
            return Claim("identity", (self.ir(r.lhs), self.ir(r.rhs)), Meta(span=r.span))
        if r.side is not None:
            kind = "from_right" if r.side == "+" else "from_left"
            return Claim(kind, (self.ir(r.lhs), self.ir(r.rhs)), Meta(span=r.span))
        node = _RELATION_NODES[r.rel]
        if isinstance(r.lhs, RRel) and r.rel == "=":  # F_1 = F_2 = 1
            value = self._side(r.rhs)
            named: list[Expr] = []
            chain: Raw = r.lhs
            while isinstance(chain, RRel):
                named.append(self._side(chain.rhs))
                chain = chain.lhs
            named.append(self._side(chain))
            equal = tuple(Eq(e, value, Meta(span=r.span)) for e in reversed(named))
            return And(equal, Meta(hints=("system",), span=r.span))
        if isinstance(r.lhs, RRel):
            first = r.lhs
            middle = self.ir(first.rhs)
            left = _RELATION_NODES[first.rel](self.ir(first.lhs), middle, Meta(span=first.span))
            right = node(middle, self.ir(r.rhs), Meta(span=(first.rhs.span[0], r.span[1])))
            return And((left, right), Meta(span=r.span))
        if r.rel == "=" and (isinstance(strip(r.rhs), RTransform) or self._is_definition(r.lhs)):
            return Eq(self._name(r.lhs), self.ir(r.rhs), Meta(span=r.span))
        if r.rel == "=":
            return Eq(self._side(r.lhs), self._side(r.rhs), Meta(span=r.span))
        return node(self.ir(r.lhs), self.ir(r.rhs), Meta(span=r.span))

    def _is_definition(self, raw: Raw) -> bool:
        """``x[n]`` in ``x[n] = 2^n``, after a transform or a recurrence with ``x[n]``, and
        ``x(t)`` after a transform with ``x(t)``"""
        found = value_call(raw)
        name = None if found is None else _letter_name(found[0])
        if found is None or name in self.called:
            return False
        return found[1].span in self.square or name in self.transformed

    def _name(self, raw: Raw) -> Expr:
        """``Y(s)`` in ``Y(s) = \\mathcal{L}\\{y(t)\\}``: a name with its variable"""
        found = value_call(raw)
        name = _letter_name(found[0]) if found is not None else None
        if found is None or name is None or _letter_name(strip(found[1].inner)) is None:
            return self.ir(raw)
        where = (found[0].span[0], found[1].span[1])
        if self._as_product(name, (found[1].inner,), where):
            return self.ir(raw)
        call = self._apply(name, (found[1].inner,), where)
        square = found[1].span in self.square
        return replace(call, meta=Meta(hints=(BRACKETS,), span=where)) if square else call

    def _side(self, raw: Raw) -> Expr:
        """One side of an equation: in a list with a differential equation, ``y(0)``
        is the value of ``y`` at 0, not a product (ADR-0020 §3)."""
        found = value_call(raw) if self.has_values else None
        if found is None:
            return self.ir(raw)
        f, group = found
        name = _letter_name(f)
        if name not in self.deps or name in vocab.FUNCTION_LETTERS:
            return self.ir(raw)
        if any(n == self.deps[name] or n in self.deps for n in _letters(group)):
            return self.ir(raw)
        return Apply(name, (self.ir(group.inner),), Meta(span=(f.span[0], group.span[1])))

    def _point(self, raw: RTuple) -> Tuple:
        _check_commas(raw)
        items: list[Expr] = []
        for item in raw.items:
            s = strip(item)
            items.append(self._point(s) if isinstance(s, RTuple) else self.ir(s))
        return Tuple(tuple(items), Meta(span=raw.span))

    def _sequences(self) -> dict[str, Span]:
        """The letters read as whole numbers because they run to infinity in
        a limit. The variable of an integral or a derivative is real."""
        if self.override(SEQUENCE, "real"):
            return {}
        s = self.survey
        return {n: span for n, span in s.sequences.items() if n not in s.calculus}

    def _called(self, raw: Raw) -> dict[str, list[str]]:
        """The letters read as sequences written as functions, ``T(n)``."""
        found = _called_sequences(raw)
        if self.override(SEQUENCE_CALL, "product"):
            for name in found:
                self.assume(SEQUENCE_CALL, (("fn", name),), raw.span, chosen="product")
            return {}
        return found

    def finish(self, expr: Expr) -> None:
        """Checks and assumptions that need the whole input."""
        for name, span in self.survey.sequences.items():
            if name in self.survey.calculus or name in self.survey.whole:
                continue
            if self.sequences and not _repeats(expr, name):
                continue  # the limit is the same for real values
            self.assume(
                SEQUENCE,
                (("var", name),),
                span,
                chosen="whole" if self.sequences else "real",
            )
        if self.d_variable and self.survey.differentials:
            var, where = self.survey.differentials[0]
            self.assume(DIFFERENTIAL, (("var", var),), where)

    def ir(self, raw: Raw) -> Expr:
        raw = strip(raw)  # brackets group; they create no node
        meta = Meta(span=raw.span)
        if isinstance(raw, RNum):
            if "." in raw.text:
                return Dec(raw.text, meta)
            return Int(int(raw.text), meta)
        if isinstance(raw, RLetter):
            return self._letter(raw)
        if isinstance(raw, RIndexed):
            written = Meta(hints=(SUBSCRIPT,), span=raw.span)
            return Apply(raw.name, (self.ir(raw.index),), written)
        if isinstance(raw, RAtom):
            return self._atom(raw)
        if isinstance(raw, RNeg):
            return Neg(self.ir(raw.arg), meta)
        if isinstance(raw, RSum):
            terms = [self.ir(raw.first)]
            for sign, sign_span, term in raw.rest:
                t = self.ir(term)
                terms.append(Neg(t, Meta(span=(sign_span[0], term.span[1]))) if sign == "-" else t)
            return Add(tuple(terms), meta)
        if isinstance(raw, RProduct):
            return self._divide(self._items(raw.factors, raw.ops), raw.span)
        if isinstance(raw, RPow):
            numbered = _numbered_prime(raw, self.numbered)
            if numbered is not None:
                return self._prime(numbered)
            return Pow(self.ir(raw.base), self.ir(raw.exp), meta)
        if isinstance(raw, RDifferential):
            return self._differential(raw)
        if isinstance(raw, RFrac):
            quotient = self._differential_quotient(raw)
            return quotient or Frac(self.ir(raw.num), self.ir(raw.den), meta)
        if isinstance(raw, RRoot):
            index = self.ir(raw.index) if raw.index is not None else Int(2)
            return Root(self.ir(raw.radicand), index, meta)
        if isinstance(raw, RCall):
            return _mul(self._call(raw), raw.span)
        if isinstance(raw, RDeriv):
            hints = ("partial",) if raw.partial else ()
            var = self._var(raw.var)
            return Derivative(
                self.ir(raw.operand), var, raw.order, Meta(hints=hints, span=raw.span)
            )
        if isinstance(raw, RPrime):
            return self._prime(raw)
        if isinstance(raw, RTransform):
            return self._transform(raw)
        if isinstance(raw, RConvolution):
            return self._convolution(raw)
        if isinstance(raw, RSwitch):
            return self._switch(raw)
        if isinstance(raw, RPieces):
            return self._pieces(raw)
        if isinstance(raw, RAt):
            return At(self.ir(raw.expr), self._var(raw.var), self.ir(raw.point), meta)
        if isinstance(raw, RIntegral):
            lower = self.ir(raw.lower) if raw.lower is not None else None
            upper = self.ir(raw.upper) if raw.upper is not None else None
            end = end_of(raw)
            if end is not None:
                self.areas.append((raw.var.name, end))
            body = self.ir(raw.body)
            if end is not None:
                self.areas.pop()
            return Integral(body, self._var(raw.var), lower, upper, meta)
        if isinstance(raw, RLimit):
            point = self.ir(raw.point)
            return Limit(self.ir(raw.body), self._var(raw.var), point, raw.side, meta)
        if isinstance(raw, RBig):
            upper = self.ir(raw.upper) if raw.upper is not None else Const(ConstKind.INF)
            kind = Sum if raw.op == "sum" else Product
            return kind(self.ir(raw.body), self._var(raw.var), self.ir(raw.lower), upper, meta)
        if isinstance(raw, RFactorial):
            return Apply("factorial", (self.ir(raw.arg),), meta)
        if isinstance(raw, RBinom):
            return Apply("binomial", (self.ir(raw.top), self.ir(raw.bottom)), meta)
        if isinstance(raw, RAbs):
            return Apply("abs", (self.ir(raw.inner),), meta)
        if isinstance(raw, RRel):
            raise ParseError(
                "A relation such as `=` or `<` can only stand at the top level or as an "
                "item of a list such as `y=x^2,\\ x=1`, not inside brackets or arguments.",
                raw.op,
                "parse-misplaced-relation",
            )
        if isinstance(raw, RTuple):
            _check_commas(raw)
            raise ParseError(
                "A list or point such as `(1, 2)` cannot be part of an expression; write it "
                "as an item of a list, as in `x^2,\\ (1, 1)`.",
                raw.span,
                "parse-misplaced-list",
            )
        raise AssertionError(f"unexpected raw node {raw!r}")  # pragma: no cover - groups stripped

    # -- atoms -------------------------------------------------------------
    def _is_imaginary(self, raw: RLetter) -> bool:
        """``j`` in ``\\frac{1}{2 + j\\omega}``"""
        if not self.signals or "j" in (*self.survey.bound, *self.inside):
            return False
        variable = self.override(CONST_J, "variable")
        self.assume(CONST_J, (), raw.span, chosen="variable" if variable else None)
        return not variable

    def _letter(self, raw: RLetter) -> Expr:
        name = raw.name
        if name in self.deps:
            return self._dependent(name, raw.span)
        if name == "j" and self._is_imaginary(raw):
            return Const(ConstKind.I, Meta(span=raw.span))
        if name in self.functions:  # \\mathcal{L}\\{f\\}
            hints = ("dependent",)
            return Apply(name, (self._sym(self.inside[-1], None),), Meta(hints, raw.span))
        if name in SWITCH_NAMES:
            shown = self.source[raw.span[0] : raw.span[1]]
            raise ParseError(
                f"Write what `{shown}` depends on in brackets, as in `{shown}(t-2)`.",
                raw.span,
                "parse-missing-operand",
            )
        letter, _, number = name.partition("_")
        if number.isdigit() and letter in self.survey.indexed:  # a_0 next to a_n
            written = Meta(hints=(SUBSCRIPT,), span=raw.span)
            return Apply(letter, (Int(int(number)),), written)
        reading = LETTER_CONSTANTS.get(name)
        if reading is not None:
            kind, rule = reading
            if name not in self.survey.bound and name not in self.survey.indices:
                if self.override(rule, "variable"):
                    self.assume(rule, (), raw.span, chosen="variable")
                else:
                    self.assume(rule, (), raw.span)
                    return Const(kind, Meta(span=raw.span))
        if name == "d":
            self.d_variable = True
        return self._sym(name, raw.span)

    def _atom(self, raw: RAtom) -> Expr:
        if raw.name == "partial":
            raise ParseError(
                "Write a partial derivative as `\\frac{\\partial}{\\partial x}` followed by the "
                "expression, or as `\\partial_x`.",
                raw.span,
                "parse-partial-form",
            )
        if raw.name in self.deps:
            return self._dependent(raw.name, raw.span)
        const = ATOM_CONSTANTS.get(raw.name)
        if const is not None:
            return Const(const, Meta(span=raw.span))
        return self._sym(raw.name, raw.span)

    def _sym(self, name: str, span: Span | None) -> Sym:
        """The variable ``name``: a whole number when it is the index of a
        sum or product, or stands in its bounds, in a factorial, in a
        binomial coefficient or in the index of a sequence (ADR-0019 §3); else
        a real number."""
        domain = Domain.INTEGER if name in self.whole else Domain.REAL
        return Sym(name, domain, Meta(span=span))

    def _dependent(self, name: str, span: Span) -> Apply:
        """``y`` standing for ``y(x)`` (``f`` for ``f(x)`` when ``f'`` occurs)."""
        hints = () if name in vocab.FUNCTION_LETTERS else ("dependent",)
        return Apply(name, (self._sym(self.deps[name], None),), Meta(hints=hints, span=span))

    def _var(self, var: RLetter | RAtom) -> Sym:
        """A bound variable (``e`` and ``i`` included)."""
        return self._sym(var.name, var.span)

    # -- products --------------------------------------------------------
    def _items(self, factors: tuple[Raw, ...], ops: tuple[str, ...]) -> list[_Item]:
        """The factors as IR with the operator before each and their spans,
        after reading function calls (``f(x)``, ``f'(x)``, ``f^2(x)``) and
        mixed numbers."""
        out: list[_Item] = []
        i, n = 0, len(factors)
        while i < n:
            op = ops[i - 1] if i else "juxt"
            f = factors[i]
            after = ops[i] if i + 1 < n else "juxt"
            if n > 1 and self._is_divided(f) and after not in ("slash", "div"):
                i += 1  # M dx + N dy = 0 is divided by dx
                continue
            if i + 1 < n and ops[i] == "juxt":
                g = factors[i + 1]
                self._factorial_call(f, g)
                joined = self._call_of(f, g)
                if joined is None:
                    joined = self._mixed(f, g)
                if joined is not None:
                    out.append((op, joined, (f.span[0], g.span[1])))
                    i += 2
                    continue
            if isinstance(f, RCall):
                (first, where), *more = self._call(f)
                out.append((op, first, where))
                out.extend(("juxt", e, w) for e, w in more)
            else:
                out.append((op, self.ir(f), f.span))
            i += 1
        return out

    def _factorial_call(self, f: Raw, g: Raw) -> None:
        """``f(n)!`` is neither ``f(n!)`` nor ``f`` times ``n!`` for sure."""
        while isinstance(g, (RPow, RPrime)):
            g = g.base
        if not (isinstance(g, RFactorial) and isinstance(g.arg, (RGroup, RTuple))):
            return
        if g.arg.bracket != "(":
            return
        name = _letter_name(f.base if isinstance(f, (RPrime, RPow)) else f)
        if name is not None and (name in vocab.FUNCTION_LETTERS or name in self.deps):
            where = (f.span[0], g.span[1])
            raise ParseError(
                f"It is not clear what `!` belongs to in `{self.source[where[0] : where[1]]}`: "
                "put the function or its argument in brackets.",
                where,
                "parse-factorial-scope",
            )

    def _divide(self, items: list[_Item], span: Span) -> Expr:
        """Group ``/`` and ``\\div`` left to right; the denominator is the one
        factor after the slash (``1/2x`` = ``\\frac{1}{2}x``, assumption
        ``slash-scope``)."""
        if all(op not in ("slash", "div") for op, _, _ in items):
            return _mul([(e, w) for _, e, w in items], span)
        current: list[_Factor] = [(items[0][1], items[0][2])]
        j = 1
        while j < len(items):
            op, e, w = items[j]
            j += 1
            if op not in ("slash", "div"):
                current.append((e, w))
                continue
            slope = [(d, w1) for d, w1 in current if self.form and isinstance(d, Derivative)]
            num = _mul([f for f in current if f not in slope] or [(Int(1), current[0][1])])
            den: list[_Factor] = [(e, w)]
            if j < len(items) and items[j][0] == "juxt":
                k = j
                while k < len(items) and items[k][0] == "juxt":
                    k += 1
                where = (current[0][1][0], items[k - 1][2][1])
                whole = self.override(SLASH_SCOPE, "product")
                written = self.source[where[0] : where[1]]
                chosen = "product" if whole else None
                self.assume(SLASH_SCOPE, (("written", written),), where, chosen=chosen)
                if whole:
                    den.extend((e2, w2) for _, e2, w2 in items[j:k])
                    j = k
            hints = ("slash",) if op == "slash" else ()
            frac_span = (current[0][1][0], den[-1][1][1])
            quotient = Frac(num, _mul(den), Meta(hints=hints, span=frac_span))
            current = [(quotient, frac_span), *slope]  # x dy/y as (x/y)(dy/dx)
        return _mul(current, span)

    def _mixed(self, f: Raw, g: Raw) -> Expr | None:
        """``2\\frac{1}{2}``: records ``mixed-number``; the mixed reading
        ``2+\\frac{1}{2}`` if overridden, else None (a product)."""
        if not (isinstance(f, RNum) and "." not in f.text and isinstance(g, RFrac)):
            return None
        num, den = strip(g.num), strip(g.den)
        if not all(isinstance(r, RNum) and "." not in r.text for r in (num, den)):
            return None
        assert isinstance(num, RNum) and isinstance(den, RNum)
        where = (f.span[0], g.span[1])
        mixed = self.override(MIXED_NUMBER, "mixed")
        params = (("whole", f.text), ("numerator", num.text), ("denominator", den.text))
        self.assume(MIXED_NUMBER, params, where, chosen="mixed" if mixed else None)
        if not mixed:
            return None
        return Add((self.ir(f), self.ir(g)), Meta(span=where))

    # -- function calls ----------------------------------------------------
    def _call_of(self, f: Raw, g: Raw) -> Expr | None:
        """``f(x)``, ``f(x, y)``, ``f'(x)``, ``f^2(x)`` (and ``f(x)^2``,
        ``f(x)'``) written as the factors ``f``, ``g``; None if not a call.

        Calls are ``f g h F G`` before a bracket, a dependent variable before
        its own variable (``y(x)``) and a primed letter before a variable or a
        constant (``y'(0)``); anything else is a product (docs/04 §2).
        """
        found = _call_core(g)
        if found is None:
            return None
        group, wraps = found
        args = group.items if isinstance(group, RTuple) else (group.inner,)
        where = (f.span[0], group.span[1])
        f = _numbered_prime(f, (*vocab.FUNCTION_LETTERS, *self.numbered)) or f
        call: Expr
        special = self._element_call(f, args, where) or self._special_letter_call(f, group, where)
        special = special or self._bessel_call(f, args, where)
        if isinstance(group, RTuple) and not group.commas and special is None:
            _check_commas(group)
        if special is not None:
            if special is _PRODUCT:
                return None
            call = special
            if isinstance(call, Apply) and call.fn in self.called and self._in_square(group):
                call = replace(call, meta=Meta(hints=(CALL, BRACKETS), span=where))
        elif isinstance(f, RPrime):
            name = _letter_name(f.base)
            if name is None or not self._prime_call(name, args):
                return None
            call = self._derivative_call(name, f, args, where)
        elif isinstance(f, RPow):
            name = _letter_name(f.base)
            if name not in vocab.FUNCTION_LETTERS:
                return None
            assert name is not None
            if _is_minus_one(f.exp):
                raise ParseError(
                    f"Inverse functions such as `{_tex(name)}^{{-1}}(x)` come in a later "
                    "version (Phase 4).",
                    where,
                    "parse-unsupported",
                )
            braced = f.exp.inner if isinstance(f.exp, RGroup) and f.exp.bracket == "{" else f.exp
            if isinstance(braced, RGroup) and braced.bracket == "(":  # f^{(n)}(x)
                raise ParseError(
                    "Write the order of a derivative as a whole number, as in "
                    f"`{_tex(name)}^{{(4)}}(x)`.",
                    f.exp.span,
                    "parse-unsupported",
                )
            if self._as_product(name, args, where):
                return None
            self.assume(FN_POWER, (("fn", name),), where)
            power = self.ir(f.exp)
            call = Pow(self._apply(name, args, where), power, Meta(hints=("fn_power",), span=where))
        else:
            name = _letter_name(f)
            if name is None:
                return None
            if not (self._is_call(name, args) or self._is_other_call(name, args, where)):
                return None
            if group.span in self.square:
                self.assume(_SQUARE_CALL, (("fn", name),), where)
            elif self._as_product(name, args, where):
                return None
            call = self._apply(name, args, where)
            if isinstance(call, Apply) and self._in_square(group):
                call = replace(call, meta=Meta(hints=(BRACKETS,), span=where))
        for wrap in reversed(wraps):
            around = (f.span[0], wrap.span[1])
            if isinstance(wrap, RPow):
                call = Pow(call, self.ir(wrap.exp), Meta(span=around))
            else:
                call = self._expression_prime(call, wrap.order, around)
        return call

    def _element_call(self, f: Raw, args: tuple[Raw, ...], where: Span) -> Expr | None:
        """``T(n-1)`` for a sequence ``T``."""
        name = _letter_name(f)
        if name is None or name not in self.called or len(args) != 1:
            return None
        if where[1] in {span[1] for span in self.square}:
            self.assume(_SQUARE_CALL, (("fn", name),), where)
        else:
            self.assume(SEQUENCE_CALL, (("fn", name),), where)
        return Apply(name, (self.ir(args[0]),), Meta(hints=(CALL,), span=where))

    def _special_letter_call(self, f: Raw, group: RGroup | RTuple, where: Span) -> Expr | None:
        """``F(\\varphi \\mid m)``, ``E(\\varphi \\mid m)`` (italic letters, with the
        bar), ``\\psi(x)`` (digamma) and ``\\psi^{(n)}(x)`` (polygamma), and ``\\zeta(s)``
        when ζ is not a letter somewhere else (``2\\zeta\\omega``); the
        :data:`_PRODUCT` marker when the client chose the product reading of
        ``\\psi(x)``; None for anything else."""
        if isinstance(group, RTuple):
            name = _letter_name(f)
            if group.seps == ("|",) and name in ("F", "E") and name not in self.deps:
                phi, m = (self.ir(item) for item in group.items)
                fn = "EllipticF" if name == "F" else "EllipticE"
                return Apply(fn, (phi, m), Meta(span=where))
            return None
        order: Raw | None = None
        if isinstance(f, RPow):
            braced = f.exp.inner if isinstance(f.exp, RGroup) and f.exp.bracket == "{" else f.exp
            if not (isinstance(braced, RGroup) and braced.bracket == "("):
                return None
            order, f = braced.inner, f.base
        if not isinstance(f, RAtom) or f.name not in ("psi", "zeta") or f.name in self.deps:
            return None
        if f.name == "zeta" and (order is not None or self.damping):
            return None
        if self._as_product(f.name, (group.inner,), where):
            return _PRODUCT
        arg = self.ir(group.inner)
        if f.name == "zeta":
            return Apply("zeta", (arg,), Meta(span=where))
        if order is None:
            return Apply("digamma", (arg,), Meta(span=where))
        return Apply("polygamma", (self.ir(order), arg), Meta(span=where))

    def _bessel_call(self, f: Raw, args: tuple[Raw, ...], where: Span) -> Expr | None:
        """``J_0(3t)``, ``J_n^2(x)`` and ``J_0'(x)`` (:mod:`incal.parse.bessel`)"""
        base = f.base if isinstance(f, (RPow, RPrime)) else f
        order = order_of(base)
        if order is None or not self.has_j or len(args) != 1:
            return None
        product = self.override(BESSEL, "product")
        written = (("fn", self._written(base)),)
        self.assume(BESSEL, written, where, chosen="product" if product else None)
        if product:
            return _PRODUCT
        n, u = self.ir(order), self.ir(args[0])
        if isinstance(f, RPrime):
            letter = _letter_name(strip(args[0]))
            x = self._sym(letter or "x", None)
            slope = Derivative(Apply("besselj", (n, x)), x, f.order, self._primed(f, where))
            return slope if letter else At(slope, x, u, Meta(span=where))
        call = Apply("besselj", (n, u), Meta(span=where))
        if isinstance(f, RPow):
            self.assume(FN_POWER, (("fn", self._written(base)),), where)
            return Pow(call, self.ir(f.exp), Meta(span=where))
        return call

    def _is_call(self, name: str, args: tuple[Raw, ...]) -> bool:
        if name in vocab.FUNCTION_LETTERS:
            return True
        return (
            name in self.deps and len(args) == 1 and _letter_name(strip(args[0])) == self.deps[name]
        )

    def _is_other_call(self, name: str, args: tuple[Raw, ...], where: Span) -> bool:
        """In a differential equation, ``P(x)`` is a function of the variable, and
        ``y(x-1)`` a value of ``y`` when ``y`` is written ``y(x)`` everywhere else;
        beside a bare ``y`` it is a product (assumption ``value-product``)."""
        if len(args) == 1 and self.inside and self._is_transformed(name, args[0], where):
            return True
        if not self.differential or len(args) != 1:
            return False
        if name not in self.deps:
            variables = self.deps.values()
            return name not in variables and _letter_name(strip(args[0])) in variables
        if name in self.unknown and any(is_place(name, args[0], v, t) for v, t in self.areas):
            return True
        used = _letters(args[0])
        if self.deps[name] not in used or name in used:
            return False
        s = self.survey
        if name in s.explicit and name not in s.alone and name not in s.bare:
            return True
        call = self.override(VALUE_PRODUCT, "call")
        written = (("fn", name), ("argument", self._written(args[0])))
        self.assume(VALUE_PRODUCT, written, where, chosen="call" if call else None)
        return call

    def _is_transformed(self, name: str, arg: Raw, where: Span) -> bool:
        """``y(t)`` inside ``\\mathcal{L}\\{…\\}`` is a function, and ``y(t-2)`` for the usual
        letters of functions; ``k(t-2)`` is a product."""
        variable = self.inside[-1]
        if name == variable:
            return False
        if name in self.deps and (  # y(t-2) beside y'(t)
            self.equations or self.deps[name] != variable or name in _letters(arg)
        ):
            return False
        if name in self.discrete:
            return True
        if _letter_name(strip(arg)) != variable and not (
            name in FUNCTION_NAMES and variable in _letters(arg)
        ):
            return False
        product = self.override(TRANSFORM_FUNCTION, "product")
        if not product:
            self.transformed.add(name)
        self.assume(
            TRANSFORM_FUNCTION, (("fn", name),), where, chosen="product" if product else None
        )
        return not product

    def _transform(self, raw: RTransform) -> Expr:
        """``\\mathcal{L}\\{f(t)\\}(s)``; the letters that are not written are the usual ones
        (:mod:`incal.ir.transforms`)."""
        variable = _variable_of(raw)
        body, meta = strip(raw.body), Meta(span=raw.span)
        kind = raw.kind
        if (
            self.task in TRANSFORMS
            and family(self.task) == family(kind) == "fourier"
            and is_inverse(self.task) == is_inverse(kind)
        ):
            kind = self.task  # the definition that the client asked for
        self.inside.append(variable)
        self.kinds.append(raw.kind)
        names = _letters(body)
        if variable not in names and not any(n in self.deps for n in names):
            self.functions = [n for n in names if n in FUNCTION_NAMES or n in BARE_FUNCTIONS]
        expr = self.ir(body)
        self.functions = []
        self.inside.pop()
        self.kinds.pop()
        if raw.target is not None:
            target = self.ir(raw.target)
        else:
            target = self._sym(default_target(kind, [*names, variable]), None)
        return Transform(kind, expr, self._sym(variable, None), target, meta)

    def _convolution(self, raw: RConvolution) -> Expr:
        """``f(t) * g(t)`` as ``\\int_0^t f(\\tau)g(t-\\tau)\\,d\\tau``, over the whole line
        in a Fourier transform, as ``\\sum_{k=0}^n f(k)g(n-k)`` in a Z transform"""
        t = self._sym(self.inside[-1], None)
        kind = self.kinds[-1] if self.kinds else self.task
        parts = []
        for side in (raw.left, raw.right):
            name = inner.name if isinstance(inner := strip(side), RLetter) else ""
            is_function = name != t.name and name in (*FUNCTION_NAMES, *BARE_FUNCTIONS)
            parts.append(Apply(name, (t,)) if is_function else self.ir(side))
        f, g = parts
        used = {x.name for e in (f, g) for _, x in e.walk() if isinstance(x, Sym)}
        choices = ("k", "m", "l", "p") if kind == "z_transform" else ("tau", "v", "w", "p", "q")
        whole = Domain.INTEGER if kind == "z_transform" else Domain.REAL
        v = Sym(next(n for n in choices if n not in used), whole)
        first, second = substitute(f, {t: v}), substitute(g, {t: Add((t, Neg(v)))})
        inside, meta = Mul((first, second), Meta(span=raw.span)), Meta(span=raw.span)
        if kind == "z_transform":
            return Sum(inside, v, Int(0), t, meta)
        if family(kind) == "fourier":
            return Integral(inside, v, Neg(Const(ConstKind.INF)), Const(ConstKind.INF), meta)
        return Integral(inside, v, Int(0), t, meta)

    def _is_discrete(self) -> bool:
        """The place is in a signal ``x[n]`` of a Z transform, or in its definition."""
        if self.kinds:
            return self.kinds[-1] == "z_transform"
        return self.task == "z_transform" or (self.of_signals and self.task != _OF_Z)

    def _in_square(self, group: Raw) -> bool:
        """``x[n]``, also for ``x(n)`` in a Z transform"""
        return self._is_discrete() or group.span in self.square

    def _switch(self, raw: RSwitch) -> Expr:
        """The unit step function or the unit impulse (:mod:`incal.parse.switches`)."""
        arg = self.ir(raw.arg)
        hints: tuple[str, ...] = (BRACKETS,) if self._is_discrete() else ()
        if raw.index is not None:
            place = self.ir(raw.index)
            if place != Int(0):
                arg = Add((arg, Neg(place)))
            hints = (*hints, INDEX)
        if raw.kind == "impulse":
            args = (arg, Int(raw.order)) if raw.order else (arg,)
            return Apply("impulse", args, Meta(hints=hints, span=raw.span))
        return Apply("step", (arg,), Meta(hints=(f"step-{raw.style}", *hints), span=raw.span))

    def _pieces(self, raw: RPieces) -> Expr:
        pieces = [
            (self.ir(value), self._condition(condition))
            for value, condition in zip(raw.values, raw.conditions, strict=True)
        ]
        return Piecewise(tuple(pieces), Meta(span=raw.span))

    def _condition(self, raw: Raw | None) -> Expr:
        if raw is None:
            return Claim("otherwise", ())
        r = strip(raw)
        if isinstance(r, RJoined):
            items = tuple(self._condition(i) for i in r.items)
            meta = Meta(span=r.span)
            return And(items, meta) if r.word == "and" else Or(items, meta)
        if not (isinstance(r, RRel) and r.rel not in ("===", "~=") and r.side is None):
            raise ParseError(
                "The condition of a piece is an equation or an inequality, such as `t \\ge 2`.",
                r.span,
                "parse-piece-form",
            )
        return self._relation(r)

    def _written(self, raw: Raw) -> str:
        return self.source[raw.span[0] : raw.span[1]]

    def _prime_call(self, name: str, args: tuple[Raw, ...]) -> bool:
        """``y'(…)`` is a value of the derivative: ``f'`` before anything,
        another letter before a variable or a constant (``y'(1+x)`` is a
        product, but not in ``\\mathcal{L}\\{y'(1+x)\\}``)."""
        if name in vocab.FUNCTION_LETTERS:
            return True
        if len(args) != 1:
            return False
        arg = strip(args[0])
        if self.inside and name in FUNCTION_NAMES and self.inside[-1] in _letters(arg):
            return True  # X'(z/2) inside a transform
        return _letter_name(arg) is not None or not _has_variables(arg)

    def _as_product(self, name: str, args: tuple[Raw, ...], where: Span) -> bool:
        """Record ``fn-call``; True if the client chose the product reading.
        ``f(x, y)`` is always a call."""
        if len(args) > 1:
            return False
        if self._is_number(name) and _has_variables(args[0]):  # h(L - x) beside hx
            product = not self.override(VALUE_PRODUCT, "call")
            written = (("fn", name), ("argument", self._written(args[0])))
            chosen = None if product else "call"
            self.assume(VALUE_PRODUCT, written, where, chosen=chosen)
            return product
        product = self.override(FN_CALL, "product")
        self.assume(FN_CALL, (("fn", name),), where, chosen="product" if product else None)
        return product

    def _is_number(self, name: str) -> bool:
        """The letter is a factor somewhere, ``hx``, and never written as a function:
        ``h(x)``, ``h'``"""
        s = self.survey
        as_function = (*s.explicit, *s.primed, *s.numbered, *s.declared, *self.deps)
        return name in s.factors and name not in as_function and not self.inside

    def _apply(self, name: str, args: tuple[Raw, ...], where: Span) -> Apply:
        own = name in self.deps and name not in vocab.FUNCTION_LETTERS
        own = own and _letter_name(strip(args[0])) == self.deps[name]  # y(x), not y(x - 1)
        hints = ("dependent",) if own else ()
        return Apply(name, tuple(self.ir(a) for a in args), Meta(hints=hints, span=where))

    def _derivative_call(self, name: str, f: RPrime, args: tuple[Raw, ...], where: Span) -> Expr:
        """``f'(x)`` → the derivative of ``f(x)``; ``f'(2)`` → that derivative
        at ``x = 2``."""
        if len(args) != 1:
            raise ParseError(
                "Derivatives of functions of several variables come in a later version (Phase 6).",
                where,
                "parse-unsupported",
            )
        hints = () if name in vocab.FUNCTION_LETTERS else ("dependent",)
        arg = strip(args[0])
        letter = _letter_name(arg)
        if self.differential and name in self.deps and letter != self.deps[name]:
            letter = None  # y'(a) = 1
        var = self._sym(letter if letter is not None else self.deps[name], None)
        function = Apply(name, (var,), Meta(hints=hints, span=where))
        derivative = Derivative(function, var, f.order, self._primed(f, where))
        if letter is not None:
            return derivative
        if self.differential and "dot" not in derivative.hints():  # y'(0), y a function of t
            derivative = Derivative(function, var, f.order, Meta(hints=("prime",), span=where))
        return At(derivative, var, self.ir(arg), Meta(span=where))

    def _call(self, raw: RCall) -> list[_Factor]:
        """``\\sin x``, ``\\sin^2 x``, ``\\sin^{-1} x``, ``\\log x``, ``\\log_b x``:
        the call, followed by the factors the ``factor`` reading of
        ``fn-arg-product`` moves out of the argument."""
        if isinstance(raw.arg, RTuple):
            special = self._special_call(raw, raw.arg)
            if special is not None:
                return special
            raise ParseError(
                f"`{self._shown(raw)}` takes one argument.",
                raw.arg.span,
                "parse-function-arity",
            )
        name = raw.name
        inverse = raw.sup is not None and _is_minus_one(raw.sup)
        reciprocal = False
        if inverse:
            target = vocab.INVERSE_NOTATION.get(name)
            if target is None:
                raise ParseError(
                    f"`^{{-1}}` after `{name}` is ambiguous; write `\\frac{{1}}{{…}}` for the "
                    "reciprocal.",
                    raw.name_span,
                    "parse-inverse-function",
                )
            reciprocal = self.override(INVERSE_TRIG, "reciprocal")
            params = (("fn", name), ("inverse", target))
            self.assume(INVERSE_TRIG, params, raw.span, chosen="reciprocal" if reciprocal else None)
            if not reciprocal:
                name = target
        base: Expr | None = None
        if name == "log":
            if raw.sub is None:
                natural = self.override(LOG_BASE_10, "natural")
                self.assume(LOG_BASE_10, (), raw.span, chosen="natural" if natural else None)
                if natural:
                    name = "ln"
                else:
                    base = Int(10, Meta(span=raw.name_span))
            else:
                base = self.ir(raw.sub)
        elif name == "lg":
            name = "log"
            base = Int(10, Meta(span=raw.name_span))
        elif name == "polylog":
            if raw.sub is None:
                raise ParseError(
                    "The polylogarithm needs its order as a subscript, for example "
                    "`\\operatorname{Li}_{2}(x)`.",
                    raw.name_span,
                    "parse-polylog-order",
                )
            base = self.ir(raw.sub)
        elif name == "expint" and raw.sub is not None:
            base = self.ir(raw.sub)  # E_n(x)
        arities = ARITIES.get(name)
        if arities is not None and 1 not in arities and base is None:
            raise ParseError(
                f"`{self._shown(raw)}` takes {' or '.join(str(k) for k in arities)} arguments"
                f"{_NOTATION.get(name, '')}.",
                raw.arg.span,
                "parse-function-arity",
            )
        exponent = None if raw.sup is None or (inverse and not reciprocal) else self.ir(raw.sup)
        arg, end, extra = self._argument(raw)
        span = (raw.span[0], end)
        call: Expr = Apply(name, (arg,) if base is None else (base, arg), Meta(span=span))
        if exponent is not None:
            hints = () if reciprocal else ("fn_power",)
            call = Pow(call, exponent, Meta(hints=hints, span=span))
        return [(call, span), *extra]

    def _shown(self, raw: RCall) -> str:
        return self.source[raw.name_span[0] : raw.name_span[1]] or raw.name

    def _special_call(self, raw: RCall, args: RTuple) -> list[_Factor] | None:
        """A special function with its argument list (``\\Gamma(a, x)``,
        ``\\Pi(n; \\varphi \\mid m)``, ``{}_2F_1(a, b; c; z)``), or None when
        ``raw`` takes one argument. Elliptic integrals need the bar (a comma
        could mean the modulus ``k``); a wrong list is a ParseError."""
        name = "uppergamma" if raw.name == "Gamma" else raw.name
        forms = _ARGUMENT_LISTS.get(name)
        if forms is None:
            return None
        if raw.sub is not None or args.seps not in forms:
            raise ParseError(
                f"`{self._shown(raw)}` takes its arguments as in {_NOTATION_EXAMPLES[name]}.",
                args.span,
                "parse-function-arity",
            )
        call: Expr = Apply(name, tuple(self.ir(item) for item in args.items), Meta(span=raw.span))
        if raw.sup is not None:
            call = Pow(call, self.ir(raw.sup), Meta(span=raw.span))
        return [(call, raw.span)]

    def _argument(self, raw: RCall) -> tuple[Expr, int, list[_Factor]]:
        """The argument of ``raw``, where it ends, and the factors moved out
        of it by the ``factor`` reading of ``fn-arg-product``."""
        arg = raw.arg
        negated = isinstance(arg, RNeg) and isinstance(arg.arg, RProduct)
        product = arg.arg if isinstance(arg, RNeg) and negated else arg
        if raw.parenthesized or not isinstance(product, RProduct):
            return self.ir(arg), raw.span[1], []
        items = [(e, w) for _, e, w in self._items(product.factors, product.ops)]
        extra: list[_Factor] = []
        after: list[_Factor] = []
        slopes = [k for k, (e, _) in enumerate(items) if k and self._is_slope(e)]
        if slopes:  # \cos x y': the derivative of the function ends the argument
            items, after = items[: slopes[0]], items[slopes[0] :]
        letters = [k for k, (e, _) in enumerate(items) if not isinstance(e, (Int, Dec))]
        if len(letters) >= 2:  # \sin x y: more than one non-number factor
            factor = self.override(FN_ARG_PRODUCT, "factor")
            chosen = "factor" if factor else None
            self.assume(FN_ARG_PRODUCT, (("fn", raw.name),), raw.span, chosen=chosen)
            if factor:
                items, extra = items[: letters[0] + 1], items[letters[0] + 1 :]
        extra += after
        end = items[-1][1][1]
        inner = _mul(items, None if extra else product.span)
        if negated:
            return Neg(inner, Meta(span=(arg.span[0], end))), end, extra
        return inner, end, extra

    def _is_slope(self, e: Expr) -> bool:
        """``y'``, ``(y')^2`` or ``\\frac{d^2y}{dx^2}`` in a differential equation"""
        slope = e.base if isinstance(e, Pow) else e
        if not (self.differential and isinstance(slope, Derivative)):
            return False
        return isinstance(slope.expr, Apply) and slope.expr.fn in self.deps

    # -- primes ------------------------------------------------------------
    def _chosen_variable(self, options: list[str], where: Span) -> str | None:
        """The ``prime-variable`` override, if given; it must be one of
        ``options``."""
        wanted = self.overrides.get(PRIME_VARIABLE.id)
        if wanted is None or wanted in options:
            return wanted
        listed = " or ".join(f"`{_tex(o)}`" for o in options)
        raise ParseError(
            f"`{wanted}` is not a variable this prime can refer to; choose {listed}.",
            where,
            "parse-bad-override",
        )

    def _prime(self, raw: RPrime) -> Expr:
        name = _letter_name(raw.base)
        if name is not None and name in self.deps:
            var = self._sym(self.deps[name], None)
            meta = self._primed(raw, raw.span)
            return Derivative(self._dependent(name, raw.base.span), var, raw.order, meta)
        return self._expression_prime(self.ir(raw.base), raw.order, raw.span)

    def _primed(self, raw: RPrime, where: Span) -> Meta:
        """A differential equation written with primes or dots is printed that way
        (``y'(t) = y(t)`` as ``\\frac{dy}{dt} = y``, to show the variable; not next to
        ``x'``, which shows it), and so is a transform."""
        name = _letter_name(raw.base)
        var = None if name is None else self.deps.get(name)
        shown = raw.dots or var is None or var in map(_usual_variable, self.deps)
        shown = shown or bool(self.inside)  # \\mathcal{L}\\{y''\\}
        if not (self.differential or self.inside):
            return Meta(span=where)
        if not shown:
            return Meta(hints=("written-prime",), span=where)
        hint = "dot" if raw.dots and raw.order <= MAX_DOTS else "prime"
        return Meta(hints=(hint,), span=where)

    def _is_divided(self, raw: Raw) -> bool:
        """The differential of the variable, by which an equation such as
        ``M\\,dx + N\\,dy = 0`` is divided."""
        if not isinstance(raw, RDifferential) or self.form is None:
            return False
        return raw.var.name == self.form[1]

    def _differential(self, raw: RDifferential) -> Expr:
        """``dy`` as ``\\frac{dy}{dx}``, ``dx`` as 1."""
        if self._is_divided(raw):
            return Int(1, Meta(span=raw.span))
        name = raw.var.name
        var = self._sym(self.deps[name], None)
        return Derivative(self._dependent(name, raw.span), var, 1, Meta(span=raw.span))

    def _differential_quotient(self, raw: RFrac) -> Expr | None:
        """``\\frac{x\\,dy}{y}`` as ``\\frac{x}{y}\\frac{dy}{dx}``."""
        num = strip(raw.num)
        factors = num.factors if isinstance(num, RProduct) else (num,)
        if self.form is None or (isinstance(num, RProduct) and num.ops != ("juxt",) * len(num.ops)):
            return None
        found = [i for i, f in enumerate(factors) if isinstance(f, RDifferential)]
        if not found or self._is_divided(factors[found[0]]):
            return None
        i = found[0]
        rest = (*factors[:i], *factors[i + 1 :])
        meta = Meta(span=raw.span)
        top: Expr = Int(1, Meta(span=factors[i].span))
        if rest:
            top = self._divide(self._items(rest, ("juxt",) * (len(rest) - 1)), raw.num.span)
        return Mul((Frac(top, self.ir(raw.den), meta), self.ir(factors[i])), meta)

    def _expression_prime(self, expr: Expr, order: int, where: Span) -> Derivative:
        """``(…)'``: the derivative with respect to ``x``, else ``t``, else the
        only variable (assumption ``prime-variable`` when there was a choice)."""
        names = _free_names(expr)
        main = [c for c in ("x", "t") if c in names]
        var: str | None = main[0] if main else (names[0] if len(names) == 1 else None)
        if not names:  # (3)': x, or t when x is itself a function here
            var = "t" if "x" in self.deps else "x"
        if len(names) > 1:
            var = self._chosen_variable(names, where) or var
        if var is None:
            listed = ", ".join(f"`{_tex(n)}`" for n in names)
            raise ParseError(
                f"Which variable? This expression has several ({listed}); write the "
                f"derivative as `\\frac{{d}}{{d{_tex(names[0])}}}(…)`.",
                where,
                "parse-prime-variable",
            )
        if len(names) > 1:
            alternatives = tuple(n for n in names if n != var)
            self.assume(
                PRIME_VARIABLE, (("var", var),), where, chosen=var, alternatives=alternatives
            )
        return Derivative(expr, Sym(var), order, Meta(span=where))


# -- helpers -----------------------------------------------------------------------
def _usual_variable(name: str | None) -> str:
    """The variable of ``y'`` when nothing names it."""
    return TIME if name is not None and name.partition("_")[0] in {"x", "i"} else "x"


_PRODUCT: Expr = Sym("product reading")
"""Marker (compared by identity): the product reading of ``\\psi(x)`` was
chosen."""

_ARGUMENT_LISTS: dict[str, tuple[tuple[str, ...], ...]] = {
    "EllipticF": (("|",),),
    "EllipticE": (("|",),),
    "EllipticPi": (("|",), (";", "|")),
    "hyp2f1": ((",", ";", ";"),),
    "uppergamma": ((",",),),
    "expint": ((",",),),
    "polygamma": ((",",),),
}
"""The separators each special function takes between its arguments."""

_NOTATION_EXAMPLES: dict[str, str] = {
    "EllipticF": "`\\operatorname{F}(\\varphi \\mid m)`",
    "EllipticE": "`\\operatorname{E}(\\varphi \\mid m)` or `\\operatorname{E}(m)`",
    "EllipticPi": "`\\Pi(n; \\varphi \\mid m)` or `\\Pi(n \\mid m)`",
    "hyp2f1": "`{}_2F_1(a, b; c; z)`",
    "uppergamma": "`\\Gamma(a, x)`",
    "expint": "`E_n(x)`",
    "polygamma": "`\\psi^{(n)}(x)`",
}

_NOTATION: dict[str, str] = {name: f", as in {ex}" for name, ex in _NOTATION_EXAMPLES.items()}


def _check_commas(raw: RTuple) -> None:
    """``;`` and ``\\mid`` separate only the arguments of special functions."""
    if not raw.commas:
        raise ParseError(
            "`;` and `\\mid` only separate the arguments of special functions, as in "
            "`\\Pi(n; \\varphi \\mid m)`; use a comma in a list or point.",
            raw.span,
            "parse-misplaced-separator",
        )


def _mul(factors: list[_Factor], span: Span | None = None) -> Expr:
    """One factor, or their product (spanning ``span``, by default from the
    first factor to the last)."""
    if len(factors) == 1:
        return factors[0][0]
    where = span if span is not None else (factors[0][1][0], factors[-1][1][1])
    return Mul(tuple(e for e, _ in factors), Meta(span=where))


def _free_names(expr: Expr) -> list[str]:
    """Names of the variables of ``expr``, sorted; variables bound by a limit,
    an evaluation bar or a definite integral are left out."""
    found: set[str] = set()  # membership only; the result is sorted

    def walk(node: Expr, bound: frozenset[str]) -> None:
        if isinstance(node, Sym):
            if node.name not in bound:
                found.add(node.name)
            return
        kids = node.children()
        if isinstance(node, (Limit, At)) or (isinstance(node, Integral) and node.lower is not None):
            walk(kids[0], bound | {node.var.name})
            kids = kids[2:]
        for kid in kids:
            walk(kid, bound)

    walk(expr, frozenset())
    return sorted(found)


def _has_variables(raw: Raw) -> bool:
    """``raw`` contains a letter other than ``e``/``i``, or a Greek letter."""
    stack = [raw]
    while stack:
        r = stack.pop()
        if isinstance(r, RLetter) and r.name not in ("e", "i"):
            return True
        if isinstance(r, RAtom) and r.name in vocab.GREEK:
            return True
        stack.extend(children(r))
    return False


def _is_minus_one(raw: Raw) -> bool:
    raw = strip(raw)
    if not isinstance(raw, RNeg):
        return False
    one = strip(raw.arg)
    return isinstance(one, RNum) and one.text == "1"
