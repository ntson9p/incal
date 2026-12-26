"""The raw presentation tree built by the Pratt parser (docs/04 §1, step 3).

It records what was *written*: juxtaposition, ``\\cdot`` and ``/`` stay
distinguishable (``RProduct.ops``), brackets stay as ``RGroup`` (with their
bracket, so ``f(x)`` can become a call), letters are not yet constants or
functions, primes are not yet derivatives. :mod:`incal.parse.interpret`
turns it into IR.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, fields, replace
from typing import Any, cast, get_args

from incal.parse.errors import Span


@dataclass(frozen=True, slots=True)
class RNum:
    """A number as written (``"12"``, ``"2.50"``)."""

    text: str
    span: Span


@dataclass(frozen=True, slots=True)
class RLetter:
    """One Latin letter, or a letter with an index (``x_0``, ``omega_0``, ``T_a``).
    ``function``: ``i`` stands for a function, as in ``\\frac{di}{dt}``."""

    name: str
    span: Span
    function: bool = False


@dataclass(frozen=True, slots=True)
class RIndexed:
    """``a_{n+1}``: a letter with an index that is not a plain number, an
    element of the sequence ``a`` (ADR-0019 §3). ``a_0`` is the
    :class:`RLetter` with the name ``a_0``."""

    name: str
    index: Raw
    span: Span


@dataclass(frozen=True, slots=True)
class RAtom:
    """A command that is an operand by itself: Greek letters, ``\\pi``,
    ``\\infty``; ``partial`` is a ``\\partial`` outside ``\\partial_x`` (only
    valid inside a Leibniz fraction)."""

    name: str
    span: Span


@dataclass(frozen=True, slots=True)
class RGroup:
    """A bracketed group ``( )``, ``[ ]``, ``{ }`` or ``\\left. \\right.``;
    creates no IR node. ``bracket`` is the opening bracket (``"ldot"`` for
    ``\\left.``)."""

    inner: Raw
    span: Span
    bracket: str = "("


@dataclass(frozen=True, slots=True)
class RTuple:
    """A comma list: ``(a, b)`` (``bracket`` ``"("``) or the bare top-level
    list ``x^2,\\ x=1`` (``bracket`` None). ``seps``: the separators between
    the items of a bracketed list, ``","``, ``";"`` or ``"|"`` (``\\mid``),
    as in ``\\Pi(n; \\varphi \\mid m)``."""

    items: tuple[Raw, ...]
    bracket: str | None
    span: Span
    seps: tuple[str, ...] = ()

    @property
    def commas(self) -> bool:
        """Only commas between the items."""
        return all(sep == "," for sep in self.seps)


@dataclass(frozen=True, slots=True)
class RInterval:
    """``[a, b]``, ``[a, b)`` or ``(a, b]`` as an item of a list: the values of the
    variable (ADR-0022 §2)."""

    lo: Raw
    hi: Raw
    left_open: bool
    right_open: bool
    span: Span


@dataclass(frozen=True, slots=True)
class RNeg:
    """Unary minus."""

    arg: Raw
    span: Span


@dataclass(frozen=True, slots=True)
class RSum:
    """``first ± term ± term …``; ``rest`` holds ``(sign, sign span, term)``."""

    first: Raw
    rest: tuple[tuple[str, Span, Raw], ...]
    span: Span


@dataclass(frozen=True, slots=True)
class RProduct:
    """Factors with the operator between each pair: ``"juxt"`` (written side
    by side), ``"cdot"``, ``"times"``, ``"slash"`` (``/``) or ``"div"``
    (``\\div``). The interpreter groups the divisions (docs/04 §2)."""

    factors: tuple[Raw, ...]
    ops: tuple[str, ...]
    span: Span


@dataclass(frozen=True, slots=True)
class RPow:
    """``base^exp``."""

    base: Raw
    exp: Raw
    span: Span


@dataclass(frozen=True, slots=True)
class RFrac:
    """``\\frac{num}{den}`` (not a derivative operator)."""

    num: Raw
    den: Raw
    span: Span


@dataclass(frozen=True, slots=True)
class RRoot:
    """``\\sqrt[index]{radicand}``; ``index`` is None for ``\\sqrt{}``."""

    radicand: Raw
    index: Raw | None
    span: Span


@dataclass(frozen=True, slots=True)
class RCall:
    """A function name with its scripts and argument: ``\\log_{sub}^{sup} arg``.

    ``parenthesized``: the argument was a bracket group right after the name
    (``\\sin(x+1)``), as opposed to a run of factors (``\\sin 2x``).
    """

    name: str
    name_span: Span
    sub: Raw | None
    sup: Raw | None
    arg: Raw
    parenthesized: bool
    span: Span


@dataclass(frozen=True, slots=True)
class RDeriv:
    """``\\frac{d^order}{d var^order}`` applied to ``operand``.

    ``partial``: written with ``\\partial``. ``in_numerator``: the operand was
    written in the numerator (``\\frac{dy}{dx}``, ``\\frac{d(x^2)}{dx}``), not
    after the fraction. A mixed partial ``\\frac{\\partial^2}{\\partial x\\partial y}``
    is two nested nodes, the rightmost variable innermost.
    """

    var: RLetter | RAtom
    order: int
    operand: Raw
    span: Span
    partial: bool = False
    in_numerator: bool = False


@dataclass(frozen=True, slots=True)
class RDifferential:
    """``dx`` as a factor in an equation such as ``x\\,dy - y\\,dx = 0``
    (ADR-0020 §3); the ``dx`` of an integral belongs to its :class:`RIntegral`."""

    var: RLetter | RAtom
    span: Span


@dataclass(frozen=True, slots=True)
class RPrime:
    """``base'``, ``base''`` …: ``order`` primes after ``base``. ``dots``:
    written ``\\dot{x}``, a derivative with respect to ``t`` (ADR-0020 §3)."""

    base: Raw
    order: int
    span: Span
    dots: bool = False


@dataclass(frozen=True, slots=True)
class RAt:
    """``expr`` evaluated at ``var = point``: ``\\left. expr \\right|_{x=a}`` or
    ``expr \\Big|_{x=a}``."""

    expr: Raw
    var: RLetter | RAtom
    point: Raw
    span: Span


@dataclass(frozen=True, slots=True)
class RIntegral:
    """``\\int_lower^upper body\\,d var``; ``differential`` is the span of
    ``d var``."""

    body: Raw
    var: RLetter | RAtom
    lower: Raw | None
    upper: Raw | None
    differential: Span
    span: Span


@dataclass(frozen=True, slots=True)
class RLimit:
    """``\\lim_{var \\to point^{side}} body``; ``side`` is ``"+"``, ``"-"`` or None."""

    var: RLetter | RAtom
    point: Raw
    side: str | None
    body: Raw
    span: Span


@dataclass(frozen=True, slots=True)
class RBig:
    """``\\sum_{var=lower}^{upper} body`` (``op`` is ``"sum"``) or
    ``\\prod`` (``"prod"``); ``upper`` is ``None`` for
    ``\\sum_{n \\ge 1}``, which runs to ``∞``. ``head`` is the span of the
    operator with its bounds. (:class:`RSum` and :class:`RProduct` are
    written additions and multiplications.)"""

    op: str
    var: RLetter | RAtom
    lower: Raw
    upper: Raw | None
    body: Raw
    head: Span
    span: Span


@dataclass(frozen=True, slots=True)
class RFactorial:
    """``arg!``."""

    arg: Raw
    span: Span


@dataclass(frozen=True, slots=True)
class RBinom:
    """``\\binom{top}{bottom}``."""

    top: Raw
    bottom: Raw
    span: Span


@dataclass(frozen=True, slots=True)
class RAbs:
    """``|inner|`` or ``\\left| inner \\right|``."""

    inner: Raw
    span: Span


@dataclass(frozen=True, slots=True)
class RRel:
    """``lhs rel rhs``; ``op`` is the span of the relation sign and ``rel``
    the relation (``=``, ``<``, ``<=``, ``>``, ``>=``, ``!=``). In a chain
    ``a < x \\le b`` the ``lhs`` is the first relation, ``a < x``. ``side`` is
    ``+`` or ``-`` for ``x = 0^+``, a point with a side (ADR-0019 §3)."""

    lhs: Raw
    rhs: Raw
    op: Span
    span: Span
    rel: str = "="
    side: str | None = None


@dataclass(frozen=True, slots=True)
class RText:
    """``\\text{about } y = -1``: a phrase (a key of ``vocab.PHRASES``) and
    the relation after it (ADR-0018 §2)."""

    phrase: str
    body: Raw
    span: Span


@dataclass(frozen=True, slots=True)
class RSystem:
    """A system written as an environment (``\\begin{cases} … \\end{cases}``):
    its lines, one relation each (:mod:`incal.parse.system`)."""

    rows: tuple[Raw, ...]
    span: Span


@dataclass(frozen=True, slots=True)
class RTransform:
    """``\\mathcal{L}\\{body\\}(target)`` (ADR-0021): ``kind`` is that of
    :class:`~incal.ir.nodes.Transform`; ``var`` is the letter in ``\\mathcal{L}_{t}``."""

    kind: str
    var: RLetter | RAtom | None
    body: Raw
    target: Raw | None
    span: Span


@dataclass(frozen=True, slots=True)
class RConvolution:
    """``f(t) * g(t)`` in a transform: ``\\int_0^t f(\\tau)g(t-\\tau)\\,d\\tau`` for the
    Laplace transform, over the whole line for the Fourier transform, ``\\sum_{k=0}^n``
    for the Z transform."""

    left: Raw
    right: Raw
    span: Span


@dataclass(frozen=True, slots=True)
class RSwitch:
    """The unit step function or the unit impulse (:mod:`incal.parse.switches`):
    ``kind`` is ``step`` or ``impulse``, ``style`` its notation, ``arg`` what stands
    in the brackets, ``index`` the ``2`` of ``u_{2}(t)`` and ``order`` the number of
    derivatives."""

    kind: str
    style: str
    arg: Raw
    index: Raw | None
    order: int
    span: Span


@dataclass(frozen=True, slots=True)
class RPieces:
    """A function given in pieces: the values, and for each its condition
    (``None``: otherwise)."""

    values: tuple[Raw, ...]
    conditions: tuple[Raw | None, ...]
    span: Span


@dataclass(frozen=True, slots=True)
class RJoined:
    """Conditions of a piece joined by ``and`` or ``or``."""

    word: str
    items: tuple[Raw, ...]
    span: Span


type Raw = (
    RNum
    | RLetter
    | RIndexed
    | RAtom
    | RGroup
    | RTuple
    | RNeg
    | RSum
    | RProduct
    | RPow
    | RFrac
    | RRoot
    | RCall
    | RDeriv
    | RDifferential
    | RPrime
    | RAt
    | RIntegral
    | RLimit
    | RBig
    | RFactorial
    | RBinom
    | RAbs
    | RRel
    | RText
    | RSystem
    | RTransform
    | RInterval
    | RConvolution
    | RSwitch
    | RPieces
    | RJoined
)


def strip(raw: Raw) -> Raw:
    """``raw`` without enclosing groups."""
    while isinstance(raw, RGroup):
        raw = raw.inner
    return raw


def map_children(raw: Raw, change: Callable[[Raw], Raw]) -> Raw:
    """``raw`` with ``change`` applied to each node right below it."""

    def mapped(value: Any) -> Any:
        if isinstance(value, _NODES):
            return change(cast(Raw, value))
        return tuple(mapped(v) for v in value) if isinstance(value, tuple) else value

    new = {f.name: mapped(getattr(raw, f.name)) for f in fields(raw)}
    return replace(raw, **new)


_NODES: tuple[type, ...] = get_args(Raw.__value__)


def children(raw: Raw) -> tuple[Raw, ...]:
    """The sub-trees of ``raw`` in written order (variables of derivatives,
    integrals, limits and evaluation bars included)."""
    if isinstance(raw, (RGroup, RNeg)):
        return (raw.inner,) if isinstance(raw, RGroup) else (raw.arg,)
    if isinstance(raw, RIndexed):
        return (raw.index,)
    if isinstance(raw, RInterval):
        return (raw.lo, raw.hi)
    if isinstance(raw, RTuple):
        return raw.items
    if isinstance(raw, RSystem):
        return raw.rows
    if isinstance(raw, RTransform):
        return (raw.body,) if raw.target is None else (raw.body, raw.target)
    if isinstance(raw, RConvolution):
        return (raw.left, raw.right)
    if isinstance(raw, RSwitch):
        return (raw.arg,) if raw.index is None else (raw.index, raw.arg)
    if isinstance(raw, RPieces):
        found = zip(raw.values, raw.conditions, strict=True)
        return tuple(r for pair in found for r in pair if r is not None)
    if isinstance(raw, RJoined):
        return raw.items
    if isinstance(raw, RSum):
        return (raw.first, *(term for _, _, term in raw.rest))
    if isinstance(raw, RProduct):
        return raw.factors
    if isinstance(raw, RPow):
        return (raw.base, raw.exp)
    if isinstance(raw, RFrac):
        return (raw.num, raw.den)
    if isinstance(raw, RRoot):
        return (raw.radicand,) if raw.index is None else (raw.index, raw.radicand)
    if isinstance(raw, RCall):
        scripts = tuple(s for s in (raw.sub, raw.sup) if s is not None)
        return (*scripts, raw.arg)
    if isinstance(raw, RDeriv):
        return (raw.var, raw.operand)
    if isinstance(raw, RDifferential):
        return (raw.var,)
    if isinstance(raw, RPrime):
        return (raw.base,)
    if isinstance(raw, RAt):
        return (raw.expr, raw.var, raw.point)
    if isinstance(raw, RIntegral):
        bounds = () if raw.lower is None or raw.upper is None else (raw.lower, raw.upper)
        return (*bounds, raw.body, raw.var)
    if isinstance(raw, RLimit):
        return (raw.var, raw.point, raw.body)
    if isinstance(raw, RBig):
        upper = () if raw.upper is None else (raw.upper,)
        return (raw.var, raw.lower, *upper, raw.body)
    if isinstance(raw, RFactorial):
        return (raw.arg,)
    if isinstance(raw, RBinom):
        return (raw.top, raw.bottom)
    if isinstance(raw, RAbs):
        return (raw.inner,)
    if isinstance(raw, RRel):
        return (raw.lhs, raw.rhs)
    if isinstance(raw, RText):
        return (raw.body,)
    return ()
