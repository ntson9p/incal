"""Expression nodes of the incal IR (docs/03-math-core-ir.md §2).

Design rules:

* Nodes are immutable and compare structurally.
* **Nothing is simplified on construction.** ``x + x`` stays ``x + x``;
  ``2 - 1`` stays ``2 - 1``. Simplification is an explicit, explainable step.
* ``Add`` and ``Mul`` keep the written order of their operands.
  Subtraction is ``Add(a, Neg(b))``, written division is ``Frac``,
  ``\\sqrt{}`` is ``Root``.
* ``meta`` (print hints, source span, …) never affects equality or hashing.
"""

from __future__ import annotations

import decimal
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field
from enum import Enum
from math import gcd
from typing import TYPE_CHECKING

from incal.ir.claims import PHRASES

if TYPE_CHECKING:
    from collections.abc import Mapping

Path = tuple[int, ...]
"""Address of a sub-expression: child indices from the root."""

_STR_SAFE_BITS = 14_000
"""Integers up to this many bits have fewer than 4300 digits, Python's
default limit for ``str(int)``."""


def int_text(n: int) -> str:
    """The decimal digits of ``n``, also beyond Python's limit on
    ``str(int)`` (which exists against slow conversions of untrusted
    text; the numbers here come from the parser's bounded literals)."""
    if n.bit_length() <= _STR_SAFE_BITS:
        return str(n)
    with decimal.localcontext() as ctx:
        ctx.prec = decimal.MAX_PREC
        return format(decimal.Decimal(n), "f")


class Domain(Enum):
    """Domain of a symbol."""

    COMPLEX = "complex"
    REAL = "real"
    POSITIVE = "positive"
    NEGATIVE = "negative"
    INTEGER = "integer"
    NATURAL = "natural"


class ConstKind(Enum):
    """Named mathematical constants."""

    E = "e"
    PI = "pi"
    I = "i"  # noqa: E741 - the imaginary unit
    EULER = "gamma"
    """Euler's constant 0.5772…, only in answers: ``\\gamma`` in a problem is a letter."""
    INF = "inf"
    NEG_INF = "-inf"
    UNDEFINED = "undefined"


@dataclass(frozen=True, slots=True)
class Meta:
    """Metadata that does not affect equality.

    ``hints``: printing hints, e.g. ``"slash"`` (print a ``Frac`` as ``a/b``),
    ``"fn_power"`` (print ``Pow(Apply(sin, x), 2)`` as ``\\sin^2 x``).
    ``span``: ``(start, end)`` offsets in the original LaTeX string.
    """

    hints: tuple[str, ...] = ()
    span: tuple[int, int] | None = None


class Expr:
    """Base class of all IR nodes."""

    __slots__ = ()

    # -- structure -------------------------------------------------------
    def children(self) -> tuple[Expr, ...]:
        """Child expressions, in path order."""
        return ()

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        """Return a copy of this node with new children (same arity)."""
        if children:
            raise ValueError(f"{type(self).__name__} has no children")
        return self

    def head(self) -> tuple[object, ...]:
        """Node type plus every non-child field; equal heads + equal children
        means equal nodes. Used by the matcher and for canonical keys."""
        return (type(self).__name__,)

    def hints(self) -> tuple[str, ...]:
        """Printing hints from the metadata."""
        meta: Meta | None = getattr(self, "meta", None)
        return meta.hints if meta is not None else ()

    # -- paths -----------------------------------------------------------
    def at(self, path: Path) -> Expr:
        """The sub-expression at ``path``."""
        node: Expr = self
        for i in path:
            node = node.children()[i]
        return node

    def replace_at(self, path: Path, new: Expr) -> Expr:
        """A new tree with the sub-expression at ``path`` replaced by ``new``."""
        if not path:
            return new
        kids = list(self.children())
        i = path[0]
        kids[i] = kids[i].replace_at(path[1:], new)
        return self.rebuild(tuple(kids))

    def walk(self, order: str = "pre") -> Iterator[tuple[Path, Expr]]:
        """All ``(path, node)`` pairs; ``order`` is ``"pre"`` (outermost
        first) or ``"post"`` (innermost first). Children left to right."""
        yield from _walk(self, (), order)

    # -- queries ---------------------------------------------------------
    def contains(self, target: Expr) -> bool:
        """True if ``target`` occurs anywhere in this tree."""
        return any(node == target for _, node in self.walk())

    def free_symbols(self) -> tuple[Sym, ...]:
        """Symbols occurring in the tree, sorted by name (deterministic).

        Bound variables (of derivatives, integrals, limits, sums) are included when
        they occur; callers that need scoping handle it themselves.
        """
        found = {node for _, node in self.walk() if isinstance(node, Sym)}
        return tuple(sorted(found, key=lambda s: (s.name, s.domain.value)))

    def free_of(self, var: Expr) -> bool:
        """True if ``var`` does not occur in this tree."""
        return not self.contains(var)

    def size(self) -> int:
        """Number of nodes."""
        return sum(1 for _ in self.walk())


def _walk(node: Expr, path: Path, order: str) -> Iterator[tuple[Path, Expr]]:
    if order == "pre":
        yield path, node
    for i, child in enumerate(node.children()):
        yield from _walk(child, (*path, i), order)
    if order == "post":
        yield path, node


_NO_META: Meta | None = None


# ---------------------------------------------------------------------------
# Numbers and atoms
# ---------------------------------------------------------------------------
@dataclass(frozen=True, slots=True)
class Int(Expr):
    """An integer literal. Written negatives are ``Neg(Int(n))``; negative
    values appear only in computed results."""

    value: int
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def head(self) -> tuple[object, ...]:
        return ("Int", self.value)


@dataclass(frozen=True, slots=True)
class Rat(Expr):
    """An exact rational value ``p/q`` in lowest terms with ``q > 1``.

    Produced by computation; a *written* fraction is ``Frac``.
    """

    p: int
    q: int
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def __post_init__(self) -> None:
        if self.q <= 1 or gcd(self.p, self.q) != 1:
            raise ValueError(f"Rat({self.p}, {self.q}) is not in lowest terms with q > 1")

    def head(self) -> tuple[object, ...]:
        return ("Rat", self.p, self.q)


@dataclass(frozen=True, slots=True)
class Dec(Expr):
    """A decimal literal, keeping the digits as written (``"2.50"``)."""

    text: str
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def head(self) -> tuple[object, ...]:
        return ("Dec", self.text)


@dataclass(frozen=True, slots=True)
class Sym(Expr):
    """A symbol (variable or parameter)."""

    name: str
    domain: Domain = Domain.REAL
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def head(self) -> tuple[object, ...]:
        return ("Sym", self.name, self.domain.value)


@dataclass(frozen=True, slots=True)
class Const(Expr):
    """A named constant: e, π, i, ±∞, undefined."""

    kind: ConstKind
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def head(self) -> tuple[object, ...]:
        return ("Const", self.kind.value)


# ---------------------------------------------------------------------------
# Arithmetic
# ---------------------------------------------------------------------------
def _is_seq_pattern(operands: tuple[Expr, ...]) -> bool:
    """A pattern such as ``Add((WildSeq("ts"),))`` may have one operand: the
    sequence wildcard stands for all of them."""
    return any(isinstance(o, WildSeq) for o in operands)


@dataclass(frozen=True, slots=True)
class Add(Expr):
    """A sum of two or more terms, in written order. ``a - b`` is
    ``Add(a, Neg(b))``."""

    terms: tuple[Expr, ...]
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def __post_init__(self) -> None:
        if len(self.terms) < 2 and not _is_seq_pattern(self.terms):
            raise ValueError("Add needs at least two terms (use incal.ir.build.add)")

    def children(self) -> tuple[Expr, ...]:
        return self.terms

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        return Add(children, self.meta)


@dataclass(frozen=True, slots=True)
class Mul(Expr):
    """A product of two or more factors, in written order."""

    factors: tuple[Expr, ...]
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def __post_init__(self) -> None:
        if len(self.factors) < 2 and not _is_seq_pattern(self.factors):
            raise ValueError("Mul needs at least two factors (use incal.ir.build.mul)")

    def children(self) -> tuple[Expr, ...]:
        return self.factors

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        return Mul(children, self.meta)


@dataclass(frozen=True, slots=True)
class Neg(Expr):
    """Unary minus."""

    arg: Expr
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def children(self) -> tuple[Expr, ...]:
        return (self.arg,)

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        (arg,) = children
        return Neg(arg, self.meta)


@dataclass(frozen=True, slots=True)
class Frac(Expr):
    """A written fraction ``num / den``."""

    num: Expr
    den: Expr
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def children(self) -> tuple[Expr, ...]:
        return (self.num, self.den)

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        num, den = children
        return Frac(num, den, self.meta)


@dataclass(frozen=True, slots=True)
class Pow(Expr):
    """A power ``base ^ exp``."""

    base: Expr
    exp: Expr
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def children(self) -> tuple[Expr, ...]:
        return (self.base, self.exp)

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        base, exp = children
        return Pow(base, exp, self.meta)


@dataclass(frozen=True, slots=True)
class Root(Expr):
    """A written root ``\\sqrt[index]{radicand}`` (index 2 for ``\\sqrt{}``)."""

    radicand: Expr
    index: Expr = field(default_factory=lambda: Int(2))
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def children(self) -> tuple[Expr, ...]:
        return (self.radicand, self.index)

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        radicand, index = children
        return Root(radicand, index, self.meta)


# ---------------------------------------------------------------------------
# Functions
# ---------------------------------------------------------------------------
KNOWN_FUNCTIONS: frozenset[str] = (
    frozenset(
        {
            "sin",
            "cos",
            "tan",
            "cot",
            "sec",
            "csc",
            "arcsin",
            "arccos",
            "arctan",
            "arccot",
            "arcsec",
            "arccsc",
            "sinh",
            "cosh",
            "tanh",
            "coth",
            "sech",
            "csch",
            "arsinh",
            "arcosh",
            "artanh",
            "exp",
            "ln",
            "log",
            "abs",
            "factorial",
            "binomial",
        }
    )
    | frozenset(
        {
            "erf",
            "erfc",
            "erfi",
            "Si",
            "Ci",
            "Shi",
            "Chi",
            "Ei",
            "li",
            "Gamma",
            "FresnelS",
            "FresnelC",
            "polylog",
        }
    )
    | frozenset(
        {
            "EllipticF",
            "EllipticE",
            "EllipticPi",
            "EllipticK",
            "hyp2f1",
            "uppergamma",
            "expint",
            "digamma",
            "polygamma",
            "zeta",
            "besselj",
        }
    )
    | frozenset({"step", "impulse", "sgn", "rect", "tri", "sinc"})
)
"""Built-in function names. ``log`` takes ``(base, x)`` and ``polylog``
``(s, z)``; the functions in :data:`ARITIES` take the numbers of arguments
listed there; all others one argument. Any other name is a user function
(``f``, ``g``, …).

The special functions (from ``erf`` on) appear in answers of integrals
with no elementary antiderivative: the error functions, the sine, cosine,
hyperbolic and exponential integrals, the logarithmic integral ``li``, the
gamma function, the Fresnel integrals ``S(x) = \\int_0^x \\sin(πt^2/2)\\,dt``
and ``C(x)``, the polylogarithm ``\\operatorname{Li}_s(z)``, and:

* the elliptic integrals with the **parameter** ``m = k^2`` (as Mathematica,
  mpmath, Maxima and SymPy write them): ``EllipticF(φ, m)`` is
  ``F(φ|m) = \\int_0^φ (1 - m\\sin^2 t)^{-1/2}\\,dt``, ``EllipticE(φ, m)``
  is ``E(φ|m)`` (the square root in the numerator), ``EllipticPi(n, φ, m)``
  is ``Π(n; φ|m)`` (an extra factor ``(1 - n\\sin^2 t)^{-1}``); with the
  amplitude left out (``EllipticK(m)``, ``EllipticE(m)``,
  ``EllipticPi(n, m)``) they are the complete integrals, ``φ = π/2``.
  Outside ``|Re φ| ≤ π/2`` they extend quasi-periodically (mpmath's and
  Mathematica's convention): ``F(φ + kπ|m) = F(φ|m) + 2kK(m)``;
* ``hyp2f1(a, b, c, z)``: Gauss's hypergeometric function
  ``{}_2F_1(a, b; c; z)``, principal branch (cut ``z ≥ 1``);
* ``uppergamma(a, x)``: the upper incomplete gamma function
  ``Γ(a, x) = \\int_x^∞ t^{a-1}e^{-t}\\,dt``, principal branch;
* ``expint(n, x)``: the generalized exponential integral
  ``E_n(x) = \\int_1^∞ e^{-xt}t^{-n}\\,dt``;
* ``digamma(x)``: ``ψ(x) = Γ'(x)/Γ(x)``, and ``polygamma(n, x)``: its
  ``n``-th derivative ``ψ^{(n)}(x)``;
* ``zeta(s)``: the Riemann zeta function, ``\\sum_{n=1}^∞ n^{-s}`` for ``s > 1``;
* ``besselj(n, x)``: the Bessel function of the first kind ``J_n(x)``.

``factorial(n)`` is ``n!`` and ``binomial(n, k)`` is ``\\binom{n}{k}``
(ADR-0019 §4), with values for whole ``n \\ge 0`` and whole ``k \\ge 0``
only (:data:`COMBINATORIAL`).

``step(u)`` is the unit step function, 0 for ``u < 0`` and 1 for ``u \\ge 0``,
and ``impulse(u)`` the unit impulse ``δ(u)``, ``impulse(u, n)`` its ``n``-th
derivative (ADR-0021; :data:`SWITCHES`). The impulse has no values. ``sgn(u)`` is
``-1``, ``0`` or ``1``, the sign of ``u``; ``rect(u)`` is 1 for ``|u| < \\frac12`` and 0 for
``|u| > \\frac12``, ``tri(u)`` is ``1 - |u|`` for ``|u| < 1`` and 0 elsewhere, and
``sinc(u)`` is ``\\frac{\\sin \\pi u}{\\pi u}``: signals in Fourier transforms (ADR-0022).

Their values are mpmath's (:mod:`incal.verify.evaluate`)."""

ARITIES: dict[str, tuple[int, ...]] = {
    "EllipticF": (2,),
    "EllipticE": (1, 2),
    "EllipticPi": (2, 3),
    "EllipticK": (1,),
    "hyp2f1": (4,),
    "uppergamma": (2,),
    "expint": (2,),
    "digamma": (1,),
    "polygamma": (2,),
    "zeta": (1,),
    "besselj": (2,),
    "factorial": (1,),
    "binomial": (2,),
    "step": (1,),
    "impulse": (1, 2),
}
"""Numbers of arguments of the built-in functions with more than one, or
with a choice (``EllipticE(m)`` and ``EllipticE(φ, m)``); ``log`` and
``polylog`` have their own checks."""

COMBINATORIAL: frozenset[str] = frozenset({"factorial", "binomial"})
"""Functions of whole numbers with their own notation, ``n!`` and
``\\binom{n}{k}``: never read or written by their names."""

SIGNALS: frozenset[str] = frozenset({"sgn", "rect", "tri", "sinc"})
"""Signals with a name, written ``\\operatorname{rect}(t)`` (ADR-0022)."""

SWITCHES: frozenset[str] = frozenset({"step", "impulse"}) | SIGNALS
"""The unit step function and the unit impulse, written ``u(t - 2)`` and
``\\delta(t - 2)`` (:mod:`incal.ir.transforms`), and the signals: only transforms,
Fourier series and differential equations work with them."""

SPECIAL_FUNCTIONS: frozenset[str] = frozenset(
    {"erf", "erfc", "erfi", "Si", "Ci", "Shi", "Chi", "Ei", "li", "Gamma"}
    | {"FresnelS", "FresnelC", "polylog"}
    | (set(ARITIES) - COMBINATORIAL - SWITCHES)
)
"""The special functions among :data:`KNOWN_FUNCTIONS`: always printed with
brackets, ``\\operatorname{erf}(x)``."""


@dataclass(frozen=True, slots=True)
class Apply(Expr):
    """Function application ``fn(args…)``."""

    fn: str
    args: tuple[Expr, ...]
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def __post_init__(self) -> None:
        if not self.args:
            raise ValueError("Apply needs at least one argument")
        if self.fn == "log" and len(self.args) != 2:
            raise ValueError("log takes (base, x); use ln for the natural log")
        if self.fn == "polylog" and len(self.args) != 2:
            raise ValueError("polylog takes (s, z)")
        arities = ARITIES.get(self.fn)
        if arities is not None and len(self.args) not in arities:
            counts = " or ".join(str(n) for n in arities)
            raise ValueError(f"{self.fn} takes {counts} arguments, not {len(self.args)}")

    def children(self) -> tuple[Expr, ...]:
        return self.args

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        return Apply(self.fn, children, self.meta)

    def head(self) -> tuple[object, ...]:
        return ("Apply", self.fn, len(self.args))

    @property
    def is_known(self) -> bool:
        """True for built-in functions, False for user functions."""
        return self.fn in KNOWN_FUNCTIONS


# ---------------------------------------------------------------------------
# Calculus (unevaluated task nodes, also used for intermediate results)
# ---------------------------------------------------------------------------
@dataclass(frozen=True, slots=True)
class Derivative(Expr):
    """``d^order/dvar^order expr``."""

    expr: Expr
    var: Sym
    order: int = 1
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def __post_init__(self) -> None:
        if self.order < 1:
            raise ValueError("derivative order must be >= 1")

    def children(self) -> tuple[Expr, ...]:
        return (self.expr, self.var)

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        expr, var = children
        if not isinstance(var, Sym):
            raise TypeError("the variable of a Derivative must be a Sym")
        return Derivative(expr, var, self.order, self.meta)

    def head(self) -> tuple[object, ...]:
        return ("Derivative", self.order)


@dataclass(frozen=True, slots=True)
class Integral(Expr):
    """``\\int_lower^upper expr d(var)``; bounds are both present or both absent."""

    expr: Expr
    var: Sym
    lower: Expr | None = None
    upper: Expr | None = None
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def __post_init__(self) -> None:
        if (self.lower is None) != (self.upper is None):
            raise ValueError("an Integral has both bounds or none")

    def children(self) -> tuple[Expr, ...]:
        if self.lower is None or self.upper is None:
            return (self.expr, self.var)
        return (self.expr, self.var, self.lower, self.upper)

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        expr, var, *bounds = children
        if not isinstance(var, Sym):
            raise TypeError("the variable of an Integral must be a Sym")
        lower, upper = bounds if bounds else (None, None)
        return Integral(expr, var, lower, upper, self.meta)

    def head(self) -> tuple[object, ...]:
        return ("Integral", self.lower is not None)


@dataclass(frozen=True, slots=True)
class Limit(Expr):
    """``\\lim_{var \\to point^{side}} expr``; ``side`` is ``"+"``, ``"-"`` or None."""

    expr: Expr
    var: Sym
    point: Expr
    side: str | None = None
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def __post_init__(self) -> None:
        if self.side not in (None, "+", "-"):
            raise ValueError("Limit side must be '+', '-' or None")

    def children(self) -> tuple[Expr, ...]:
        return (self.expr, self.var, self.point)

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        expr, var, point = children
        if not isinstance(var, Sym):
            raise TypeError("the variable of a Limit must be a Sym")
        return Limit(expr, var, point, self.side, self.meta)

    def head(self) -> tuple[object, ...]:
        return ("Limit", self.side)


@dataclass(frozen=True, slots=True)
class At(Expr):
    """``expr`` evaluated at ``var = point``: ``\\left. expr \\right|_{var=point}``.

    Used for "the derivative at a point": ``At(Derivative(f, x), x, 2)``.
    ``var`` is bound inside ``expr``.
    """

    expr: Expr
    var: Sym
    point: Expr
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def children(self) -> tuple[Expr, ...]:
        return (self.expr, self.var, self.point)

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        expr, var, point = children
        if not isinstance(var, Sym):
            raise TypeError("the variable of an At must be a Sym")
        return At(expr, var, point, self.meta)


@dataclass(frozen=True, slots=True)
class Bounds(Expr):
    """``expr`` evaluated between two bounds: ``\\left[ expr \\right]_{lower}^{upper}``,
    the number ``expr(upper) - expr(lower)`` (the fundamental theorem of
    calculus). ``var`` is bound inside ``expr``."""

    expr: Expr
    var: Sym
    lower: Expr
    upper: Expr
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def children(self) -> tuple[Expr, ...]:
        return (self.expr, self.var, self.lower, self.upper)

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        expr, var, lower, upper = children
        if not isinstance(var, Sym):
            raise TypeError("the variable of Bounds must be a Sym")
        return Bounds(expr, var, lower, upper, self.meta)


TRANSFORMS: frozenset[str] = frozenset(
    f"{way}{name}"
    for name in (
        "laplace",
        "fourier",
        "fourier_unitary",
        "fourier_frequency",
        "z_transform",
        "mellin",
    )
    for way in ("", "inverse_")
)
"""The kinds of :class:`Transform`."""


@dataclass(frozen=True, slots=True)
class Transform(Expr):
    """A transform (ADR-0021, ADR-0022): ``\\mathcal{L}\\{expr\\}(target)``.

    ``laplace``: the number ``\\int_0^\\infty e^{-s t} f(t)\\,dt`` for ``expr`` ``=
    f(t)``, ``var`` ``= t`` and ``target`` ``= s``. ``inverse_laplace``: the value at
    ``target`` ``= t`` of the function on ``t \\ge 0`` whose transform is ``expr`` ``=
    F(s)``. ``var`` is bound inside ``expr``; ``target`` is any expression
    (``\\mathcal{L}\\{\\sin t\\}(s + 1)``).

    ``fourier``: ``\\int_{-\\infty}^\\infty f(t) e^{-i\\omega t}\\,dt``, in the sense of
    generalized functions (``\\mathcal{F}\\{1\\} = 2\\pi\\delta(\\omega)``);
    ``fourier_unitary``: the same times ``\\frac{1}{\\sqrt{2\\pi}}``; ``fourier_frequency``:
    ``\\int_{-\\infty}^\\infty f(t) e^{-2\\pi i\\xi t}\\,dt``. ``z_transform``:
    ``\\sum_{n=0}^\\infty x[n] z^{-n}``. ``mellin``: ``\\int_0^\\infty x^{s-1} f(x)\\,dx``.
    ``inverse_…``: the function with this transform."""

    kind: str
    expr: Expr
    var: Sym
    target: Expr
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def __post_init__(self) -> None:
        if self.kind not in TRANSFORMS:
            raise ValueError(f"unknown transform {self.kind!r}")

    def children(self) -> tuple[Expr, ...]:
        return (self.expr, self.var, self.target)

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        expr, var, target = children
        if not isinstance(var, Sym):
            raise TypeError("the variable of a Transform must be a Sym")
        return Transform(self.kind, expr, var, target, self.meta)

    def head(self) -> tuple[object, ...]:
        return ("Transform", self.kind)


@dataclass(frozen=True, slots=True)
class Piecewise(Expr):
    """A function given in pieces (ADR-0021): the first value whose condition
    holds. ``pieces`` are ``(value, condition)``; the last condition may be the
    claim ``otherwise``."""

    pieces: tuple[tuple[Expr, Expr], ...]
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def __post_init__(self) -> None:
        if not self.pieces:
            raise ValueError("a Piecewise has at least one piece")

    def children(self) -> tuple[Expr, ...]:
        return tuple(e for piece in self.pieces for e in piece)

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        pairs = tuple(zip(children[::2], children[1::2], strict=True))
        return Piecewise(pairs, self.meta)


@dataclass(frozen=True, slots=True)
class BigOperator(Expr):
    """``expr`` for each whole ``var`` from ``lower`` to ``upper``, joined by
    one operation (:class:`Sum`, :class:`Product`; ADR-0019 §4).

    ``var`` is the index: it is bound in ``expr`` (not in the bounds) and has
    the domain ``INTEGER``. ``upper`` can be ``∞``. ``upper = lower - 1`` is
    the empty sum 0 (the empty product 1); a smaller ``upper`` has no value.
    """

    expr: Expr
    var: Sym
    lower: Expr
    upper: Expr
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def __post_init__(self) -> None:
        if isinstance(self.var, Sym) and self.var.domain is not Domain.INTEGER:
            raise ValueError("the index of a sum or product is a whole number (Domain.INTEGER)")

    def children(self) -> tuple[Expr, ...]:
        return (self.expr, self.var, self.lower, self.upper)

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        expr, var, lower, upper = children
        if not isinstance(var, Sym):
            raise TypeError("the index of a sum or product must be a Sym")
        return type(self)(expr, var, lower, upper, self.meta)

    @property
    def is_infinite(self) -> bool:
        """The upper bound is ``∞``."""
        return isinstance(self.upper, Const) and self.upper.kind is ConstKind.INF


@dataclass(frozen=True, slots=True)
class Sum(BigOperator):
    """``\\sum_{var=lower}^{upper} expr``. (The parser's ``RSum`` is a
    written addition, an :class:`Add` here.)"""


@dataclass(frozen=True, slots=True)
class Product(BigOperator):
    """``\\prod_{var=lower}^{upper} expr``. (The parser's ``RProduct`` is a
    written multiplication, a :class:`Mul` here.)"""


@dataclass(frozen=True, slots=True)
class Tuple(Expr):
    """An ordered list: a point ``(1, 2)`` or a problem with parameters
    (``x^2, x=1``). Has no numeric value."""

    items: tuple[Expr, ...]
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def __post_init__(self) -> None:
        if len(self.items) < 2 and not _is_seq_pattern(self.items):
            raise ValueError("a Tuple has at least two items")

    def children(self) -> tuple[Expr, ...]:
        return self.items

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        return Tuple(children, self.meta)


@dataclass(frozen=True, slots=True)
class Table(Expr):
    """A table of values: a header row and rows with as many cells (the
    iterations of a numerical method, ADR-0017 §9). Has no numeric value."""

    header: tuple[Expr, ...]
    rows: tuple[tuple[Expr, ...], ...]
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def __post_init__(self) -> None:
        if not self.header or any(len(r) != len(self.header) for r in self.rows):
            raise ValueError("every row of a Table has as many cells as its header")

    def children(self) -> tuple[Expr, ...]:
        return (*self.header, *(c for r in self.rows for c in r))

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        n = len(self.header)
        rows = tuple(children[i : i + n] for i in range(n, len(children), n))
        return Table(children[:n], rows, self.meta)


@dataclass(frozen=True, slots=True)
class Claim(Expr):
    """A statement about the problem's function with a fixed meaning and
    fixed words (ADR-0018 §3): ``kind`` is a key of
    :data:`incal.ir.claims.PHRASES`, ``items`` what it lists (intervals,
    points, lines, values ``f(-1) = 2``; the function's name for parity;
    the two sides of an identity). Has no numeric value."""

    kind: str
    items: tuple[Expr, ...]
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def __post_init__(self) -> None:
        phrase = PHRASES.get(self.kind)
        if phrase is None:
            raise ValueError(f"unknown claim kind {self.kind!r}")
        if phrase.layout == "subject" and len(self.items) != 1:
            raise ValueError(f"a {self.kind!r} claim names one function")
        if phrase.layout in ("relation", "side") and len(self.items) != 2:
            raise ValueError(f"a {self.kind!r} claim has two sides")
        if phrase.layout == "label" and not phrase.none and not self.items:
            raise ValueError(f"a {self.kind!r} claim lists something")
        if phrase.layout == "words" and self.items:
            raise ValueError(f"a {self.kind!r} claim lists nothing")
        if phrase.layout == "expansion" and len(self.items) < 2:
            raise ValueError(f"a {self.kind!r} claim has a function and its first terms")

    def children(self) -> tuple[Expr, ...]:
        return self.items

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        return Claim(self.kind, children, self.meta)


# ---------------------------------------------------------------------------
# Relations
# ---------------------------------------------------------------------------
@dataclass(frozen=True, slots=True)
class Eq(Expr):
    """An equation ``lhs = rhs``."""

    lhs: Expr
    rhs: Expr
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def children(self) -> tuple[Expr, ...]:
        return (self.lhs, self.rhs)

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        lhs, rhs = children
        return Eq(lhs, rhs, self.meta)


@dataclass(frozen=True, slots=True)
class Approx(Expr):
    r"""An approximate value ``lhs \approx rhs`` of a root (ADR-0017 §7):
    ``x \approx 1.1673`` says that one solution lies within half a unit
    of the last digit of the decimal ``rhs``. It is an item of an answer,
    never a problem."""

    lhs: Expr
    rhs: Expr
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def children(self) -> tuple[Expr, ...]:
        return (self.lhs, self.rhs)

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        lhs, rhs = children
        return Approx(lhs, rhs, self.meta)


@dataclass(frozen=True, slots=True)
class Ne(Expr):
    """A condition ``lhs ≠ rhs`` (used for side conditions such as ``x ≠ 0``)."""

    lhs: Expr
    rhs: Expr
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def children(self) -> tuple[Expr, ...]:
        return (self.lhs, self.rhs)

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        lhs, rhs = children
        return Ne(lhs, rhs, self.meta)


@dataclass(frozen=True, slots=True)
class Lt(Expr):
    """A condition ``lhs < rhs``."""

    lhs: Expr
    rhs: Expr
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def children(self) -> tuple[Expr, ...]:
        return (self.lhs, self.rhs)

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        lhs, rhs = children
        return Lt(lhs, rhs, self.meta)


@dataclass(frozen=True, slots=True)
class Le(Expr):
    """A condition ``lhs ≤ rhs``."""

    lhs: Expr
    rhs: Expr
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def children(self) -> tuple[Expr, ...]:
        return (self.lhs, self.rhs)

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        lhs, rhs = children
        return Le(lhs, rhs, self.meta)


@dataclass(frozen=True, slots=True)
class Gt(Expr):
    """A condition ``lhs > rhs`` (e.g. ``x > 0`` for ``\\ln x``)."""

    lhs: Expr
    rhs: Expr
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def children(self) -> tuple[Expr, ...]:
        return (self.lhs, self.rhs)

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        lhs, rhs = children
        return Gt(lhs, rhs, self.meta)


@dataclass(frozen=True, slots=True)
class Ge(Expr):
    """A condition ``lhs ≥ rhs``."""

    lhs: Expr
    rhs: Expr
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def children(self) -> tuple[Expr, ...]:
        return (self.lhs, self.rhs)

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        lhs, rhs = children
        return Ge(lhs, rhs, self.meta)


# ---------------------------------------------------------------------------
# Statements and sets (ADR-0017)
# ---------------------------------------------------------------------------
@dataclass(frozen=True, slots=True)
class And(Expr):
    """All items hold: an equation with the conditions it is solved under
    (``x^2 = x + 2 \\text{ and } x \\ge 0``)."""

    items: tuple[Expr, ...]
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def __post_init__(self) -> None:
        if len(self.items) < 2 and not _is_seq_pattern(self.items):
            raise ValueError("an And has at least two items")

    def children(self) -> tuple[Expr, ...]:
        return self.items

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        return And(children, self.meta)


@dataclass(frozen=True, slots=True)
class Or(Expr):
    """At least one item holds: the cases of a solution
    (``x = 2 \\text{ or } x = 3``)."""

    items: tuple[Expr, ...]
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def __post_init__(self) -> None:
        if len(self.items) < 2 and not _is_seq_pattern(self.items):
            raise ValueError("an Or has at least two items")

    def children(self) -> tuple[Expr, ...]:
        return self.items

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        return Or(children, self.meta)


@dataclass(frozen=True, slots=True)
class In(Expr):
    """Membership ``element \\in set`` (``x \\in \\varnothing``,
    ``k \\in \\mathbb{Z}``)."""

    element: Expr
    set: Expr
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def children(self) -> tuple[Expr, ...]:
        return (self.element, self.set)

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        element, set_ = children
        return In(element, set_, self.meta)


@dataclass(frozen=True, slots=True)
class FiniteSet(Expr):
    """``{a, b, …}`` in the order written; with no items, the empty set."""

    items: tuple[Expr, ...] = ()
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def children(self) -> tuple[Expr, ...]:
        return self.items

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        return FiniteSet(children, self.meta)


@dataclass(frozen=True, slots=True)
class Interval(Expr):
    """An interval of real numbers; an infinite end is always open."""

    lo: Expr
    hi: Expr
    left_open: bool
    right_open: bool
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def __post_init__(self) -> None:
        lo_inf = isinstance(self.lo, Const) and self.lo.kind in (ConstKind.INF, ConstKind.NEG_INF)
        hi_inf = isinstance(self.hi, Const) and self.hi.kind in (ConstKind.INF, ConstKind.NEG_INF)
        if (lo_inf and not self.left_open) or (hi_inf and not self.right_open):
            raise ValueError("an infinite end of an interval is open")

    def children(self) -> tuple[Expr, ...]:
        return (self.lo, self.hi)

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        lo, hi = children
        return Interval(lo, hi, self.left_open, self.right_open, self.meta)

    def head(self) -> tuple[object, ...]:
        return ("Interval", self.left_open, self.right_open)


@dataclass(frozen=True, slots=True)
class Union(Expr):
    """The union of sets, in the order written."""

    items: tuple[Expr, ...]
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def __post_init__(self) -> None:
        if len(self.items) < 2 and not _is_seq_pattern(self.items):
            raise ValueError("a Union has at least two items")

    def children(self) -> tuple[Expr, ...]:
        return self.items

    def rebuild(self, children: tuple[Expr, ...]) -> Expr:
        return Union(children, self.meta)


class SetKind(Enum):
    """Named sets of numbers."""

    REALS = "reals"
    INTEGERS = "integers"


@dataclass(frozen=True, slots=True)
class NamedSet(Expr):
    """ℝ or ℤ."""

    kind: SetKind
    meta: Meta | None = field(default=_NO_META, compare=False, hash=False, repr=False)

    def head(self) -> tuple[object, ...]:
        return ("NamedSet", self.kind.value)


REALS = NamedSet(SetKind.REALS)
INTEGERS = NamedSet(SetKind.INTEGERS)
EMPTY_SET = FiniteSet(())


# ---------------------------------------------------------------------------
# Pattern wildcards (only ever appear in rule patterns)
# ---------------------------------------------------------------------------
Guard = Callable[[Expr, "Mapping[str, object]"], bool]
"""A wildcard guard: ``(candidate, bindings so far) -> bool``."""


@dataclass(frozen=True, slots=True)
class Wild(Expr):
    """Matches one expression; the same name must match equal expressions."""

    name: str
    guard: Guard | None = field(default=None, compare=False, hash=False, repr=False)

    def head(self) -> tuple[object, ...]:
        return ("Wild", self.name)


@dataclass(frozen=True, slots=True)
class WildSeq(Expr):
    """Inside an ``Add``/``Mul`` pattern: matches the remaining operands
    (possibly none), bound as a tuple in their written order."""

    name: str

    def head(self) -> tuple[object, ...]:
        return ("WildSeq", self.name)
