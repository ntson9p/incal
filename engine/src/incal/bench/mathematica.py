"""Mathematica ``InputForm`` (the syntax of the Rubi test suite) into IR.

Benchmark data only: user input goes through :mod:`incal.parse`. The text
is never evaluated. Brackets are translated (``F[a, b]`` → ``F(a, b)``,
``{a, b}`` → ``[a, b]``) and the result is read by the grammar we use for
the answer engines (:mod:`incal.oracle.engines.syntax`) with a Mathematica
normalization table. A name outside the table is an error, never a guess.
"""

from __future__ import annotations

from collections.abc import Mapping

from incal.ir.build import PI, E, I
from incal.ir.nodes import Add, Apply, Expr, Int, Neg, Root, Sym
from incal.oracle.engines.syntax import (
    COMMON_CALLS,
    Call,
    Dialect,
    Handler,
    Name,
    Node,
    Reader,
    ReadError,
    gamma_handler,
    parse,
    reciprocal,
    sign_handler,
    special,
    unary,
    via,
)

__all__ = ["DIALECT", "MathematicaError", "names", "read", "to_ir"]


class MathematicaError(ValueError):
    """Text this reader does not accept (outside the grammar or the table)."""


def _log(r: Reader, nodes: tuple[Node, ...]) -> Expr:
    """``Log[z]`` is ``ln z``; ``Log[b, z]`` the logarithm to base ``b``."""
    if len(nodes) == 1:
        return Apply("ln", (r.convert(nodes[0]),))
    base, z = r.args(nodes, 2, "Log")
    return Apply("log", (base, z))


def _gamma(r: Reader, nodes: tuple[Node, ...]) -> Expr:
    if len(nodes) == 3:
        a, x0, x1 = r.args(nodes, 3, "Gamma")
        return Add((Apply("uppergamma", (a, x0)), Neg(Apply("uppergamma", (a, x1)))))
    return _gamma_one_or_two(r, nodes)


_gamma_one_or_two = gamma_handler("Gamma")


def _polygamma(r: Reader, nodes: tuple[Node, ...]) -> Expr:
    if len(nodes) == 1:
        return Apply("digamma", (r.convert(nodes[0]),))
    n, z = r.args(nodes, 2, "PolyGamma")
    return Apply("digamma", (z,)) if n == Int(0) else Apply("polygamma", (n, z))


_FUNCTIONS = {
    "Sin": "sin",
    "Cos": "cos",
    "Tan": "tan",
    "Cot": "cot",
    "Sec": "sec",
    "Csc": "csc",
    "Sinh": "sinh",
    "Cosh": "cosh",
    "Tanh": "tanh",
    "Coth": "coth",
    "Sech": "sech",
    "Csch": "csch",
    "ArcSin": "arcsin",
    "ArcCos": "arccos",
    "ArcTan": "arctan",
    "ArcCot": "arccot",
    "ArcSec": "arcsec",
    "ArcCsc": "arccsc",
    "ArcSinh": "arsinh",
    "ArcCosh": "arcosh",
    "ArcTanh": "artanh",
    "Abs": "abs",
    "Erf": "erf",
    "Erfc": "erfc",
    "Erfi": "erfi",
    "SinIntegral": "Si",
    "CosIntegral": "Ci",
    "SinhIntegral": "Shi",
    "CoshIntegral": "Chi",
    "ExpIntegralEi": "Ei",
    "LogIntegral": "li",
    "FresnelS": "FresnelS",
    "FresnelC": "FresnelC",
}
"""Mathematica names with the same meaning (and principal branches) in IR.
``ArcCot[z]`` is ``arctan(1/z)`` in both; ``FresnelS``/``FresnelC`` are
``\\int_0^x \\sin(πt^2/2)\\,dt`` and its cosine twin in both."""

_CALLS: dict[str, Handler] = {
    **{name: unary(fn) for name, fn in _FUNCTIONS.items()},
    # ArcCoth z = artanh(1/z), ArcSech z = arcosh(1/z), ArcCsch z = arsinh(1/z):
    # Mathematica's definitions, as for the engines (DLMF 4.37)
    "ArcCoth": reciprocal("artanh", "ArcCoth"),
    "ArcSech": reciprocal("arcosh", "ArcSech"),
    "ArcCsch": reciprocal("arsinh", "ArcCsch"),
    "Log": _log,
    "Exp": COMMON_CALLS["exp"],
    "Sqrt": via(lambda u: Root(u, Int(2)), 1, "Sqrt"),
    "Sign": sign_handler,
    "PolyLog": via(lambda s, z: Apply("polylog", (s, z)), 2, "PolyLog"),
    "Gamma": _gamma,
    "PolyGamma": _polygamma,
    "EllipticF": special("EllipticF", "EllipticF"),
    "EllipticE": special("EllipticE", "EllipticE"),
    "EllipticPi": special("EllipticPi", "EllipticPi"),
    "EllipticK": special("EllipticK", "EllipticK"),
    "Hypergeometric2F1": special("hyp2f1", "Hypergeometric2F1"),
    "ExpIntegralE": special("expint", "ExpIntegralE"),
}
"""The special functions have Mathematica's argument order and conventions
in IR: ``EllipticF[φ, m]``, ``EllipticE[m]``, ``EllipticE[φ, m]``,
``EllipticPi[n, m]``, ``EllipticPi[n, φ, m]`` and ``EllipticK[m]`` take the
parameter ``m = k²``; ``Gamma[a, x]`` is the upper incomplete gamma
function and ``Gamma[a, x₀, x₁] = Γ(a, x₀) − Γ(a, x₁)``; ``PolyGamma[z]``
is ψ and ``PolyGamma[n, z]`` is ψ⁽ⁿ⁾."""

DIALECT = Dialect(
    engine="mathematica",
    constants={"E": E, "Pi": PI, "I": I},
    calls=_CALLS,
    unevaluated=frozenset({"Int", "Integrate", "Unintegrable", "CannotIntegrate"}),
    unsupported={
        "EulerGamma": "Euler's constant has no IR form yet",
        "Catalan": "Catalan's constant has no IR form yet",
        "HypergeometricPFQ": "hypergeometric functions other than 2F1 have no IR form",
        # mpmath takes seconds per value of F1, too slow for the verifier
        "AppellF1": "Appell functions have no IR form",
        "ProductLog": "the Lambert W function has no IR form",
        "LogGamma": "the log-gamma function has no IR form",
        "Zeta": "the zeta function has no IR form",
        "If": "piecewise answers have no IR form",
    },
    # x^(1/3) is the principal complex root in Mathematica (as in Giac)
    real_odd_roots=False,
)


def _brackets(text: str) -> str:
    """``F[a]`` → ``F(a)`` and ``{a}`` → ``[a]`` (the engines' grammar)."""
    if "[[" in text:
        raise MathematicaError("Part expressions ([[…]]) are not read")
    return text.translate(str.maketrans("[]{}", "()[]"))


def read(text: str) -> Node:
    """The syntax tree of ``text``."""
    try:
        return parse(_brackets(text))
    except ReadError as err:
        raise MathematicaError(err.detail) from err


def names(node: Node) -> set[str]:
    """The symbol names in a syntax tree: names that are neither called
    nor Mathematica constants."""
    out: set[str] = set()

    def visit(n: Node) -> None:
        if isinstance(n, Name):
            if n.name not in DIALECT.constants:
                out.add(n.name)
            return
        for child in _children(n):
            visit(child)

    visit(node)
    return out


def _children(n: Node) -> tuple[Node, ...]:
    if isinstance(n, Call):
        return (*n.subscripts, *n.args)
    kids: list[Node] = []
    for attr in ("arg", "left", "right"):
        value = getattr(n, attr, None)
        if isinstance(value, Node):
            kids.append(value)
    items = getattr(n, "items", None)
    if isinstance(items, tuple):
        kids.extend(i for i in items if isinstance(i, Node))
    subscripts = getattr(n, "subscripts", None)
    if isinstance(subscripts, tuple):
        kids.extend(i for i in subscripts if isinstance(i, Node))
    return tuple(kids)


def to_ir(node: Node, symbols: Mapping[str, Sym]) -> Expr:
    """Convert a syntax tree; ``symbols`` maps every symbol name (see
    :func:`names`) to its IR symbol."""
    try:
        return Reader(DIALECT, symbols).convert(node)
    except ReadError as err:
        raise MathematicaError(f"{err.reason}: {err.detail}") from err
