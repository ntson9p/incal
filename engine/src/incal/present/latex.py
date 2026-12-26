"""LaTeX printer for the IR (docs/03 §8).

* Minimal parentheses from precedence; ``\\left( \\right)`` only around tall
  content (fractions, big operators).
* Highlights: ``highlights`` maps a path to a class number; the printed
  sub-expression is wrapped in ``\\htmlClass{hl-N}{…}`` (KaTeX, with
  ``trust`` limited to ``\\htmlClass``). ``color=True`` emits
  ``\\color{…}`` instead, for static exports.
* The output re-parses to the same tree with ``incal.parse`` (round trip).
  Statements and sets (``\\text{ or }``, ``\\in``, intervals; ADR-0017)
  and claims (``\\text{local maximum: } f(-1) = 2``, ADR-0018 §3) are
  printed for reading; the parser reads them as their packages land.
* A derivative of the problem's function in its variable is written with
  primes: ``f'(x)``, ``f''(-1)`` (up to the third order).
"""

from __future__ import annotations

from collections.abc import Mapping

from incal.ir.claims import PARTS_LATEX, PHRASES
from incal.ir.nodes import (
    COMBINATORIAL,
    SIGNALS,
    SPECIAL_FUNCTIONS,
    SWITCHES,
    Add,
    And,
    Apply,
    Approx,
    At,
    BigOperator,
    Bounds,
    Claim,
    Const,
    ConstKind,
    Dec,
    Derivative,
    Domain,
    Eq,
    Expr,
    FiniteSet,
    Frac,
    Ge,
    Gt,
    In,
    Int,
    Integral,
    Interval,
    Le,
    Limit,
    Lt,
    Meta,
    Mul,
    NamedSet,
    Ne,
    Neg,
    Or,
    Path,
    Piecewise,
    Pow,
    Rat,
    Root,
    SetKind,
    Sym,
    Table,
    Transform,
    Tuple,
    Union,
    Wild,
    WildSeq,
    int_text,
)
from incal.ir.sequences import is_subscript
from incal.ir.transforms import (
    BRACKETS,
    INDEX,
    SCRIPTS,
    STEPS,
    family,
    is_inverse,
    shown_letters,
    step_name,
)

PREC_REL = 1
PREC_ADD = 10
PREC_NEG = 15
PREC_MUL = 20
PREC_APPLY = 25
PREC_POW = 30
PREC_ATOM = 100

_OPERATOR_NAMES = {
    "sin",
    "cos",
    "tan",
    "cot",
    "sec",
    "csc",
    "arcsin",
    "arccos",
    "arctan",
    "sinh",
    "cosh",
    "tanh",
    "coth",
    "ln",
    "exp",
}
_CONSTANTS = {
    ConstKind.E: "e",
    ConstKind.PI: "\\pi",
    ConstKind.I: "i",
    ConstKind.EULER: "\\gamma",
    ConstKind.INF: "\\infty",
    ConstKind.NEG_INF: "-\\infty",
    ConstKind.UNDEFINED: "\\text{undefined}",
}
_RELATIONS = {"Approx": "\\approx", "Ne": "\\neq", "Lt": "<", "Le": "\\le", "Gt": ">", "Ge": "\\ge"}
CONNECTIVES = {"And": "\\text{ and }", "Or": "\\text{ or }"}
"""The words between the items of ``And`` and ``Or``: English, like the
first release; they move to the message files with a second locale
(ADR-0017 §1)."""
_SETS = {SetKind.REALS: "\\mathbb{R}", SetKind.INTEGERS: "\\mathbb{Z}"}
_TALL = ("\\frac", "\\int", "\\sum", "\\prod", "\\lim", "\\sqrt", "\\binom")
_BIG = {"Sum": "\\sum", "Product": "\\prod"}
_COLORS = ("#1565c0", "#c62828", "#2e7d32", "#6a1b9a", "#ef6c00", "#00838f")


def to_latex(
    expr: Expr, highlights: Mapping[Path, int] | None = None, *, color: bool = False
) -> str:
    """Render ``expr`` as LaTeX, wrapping highlighted paths."""
    return _Printer(dict(highlights or {}), color).p(expr, (), 0)


def is_chain(e: Expr) -> bool:
    """``a < x and x \\le b`` (two inequalities that point the same way and
    share the middle term): written as the chain ``a < x \\le b``."""
    if not (isinstance(e, And) and len(e.items) == 2):
        return False
    first, second = e.items
    if isinstance(first, (Lt, Le)) and isinstance(second, (Lt, Le)):
        return first.rhs == second.lhs
    if isinstance(first, (Gt, Ge)) and isinstance(second, (Gt, Ge)):
        return first.rhs == second.lhs
    return False


def plus_minus(e: Expr) -> Expr | None:
    """``y = \\pm\\sqrt{x}`` for ``y = \\sqrt{x} \\text{ or } y = -\\sqrt{x}`` with the
    hint ``pm``: the second equation, its minus sign marked with ``pm``. The two may
    differ in that sign only (``\\frac{1 \\pm \\sqrt{x}}{2}``)."""
    if not (isinstance(e, Or) and "pm" in e.hints() and len(e.items) == 2):
        return None
    first, second = e.items
    if not (isinstance(first, Eq) and isinstance(second, Eq) and first.lhs == second.lhs):
        return None
    rhs = _both_signs(first.rhs, second.rhs)
    return None if rhs is None else Eq(first.lhs, rhs)


def _both_signs(a: Expr, b: Expr) -> Expr | None:
    if b == Neg(a) or (isinstance(a, Int) and isinstance(b, Int) and a.value == -b.value > 0):
        return Neg(a, Meta(hints=("pm",)))
    x, y = a.children(), b.children()
    places = [i for i, (u, v) in enumerate(zip(x, y, strict=False)) if u != v]
    if len(x) != len(y) or len(places) != 1 or a.rebuild(y) != b:
        return None  # not the same but for one place
    (i,) = places
    found = _both_signs(x[i], y[i])
    return None if found is None else b.rebuild((*y[:i], found, *y[i + 1 :]))


def is_system(e: Expr) -> bool:
    """A system of equations (an ``and`` with the hint ``system``): written
    as ``\\begin{cases} … \\\\ … \\end{cases}``, one item per line."""
    return isinstance(e, And) and "system" in e.hints()


def counted(items: tuple[Expr, ...]) -> int:
    """How many things the items of a claim name, for its label: a family
    of points (``(\\pi k, 0)``, with an integer ``k``) counts as many."""
    many = any(s.domain is Domain.INTEGER for i in items for s in i.free_symbols())
    return max(len(items), 2) if many else len(items)


def is_parts(e: Expr) -> bool:
    """An answer in parts (a tuple with the hint ``parts``, ADR-0018 §3):
    written with ``;\\ `` between them."""
    return isinstance(e, Tuple) and "parts" in e.hints()


MAX_PRIMES = 3
"""Derivatives of a user function up to this order are written with primes,
the others as ``f^{(4)}(x)``."""


def prime_function(e: Derivative) -> Apply | None:
    """``f(x)`` when ``e`` is a derivative of a user function of one
    variable in that variable: written ``f'(x)``, ``f''(x)``, ``f^{(4)}(x)``
    (ADR-0018 §4, ADR-0019 §5)."""
    f = e.expr
    if isinstance(f, Apply) and not f.is_known and not is_dependent(f) and f.args == (e.var,):
        return f
    return None


def _primes(order: int) -> str:
    return "'" * order if order <= MAX_PRIMES else f"^{{({order})}}"


def _primed(f: Apply, order: int, argument: str) -> str:
    """``f'(x)``: the name, ``order`` primes or ``(order)``, the argument."""
    return f"{_symbol(f.fn)}{_primes(order)}{paren(argument)}"


MAX_DOTS = 2


def primed_dependent(e: Expr) -> str | None:
    """How a derivative of ``y`` is written in a differential equation given with
    primes or dots: ``y'``, ``y''``, ``\\dot{y}`` (the hints ``prime`` and ``dot``,
    ADR-0020 §3); None for ``\\frac{dy}{dx}``."""
    if not (isinstance(e, Derivative) and is_dependent(e.expr)):
        return None
    assert isinstance(e.expr, Apply)
    name = _symbol(e.expr.fn)
    if "dot" in e.hints() and e.order <= MAX_DOTS:
        return f"\\{'d' * e.order}ot{{{name}}}"
    return f"{name}{_primes(e.order)}" if "prime" in e.hints() else None


MAX_SUBSCRIPTS = 3
"""Partial derivatives of a user function of several variables up to this
order are written with subscripts."""


def partial_subscripts(e: Derivative) -> tuple[Apply, tuple[Sym, ...]] | None:
    """``f(x, y)`` and the variables, in the order of differentiation, when
    ``e`` is a partial derivative of a user function of several variables:
    written ``f_{x}(x, y)``, ``f_{xy}(x, y)`` (first ``x``, then ``y``);
    ``f_{xy}`` alone when ``f(x, y)`` has the ``short`` hint. A derivative
    with the ``partial`` hint (of a partial-derivative problem) keeps its
    ``\\frac{\\partial}{\\partial x}`` form."""
    path: list[Sym] = []
    inner: Expr = e
    while isinstance(inner, Derivative):
        if "partial" in inner.hints():
            return None  # a partial-derivative problem keeps its ∂ form
        path[:0] = [inner.var] * inner.order
        inner = inner.expr
    if not (
        isinstance(inner, Apply)
        and not inner.is_known
        and not is_dependent(inner)
        and len(inner.args) >= 2
        and all(isinstance(a, Sym) for a in inner.args)
        and all(v in inner.args for v in path)
        and len(path) <= MAX_SUBSCRIPTS
    ):
        return None
    return inner, tuple(path)


def prime_at(e: At) -> str | None:
    """``f'`` when ``e`` is such a derivative at a point: ``f'(-1)``."""
    if not (isinstance(e.expr, Derivative) and e.var == e.expr.var):
        return None
    f = prime_function(e.expr)
    if f is not None:
        return f"{_symbol(f.fn)}{_primes(e.expr.order)}"
    return primed_dependent(e.expr)


def precedence(expr: Expr) -> int:
    """Binding strength of the node's outermost operator."""
    if isinstance(expr, Tuple) and ("bare" in expr.hints() or "parts" in expr.hints()):
        return 0
    if isinstance(expr, Claim):
        return PREC_REL if PHRASES[expr.kind].layout in ("relation", "side") else 0
    if isinstance(expr, Derivative) and (
        prime_function(expr) is not None
        or primed_dependent(expr) is not None
        or partial_subscripts(expr) is not None
    ):
        return PREC_ATOM
    if isinstance(expr, At) and prime_at(expr) is not None:
        return PREC_ATOM
    if is_system(expr):
        return PREC_ATOM
    if isinstance(expr, (And, Or)):
        return PREC_REL if plus_minus(expr) is not None else 0
    if isinstance(expr, (Eq, Approx, Ne, Lt, Le, Gt, Ge, In)):
        return PREC_REL
    if isinstance(expr, Union):
        return PREC_ADD
    if isinstance(expr, Add):
        return PREC_ADD
    if isinstance(expr, Neg):
        return PREC_NEG
    if isinstance(expr, (Mul, Integral, Limit, BigOperator)):
        return PREC_MUL
    if isinstance(expr, (Derivative, At)):  # (\left. … \right|_{x=1})^{2}
        return PREC_APPLY
    if isinstance(expr, Bounds):  # \left[ … \right]_{0}^{1} is bracketed already
        return PREC_ATOM
    if isinstance(expr, Apply):
        own = expr.fn in ("abs", "binomial", *SWITCHES) or not expr.is_known
        return PREC_ATOM if own else PREC_APPLY
    if isinstance(expr, Pow):
        return PREC_POW
    if isinstance(expr, Int) and expr.value < 0:
        return PREC_NEG
    if isinstance(expr, Rat):
        return PREC_NEG if expr.p < 0 else PREC_ATOM
    if isinstance(expr, Dec) and expr.text.startswith("-"):
        return PREC_NEG
    if isinstance(expr, Const) and expr.kind is ConstKind.NEG_INF:
        return PREC_NEG
    return PREC_ATOM


def paren(s: str) -> str:
    """Parenthesize; ``\\left( \\right)`` only for tall content."""
    if any(t in s for t in _TALL):
        return f"\\left({s}\\right)"
    return f"({s})"


def square(s: str) -> str:
    """``[n - 1]``, the brackets of a signal"""
    if any(t in s for t in _TALL):
        return f"\\left[{s}\\right]"
    return f"[{s}]"


class _Printer:
    def __init__(self, highlights: dict[Path, int], color: bool) -> None:
        self.highlights = highlights
        self.color = color

    def p(self, e: Expr, path: Path, min_prec: int) -> str:
        """Print ``e`` at ``path``; parenthesize if it binds weaker than
        ``min_prec``."""
        s = self._wrap(path, self._node(e, path))
        if "paren" in e.hints():
            return f"\\left({s}\\right)"
        return paren(s) if precedence(e) < min_prec else s

    def _node(self, e: Expr, path: Path) -> str:
        if isinstance(e, Int):
            return int_text(e.value)
        if isinstance(e, Rat):
            sign = "-" if e.p < 0 else ""
            return f"{sign}\\frac{{{int_text(abs(e.p))}}}{{{int_text(e.q)}}}"
        if isinstance(e, Dec):
            return e.text
        if isinstance(e, Sym):
            return _symbol(e.name)
        if isinstance(e, Const):
            if e.kind is ConstKind.UNDEFINED and e.meta is not None and "divergent" in e.meta.hints:
                return "\\text{diverges}"
            if e.kind is ConstKind.UNDEFINED and e.meta is not None and "no_limit" in e.meta.hints:
                return "\\text{does not exist}"
            return _CONSTANTS[e.kind]
        if isinstance(e, Add):
            return self._add(e, path)
        if isinstance(e, Mul):
            return self._mul(e, path)
        if isinstance(e, Neg):
            inner = self.p(e.arg, (*path, 0), PREC_MUL)
            return f"\\pm {inner}" if "pm" in e.hints() else f"-{inner}"
        if isinstance(e, Frac):
            num = self.p(e.num, (*path, 0), 0)
            den = self.p(e.den, (*path, 1), 0)
            return f"\\frac{{{num}}}{{{den}}}"
        if isinstance(e, Pow):
            return self._pow(e, path)
        if isinstance(e, Root):
            rad = self.p(e.radicand, (*path, 0), 0)
            if isinstance(e.index, Int) and e.index.value == 2:
                return f"\\sqrt{{{rad}}}"
            return f"\\sqrt[{self.p(e.index, (*path, 1), 0)}]{{{rad}}}"
        if isinstance(e, Apply):
            return self._apply(e, path, force_parens=False)
        if (written := primed_dependent(e)) is not None:
            return written
        if isinstance(e, Derivative) and is_dependent(e.expr):
            # dy/dx for a dependent variable y = y(x) (implicit differentiation)
            assert isinstance(e.expr, Apply)
            name, var = _symbol(e.expr.fn), self.p(e.var, (*path, 1), PREC_ATOM)
            if e.order == 1:
                return f"\\frac{{d{name}}}{{d{var}}}"
            return f"\\frac{{d^{{{e.order}}}{name}}}{{d{var}^{{{e.order}}}}}"
        if isinstance(e, Derivative) and (f := prime_function(e)) is not None:
            return _primed(f, e.order, self.p(e.var, (*path, 1), 0))
        if isinstance(e, Derivative) and (found := partial_subscripts(e)) is not None:
            g, variables = found
            names = "".join(self.p(v, (*path, 1), PREC_ATOM) for v in variables)
            if "short" in g.hints():
                return f"{_symbol(g.fn)}_{{{names}}}"
            args = ", ".join(self.p(a, (*path, 0, i), 0) for i, a in enumerate(g.args))
            return f"{_symbol(g.fn)}_{{{names}}}({args})"
        if isinstance(e, Derivative):
            var = self.p(e.var, (*path, 1), PREC_ATOM)
            d = "\\partial " if "partial" in e.hints() else "d"
            if e.order == 1:
                op = f"\\frac{{{d.strip()}}}{{{d}{var}}}"
            else:
                op = f"\\frac{{{d.strip()}^{{{e.order}}}}}{{{d}{var}^{{{e.order}}}}}"
            return f"{op}{paren(self.p(e.expr, (*path, 0), 0))}"
        if isinstance(e, At) and (written := prime_at(e)) is not None:
            return f"{written}{paren(self.p(e.point, (*path, 2), 0))}"
        if isinstance(e, At):
            body = self.p(e.expr, (*path, 0), 0)
            var = self.p(e.var, (*path, 1), PREC_ATOM)
            point = self.p(e.point, (*path, 2), 0)
            return f"\\left. {body} \\right|_{{{var}={point}}}"
        if isinstance(e, Bounds):
            body = self.p(e.expr, (*path, 0), 0)
            lo = self.p(e.lower, (*path, 2), 0)
            hi = self.p(e.upper, (*path, 3), 0)
            return f"\\left[ {body} \\right]_{{{lo}}}^{{{hi}}}"
        if isinstance(e, Transform):
            return self._transform(e, path)
        if isinstance(e, Piecewise):
            items = [self.p(c, (*path, i), 0) for i, c in enumerate(e.children())]
            lines = [f"{v} & {c}" for v, c in zip(items[::2], items[1::2], strict=True)]
            return f"\\begin{{cases}} {' \\\\ '.join(lines)} \\end{{cases}}"
        if isinstance(e, Table):
            cells = [self.p(c, (*path, i), 0) for i, c in enumerate(e.children())]
            n = len(e.header)
            lines = [" & ".join(cells[i : i + n]) for i in range(0, len(cells), n)]
            columns = "|".join("c" for _ in range(n))
            body = " \\\\ ".join(lines[1:])
            line = " " if "plain" in e.hints() else " \\hline "  # equations have no header
            return f"\\begin{{array}}{{{columns}}} {lines[0]} \\\\{line}{body} \\end{{array}}"
        if isinstance(e, Tuple) and is_parts(e):
            return PARTS_LATEX.join(self.p(t, (*path, i), 0) for i, t in enumerate(e.items))
        if isinstance(e, Claim):
            return self._claim(e, path)
        if isinstance(e, Tuple):
            bare = "bare" in e.hints()  # items side by side: a chain needs no brackets
            level = 0 if bare else PREC_REL
            items = [self.p(t, (*path, i), level) for i, t in enumerate(e.items)]
            if bare:
                return ",\\ ".join(items)
            return paren(", ".join(items))
        if isinstance(e, Integral):
            body = self.p(e.expr, (*path, 0), PREC_MUL)  # \int x e^{x}\,dx, \int (x + 1)\,dx
            var = self.p(e.var, (*path, 1), PREC_ATOM)
            if e.lower is not None and e.upper is not None:
                lo = self.p(e.lower, (*path, 2), 0)
                hi = self.p(e.upper, (*path, 3), 0)
                return f"\\int_{{{lo}}}^{{{hi}}} {body}\\,d{var}"
            return f"\\int {body}\\,d{var}"
        if isinstance(e, Limit):
            var = self.p(e.var, (*path, 1), PREC_ATOM)
            point = self.p(e.point, (*path, 2), 0)
            side = f"^{{{e.side}}}" if e.side else ""
            body = self.p(e.expr, (*path, 0), PREC_MUL + 1)
            return f"\\lim_{{{var}\\to {point}{side}}} {body}"
        if isinstance(e, BigOperator):
            # \sum runs over the product after it, up to a + or a - (ADR-0019 §3)
            body = self.p(e.expr, (*path, 0), PREC_MUL)
            if body.startswith("-"):
                body = paren(body)
            var = self.p(e.var, (*path, 1), PREC_ATOM)
            lo, hi = self.p(e.lower, (*path, 2), 0), self.p(e.upper, (*path, 3), 0)
            return f"{_BIG[type(e).__name__]}_{{{var}={lo}}}^{{{hi}}} {body}"
        if isinstance(e, Eq):
            return f"{self.p(e.lhs, (*path, 0), PREC_ADD)} = {self.p(e.rhs, (*path, 1), PREC_ADD)}"
        if isinstance(e, (Approx, Ne, Lt, Le, Gt, Ge)):
            lhs, rhs = self.p(e.lhs, (*path, 0), PREC_ADD), self.p(e.rhs, (*path, 1), PREC_ADD)
            return f"{lhs} {_RELATIONS[type(e).__name__]} {rhs}"
        if isinstance(e, And) and is_chain(e):
            first, second = e.items
            assert isinstance(first, (Lt, Le, Gt, Ge)) and isinstance(second, (Lt, Le, Gt, Ge))
            lo = self.p(first.lhs, (*path, 0, 0), PREC_ADD)
            mid = self.p(first.rhs, (*path, 0, 1), PREC_ADD)
            hi = self.p(second.rhs, (*path, 1, 1), PREC_ADD)
            op1, op2 = _RELATIONS[type(first).__name__], _RELATIONS[type(second).__name__]
            return f"{lo} {op1} {mid} {op2} {hi}"
        if is_system(e):
            assert isinstance(e, And)
            lines = [self.p(t, (*path, i), 0) for i, t in enumerate(e.items)]
            return f"\\begin{{cases}} {' \\\\ '.join(lines)} \\end{{cases}}"
        both = None if self.highlights else plus_minus(e)
        if both is not None:
            return self._node(both, path)
        if isinstance(e, (And, Or)):
            items = [self.p(t, (*path, i), PREC_REL) for i, t in enumerate(e.items)]
            return f" {CONNECTIVES[type(e).__name__]} ".join(items)
        if isinstance(e, In):
            element = self.p(e.element, (*path, 0), PREC_ADD)
            return f"{element} \\in {self.p(e.set, (*path, 1), PREC_ADD)}"
        if isinstance(e, FiniteSet):
            if not e.items:
                return "\\varnothing"
            items = [self.p(t, (*path, i), 0) for i, t in enumerate(e.items)]
            return f"\\left\\{{{', '.join(items)}\\right\\}}"
        if isinstance(e, Interval):
            lo, hi = self.p(e.lo, (*path, 0), 0), self.p(e.hi, (*path, 1), 0)
            left = "\\left(" if e.left_open else "\\left["
            right = "\\right)" if e.right_open else "\\right]"
            return f"{left}{lo}, {hi}{right}"
        if isinstance(e, Union):
            items = [self.p(t, (*path, i), PREC_ADD + 1) for i, t in enumerate(e.items)]
            return " \\cup ".join(items)
        if isinstance(e, NamedSet):
            return _SETS[e.kind]
        if isinstance(e, Wild):
            return f"\\mathtt{{{e.name}}}"
        if isinstance(e, WildSeq):
            return f"\\mathtt{{{e.name}\\ldots}}"
        raise TypeError(f"no LaTeX form for {type(e).__name__}")  # pragma: no cover

    def _add(self, e: Add, path: Path) -> str:
        parts: list[str] = []
        for i, t in enumerate(e.terms):
            tp = (*path, i)
            if i == 0:
                s = self.p(t, tp, PREC_ADD)
                parts.append(paren(s) if isinstance(t, Add) and "group" in t.hints() else s)
            elif isinstance(t, Neg) and tp not in self.highlights:
                sign = "\\pm" if "pm" in t.hints() else "-"
                parts.append(f" {sign} {self.p(t.arg, (*tp, 0), PREC_MUL)}")
            elif isinstance(t, Int) and t.value < 0 and tp not in self.highlights:
                parts.append(f" - {-t.value}")
            else:
                s = self.p(t, tp, PREC_ADD + 1)
                if s.startswith("-"):
                    s = paren(s)
                parts.append(f" + {s}")
        return "".join(parts)

    def _mul(self, e: Mul, path: Path, *, followed: bool = False) -> str:
        # Operator choices are made on the *plain* rendering, so highlight
        # markup can never hide a digit that needs a \cdot.
        plain = _Printer({}, color=False) if self.highlights else self
        out = ""
        prev_plain = ""
        prev: Expr | None = None
        n = len(e.factors)
        for i, f in enumerate(e.factors):
            fp = (*path, i)
            # A bare function argument runs on over the factors after it
            # (\sin x y is \sin(xy)) up to the next function name: close it
            # with brackets unless a function follows (\sin x\cos x).
            # The same after a product inside a product: 2\cos(1) \cdot x.
            closed = followed if i == n - 1 else not _leads_with_function(e.factors[i + 1])
            if isinstance(f, (Integral, BigOperator)):
                # 3\int f\,dx: the integral runs to its dx (a sum over every
                # factor after it), so only the last factor goes without brackets
                prec = 0 if i == n - 1 else PREC_ATOM + 1
                s, s_plain = self.p(f, fp, prec), plain.p(f, fp, prec)
            else:
                s, s_plain = self._factor(f, fp, i, closed), plain._factor(f, fp, i, closed)
            if i > 0 and s_plain.startswith("-"):
                s, s_plain = paren(s), paren(s_plain)
            if prev is not None and (
                _needs_cdot(prev, prev_plain, s_plain)
                or _fractions_side_by_side(prev, f)
                or _bare_factorial(f, s_plain)
            ):
                out += " \\cdot "
            elif _ends_in_control_word(prev_plain) and s_plain[:1].isalpha():
                out += " "  # \pi x, not \pix
            out += s
            prev, prev_plain = f, s_plain
        return out

    def _factor(self, f: Expr, fp: Path, i: int, closed: bool) -> str:
        if isinstance(f, Apply) and f.is_known and closed:
            return self._wrap(fp, self._apply(f, fp, force_parens=True))
        if isinstance(f, Pow) and _is_fn_power(f) and closed:  # \sin^{2}(x)y
            return self._wrap(fp, self._pow(f, fp, force_parens=True))
        if isinstance(f, Mul) and i == 0 and closed:
            return self._wrap(fp, self._mul(f, fp, followed=True))
        return self.p(f, fp, PREC_MUL + 1 if i > 0 else PREC_MUL)

    def _wrap(self, path: Path, s: str) -> str:
        if path in self.highlights:
            k = self.highlights[path]
            if self.color:
                return f"{{\\color{{{_COLORS[(k - 1) % len(_COLORS)]}}}{s}}}"
            return f"\\htmlClass{{hl-{k}}}{{{s}}}"
        return s

    def _pow(self, e: Pow, path: Path, *, force_parens: bool = False) -> str:
        exp = self.p(e.exp, (*path, 1), 0)
        if isinstance(e.base, Const) and e.base.kind is ConstKind.E:
            return f"e^{{{exp}}}"
        if isinstance(e.base, Apply) and _is_fn_power(e):
            fn = _function_name(e.base.fn)
            a = e.base.args[0]
            arg = self.p(a, (*path, 0, 0), 0)
            # The same rule as for \sin x: brackets unless the argument is a
            # single symbol or number (\cos^{2}(x^{2}), not \cos^{2} x^{2});
            # inside a product also when a factor follows (\sin^{2}(x)y).
            if force_parens or not _bare_argument(a):
                return f"{fn}^{{{exp}}}{paren(arg)}"
            return f"{fn}^{{{exp}}} {arg}"
        if isinstance(e.base, (Frac, Rat)):
            # \left(\frac{a}{b}\right)^{n}: on a bare fraction the exponent
            # would sit on the denominator
            return f"{paren(self.p(e.base, (*path, 0), 0))}^{{{exp}}}"
        if primed_dependent(e.base) is not None:  # (y')^{2}
            return f"{paren(self.p(e.base, (*path, 0), 0))}^{{{exp}}}"
        if isinstance(e.base, Apply) and e.base.fn in WITH_BRACKETS:  # \\Gamma(s)^{2}
            return f"{self.p(e.base, (*path, 0), 0)}^{{{exp}}}"
        if isinstance(e.base, Root) and not isinstance(e.exp, Int):
            return f"{paren(self.p(e.base, (*path, 0), 0))}^{{{exp}}}"  # (\\sqrt{2})^{n}
        base = self.p(e.base, (*path, 0), PREC_POW + 1)
        return f"{base}^{{{exp}}}"

    def _transform(self, e: Transform, path: Path) -> str:
        """``\\mathcal{L}\\{f\\}`` and the other transforms, with the letters that are not the
        usual ones (:mod:`incal.ir.transforms`)."""
        variable, target = shown_letters(e)
        body = self.p(e.expr, (*path, 0), 0)
        tall = any(t in body for t in (*_TALL, "\\begin"))
        left, right = ("\\left\\{", "\\right\\}") if tall else ("\\{", "\\}")
        name = f"\\mathcal{{{SCRIPTS[family(e.kind)]}}}"
        if variable:
            name += f"_{{{self.p(e.var, (*path, 1), 0)}}}"
        if is_inverse(e.kind):
            name += "^{-1}"
        after = paren(self.p(e.target, (*path, 2), 0)) if target else ""
        return f"{name}{left}{body}{right}{after}"

    def _claim(self, e: Claim, path: Path) -> str:
        """A claim in its words (:mod:`incal.ir.claims`)."""
        phrase = PHRASES[e.kind]
        if phrase.layout == "relation":
            lhs, rhs = (self.p(t, (*path, i), PREC_ADD) for i, t in enumerate(e.items))
            return f"{lhs} {phrase.one} {rhs}"
        if phrase.layout == "words":
            return f"\\text{{{phrase.one}}}"
        if phrase.layout == "side":
            letter, point = (self.p(t, (*path, i), PREC_POW) for i, t in enumerate(e.items))
            return f"{letter} = {point}^{{{phrase.one}}}"
        if phrase.layout == "expansion":
            sides = [self.p(t, (*path, i), PREC_ADD) for i, t in enumerate(e.items)]
            return " = ".join(sides) + phrase.one
        # a single statement and "for 0 < x < 1, x ≠ 1/2": no brackets
        alone = (len(e.items) == 1 and phrase.layout != "subject") or e.kind == "valid_for"
        prec = 0 if alone else PREC_REL
        items = [self.p(t, (*path, i), prec) for i, t in enumerate(e.items)]
        if phrase.layout == "subject":
            return f"{items[0]} \\text{{{phrase.one}}}"
        if not items:
            return f"\\text{{{phrase.none}}}"
        return f"\\text{{{phrase.label(counted(e.items))}}} {',\\ '.join(items)}"

    def _apply(self, e: Apply, path: Path, *, force_parens: bool) -> str:
        if is_dependent(e):
            return _symbol(e.fn)
        args = [self.p(a, (*path, i), 0) for i, a in enumerate(e.args)]
        if is_subscript(e):
            return f"{_symbol(e.fn)}_{{{args[0]}}}"
        if e.fn == "abs":
            return f"\\left|{args[0]}\\right|"
        if e.fn == "factorial":
            return f"{self.p(e.args[0], (*path, 0), PREC_ATOM)}!"
        if e.fn == "binomial":
            return f"\\binom{{{args[0]}}}{{{args[1]}}}"
        if e.fn == "exp":
            return f"e^{{{args[0]}}}"
        if e.fn == "log":
            return f"\\log_{{{args[0]}}}{paren(args[1])}"
        if e.fn == "step" and INDEX in e.hints() and (place := _switched_at(e.args[0])):
            var, at = place
            return f"{STEPS[step_name(e)]}_{{{self.p(at, path, 0)}}}({_symbol(var.name)})"
        around = square if BRACKETS in e.hints() else paren
        if e.fn == "step":
            return f"{STEPS[step_name(e)]}{around(args[0])}"
        if e.fn == "impulse":
            primes = f"^{{({args[1]})}}" if len(e.args) > 1 else ""
            if primes and isinstance(e.args[1], Int):
                primes = _primes(e.args[1].value)
            return f"\\delta{primes}{around(args[0])}"
        if e.fn in SIGNALS:
            return f"\\operatorname{{{e.fn}}}{paren(args[0])}"
        if e.fn == "polylog":
            return f"\\operatorname{{Li}}_{{{args[0]}}}{paren(args[1])}"
        if e.fn == "expint":
            return f"E_{{{args[0]}}}{paren(args[1])}"
        if e.fn == "besselj":
            return f"J_{{{args[0]}}}{paren(args[1])}"
        if e.fn == "polygamma":
            return f"\\psi^{{({args[0]})}}{paren(args[1])}"
        if e.fn == "hyp2f1":
            a, b, c, z = args
            return f"{{}}_{{2}}F_{{1}}{paren(f'{a}, {b}; {c}; {z}')}"
        if e.fn in ("EllipticF", "EllipticE", "EllipticPi") and len(args) > 1:
            # F(\varphi \mid m), \Pi(n; \varphi \mid m): the bar marks the
            # parameter m (a comma is often used for the modulus k)
            inner = "; ".join(args[:-1]) + " \\mid " + args[-1]
            return f"{_SPECIAL_NAMES[e.fn]}{paren(inner)}"
        if e.fn in SPECIAL_FUNCTIONS:
            return f"{_function_name(e.fn)}{paren(', '.join(args))}"
        if not e.is_known:
            return f"{_symbol(e.fn)}{around(', '.join(args))}"
        fn = _fn_name(e.fn)
        (arg,) = e.args
        if _bare_argument(arg) and not force_parens:
            return f"{fn} {args[0]}"
        return f"{fn}{paren(args[0])}"


def _switched_at(u: Expr) -> tuple[Sym, Expr] | None:
    """``t`` and ``2`` for ``t - 2``, ``t`` and ``0`` for ``t``."""
    if isinstance(u, Sym):
        return u, Int(0)
    if isinstance(u, Add) and len(u.terms) == 2:
        var, last = u.terms
        if isinstance(var, Sym) and isinstance(last, Neg) and last.arg.free_of(var):
            return var, last.arg
    return None


def _bare_argument(a: Expr) -> bool:
    """A function argument printed without brackets: one symbol, constant or
    unsigned number (``\\sin x``, ``\\ln 5``, ``\\cos y``). Anything else
    gets them, for ``f(u)`` and ``f^{n}(u)`` alike: ``\\sin(2x)``,
    ``\\cos^{2}(x^{2})``."""
    return (
        isinstance(a, Sym)
        or (isinstance(a, Apply) and a.fn == "abs")  # \\ln|x|: the bars delimit it
        or (isinstance(a, Const) and a.kind is not ConstKind.NEG_INF)
        or (isinstance(a, Int) and a.value >= 0)
        or (isinstance(a, Dec) and not a.text.startswith("-"))
        or is_dependent(a)
    )


def _leads_with_function(e: Expr) -> bool:
    """``e``, printed as a later factor of a product, starts with a function
    name (``\\cos``, ``\\operatorname{sech}``, ``\\log_{2}``), which ends the
    bare argument of a function before it: the parser reads ``\\sin x\\cos x``
    as ``\\sin(x)\\cos(x)`` (docs/04 §2)."""
    if isinstance(e, Apply):
        return e.is_known and e.fn not in _NOT_FUNCTION_TOKENS and not is_dependent(e)
    return isinstance(e, Pow) and _is_fn_power(e)


_NOT_FUNCTION_TOKENS = frozenset(
    {"abs", "exp", "digamma", "polygamma", "zeta", "besselj", *COMBINATORIAL, *SWITCHES}
)
"""Known functions whose printed form does not start with a function name:
``|x|``, ``e^{x}``, ``n!``, ``\\binom{n}{k}``, ``u(t - 2)``, and ``\\psi(x)`` and
``\\zeta(x)``, which the parser reads as a call of
the letter (``\\sin x\\psi(x)`` is ``\\sin(x\\psi(x))``)."""


def is_dependent(e: Expr) -> bool:
    """``y`` standing for ``y(x)``: a user function with the ``dependent``
    hint (implicit differentiation, ODEs). Printed as its name."""
    return isinstance(e, Apply) and not e.is_known and "dependent" in e.hints()


_SPECIAL_NAMES = {
    "Gamma": "\\Gamma",
    "uppergamma": "\\Gamma",
    "digamma": "\\psi",
    "zeta": "\\zeta",
    "EllipticF": "\\operatorname{F}",
    "EllipticE": "\\operatorname{E}",
    "EllipticK": "\\operatorname{K}",
    "EllipticPi": "\\Pi",
}
"""Special functions whose printed name differs from the IR name. The
Fresnel integrals keep their full names (``\\operatorname{FresnelS}``):
``\\operatorname{S}(x)`` would read back as ``S \\cdot x``. The elliptic
integrals are upright (``\\operatorname{K}(m)``) for the same reason: an
italic ``K(m)`` is the product ``K \\cdot m``. ``\\Gamma(a, x)`` is the
upper incomplete gamma function."""


def _fn_name(fn: str) -> str:
    return f"\\{fn}" if fn in _OPERATOR_NAMES else f"\\operatorname{{{fn}}}"


def _function_name(fn: str) -> str:
    return _SPECIAL_NAMES.get(fn, _fn_name(fn))


def _symbol(name: str) -> str:
    greek = {
        "alpha",
        "beta",
        "gamma",
        "delta",
        "epsilon",
        "theta",
        "lambda",
        "mu",
        "phi",
        "psi",
        "omega",
        "sigma",
        "tau",
        "rho",
        "eta",
        "zeta",
        "xi",
        "nu",
        "kappa",
        "chi",
        "iota",
        "upsilon",
        "varepsilon",
        "vartheta",
        "varrho",
        "varsigma",
        "varphi",
    }
    if name in greek:
        return f"\\{name}"
    letter, _, index = name.partition("_")
    if letter and (index.isdigit() or (len(index) == 1 and index.isalpha())):
        return f"{_symbol(letter)}_{{{index}}}"  # x_0 is written x_{0}, x_n x_{n}
    if letter and index.isalpha():
        shown = f"\\{index}" if index in greek or index == "infty" else f"\\text{{{index}}}"
        return f"{_symbol(letter)}_{{{shown}}}"  # T_{\\infty}, T_{\\text{env}}
    if len(name) == 1:
        return name
    return f"\\mathrm{{{name}}}"


WITH_BRACKETS = ("Gamma", "digamma", "zeta", "besselj")
"""``\\Gamma(s)``: the name is a letter, and the brackets are always there."""


def _is_fn_power(e: Pow) -> bool:
    """``Pow(Apply(f, x), n)`` to be printed as ``\\sin^{n} x`` (one-argument
    known functions only: ``\\log_b`` has no such form). Never for the
    exponent -1: ``\\sin^{-1} x`` reads as ``\\arcsin x``."""
    base = e.base
    return (
        isinstance(base, Apply)
        and base.is_known
        # |x|^{2}; \\psi^{2}(x) is ψ²·x; \\Gamma(s)^{2}
        and base.fn not in ("abs", *WITH_BRACKETS)
        and base.fn not in COMBINATORIAL  # (n!)^{2}
        and base.fn not in SWITCHES
        and len(base.args) == 1
        and "fn_power" in e.hints()
        and not _is_minus_one(e.exp)
    )


def _is_minus_one(e: Expr) -> bool:
    return (isinstance(e, Neg) and e.arg == Int(1)) or e == Int(-1)


def _ends_in_control_word(s: str) -> bool:
    """``s`` ends with a command such as ``\\pi``, which would swallow a
    following letter (``\\pix``)."""
    head = s.rstrip("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ")
    return len(head) < len(s) and head.endswith("\\")


_FUNCTION_LETTERS = frozenset("fghFG")
"""Letters the parser reads as functions before a bracket (docs/04 §2); so
does ``\\psi`` (the digamma function)."""


def _fractions_side_by_side(prev: Expr, nxt: Expr) -> bool:
    """Two quotients in a row, the first not a number:
    ``\\frac{\\sin 4x}{4x} \\cdot \\frac{7x}{\\sin 7x}`` reads better with the dot
    (a numeric coefficient, ``\\frac{1}{2}\\frac{x}{3}``, does not need it)."""
    return isinstance(prev, Frac) and isinstance(nxt, Frac) and not _is_number(prev)


def _is_number(e: Expr) -> bool:
    return not any(isinstance(n, Sym) for _, n in e.walk())


def _bare_factorial(e: Expr, plain: str) -> bool:
    """``n!`` after another factor: ``2n!`` could be read ``(2n)!``, so it
    is written ``2 \\cdot n!``; ``n(n - 1)!`` is clear."""
    return isinstance(e, Apply) and e.fn == "factorial" and not plain.startswith(("(", "\\left("))


def _needs_cdot(prev: Expr, prev_plain: str, nxt_plain: str) -> bool:
    """Juxtaposition would misread: ``3`` ``2`` → 32, ``2`` ``\\frac12`` →
    a mixed number, an operator followed by a factor (``\\frac{d}{dx}``,
    ``\\lim``), ``f`` ``(x+1)`` → the call ``f(x+1)``."""
    if primed_dependent(prev) is not None:  # y' \\cdot (x + 1), not the call y'(x + 1)
        return nxt_plain.startswith(("(", "\\left("))
    if isinstance(prev, (Derivative, Limit)):
        return True
    if isinstance(prev, Transform) and prev_plain.endswith("}"):
        return nxt_plain.startswith(("(", "\\left("))  # not \\mathcal{L}\\{f\\} at (s + 1)
    head = prev.base if isinstance(prev, Pow) else prev
    calls = isinstance(head, Sym) and (
        head.name in _FUNCTION_LETTERS or head.name in ("psi", "zeta")
    )
    if calls and nxt_plain.startswith(("(", "\\left(")):
        return True
    if nxt_plain[:1].isdigit() or nxt_plain.startswith("."):
        return True
    if isinstance(prev, Const) and prev.kind is ConstKind.E and nxt_plain.startswith("e^"):
        return True  # e \\cdot e^{x}, not ee^{x}
    return nxt_plain.startswith("\\frac") and prev_plain[-1:].isdigit()
