"""Round trip and robustness properties of the parser (docs/04 §6).

* random Phase 0 IR → :func:`incal.present.latex.to_latex` → :func:`parse_latex`
  gives the same tree (also with highlight markup);
* the same for Phase 1 IR (evaluation bars, integrals, limits, partial
  derivatives, comma lists and points, and implicit problems with a dependent
  ``y``), comparing the hints the parser sets as well;
* the same for sums, products, factorials and binomials (Phase 5): the tree
  comes back, or, when an index stands outside its sum, the input is refused
  with ``parse-sum-scope``;
* random LaTeX-ish strings never raise anything but :class:`ParseError`, and
  error spans lie inside the input.
"""

from __future__ import annotations

import time

import pytest
from hypothesis import HealthCheck, given, settings
from hypothesis import strategies as st

from incal.ir.build import INF, PI, E, sym
from incal.ir.nodes import (
    Add,
    Apply,
    At,
    BigOperator,
    Dec,
    Derivative,
    Domain,
    Eq,
    Expr,
    Frac,
    Int,
    Integral,
    Limit,
    Meta,
    Mul,
    Neg,
    Pow,
    Product,
    Root,
    Sum,
    Sym,
    Tuple,
)
from incal.parse import ParseError, parse_latex
from incal.present.latex import to_latex

X, Y = sym("x"), sym("y")

# ---------------------------------------------------------------------------
# Random IR of the Phase 0 subset
# ---------------------------------------------------------------------------
# Exclusions, each a form that is legitimately ambiguous to print or that the
# printer deliberately flattens:
#   * Add directly inside Add and Mul directly inside Mul: the printer emits
#     no brackets (``a + b + c``), which reads back as one flat node.
#   * Neg(Neg(…)): excluded as in the brief (it does round-trip as ``-(-x)``).
#   * Neg(Int) and Int < 0 are not generated: a written negative number is
#     ``Neg(Int)`` and prints the same way.
#   * Apply("exp", …) prints as ``e^{…}``, which reads back as Pow(e, …).
#   * Pow(Apply(f, …), -1) with the ``fn_power`` hint prints ``\sin^{-1} x``,
#     which reads back as ``\arcsin x`` (docs/04 §2).
#   * Only the symbols x and y: ``d`` would print ``\frac{d}{dx}``-like
#     fractions that read back as derivative operators.
# Not excluded (they do round-trip): a Mul whose first factor is a Neg
# (``(-x)y``), Neg factors after the first (``x(-y)``), Pow of a function
# with and without the ``fn_power`` hint, derivatives anywhere.

LEAVES: st.SearchStrategy[Expr] = st.one_of(
    st.integers(min_value=0, max_value=1000).map(Int),
    st.sampled_from([X, Y]),
    st.sampled_from([PI, E]),
    st.sampled_from([Dec("2.5"), Dec("0.75")]),
)

# Functions printed as \sin, as \operatorname{sech} and (for Apply only) as
# bars: a function name ends a bare argument before it (\sin x\cos x),
# anything else is absorbed (\sin x y), so the printer brackets by what
# follows.
FUNCTIONS = ["sin", "cos", "ln", "tan", "sech"]

FN_POWER = Meta(hints=("fn_power",))


def _add(children: st.SearchStrategy[Expr]) -> st.SearchStrategy[Expr]:
    term = children.filter(lambda e: not isinstance(e, Add))
    later = st.one_of(term, term.filter(lambda e: not isinstance(e, Neg)).map(Neg))
    return st.tuples(term, st.lists(later, min_size=1, max_size=3)).map(
        lambda p: Add((p[0], *p[1]))
    )


def _mul(children: st.SearchStrategy[Expr]) -> st.SearchStrategy[Expr]:
    factor = children.filter(lambda e: not isinstance(e, Mul))
    return st.lists(factor, min_size=2, max_size=3).map(lambda fs: Mul(tuple(fs)))


def _pow(children: st.SearchStrategy[Expr]) -> st.SearchStrategy[Expr]:
    exponent = st.one_of(
        st.integers(min_value=0, max_value=20).map(Int),
        st.integers(min_value=1, max_value=5).map(lambda n: Neg(Int(n))),
        children,
    )
    plain = st.builds(Pow, children, exponent)
    fn_power = st.builds(
        lambda f, a, n: Pow(Apply(f, (a,)), n, FN_POWER),
        st.sampled_from(FUNCTIONS),
        children,
        exponent.filter(lambda n: n != Neg(Int(1))),
    )
    return st.one_of(plain, fn_power)


def _extend(children: st.SearchStrategy[Expr]) -> st.SearchStrategy[Expr]:
    return st.one_of(
        _add(children),
        _mul(children),
        children.filter(lambda e: not isinstance(e, Neg)).map(Neg),
        st.builds(Frac, children, children),
        _pow(children),
        st.builds(Root, children, st.one_of(st.just(Int(2)), st.just(Int(3)), children)),
        st.builds(lambda f, a: Apply(f, (a,)), st.sampled_from([*FUNCTIONS, "abs"]), children),
        st.builds(Derivative, children, st.sampled_from([X, Y]), st.integers(1, 3)),
    )


EXPRS: st.SearchStrategy[Expr] = st.recursive(LEAVES, _extend, max_leaves=12)
PROBLEMS: st.SearchStrategy[Expr] = st.one_of(EXPRS, st.builds(Eq, EXPRS, EXPRS))


@settings(
    max_examples=600, derandomize=True, deadline=None, suppress_health_check=[HealthCheck.too_slow]
)
@given(PROBLEMS)
def test_print_then_parse_is_identity(e: Expr) -> None:
    latex = to_latex(e)
    assert parse_latex(latex).expr == e, latex


# ---------------------------------------------------------------------------
# Random IR of the Phase 1 subset
# ---------------------------------------------------------------------------
# On top of the Phase 0 exclusions:
#   * Limit points are Phase 0 expressions or ±∞: an integral ending a point
#     would print ``\lim_{x\to \int x\,dx^{+}}``, where ``dx^{+}`` is no
#     differential; the IR constant NEG_INF prints as ``-\infty``, which reads
#     back as Neg(∞).
#   * Lists and points only at the top (a bare list's items may be points
#     and equations), as the parser accepts them.
#   * Implicit problems use a separate strategy: ``y`` is ``y(x)`` (the
#     ``dependent`` hint) everywhere, and a dependent derivative occurs.

PARTIAL = Meta(hints=("partial",))
BARE = Meta(hints=("bare",))
Y_DEP = Apply("y", (X,), Meta(hints=("dependent",)))
VARS = st.sampled_from([X, Y])
ORDERS = st.integers(1, 3)
LIMIT_POINTS = st.one_of(EXPRS, st.just(INF), st.just(Neg(INF)))
HINTS = ("partial", "dependent", "bare", "fn_power")


def _calculus(children: st.SearchStrategy[Expr]) -> st.SearchStrategy[Expr]:
    return st.one_of(
        _extend(children),
        st.builds(lambda e, v, n: Derivative(e, v, n, PARTIAL), children, VARS, ORDERS),
        st.builds(At, children, VARS, children),
        st.builds(Integral, children, VARS),
        st.builds(Integral, children, VARS, children, children),
        st.builds(Limit, children, VARS, LIMIT_POINTS, st.sampled_from([None, "+", "-"])),
    )


# ``f`` is a symbol here: a product such as ``f \\cdot (x+1)`` must not print as
# the call ``f(x+1)``.
LEAVES_V1: st.SearchStrategy[Expr] = st.one_of(LEAVES, st.just(sym("f")))
EXPRS_V1: st.SearchStrategy[Expr] = st.recursive(LEAVES_V1, _calculus, max_leaves=10)
EQUATIONS_V1 = st.builds(Eq, EXPRS_V1, EXPRS_V1)
POINTS = st.lists(EXPRS_V1, min_size=2, max_size=3).map(lambda items: Tuple(tuple(items)))
BARE_LISTS = st.lists(st.one_of(EXPRS_V1, EQUATIONS_V1, POINTS), min_size=2, max_size=3).map(
    lambda items: Tuple(tuple(items), BARE)
)
PROBLEMS_V1: st.SearchStrategy[Expr] = st.one_of(EXPRS_V1, EQUATIONS_V1, BARE_LISTS)


def _dependent(children: st.SearchStrategy[Expr]) -> st.SearchStrategy[Expr]:
    return st.one_of(
        _extend(children).filter(lambda e: not isinstance(e, Derivative) or e.var == X),
        st.builds(Derivative, children, st.just(X), ORDERS),
    )


DEP_LEAVES: st.SearchStrategy[Expr] = st.one_of(
    st.integers(min_value=0, max_value=100).map(Int),
    st.sampled_from([X, Y_DEP, PI, E]),
    ORDERS.map(lambda n: Derivative(Y_DEP, X, n)),
)
DEP_EXPRS: st.SearchStrategy[Expr] = st.recursive(DEP_LEAVES, _dependent, max_leaves=10)
DEP_PROBLEMS: st.SearchStrategy[Expr] = st.one_of(
    st.builds(lambda n, rhs: Eq(Derivative(Y_DEP, X, n), rhs), ORDERS, DEP_EXPRS),
    st.builds(
        lambda n, lhs, rhs: Tuple((Derivative(Y_DEP, X, n), Eq(lhs, rhs)), BARE),
        ORDERS,
        DEP_EXPRS,
        DEP_EXPRS,
    ),
)


# Hypothesis notes the repr of a strategy whose filter rejected a draw; for
# these nested strategies that repr is large, which it reports as a warning.
LARGE_REPR = pytest.mark.filterwarnings("ignore:Generating overly large repr")


def shape(e: Expr) -> object:
    """``e`` with the hints the parser sets (meta is not part of equality)."""
    hints = tuple(h for h in e.hints() if h in HINTS)
    return (type(e).__name__, hints, tuple(shape(c) for c in e.children()))


@LARGE_REPR
@settings(
    max_examples=600, derandomize=True, deadline=None, suppress_health_check=[HealthCheck.too_slow]
)
@given(PROBLEMS_V1)
def test_phase_1_print_then_parse_is_identity(e: Expr) -> None:
    latex = to_latex(e)
    parsed = parse_latex(latex).expr
    assert parsed == e, latex
    assert shape(parsed) == shape(e), latex


@LARGE_REPR
@settings(
    max_examples=300, derandomize=True, deadline=None, suppress_health_check=[HealthCheck.too_slow]
)
@given(DEP_PROBLEMS)
def test_implicit_problem_print_then_parse_is_identity(e: Expr) -> None:
    latex = to_latex(e)
    parsed = parse_latex(latex).expr
    assert parsed == e, latex
    assert shape(parsed) == shape(e), latex


@settings(
    max_examples=300, derandomize=True, deadline=None, suppress_health_check=[HealthCheck.too_slow]
)
@given(PROBLEMS, st.data(), st.booleans())
def test_highlighted_print_then_parse_is_identity(
    e: Expr, data: st.DataObject, color: bool
) -> None:
    paths = [p for p, _ in e.walk()]
    path = data.draw(st.sampled_from(paths))
    latex = to_latex(e, {path: 1}, color=color)
    assert parse_latex(latex).expr == e, latex


@LARGE_REPR
@settings(
    max_examples=300, derandomize=True, deadline=None, suppress_health_check=[HealthCheck.too_slow]
)
@given(st.data(), st.booleans())
def test_phase_1_highlighted_print_then_parse_is_identity(data: st.DataObject, color: bool) -> None:
    e = data.draw(PROBLEMS_V1 if data.draw(st.booleans()) else DEP_PROBLEMS, label="problem")
    # A whole bare list is never highlighted: steps highlight parts of it.
    paths = [p for p, _ in e.walk() if p or not isinstance(e, Tuple)]
    path = data.draw(st.sampled_from(paths))
    latex = to_latex(e, {path: 1}, color=color)
    assert parse_latex(latex).expr == e, latex


# ---------------------------------------------------------------------------
# Random IR of the Phase 5 subset: sums, products, n!, binomials (ADR-0019)
# ---------------------------------------------------------------------------
# On top of the Phase 0 exclusions: a base or factor may be any of them. The
# letters are generated without a domain; ``whole`` then makes whole numbers
# of the ones that the parser reads as such.
K, M, N = (Sym(name, Domain.INTEGER) for name in "kmn")
LEAVES_V5: st.SearchStrategy[Expr] = st.one_of(LEAVES, st.sampled_from([K, M, N]))


def _sums(children: st.SearchStrategy[Expr]) -> st.SearchStrategy[Expr]:
    index = st.sampled_from([K, M])
    upper = st.one_of(children, st.just(INF))
    return st.one_of(
        _extend(children),
        st.builds(Sum, children, index, children, upper),
        st.builds(Product, children, index, children, upper),
        children.map(lambda a: Apply("factorial", (a,))),
        st.builds(lambda a, b: Apply("binomial", (a, b)), children, children),
    )


EXPRS_V5: st.SearchStrategy[Expr] = st.recursive(LEAVES_V5, _sums, max_leaves=10)


def _whole_names(e: Expr) -> set[str]:
    names: set[str] = set()
    for _, node in e.walk():
        parts: tuple[Expr, ...] = ()
        if isinstance(node, BigOperator):
            parts = (node.var, node.lower, node.upper)
        elif isinstance(node, Apply) and node.fn in ("factorial", "binomial"):
            parts = node.args
        for part in parts:
            names |= {s.name for _, s in part.walk() if isinstance(s, Sym)}
        if isinstance(node, Product):  # the letters i to n of a factor (ADR-0019 §8)
            letters = {s.name for _, s in node.expr.walk() if isinstance(s, Sym)}
            names |= letters & set("ijklmn")
    return names


def _with_domains(e: Expr, whole: set[str]) -> Expr:
    if isinstance(e, Sym):
        return Sym(e.name, Domain.INTEGER if e.name in whole else Domain.REAL)
    kids = e.children()
    return e.rebuild(tuple(_with_domains(c, whole) for c in kids)) if kids else e


def _outside(e: Expr, inside: frozenset[str] = frozenset()) -> set[str]:
    """The letters that stand outside every sum with that index."""
    if isinstance(e, Sym):
        return set() if e.name in inside else {e.name}
    if isinstance(e, BigOperator):
        bounds = _outside(e.lower, inside) | _outside(e.upper, inside)
        return bounds | _outside(e.expr, inside | {e.var.name})
    return set().union(*(_outside(c, inside) for c in e.children()))


@LARGE_REPR
@settings(
    max_examples=900, derandomize=True, deadline=None, suppress_health_check=[HealthCheck.too_slow]
)
@given(EXPRS_V5)
def test_phase_5_print_then_parse_is_identity(drawn: Expr) -> None:
    e = _with_domains(drawn, _whole_names(drawn))
    latex = to_latex(e)
    indices = {n.var.name for _, n in e.walk() if isinstance(n, BigOperator)}
    if indices & _outside(e):
        with pytest.raises(ParseError) as err:
            parse_latex(latex)
        assert err.value.key == "parse-sum-scope", latex
    else:
        assert parse_latex(latex).expr == e, latex


# ---------------------------------------------------------------------------
# Fuzzing: only ParseError, quickly, with spans inside the input
# ---------------------------------------------------------------------------
FRAGMENTS = [
    "x", "y", "e", "i", "d", "2", "10", "2.5", ".", ",", " ", "+", "-", "=", "^", "_",
    "{", "}", "(", ")", "[", "]", "|", "'", "!", "/", "*", "~", "\\", "−", "×", "·", "π", "²",
    "\\frac", "\\dfrac", "\\sqrt", "\\sin", "\\cos", "\\ln", "\\log", "\\exp", "\\lg",
    "\\cdot", "\\times", "\\pi", "\\alpha", "\\infty", "\\left(", "\\right)", "\\left|",
    "\\right|", "\\left.", "\\left", "\\right", "\\bigl(", "\\bigr)", "\\,", "\\;", "\\quad",
    "\\displaystyle", "\\mathrm{d}", "\\mathrm{e}", "\\mathrm", "\\operatorname{arccot}",
    "\\operatorname{", "\\operatorname{foo}", "\\htmlClass{hl-1}", "\\color{red}", "\\color",
    "\\frac{d}{dx}", "\\frac{d^2}{dx^2}", "\\frac{dy}{dx}", "\\int", "\\foo", "\\sinx",
    "\\lvert", "\\rvert", "\\{", "\\}", "\\\\", "&",
    # Phase 1
    "dx", "\\,dx", "dy", "d", "t", "f", "g", "y'", "''", "^{\\prime}", "\\prime", "′",
    "\\int_0^1", "\\iint", "\\oint", "∫", "\\lim", "\\lim_{x\\to 0}", "_{x\\to", "\\to",
    "\\rightarrow", "^+", "^{-}", "\\partial", "\\frac{\\partial}{\\partial x}", "∂",
    "\\partial_x", "\\right|_{x=1}", "\\Big|", "|_{x=2}", "\\right.", "\\div", ",\\ ",
    "(1, 2)", "1,5", "\\sum", "\\begin{cases}", "\\end{cases}", "\\begin{vmatrix}", "<",
    # Phase 5
    "\\sum_{k=1}^{n}", "\\sum_{n=0}^\\infty", "\\prod", "\\prod_{k=1}^3", "k", "n!", "\\binom",
    "\\binom{n}{k}", "\\dbinom", "_{k=1}", "_{n\\ge 1}", "\\choose", "\\cdots",
    "\\le", "\\operatorname{arcsinh}", "\\sinh^{-1}", "f^{-1}", "2\\frac{1}{2}", "1/2x",
]  # fmt: skip


@settings(max_examples=1500, derandomize=True, deadline=None)
@given(
    st.one_of(st.lists(st.sampled_from(FRAGMENTS), max_size=30).map("".join), st.text(max_size=40))
)
def test_fuzz_only_parse_errors(source: str) -> None:
    elapsed = _timed_parse(source)
    if elapsed >= FUZZ_SECONDS:
        # A pathological input is slow every time; one stall of the machine
        # (a busy CI runner, a garbage collection) is not (CI, 2026-12-19:
        # 0.91 s once, fast on replay).
        elapsed = min(elapsed, _timed_parse(source))
    assert elapsed < FUZZ_SECONDS, source


FUZZ_SECONDS = 0.5


def _timed_parse(source: str) -> float:
    start = time.perf_counter()
    try:
        result = parse_latex(source)
    except ParseError as err:
        lo, hi = err.span
        assert 0 <= lo <= hi <= len(source), (source, err)
        assert err.key.startswith("parse-")
        assert err.message
    else:
        # anything that parses can be printed and read back
        parse_latex(to_latex(result.expr))
    return time.perf_counter() - start
