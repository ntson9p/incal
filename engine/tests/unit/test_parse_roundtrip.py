"""Round trip and robustness properties of the parser (docs/04 §6).

* random Phase 0 IR → :func:`incal.present.latex.to_latex` → :func:`parse_latex`
  gives the same tree (also with highlight markup);
* random LaTeX-ish strings never raise anything but :class:`ParseError`, and
  error spans lie inside the input.
"""

from __future__ import annotations

import time

from hypothesis import HealthCheck, given, settings
from hypothesis import strategies as st

from incal.ir.build import PI, E, sym
from incal.ir.nodes import (
    Add,
    Apply,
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
)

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
        st.sampled_from(["sin", "cos", "ln"]),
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
        st.builds(lambda f, a: Apply(f, (a,)), st.sampled_from(["sin", "cos", "ln"]), children),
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
]  # fmt: skip


@settings(max_examples=1500, derandomize=True, deadline=None)
@given(
    st.one_of(st.lists(st.sampled_from(FRAGMENTS), max_size=30).map("".join), st.text(max_size=40))
)
def test_fuzz_only_parse_errors(source: str) -> None:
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
    assert time.perf_counter() - start < 0.5
