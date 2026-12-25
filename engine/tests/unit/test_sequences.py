r"""Sequences in the input (work package P5.7): ``a_{n+1}`` and ``T(n - 1)`` in
the parser and the printers, and what the router reads from recurrences."""

from __future__ import annotations

import pytest

from incal.ir.nodes import Apply, Eq, Expr, Int, Sym, Tuple
from incal.ir.sequences import CALL, elements
from incal.parse import ParseError, parse_latex
from incal.present.latex import to_latex
from incal.present.text import to_text
from incal.router import RouteError, route


def expr(latex: str) -> Expr:
    return parse_latex(latex).expr


# -- reading and printing --------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("latex", "printed", "text"),
    [
        ("a_n", "a_{n}", "a_n"),
        ("a_{n+1}", "a_{n + 1}", "a_(n + 1)"),
        ("a_n^2", "a_{n}^{2}", "a_n^2"),
        ("a_{2n}", "a_{2n}", "a_(2*n)"),
        ("x_{n+1}=x_n^2", "x_{n + 1} = x_{n}^{2}", "x_(n + 1) = x_n^2"),
        (r"\sum_{k=1}^{n}a_k", r"\sum_{k=1}^{n} a_{k}", "sum(a_k, k, 1, n)"),
        ("a_n!", "a_{n}!", "a_n!"),
        (r"\frac{a_{n+1}}{a_n}", r"\frac{a_{n + 1}}{a_{n}}", "a_(n + 1)/a_n"),
        (
            "a_{n+1}=2a_n+1,a_0=0",
            r"a_{n + 1} = 2a_{n} + 1,\ a_{0} = 0",
            "a_(n + 1) = 2*a_n + 1, a_0 = 0",
        ),
    ],
)
def test_elements_are_read_and_printed(latex: str, printed: str, text: str) -> None:
    e = expr(latex)
    assert to_latex(e) == printed
    assert to_text(e) == text
    assert expr(printed) == e


def test_a_number_as_index_stays_a_letter_of_its_own() -> None:
    assert expr("x_1+x_2").free_symbols() == (Sym("x_1"), Sym("x_2"))
    assert not elements(expr("n_0"))


def test_first_values_belong_to_the_sequence() -> None:
    e = expr("a_{n+1}=2a_n+1,a_0=0")
    assert isinstance(e, Tuple)
    given = e.items[1]
    assert isinstance(given, Eq) and isinstance(given.lhs, Apply)
    assert given.lhs.fn == "a" and given.lhs.args == (Int(0),)


@pytest.mark.parametrize(
    "latex",
    [
        "T(n)=2T(n-1)+1",
        "T(n)=2T(n/2)+n,T(1)=1",
        "f(n)=f(n-1)+f(n-2)",
        "f(n+1)=(n+1)f(n),f(0)=1",
    ],
)
def test_brackets_after_a_letter_are_an_index_in_a_recurrence(latex: str) -> None:
    found = parse_latex(latex)
    assert "assume-sequence-call" in [a.message_key for a in found.assumptions]
    assert all(CALL in x.hints() for x in elements(found.expr))
    assert elements(found.expr)
    assert "_" not in to_latex(found.expr)


@pytest.mark.parametrize("latex", ["f(x)=2x", "y(x+1)=2y(x)", "T(n-1)+T(n)", "a(n+1)=5"])
def test_other_brackets_are_not_an_index(latex: str) -> None:
    found = parse_latex(latex)
    assert "assume-sequence-call" not in [a.message_key for a in found.assumptions]
    assert not elements(found.expr)


@pytest.mark.parametrize("latex", ["(x)_n", "(a+b)_n", "2_n", r"\pi_n"])
def test_an_index_needs_a_letter_before_it(latex: str) -> None:
    with pytest.raises(ParseError) as err:
        parse_latex(latex)
    assert err.value.key == "parse-unsupported-subscript"


# -- the router ------------------------------------------------------------------------------------
def test_the_parts_of_a_recurrence() -> None:
    p = route(expr("a_{n+2}=a_{n+1}+a_n,a_0=0,a_1=1"))
    rec = p.recurrence
    assert p.kind == "recurrence" and rec is not None
    assert rec.names == ("a",) and rec.n.name == "n" and rec.start == 0 and rec.base == 1
    assert [(i.name, i.place) for i in rec.initial] == [("a", 0), ("a", 1)]
    assert len(rec.equations) == 1 and not rec.call


@pytest.mark.parametrize(
    ("latex", "start"),
    [
        ("a_{n+1}=2a_n", 0),
        ("a_{n+1}=2a_n,a_3=1", 3),
        ("a_{n+1}=2a_n,a_{-2}=1", -2),
        (r"a_{n+1}=2a_n,\ n\ge 5", 5),
        (r"a_{n}=2a_{n-1},\ n>5", 5),
        (r"a_{n+1}=\frac{a_n}{n}", 1),
        (r"a_{n+1}=\frac{n+2}{n}a_n", 1),
        ("a_n=a_{n-1}+n", 0),
        ("T(n)=2T(n/2)+n", 1),
        ("T(n)=2T(n/2)+n,T(4)=1", 4),
    ],
)
def test_the_first_index(latex: str, start: int) -> None:
    rec = route(expr(latex)).recurrence
    assert rec is not None and rec.start == start


def test_a_part_of_n_has_a_base() -> None:
    rec = route(expr("T(n)=9T(n/3)+n,T(1)=1")).recurrence
    assert rec is not None and rec.base == 3 and rec.call


@pytest.mark.parametrize("limit", ["a_n>0", r"a_n\ge 0", "0<a_n"])
def test_elements_that_are_not_negative(limit: str) -> None:
    rec = route(expr(f"a_{{n+1}}^2=4a_n^2,a_0=1,{limit}")).recurrence
    assert rec is not None and rec.positive


@pytest.mark.parametrize(
    ("latex", "key"),
    [
        ("a_n", "route-recurrence-form"),
        ("a_n+a_{n+1}", "route-recurrence-form"),
        ("a_n>2", "route-recurrence-form"),
        ("a_{n+1}=2a_n,b_0=6", "route-recurrence-form"),
        ("a_{n+1}=2a_n,x=0", "route-recurrence-form"),
        ("a_n=n^2", "route-recurrence-explicit"),
        ("a_{n+1}=a_{n+1}", "route-recurrence-explicit"),
        ("a_{n+x}=a_n", "route-recurrence-index"),
        ("a_{2n}=a_n", "route-recurrence-shift"),
        ("a_{n^2}=a_n", "route-recurrence-shift"),
        ("a_{n+1/2}=a_n", "route-recurrence-shift"),
        ("a_{-n}=a_n", "route-recurrence-shift"),
        ("a_{n+1}=a_{a_n}", "route-recurrence-shift"),
        ("T(n)=T(n/2)+T(n/4)+n", "route-recurrence-shift"),
        ("a_{n+30}=a_n", "route-recurrence-order"),
        ("a_{n+1}=2a_n,a_{100}=1", "route-recurrence-place"),
        ("a_{n+1}=2a_n,a_0=1,a_0=2", "route-recurrence-twice"),
        ("a_{n+1}=2a_n,a_{n+1}=3a_n", "route-recurrence-count"),
        ("a_{n+1}=2b_n,a_0=1", "route-recurrence-count"),
        ("a_{n+1}=ia_n", "route-recurrence-real"),
        ("a_{n+1}=aa_n", "route-recurrence-letter"),
        (r"a_{n+1}=2a_n,\ n\ge 3,\ a_0=1", "route-recurrence-range"),
        ("T(n)=2T(n/2)+n,T(1)=1,T(2)=4", "route-recurrence-power"),
        (r"\sum_{k=1}^{n}a_k", "route-recurrence-calculus"),
        (r"\lim_{n\to\infty}a_n", "route-recurrence-calculus"),
        (r"\frac{d}{dx}a_{n+1}x^2", "route-recurrence-calculus"),
    ],
)
def test_what_is_not_a_recurrence(latex: str, key: str) -> None:
    with pytest.raises(RouteError) as err:
        route(expr(latex))
    assert err.value.key == key


@pytest.mark.parametrize("task", ["differentiate", "integrate", "limit", "taylor", "maximize"])
def test_other_tasks_take_no_sequences(task: str) -> None:
    with pytest.raises(RouteError) as err:
        route(expr("a_{n+1}=2a_n"), task)
    assert err.value.key == "route-recurrence-task"


def test_a_generating_function_belongs_to_one_sequence() -> None:
    assert route(expr("a_{n+1}=2a_n,a_0=1"), "generating_function").kind == "generating"
    for latex in ("a_{n+1}=b_n,b_{n+1}=a_n", "T(n)=2T(n/2)+n"):
        with pytest.raises(RouteError) as err:
            route(expr(latex), "generating_function")
        assert err.value.key == "route-generating-form"
