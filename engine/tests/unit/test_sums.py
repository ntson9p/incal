r"""Finite sums with steps (P5.1): :mod:`incal.solvers.sums` and its
pipeline. No expected value is written here from memory: every answer is
read back from its LaTeX and compared with SymPy, which adds up the terms
of the original sum one by one (:func:`_added`)."""

from __future__ import annotations

import itertools

import pytest
import sympy

from incal.core.steps import VStatus
from incal.ir.nodes import Expr
from incal.oracle.sympy_adapter import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.schema import SolutionDoc
from incal.verify import equivalent

VALUES = {
    "x": sympy.Rational(3, 5),
    "a": sympy.Rational(7, 3),
    "b": sympy.Rational(-2, 7),
    "r": sympy.Rational(-5, 4),
    "c": sympy.Integer(3),
}
"""The letters that are not a bound."""
WHOLE = ("n", "m")


def _added(e: sympy.Expr, env: dict[str, sympy.Expr]) -> sympy.Expr:
    """``e`` at ``env``, every sum and product term by term."""
    if isinstance(e, sympy.Sum | sympy.Product):
        *inner, (index, lower, upper) = e.limits  # the last one is the outermost
        term = e.func(e.function, *inner) if inner else e.function
        low, high = _added(lower, env), _added(upper, env)
        terms = [
            _added(term, {**env, index.name: sympy.Integer(i)})
            for i in range(int(low), int(high) + 1)
        ]
        return sympy.Add(*terms) if isinstance(e, sympy.Sum) else sympy.Mul(*terms)
    if isinstance(e, sympy.Symbol):
        return sympy.sympify(env.get(e.name, e))
    if not e.args:
        return e
    return e.func(*(_added(a, env) for a in e.args))


def _expression(latex: str) -> sympy.Expr:
    return to_sympy(parse_latex(latex).expr)


def _same(u: sympy.Expr, v: sympy.Expr) -> bool:
    if u.is_Rational and v.is_Rational:
        return bool(u == v)
    return bool(abs(sympy.N(u - v, 40)) < sympy.Float("1e-25") * (1 + abs(sympy.N(u, 40))))


def _check(source: str, doc: SolutionDoc, first: int = 1) -> None:
    """The answer of ``doc`` has the value of ``source``, also in its other
    forms, for bounds from ``first`` on."""
    answer = doc["answer"]
    assert answer is not None
    problem = _expression(source)
    letters = [w for w in WHOLE if any(s.name == w for s in problem.free_symbols)]
    for latex in (answer["latex"], *(f["latex"] for f in answer["alt_forms"])):
        value = _expression(latex)
        for point in itertools.product(range(first, first + 5), repeat=len(letters)):
            env = {**VALUES, **dict(zip(letters, map(sympy.Integer, point), strict=True))}
            if "m" in env and "n" in env and env["n"] < env["m"]:
                continue
            assert _same(_added(problem, env), _added(value, env)), (latex, env)


PROVEN = [
    # sums of powers and linearity
    (r"\sum_{k=1}^{n} k", 1),
    (r"\sum_{k=1}^{n} k^2", 1),
    (r"\sum_{k=1}^{n} k^3", 1),
    (r"\sum_{k=1}^{n} k^7", 1),
    (r"\sum_{k=0}^{n} k^2", 0),
    (r"\sum_{k=1}^{n} (2k-1)", 1),
    (r"\sum_{k=1}^{n} (3k^2-5k+4)", 1),
    (r"\sum_{k=1}^{n} (2k+1)^2", 1),
    (r"\sum_{k=1}^{n} k(k+1)(k+2)", 1),
    (r"\sum_{k=1}^{n} (a k+b)", 1),
    (r"\sum_{k=1}^{n} \frac{k}{n^2}", 1),
    (r"\frac{2}{n}\sum_{k=1}^{n} \left(1+\frac{2k}{n}\right)^2", 1),
    (r"2\sum_{k=1}^{n} k+n", 1),
    (r"\left(\sum_{k=1}^{n} k\right)^2-\sum_{k=1}^{n} k^3", 1),
    # other bounds
    (r"\sum_{k=3}^{n} k^2", 3),
    (r"\sum_{k=-3}^{n} k^3", 1),
    (r"\sum_{k=-20}^{n} k^2", 1),
    (r"\sum_{k=m}^{n} k", 1),
    (r"\sum_{k=1}^{2n} k^2", 1),
    (r"\sum_{k=n}^{2n} k", 1),
    (r"\sum_{k=n+1}^{2n} (2k-1)", 1),
    (r"\sum_{k=1}^{n} \sum_{j=1}^{k} j", 1),
    (r"\sum_{k=1}^{n} \sum_{j=1}^{m} (k+j)", 1),
    # geometric sums
    (r"\sum_{k=0}^{n} 2^k", 1),
    (r"\sum_{k=1}^{n} \frac{1}{2^k}", 1),
    (r"\sum_{k=0}^{n} x^k", 1),
    (r"\sum_{k=1}^{n} a r^{k-1}", 1),
    (r"\sum_{k=0}^{n} (-1)^k", 1),
    (r"\sum_{k=2}^{n} \frac{3\cdot 2^k}{5^{k+1}}", 2),
    (r"\sum_{k=1}^{n} (2^k+k)", 1),
    # a polynomial times a geometric term
    (r"\sum_{k=1}^{n} k\cdot 2^k", 1),
    (r"\sum_{k=1}^{n} \frac{k}{2^k}", 1),
    (r"\sum_{k=1}^{n} k^2\cdot 3^k", 1),
    (r"\sum_{k=1}^{n} (-1)^k k", 1),
    (r"\sum_{k=1}^{n} (-1)^{k-1} k^2", 1),
    (r"\sum_{k=1}^{n} k x^k", 1),
    (r"\sum_{k=1}^{n} k x^{k-1}", 1),
    (r"\sum_{k=0}^{n} (2k+1) x^k", 1),
    (r"\sum_{k=1}^{n} k^2 x^k", 1),
    # telescoping sums
    (r"\sum_{k=1}^{n} \left(\frac{1}{k}-\frac{1}{k+1}\right)", 1),
    (r"\sum_{k=1}^{n} \frac{1}{k(k+1)}", 1),
    (r"\sum_{k=1}^{n} \frac{1}{k(k+2)}", 1),
    (r"\sum_{k=1}^{n} \frac{1}{4k^2-1}", 1),
    (r"\sum_{k=2}^{n} \frac{1}{k^2-1}", 2),
    (r"\sum_{k=1}^{n} \frac{1}{k(k+1)(k+2)}", 1),
    (r"\sum_{k=1}^{n} \frac{3k+1}{k(k+1)(k+2)}", 1),
    (r"\sum_{k=1}^{n} \frac{2k+1}{k^2(k+1)^2}", 1),
    (r"\sum_{k=1}^{n} \frac{k}{k^4+k^2+1}", 1),
    (r"\sum_{k=1}^{n} \frac{k^2}{4k^2-1}", 1),
    (r"\sum_{k=1}^{n} \left(k+\frac{1}{k(k+1)}\right)", 1),
    (r"\sum_{k=1}^{n} \frac{1}{(k+a)(k+a+1)}", 1),
    (r"\sum_{k=1}^{n} \frac{(-1)^{k+1}(2k+1)}{k(k+1)}", 1),
    # factorials and binomials
    (r"\sum_{k=1}^{n} k\cdot k!", 1),
    (r"\sum_{k=1}^{n} \frac{k}{(k+1)!}", 1),
    (r"\sum_{k=1}^{n} (k^2+1) k!", 1),
    (r"\sum_{k=1}^{n} \frac{k\cdot 2^k}{(k+2)!}", 1),
    (r"\sum_{k=0}^{n} \frac{k\cdot 2^k}{(k+1)(k+2)}", 1),
    (r"\sum_{k=2}^{n} \binom{k}{2}", 2),
    (r"\sum_{k=m}^{n} \binom{k}{m}", 1),
    (r"\sum_{k=0}^{n} \binom{m+k}{k}", 1),
    # numbers as bounds
    (r"\sum_{k=1}^{4} k^2", 1),
    (r"\sum_{k=1}^{100} k", 1),
    (r"\sum_{k=5}^{30} (k^2-k)", 1),
    (r"\sum_{k=-20}^{-10} k^2", 1),
    (r"\sum_{k=1}^{100} k\cdot 2^k", 1),
    (r"\sum_{k=1}^{99} \frac{1}{k(k+1)}", 1),
    (r"\sum_{k=1}^{20} \frac{1}{k}", 1),
    (r"\sum_{k=0}^{4} \binom{4}{k}", 1),
    (r"\sum_{k=0}^{3} \frac{x^k}{k!}", 1),
    (r"\sum_{k=1}^{60} k!", 1),
    (r"\sum_{k=1}^{0} k", 1),
    (r"\sum_{k=1}^{200} k\cdot 2^k", 1),
    (r"\sum_{k=1}^{200} (-3)^k", 1),
    # without a sum
    ("5!", 1),
    (r"\binom{10}{3}", 1),
    (r"\frac{(n+1)!}{n!}", 1),
    (r"\frac{(2n)!}{(2n-2)!}", 1),
    (r"\binom{n}{2}+\binom{n}{3}", 1),
]


@pytest.mark.parametrize(("source", "first"), PROVEN)
def test_proven_for_every_bound(source: str, first: int) -> None:
    doc = solve(source)
    assert doc["status"] == "full_steps", doc.get("error")
    assert doc["steps"]
    assert doc["verification"]["status"] == "passed", doc["verification"]
    _check(source, doc, first)


NUMERIC = [
    (r"\sum_{k=1}^{n} \left(\sqrt{k+1}-\sqrt{k}\right)", 1),
    (r"\sum_{k=1}^{n} \frac{1}{\sqrt{k+1}+\sqrt{k}}", 1),
    (r"\sum_{k=1}^{n} \frac{1}{\sqrt{2k+1}+\sqrt{2k-1}}", 1),
    (r"\sum_{k=1}^{n} \frac{1}{(k+1)\sqrt{k}+k\sqrt{k+1}}", 1),
    (r"\sum_{k=1}^{n} \ln\frac{k+1}{k}", 1),
    (r"\sum_{k=1}^{n} \ln\left(1+\frac{1}{k}\right)", 1),
    (r"\sum_{k=2}^{n} \ln\left(1-\frac{1}{k^2}\right)", 2),
    (r"\sum_{k=1}^{n} \left(\arctan(k+1)-\arctan k\right)", 1),
    (r"\sum_{k=1}^{n} \sin(kx)", 1),
    (r"\sum_{k=1}^{n} \cos(kx)", 1),
    (r"\sum_{k=1}^{n} \cos\frac{k\pi}{3}", 1),
    (r"\sum_{k=1}^{n} k\cos(k\pi)", 1),
    (r"\sum_{k=1}^{n} \sin(k\pi)", 1),
    (r"\sum_{k=1}^{4} \sin\frac{k\pi}{2}", 1),
    (r"\sum_{k=1}^{3} \sqrt{k}", 1),
    (r"\sum_{k=1}^{3} \ln k", 1),
]


@pytest.mark.parametrize(("source", "first"), NUMERIC)
def test_checked_with_50_digits(source: str, first: int) -> None:
    doc = solve(source)
    assert doc["status"] == "full_steps", doc.get("error")
    assert doc["verification"]["status"] == "numeric"
    _check(source, doc, first)


def _conditions(source: str) -> list[str]:
    return [c["latex"] for c in solve(source)["conditions"]]


def test_conditions() -> None:
    assert _conditions(r"\sum_{k=1}^{n} k^2") == [r"n \ge 1"]
    assert _conditions(r"\sum_{k=0}^{n} x^k") == [r"n \ge 0", r"x \neq 1"]
    assert _conditions(r"\sum_{k=0}^{n} 2^k") == [r"n \ge 0"]
    assert _conditions(r"\sum_{k=m}^{n} \binom{k}{m}") == [r"n \ge m", r"m \ge 0"]
    assert _conditions(r"\sum_{k=1}^{100} k") == []
    assert _conditions(r"\sum_{k=1}^{2n-1} k") == [r"n \ge 1"]


@pytest.mark.parametrize(
    "source",
    [
        r"\sum_{k=1}^{n} \frac{1}{k}",
        r"\sum_{k=1}^{n} \frac{1}{k^2}",
        r"\sum_{k=1}^{n} k!",
        r"\sum_{k=1}^{n} \sqrt{k}",
        r"\sum_{k=1}^{n} \frac{2^k}{k}",
        r"\sum_{k=1}^{n} \frac{1}{2k-1}",
        r"\sum_{k=1}^{n} \frac{1}{k!}",
    ],
)
def test_no_formula(source: str) -> None:
    doc = solve(source)
    assert doc["status"] == "unsolved"
    assert doc["error_key"] == "sum-no-formula"
    assert doc["answer"] is None


@pytest.mark.parametrize(
    "source",
    [
        r"\sum_{k=1}^{1000} \frac{1}{k}",
        r"\sum_{k=1}^{100} \sqrt{k}",
        r"\sum_{k=1}^{100} k!",
        r"\sum_{k=1}^{200} \sqrt{k!}",
        r"-\sum_{k=1}^{50} \frac{\sin k}{k}",
        r"\sum_{k=50}^{60} \frac{1}{\sqrt{k!}}",
    ],
)
def test_added_up_as_a_decimal(source: str) -> None:
    doc = solve(source)
    assert doc["status"] == "full_steps"
    assert doc["verification"]["status"] == "numeric"
    assert doc["answer"] is not None
    exact = sympy.N(_added(_expression(source), {}), 40)
    for latex, digits in (
        (doc["answer"]["latex"], 4),
        (doc["answer"]["alt_forms"][0]["latex"], 14),
    ):
        written, decimal = latex.split(r"\approx")
        assert written.strip() == doc["problem"]["latex"]
        error = abs(sympy.N(_expression(decimal), 40) - exact)
        assert error <= abs(exact) * sympy.Float(10) ** -digits


@pytest.mark.parametrize(
    ("source", "formula"),
    [
        (r"\sum_{k=1}^{3000} k", r"\sum_{k=1}^{n} k"),
        (r"\sum_{k=1}^{1000000} k^3", r"\sum_{k=1}^{n} k^3"),
        (r"\sum_{k=0}^{5000} 2^k", r"\sum_{k=0}^{n} 2^k"),
        (r"\sum_{k=1}^{5000} \frac{1}{k(k+1)}", r"\sum_{k=1}^{n} \frac{1}{k(k+1)}"),
    ],
)
def test_too_many_terms_to_add(source: str, formula: str) -> None:
    """Proven for every upper bound; the same number as the general formula."""
    long, general = solve(source), solve(formula)
    assert long["verification"]["status"] == general["verification"]["status"] == "passed"
    assert long["answer"] is not None
    assert general["answer"] is not None
    upper = int(source.split("^{")[1].split("}", maxsplit=1)[0])
    assert _expression(long["answer"]["latex"]) == _added(
        _expression(general["answer"]["latex"]), {"n": sympy.Integer(upper)}
    )


def test_too_many_terms_without_a_formula() -> None:
    doc = solve(r"\sum_{k=1}^{1000000} \frac{1}{k}")
    assert doc["status"] == "unsolved"
    assert doc["error_key"] == "sum-too-long"


def test_large_numbers_keep_their_powers() -> None:
    doc = solve(r"\sum_{k=1}^{1000} 2^k")
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == r"2^{1001} - 2"


def test_steps_of_a_telescoping_sum() -> None:
    doc = solve(r"\sum_{k=1}^{n} \frac{1}{k(k+1)}")
    assert [s["rule_id"] for s in doc["steps"]] == [
        "sum.partial_fractions",
        "sum.telescope",
        "sum.collect",
    ]
    text = doc["steps"][1]["explanation"]
    assert r"\left(1 - \frac{1}{2}\right) + \left(\frac{1}{2} - \frac{1}{3}\right)" in text


def test_nothing_to_simplify() -> None:
    doc = solve(r"\frac{n!}{m!}")
    assert doc["status"] == "unsolved"
    assert doc["error_key"] == "factorial-simple"


@pytest.mark.parametrize("source", [r"\sum_{k=1}^{n} k^2", r"\sum_{k=1}^{n} \frac{k}{(k+1)!}"])
def test_the_same_document_every_time(source: str) -> None:
    first, second = solve(source), solve(source)
    for doc in (first, second):
        doc.pop("timings_ms", None)  # type: ignore[misc]
        doc.pop("stats", None)  # type: ignore[misc]
    assert first["steps"] == second["steps"]
    assert first["answer"] == second["answer"]


# -- terms without a value -----------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "index"),
    [
        (r"\sum_{k=0}^{n} \frac{1}{k(k+1)}", "k = 0"),
        (r"\sum_{k=0}^{n} \frac{k^2}{k}", "k = 0"),
        (r"\sum_{k=1}^{n} \frac{1}{(k-100)(k-99)}", "k = 99"),
        (r"\sum_{k=-8}^{n^2} \binom{k+1}{k}", "k = -8"),
        (r"\sum_{k=-2}^{n} k!", "k = -2"),
        (r"\sum_{k=0}^{10} \frac{1}{k}", "k = 0"),
        (r"\sum_{k=1}^{n} \frac{1}{n-k}", "k = n"),
        (r"\sum_{k=1}^{4} \sqrt{k-3}", "k = 1"),
        (r"\sum_{k=1}^{3} \ln(k-1)", "k = 1"),
        (r"\sum_{k=1}^{3} \tan\frac{k\pi}{2}", "k = 1"),
        (r"\sum_{k=1}^{n} \sum_{j=0}^{k} \frac{j}{j}", "k = 1"),
    ],
)
def test_a_term_without_a_value(source: str, index: str) -> None:
    doc = solve(source)
    assert doc["status"] == "unsolved"
    assert doc["error_key"] == "sum-undefined-term"
    assert index in doc["error"]
    if r"\frac{k^2}{k}" in source or r"\frac{j}{j}" in source or r"\binom" in source:
        return  # SymPy cancels first, and has \binom{-7}{-8} = 0
    # SymPy agrees: at an upper bound that takes in the term, the sum has no real value
    if "n" in {s.name for s in _expression(source).free_symbols}:
        value = _added(_expression(source), {"n": sympy.Integer(100)})
    else:
        value = _added(_expression(source), {})
    assert not value.is_real


@pytest.mark.parametrize(
    "source",
    [
        r"\sum_{k=1}^{20} \sqrt{x-k}",
        r"\sum_{k=1}^{20} (m-k)!",
        r"\sum_{k=1}^{3} \arcsin(x+100k)",
        r"\sum_{k=0}^{n} x^{-k}",
        r"\sum_{k=1}^{100} 10^{k!}",
        r"\sum_{k=1}^{5} \frac{1}{e^{-50k}}",
        r"\sum_{k=0}^{n-1} \frac{1}{n-k}",
    ],
)
def test_terms_with_a_value_for_some_letters(source: str) -> None:
    assert solve(source).get("error_key") != "sum-undefined-term"


@pytest.mark.parametrize(
    ("source", "condition"),
    [
        (r"\sum_{k=m}^{n} \frac{1}{k(k+1)}", r"m \ge 1"),
        (r"\sum_{k=m}^{n} \frac{1}{k(k-2)}", r"m \ge 3"),
        (r"\sum_{k=m+1}^{n} \frac{1}{k(k-2)}", r"m \ge 2"),
        (r"\sum_{k=n}^{2n} \frac{1}{k(k+1)}", r"n \ge 1"),
        (r"\sum_{k=m}^{n} (\sqrt{k+1}-\sqrt{k})", r"m \ge 0"),
    ],
)
def test_the_lower_bound_keeps_clear_of_poles(source: str, condition: str) -> None:
    assert condition in _conditions(source)


def test_the_certificate_needs_every_term() -> None:
    def expr(latex: str) -> Expr:
        return parse_latex(latex).expr

    for a, b in (
        (r"\sum_{k=0}^{n} \frac{k^2}{k}", r"\sum_{k=0}^{n} k"),
        (r"\sum_{k=0}^{n} \frac{k}{k(k+1)}", r"\sum_{k=0}^{n} \frac{1}{k+1}"),
    ):
        assert equivalent(expr(a), expr(b)).status is VStatus.UNKNOWN
        fine = [expr(s.replace("k=0", "k=1")) for s in (a, b)]
        assert equivalent(*fine).status is VStatus.PASSED


@pytest.mark.parametrize(
    ("source", "answer", "condition"),
    [
        (
            r"\sum_{k=1}^{n} k e^k",
            r"\frac{e(1 - (n + 1)e^{n} + ne^{n + 1})}{(e - 1)^{2}}",
            None,
        ),
        (r"\sum_{k=0}^{n} x^{-k}", r"\frac{x^{n + 1} - 1}{x^{n}(x - 1)}", r"x \neq 1"),
        (r"\sum_{k=1}^{n} e^{-kx}", r"\frac{e^{nx} - 1}{e^{nx}(e^{x} - 1)}", r"x \neq 0"),
        (r"\sum_{k=1}^{n} x^{2k}", r"\frac{x^{2}(x^{2n} - 1)}{x^{2} - 1}", None),
        (r"\sum_{k=1}^{4} x^k", "x + x^{2} + x^{3} + x^{4}", None),
        (r"\sum_{k=0}^{n} (2x)^k", r"\frac{1 - (2x)^{n + 1}}{1 - 2x}", r"x \neq \frac{1}{2}"),
        (r"\sum_{k=1}^{100} k x^k", r"\frac{x - 101x^{101} + 100x^{102}}{(x - 1)^{2}}", None),
        (r"\sum_{k=0}^{50} x^k", r"\frac{x^{51} - 1}{x - 1}", r"x \neq 1"),
        (r"\sum_{k=0}^{3000} (k+x) 2^k", r"(x + 2999) \cdot 2^{3001} - x + 2", None),
    ],
)
def test_the_form_of_the_answer(source: str, answer: str, condition: str | None) -> None:
    """How the value is written; that it is right is checked by adding up."""
    doc = solve(source)
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == answer
    if condition:
        assert condition in [c["latex"] for c in doc["conditions"]]
    _check(source, doc)
