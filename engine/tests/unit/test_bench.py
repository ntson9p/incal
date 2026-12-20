"""The benchmark readers (incal.bench): Mathematica InputForm and the Rubi
test-suite files, and the parity grades."""

from __future__ import annotations

import pytest

from incal.bench import parity
from incal.bench.mathematica import MathematicaError, names, read, to_ir
from incal.bench.rubi import SuiteError, entries, prepare, renaming, strip_comments
from incal.ir.build import PI, E, I, add, apply, frac, mul, neg, power, sqrt
from incal.ir.nodes import Apply, Expr, Int, Sym

x, a, b = Sym("x"), Sym("a"), Sym("b")


def ir(text: str) -> Expr:
    node = read(text)
    return to_ir(node, {n: Sym(n) for n in names(node)})


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("Sqrt[x]", sqrt(x)),
        ("E^x", power(E, x)),
        ("Pi*I", mul(PI, I)),
        ("Log[x]", apply("ln", x)),
        ("Log[2, x]", apply("log", Int(2), x)),
        ("ArcTanh[x]", apply("artanh", x)),
        ("ArcCoth[x]", Apply("artanh", (frac(Int(1), x),))),
        ("PolyLog[2, x]", apply("polylog", Int(2), x)),
        ("SinIntegral[x]", apply("Si", x)),
        ("EllipticF[x, 2]", apply("EllipticF", x, Int(2))),
        ("EllipticE[x]", apply("EllipticE", x)),
        ("EllipticE[x, a]", apply("EllipticE", x, a)),
        ("EllipticPi[a, x]", apply("EllipticPi", a, x)),
        ("EllipticPi[a, x, b]", apply("EllipticPi", a, x, b)),
        ("EllipticK[x]", apply("EllipticK", x)),
        ("Hypergeometric2F1[1, 2, 3, x]", apply("hyp2f1", Int(1), Int(2), Int(3), x)),
        ("Gamma[x]", apply("Gamma", x)),
        ("Gamma[a, x]", apply("uppergamma", a, x)),
        ("Gamma[a, 0, x]", add(apply("uppergamma", a, Int(0)), neg(apply("uppergamma", a, x)))),
        ("ExpIntegralE[2, x]", apply("expint", Int(2), x)),
        ("PolyGamma[x]", apply("digamma", x)),
        ("PolyGamma[0, x]", apply("digamma", x)),
        ("PolyGamma[2, x]", apply("polygamma", Int(2), x)),
    ],
)
def test_mathematica_names(text: str, expected: Expr) -> None:
    assert ir(text) == expected


def test_mathematica_precedence() -> None:
    # -x^2 is -(x^2); a/b*x is (a/b)*x
    assert ir("-x^2") == ir("-(x^2)")
    assert ir("a/b*x") == ir("(a/b)*x")


@pytest.mark.parametrize(
    "text",
    [
        "AppellF1[1, 2, 3, 4, x, x]",
        "HypergeometricPFQ[{1}, {2, 3}, x]",
        "EllipticF[x]",
        "Gamma[a, b, x, x]",
        "Foo[x]",
    ],
)
def test_functions_without_ir_form_are_errors(text: str) -> None:
    with pytest.raises(MathematicaError):
        ir(text)


def test_names_are_the_symbols() -> None:
    assert names(read("a*Sin[b*x] + E^Pi")) == {"a", "b", "x"}


SUITE = """(* ::Package:: *)
(* a comment (* nested *) with {braces, x, 1, x} *)
{x^2, x, 1, x^3/3}
{(d + e*x)^2, x, 1, (d + e*x)^3/(3*e)}

{Sqrt[x],
 x, 1, (2/3)*x^(3/2)}
"""


def test_entries_skip_comments_and_keep_lines() -> None:
    found = entries(SUITE, "t.m")
    assert [e.integrand for e in found] == ["x^2", "(d + e*x)^2", "Sqrt[x]"]
    assert [e.line for e in found] == [3, 4, 6]
    assert found[2].optimal == "(2/3)*x^(3/2)"
    assert strip_comments("a(*b*)c") == "a     c"


def test_risky_symbols_are_renamed_alike() -> None:
    p = prepare(entries(SUITE, "t.m")[1])
    assert dict(p.rename) == {"d": "a", "e": "b"}
    assert p.integrand == power(sym_sum("a", "b"), 2)
    assert p.optimal is not None
    assert renaming({"x", "c"}, "x") == {}


def sym_sum(c: str, k: str) -> Expr:
    return ir(f"{c} + {k}*x")


def test_an_integrand_without_ir_form_is_refused() -> None:
    with pytest.raises(SuiteError):
        prepare(entries("{AppellF1[1, 2, 3, 4, x, x], x, 0, 0}", "t.m")[0])


def test_grades() -> None:
    optimal = ir("x^3/3")
    assert parity.grade(ir("x^3/3"), ir("x^2"), optimal) == "A"
    big = ir("(x^3 + x^3 + x^3 + x^3 + x^3 + x^3 - 5*x^3)/3 + 0*Sin[x]*Cos[x]")
    assert parity.grade(big, ir("x^2"), optimal) == "B"
    assert parity.grade(ir("x^3/3 + I - I"), ir("x^2"), optimal) == "C"
    assert parity.grade(ir("Erf[x] - Erf[x] + x^3/3"), ir("x^2"), optimal) == "C"
    assert parity.grade(ir("x^3/3"), ir("x^2"), None) == "V"


def test_parity_json_round_trip_and_merge() -> None:
    from incal.bench.parity import Cell, Row, from_json, merged, timed_out, to_json  # noqa: PLC0415

    slow = Row("p1", "1 Algebraic", 3, 10, {"giac": Cell("F", "timeout", seconds=8.0)})
    done = Row("p2", "2 Exponentials", 1, 5, {"giac": Cell("A", "verified", 6, 0.1)})
    rows, meta = from_json(to_json([slow, done], {"title": "t"}))
    assert rows == [slow, done] and meta == {"title": "t"}
    assert [r.id for r in rows if timed_out(r)] == ["p1"]
    again = Row("p1", "1 Algebraic", 3, 10, {"giac": Cell("A", "verified", 9, 2.0)})
    assert merged(rows, [again]) == [again, done]
    # a resumed run adds the rows the earlier one did not have
    late = Row("p3", "3 Logarithms", 2, 7, {"giac": Cell("B", "verified", 12, 0.3)})
    assert merged(rows, [late, again]) == [again, done, late]
