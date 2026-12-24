r"""Where a function has a real value (``incal.verify.defined``), compared with
the values of mpmath at many numbers of each set and close to its ends."""

from __future__ import annotations

import mpmath
import pytest
import sympy

from incal.core.steps import VStatus
from incal.ir.nodes import REALS, And, Expr, In, Or, Root, Sym
from incal.oracle.sympy_adapter import to_sympy
from incal.parse import parse_latex
from incal.verify.defined import gaps, natural_set, unproved, zeros
from incal.verify.evaluate import mp_value
from incal.verify.power_series import is_true

X = Sym("x")
EVERYWHERE = In(X, REALS)


def read(latex: str) -> Expr:
    return parse_latex(latex).expr


def region(latex: str) -> tuple[Expr, tuple[Expr, ...]]:
    """``-1 < x < 1, 0``: a set and the numbers that are left out."""
    first, *holes = latex.split(", ")
    if first == "all":
        return EVERYWHERE, tuple(map(read, holes))
    either = [read(p) for p in first.split(" or ")]
    return (either[0] if len(either) == 1 else Or(tuple(either))), tuple(map(read, holes))


def looked_at(ends: list[str]) -> list[Expr]:
    """The ends, numbers close to them, and others."""
    out = [read(str(k)) for k in (-7, -3, -2, -1, 0, 1, 2, 3, 7)]
    out += [read(rf"\frac{{{k}}}{{10}}") for k in (-25, -15, -5, 5, 15, 25)]
    for e in ends:
        out += [read(e), read(rf"{e} + \frac{{1}}{{1000}}"), read(rf"{e} - \frac{{1}}{{1000}}")]
    return out


def has_value(f: Expr, v: Expr) -> bool:
    if any(isinstance(n, Root) for _, n in v.walk()):  # an end, where rounding decides
        exact = sympy.simplify(to_sympy(f).subs(to_sympy(X), to_sympy(v)))
        return bool(exact.is_finite and exact.is_real)
    with mpmath.workdps(40):
        at = mp_value(v, {})
        found = mp_value(f, {X: at})
        return found is not None and bool(mpmath.isfinite(found)) and abs(mpmath.im(found)) < 1e-25


# -- the natural set -------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("f", "ends"),
    [
        (r"x^2 e^x", []),
        (r"\frac{1}{x^2-x-6}", ["-2", "3"]),
        (r"\frac{x}{x^2+1}", []),
        (r"\frac{x-1}{x^2-1}", ["1", "-1"]),
        (r"\sqrt{x^2-2}", [r"\sqrt{2}", r"-\sqrt{2}"]),
        (r"\frac{1}{\sqrt{4-x^2}}", ["2", "-2"]),
        (r"\ln(x^2-x)", ["0", "1"]),
        (r"\ln(x-1)-\ln(3-x)", ["1", "3"]),
        (r"\sqrt{x-1}+\sqrt{1-x^2}", ["1", "-1"]),
        (r"\arcsin(2x-1)", ["0", "1"]),
        (r"\operatorname{arsinh}\frac{1}{x}", ["0"]),
        (r"\operatorname{artanh}(3x)", [r"\frac{1}{3}", r"-\frac{1}{3}"]),
        (r"\operatorname{arcosh} x", ["1"]),
        (r"\sqrt[3]{x-2}", ["2"]),
        (r"\frac{1}{\sqrt[3]{x-2}}", ["2"]),
        (r"\frac{1}{e^x-2}", [r"\ln 2"]),
        (r"\ln(e^{2x}-3e^x+2)", [r"\ln 2", "0"]),
        (r"\frac{1}{\ln x}", ["0", "1"]),
        (r"\sqrt{\ln x}", ["0", "1"]),
        (r"\ln(\ln x)", ["0", "1"]),
        (r"\frac{1}{1-\sqrt{x}}", ["0", "1"]),
        (r"\ln(1+\frac{1}{x})", ["0", "-1"]),
        (r"\ln|x|", ["0"]),
        (r"\frac{|x|}{x}", ["0"]),
        (r"\sqrt{|x|}", ["0"]),
        (r"e^{\frac{1}{x}}", ["0"]),
        (r"x^{\frac{5}{2}}", ["0"]),
        (r"x^{-\frac{1}{2}}", ["0"]),
        (r"\frac{1}{x^2-2x-1}", [r"1+\sqrt{2}", r"1-\sqrt{2}"]),
    ],
)
def test_the_natural_set_is_where_the_function_has_values(f: str, ends: list[str]) -> None:
    e = read(f)
    found = natural_set(e, X)
    if found is None:  # empty
        assert f == r"\sqrt{x-1}+\sqrt{1-x^2}"
        return
    where, holes, named = found
    assert named == ()
    for v in looked_at(ends):
        inside = is_true(where, X, v)
        assert inside is not None
        close = [abs(mp_value(v, {}) - mp_value(h, {})) < 1e-12 for h in holes]
        assert (inside and not any(close)) is has_value(e, v), f"{f} at {to_sympy(v)}"
    assert gaps(e, X, where, holes) == ()


def test_parts_that_are_not_zero_are_named() -> None:
    found = natural_set(read(r"\frac{x\sin x}{\sin x}"), X)
    assert found == (EVERYWHERE, (), (read(r"\sin x"),))


@pytest.mark.parametrize("f", [r"\ln(-x^2-1)", r"\ln(\sin x)", r"\sqrt{x+\cos x}"])
def test_no_natural_set(f: str) -> None:
    assert natural_set(read(f), X) is None


# -- is there a value on the whole of a set? -------------------------------------------------------
@pytest.mark.parametrize(
    ("f", "where"),
    [
        (r"e^{\ln x}", "x > 0"),
        (r"\ln(1+x)", "-1 < x < 1"),
        (r"\frac{1}{1-x}", "all, 1"),
        (r"\frac{1}{x}", "x < 0 or x > 0"),
        (r"\frac{1}{1-x^2}", "-1 < x < 1"),
        (r"\sqrt{2+\sin x}", "all"),
        (r"\frac{1}{\cos x}", "-1 < x < 1"),
        (r"\ln(\cos x)", "-1 < x < 1"),
        (r"\Gamma(x)", "x > 0"),
        (r"\arctan\frac{1}{x}", "x > 0"),
    ],
)
def test_values_on_the_whole_set(f: str, where: str) -> None:
    said, holes = region(where)
    assert unproved(read(f), X, said, holes) is None


@pytest.mark.parametrize(
    ("f", "where"),
    [
        (r"e^{\ln x}", "all"),
        (r"e^{\ln x}", r"x \ge 0"),
        (r"e^{\ln x}", "all, 0"),
        (r"\ln(1+x)", r"-1 \le x < 1"),
        (r"\frac{1}{1-x}", "all"),
        (r"\frac{1}{1-x}", "all, 0"),
        (r"\frac{1}{x^2-2}", "1 < x < 2"),
        (r"\frac{1}{x^2-2}", r"1 < x < 2, \frac{3}{2}"),
        (r"\sqrt{x^3-x}", "x > -1"),
        (r"\arcsin x", "-2 < x < 2"),
        (r"\frac{x}{\sin x}", "-4 < x < 4, 0"),
        (r"\Gamma(x)", "x > -1"),
        (r"\frac{1}{e^x-2}", "0 < x < 1"),
    ],
)
def test_a_set_with_numbers_without_a_value_is_not_accepted(f: str, where: str) -> None:
    said, holes = region(where)
    found = unproved(read(f), X, said, holes)
    assert found is not None
    assert found.status in (VStatus.FAILED, VStatus.UNKNOWN)


def test_what_is_not_proved_is_unknown() -> None:
    where, holes = region("-3 < x < 3, 0")
    found = unproved(read(r"\frac{x}{\sin x}"), X, where, holes)
    assert found is not None and found.status is VStatus.UNKNOWN


def test_a_condition_that_is_not_needed_is_wrong() -> None:
    f = read(r"\frac{x\sin x}{\sin x}")
    assert unproved(f, X, EVERYWHERE, (), (read(r"\sin x"),)) is None
    assert unproved(f, X, EVERYWHERE, ()) is not None
    wrong = unproved(f, X, EVERYWHERE, (), (read(r"\sin x"), read(r"\cos x")))
    assert wrong is not None and wrong.status is VStatus.FAILED


def test_intervals_with_two_conditions() -> None:
    both = And((read("0 < x"), read("x < 1")))
    assert unproved(read(r"\sqrt{x-x^2}"), X, both) is None


# -- zeros -----------------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("e", "values"),
    [
        (r"x^2-2", [r"-\sqrt{2}", r"\sqrt{2}"]),
        (r"x^2-2x-1", [r"1-\sqrt{2}", r"1+\sqrt{2}"]),
        (r"x^2+1", []),
        (r"x(x-1)^2", ["0", "1"]),
        (r"e^x", []),
        (r"e^x-3", [r"\ln 3"]),
        (r"\ln x-1", ["e"]),
        (r"\ln(x+1)", ["0"]),
        (r"\sqrt{x}-2", ["4"]),
        (r"\sqrt{x}+2", []),
    ],
)
def test_zeros(e: str, values: list[str]) -> None:
    found = zeros(read(e), X)
    assert found is not None
    with mpmath.workdps(30):
        ours = sorted(mp_value(v, {}) for v in found)
        wanted = sorted(mp_value(read(v), {}) for v in values)
        assert len(ours) == len(wanted)
        assert all(abs(a - b) < 1e-25 for a, b in zip(ours, wanted, strict=True))


def test_zeros_that_are_not_known() -> None:
    assert zeros(read(r"x+\cos x"), X) is None
