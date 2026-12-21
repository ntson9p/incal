"""The public input path on odd and oversized input (v1.0 hardening H2).

Every input here comes from ``tools/fuzz_input.py`` (a seeded fuzzer) or is
the same shape at the edge of a limit. The contract: ``parse_latex`` returns
or raises :class:`ParseError`; ``solve`` returns a document with one of the
schema's statuses and, when it gives up, a stable ``error_key``. Expected
answers are not checked here (the corpora do that); where a solution is
found, its steps are checked by the verifier as always.
"""

from __future__ import annotations

import decimal
import random
import sys
from collections.abc import Callable
from fractions import Fraction
from pathlib import Path
from typing import get_args

import mpmath
import pytest

from incal.algebra.values import square_part, times_sqrt
from incal.ir.nodes import Int, int_text
from incal.ir.normal import canonical_key
from incal.parse import MAX_DIGITS, ParseError, parse_latex
from incal.pipeline import RESOURCE_ERRORS, solve
from incal.present.latex import to_latex
from incal.present.schema import SolutionStatus
from incal.router.route import MAX_DERIVATIVE_ORDER
from incal.verify.evaluate import mp_value

TOOLS = Path(__file__).resolve().parents[2] / "tools"
STATUSES = set(get_args(SolutionStatus))
N = "9" * MAX_DIGITS


# -- limits on the input ---------------------------------------------------------------------
def test_a_number_may_have_up_to_max_digits() -> None:
    parse_latex(r"\frac{d}{dx}x^{" + N + "}")
    with pytest.raises(ParseError) as err:
        parse_latex(r"\frac{d}{dx}x^{" + N + "9}")
    assert err.value.key == "parse-number-too-long"
    # digits after the point count too
    with pytest.raises(ParseError):
        parse_latex("0." + N)


def test_too_long_numbers_are_invalid_input_with_a_key() -> None:
    doc = solve(r"\int \frac{x^2}{x^2+" + "9" * 3000 + r"x+2}\,dx", use_oracle=False)
    assert doc["status"] == "invalid_input"
    assert doc["error_key"] == "parse-number-too-long"


def test_derivative_order_limit() -> None:
    k = MAX_DERIVATIVE_ORDER
    ok = solve(rf"\frac{{d^{{{k}}}}}{{dx^{{{k}}}}}\sin x", use_oracle=False)
    assert ok["status"] == "full_steps"
    for order in (k + 1, 5000, int(N)):
        doc = solve(rf"\frac{{d^{{{order}}}}}{{dx^{{{order}}}}}\sin x", use_oracle=False)
        assert doc["status"] == "unsolved"
        assert doc["error_key"] == "route-order-too-high"


def test_errors_carry_their_keys() -> None:
    assert solve("x +", use_oracle=False)["error_key"] == "parse-trailing-operator"
    assert solve("x+1", task="limit", use_oracle=False)["error_key"] == "route-limit-form"
    assert "error_key" not in solve(r"\frac{d}{dx}x^2", use_oracle=False)


# -- inputs the fuzzer found -----------------------------------------------------------------
FOUND = [
    # MemoryError: a dense coefficient list of degree 10^100
    r"\lim_{x\to+\infty}\frac{x^{3}-2x^{2}+1}{5x^{" + N + "}+x}",
    r"\int \frac{dx}{\sqrt{x}-\sqrt[" + N + r"]{x}}",
    r"\lim_{x\to -\infty}x^{" + N + "}e^{x}",
    # MemoryError: a power tower evaluated at a sample point
    r"\frac{d}{dx}x^{x^{x^{x^{x^{x^{x^{x}}}}}}}",
    # OverflowError: e^{Nx} as a power of e^x
    r"\int \frac{e^x}{e^{" + N + r"x}+2e^x+2}\,dx",
    # minutes: the square part of a 32-digit number by trial division
    r"\int \frac{x}{x^2+9999999999999999x+5}\,dx",
    r"\int \sqrt{3-" + N + r"x^2}\,dx",
    r"\int \frac{\sqrt{x^2+" + N + r"}}{x}\,dx",
    # minutes: 2^depth normalizations of nested functions
    r"\frac{d}{dx}" + r"\sin(" * 12 + "x" + ")" * 12,
    # RecursionError: a 5000th derivative
    r"\frac{d^{5000}}{dx^{5000}}\sin x",
    # a power of a long number is not worked out past MAX_FOLDED_BITS
    r"\frac{d}{dx}\left(" + N + r"^{64}x\right)",
]


@pytest.mark.parametrize("latex", FOUND)
def test_inputs_the_fuzzer_found_give_a_document(latex: str) -> None:
    doc = solve(latex, use_oracle=False)
    assert doc["status"] in STATUSES
    assert doc.get("error_key") not in RESOURCE_ERRORS
    # never a failed check; "unknown" is allowed (docs/07 §1.5): the roots of
    # 3 - 10^{100} x^2 leave a domain about 10^{-50} wide, too narrow to sample
    assert doc["verification"]["status"] != "failed"


def test_the_quadratic_with_a_16_digit_coefficient_is_solved() -> None:
    doc = solve(r"\int \frac{x}{x^2+9999999999999999x+5}\,dx", use_oracle=False)
    assert doc["status"] == "full_steps"


# -- the fixes, one by one -------------------------------------------------------------------
def test_square_part_is_exact_below_ten_to_the_ten_and_bounded_above() -> None:
    for n in (1, 2, 8, 12, 72, 97, 3 * 7**2 * 11**2, 999_983**2 * 2):
        k, m = square_part(n)
        assert k * k * m == n
        # m is square-free
        assert all(m % (d * d) for d in range(2, 1000))
    # a 32-digit number with a large square factor: found by the perfect-square test
    p = 10**16 + 61
    assert square_part(p * p) == (p, 1)
    assert times_sqrt(Fraction(1), p * p, 1) == (Fraction(p), 1)
    # a large prime squared times 2 stays inside the root (correct, not simplest)
    k, m = square_part(2 * p * p)
    assert k * k * m == 2 * p * p


def test_integers_past_the_str_limit_print_and_key() -> None:
    big = 7**12000  # 10142 digits; str(big) fails under Python's default limit of 4300
    text = int_text(big)
    assert len(text) == 10142
    assert decimal.Decimal(text) == big  # Decimal reads any length
    assert int_text(-big) == "-" + text
    assert to_latex(Int(big)) == text
    assert canonical_key(Int(big)) != canonical_key(Int(big + 1))
    # small integers are written as before (keys and output unchanged)
    assert int_text(-12) == "-12"
    assert canonical_key(Int(12)) == f"{'Int'!r},12"


def test_the_evaluator_does_not_build_astronomical_numbers() -> None:
    tower = parse_latex("x^{x^{x^{x^{x^{x}}}}}").expr
    x = next(iter(tower.free_symbols()))
    assert mp_value(tower, {x: mpmath.mpf("2.7")}) is None
    # values of ordinary size still evaluate, up to the last limit sample
    e_t = parse_latex("e^{t}").expr
    t = next(iter(e_t.free_symbols()))
    v = mp_value(e_t, {t: mpmath.mpf(10) ** 128})
    assert v is not None and mpmath.mag(v) > 10**127


@pytest.mark.parametrize(
    ("latex", "direct"),
    [
        # limit samples of the corpus (ipow031, lh004, Phase 2 improper integrals)
        (r"\ln(1+e^{t})", lambda t: mpmath.log(1 + mpmath.exp(t))),
        (r"\left(e^{t}+t\right)^{1/t}", lambda t: mpmath.power(mpmath.exp(t) + t, 1 / t)),
        (r"\arctan(\sinh t)", lambda t: mpmath.atan(mpmath.sinh(t))),
    ],
)
def test_scale_free_functions_evaluate_at_huge_values(
    latex: str, direct: Callable[[mpmath.mpf], mpmath.mpf]
) -> None:
    expr = parse_latex(latex).expr
    t = next(iter(expr.free_symbols()))
    at = mpmath.mpf(10) ** 128
    v = mp_value(expr, {t: at})
    assert v is not None
    assert mpmath.almosteq(v, direct(at), rel_eps=mpmath.mpf(2) ** -40)


def test_functions_that_cost_more_with_size_are_not_evaluated_at_huge_values() -> None:
    expr = parse_latex(r"\sin(e^{t})").expr
    t = next(iter(expr.free_symbols()))
    assert mp_value(expr, {t: mpmath.mpf(10) ** 128}) is None
    assert mp_value(expr, {t: mpmath.mpf(3)}) is not None


# -- a seeded fuzz sample ---------------------------------------------------------------------
def test_a_seeded_sample_of_fuzz_inputs_parses_or_fails_cleanly() -> None:
    sys.path.insert(0, str(TOOLS))
    try:
        import fuzz_input  # noqa: PLC0415
    finally:
        sys.path.remove(str(TOOLS))
    texts = fuzz_input.inputs("incal input fuzz (unit test)", 400)
    assert texts == fuzz_input.inputs("incal input fuzz (unit test)", 400)  # seeded
    assert [t for t in texts if fuzz_input.check_parse(t) is not None] == []
    rng = random.Random(fuzz_input.seed_of("incal input fuzz (unit test)"))
    for text in rng.sample(texts, 12):
        # Deep nests cost time polynomial in the depth (about a minute for 30
        # nested square roots under an integral; docs/04 §5.1): the service's
        # time limit bounds them, and the fuzzer runs them with its timeout.
        if _depth(text) > SHALLOW:
            continue
        doc = solve(text, use_oracle=False)
        assert doc["status"] in STATUSES, text


SHALLOW = 12


def _depth(text: str) -> int:
    try:
        expr = parse_latex(text).expr
    except ParseError:
        return 0
    return max(len(path) for path, _ in expr.walk())


def test_nesting_at_the_parser_limit() -> None:
    from incal.parse import MAX_DEPTH  # noqa: PLC0415

    parse_latex("(" * MAX_DEPTH + "x" + ")" * MAX_DEPTH)
    with pytest.raises(ParseError) as info:
        parse_latex("(" * (MAX_DEPTH + 1) + "x" + ")" * (MAX_DEPTH + 1))
    assert info.value.key == "parse-too-deep"
    # the limit operator is one level, so its argument may nest one less
    inner = MAX_DEPTH - 1
    assert solve(r"\lim_{x\to 0}" + "(" * inner + "x" + ")" * inner)["status"] == "full_steps"
    doc = solve(r"\lim_{x\to 0}" + "(" * MAX_DEPTH + "x" + ")" * MAX_DEPTH)
    assert (doc["status"], doc["error_key"]) == ("invalid_input", "parse-too-deep")
