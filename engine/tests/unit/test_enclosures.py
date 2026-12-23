r"""Proven intervals around infinite sums and products (ADR-0019 §6,
work package P5.3).

The values are constants and functions of mpmath, which works them out in
other ways: ``\zeta``, Catalan's constant, the polylogarithm, ``\Gamma``,
theta functions, the ``q``-Pochhammer symbol.
"""

from __future__ import annotations

from collections.abc import Callable
from typing import Any

import mpmath
import pytest
from mpmath import iv, mpf

from incal.ir.nodes import BigOperator
from incal.parse import parse_latex
from incal.verify import enclosures
from incal.verify.bounded import Start, enclosed, expander
from incal.verify.enclosures import enclosure, number
from incal.verify.growth import Series
from incal.verify.intervals import UnsupportedError, precision


def read(latex: str) -> BigOperator:
    e = parse_latex(latex).expr
    assert isinstance(e, BigOperator)
    return e


def zeta(*args: Any) -> Any:
    return mpmath.zeta(*args)


VALUES: list[tuple[str, Callable[[], Any], float]] = [
    # powers of n, by Euler and Maclaurin
    (r"\sum_{n=1}^{\infty} \frac{1}{n^3}", lambda: zeta(3), 1e-18),
    (r"\sum_{n=1}^{\infty} \frac{1}{n^{3/2}}", lambda: zeta(1.5), 1e-18),
    (r"\sum_{n=1}^{\infty} \frac{1}{n^{1.1}}", lambda: zeta(mpf(11) / 10), 1e-15),
    (r"\sum_{n=1}^{\infty} \frac{\ln n}{n^2}", lambda: -mpmath.diff(zeta, 2), 1e-15),
    (r"\sum_{n=1}^{\infty} \frac{\ln^2 n}{n^2}", lambda: mpmath.diff(zeta, 2, 2), 1e-12),
    (
        r"\sum_{n=1}^{\infty} \frac{1}{n^2+1}",
        lambda: (mpmath.pi * mpmath.coth(mpmath.pi) - 1) / 2,
        1e-18,
    ),
    (r"\sum_{n=0}^{\infty} \frac{1}{(3n+1)^2}", lambda: zeta(2, mpf(1) / 3) / 9, 1e-18),
    # alternating signs, without absolute convergence too
    (r"\sum_{n=1}^{\infty} \frac{(-1)^n}{\sqrt{n}}", lambda: -mpmath.altzeta(0.5), 1e-18),
    (r"\sum_{n=1}^{\infty} \frac{(-1)^{n+1}}{n}", lambda: mpmath.ln(2), 1e-18),
    (r"\sum_{n=0}^{\infty} \frac{(-1)^n}{(2n+1)^2}", lambda: +mpmath.catalan, 1e-18),
    (
        r"\sum_{n=1}^{\infty} \frac{(-1)^n \ln n}{n}",
        lambda: mpmath.diff(mpmath.altzeta, 1),
        1e-15,
    ),
    # waves, by parts
    (r"\sum_{n=1}^{\infty} \frac{\sin n}{n}", lambda: (mpmath.pi - 1) / 2, 1e-15),
    (
        r"\sum_{n=1}^{\infty} \frac{\cos n}{n}",
        lambda: -mpmath.ln(2 - 2 * mpmath.cos(1)) / 2,
        1e-15,
    ),
    (
        r"\sum_{n=1}^{\infty} \frac{\cos(2n)}{n^3}",
        lambda: mpmath.polylog(3, mpmath.exp(2j)).real,
        1e-15,
    ),
    # terms that fall like a power of q, or faster
    (
        r"\sum_{n=0}^{\infty} \frac{1}{(3n+1)2^n}",
        lambda: mpmath.hyp2f1(1, mpf(1) / 3, mpf(4) / 3, 0.5),
        1e-18,
    ),
    (r"\sum_{n=1}^{\infty} \frac{1}{n^2 3^n}", lambda: mpmath.polylog(2, mpf(1) / 3), 1e-18),
    (r"\sum_{n=1}^{\infty} \frac{(-1)^n}{4^n n}", lambda: -mpmath.ln(1.25), 1e-18),
    (r"\sum_{n=1}^{\infty} \frac{1}{(n!)^2}", lambda: mpmath.besseli(0, 2) - 1, 1e-18),
    (r"\sum_{n=1}^{\infty} e^{-n^2}", lambda: (mpmath.jtheta(3, 0, mpmath.e**-1) - 1) / 2, 1e-18),
    (
        r"\sum_{n=0}^{\infty} \frac{1}{\binom{2n}{n}}",
        lambda: mpf(4) / 3 + 2 * mpmath.pi * mpmath.sqrt(3) / 27,
        1e-18,
    ),
    # products, by the logarithms
    (r"\prod_{n=1}^{\infty} \left(1-\frac{1}{2^n}\right)", lambda: mpmath.qp(0.5), 1e-18),
    (
        r"\prod_{n=1}^{\infty} \left(1+\frac{1}{n^3}\right)",
        lambda: mpmath.cosh(mpmath.pi * mpmath.sqrt(3) / 2) / mpmath.pi,
        1e-18,
    ),
    (r"\prod_{n=2}^{\infty} \left(1-\frac{1}{n^2}\right)", lambda: mpf(1) / 2, 1e-18),
]


@pytest.mark.parametrize(("latex", "value", "width"), VALUES, ids=[v[0] for v in VALUES])
def test_the_value_lies_in_a_narrow_interval(
    latex: str, value: Callable[[], Any], width: float
) -> None:
    found = enclosure(read(latex))
    assert found is not None
    low, high = found
    with mpmath.workdps(40):
        x = +value()
        assert low <= x <= high
        assert high - low <= width * max(1, abs(x))


@pytest.mark.parametrize("latex", [v[0] for v in VALUES[::2]])
def test_the_intervals_from_every_start_meet(latex: str, monkeypatch: pytest.MonkeyPatch) -> None:
    op, found = read(latex), []
    for at in enclosures.STARTS[:4]:
        monkeypatch.setattr(enclosures, "STARTS", (at,))
        enclosure.cache_clear()
        ends = enclosure(op)
        if ends is not None:
            found.append(ends)
    enclosure.cache_clear()
    assert found
    assert max(low for low, _ in found) <= min(high for _, high in found)


@pytest.mark.parametrize(
    "latex",
    [
        r"\sum_{n=1}^{\infty} \frac{1}{n}",
        r"\sum_{n=1}^{\infty} (-1)^n",
        r"\sum_{n=2}^{\infty} \frac{1}{n \ln n}",
        r"\prod_{n=1}^{\infty} \left(1+\frac{1}{n}\right)",
        r"\prod_{n=1}^{\infty} \frac{1}{2}",
        r"\sum_{n=0}^{\infty} \frac{x^n}{n!}",
        r"\sum_{n=1}^{5} \frac{1}{n^2}",
    ],
)
def test_there_is_no_interval_without_a_value(latex: str) -> None:
    assert enclosure(read(latex)) is None


def test_an_expression_with_sums_in_it() -> None:
    e = parse_latex(
        r"2\sum_{n=1}^{\infty} \frac{1}{2^n} + \sum_{n=1}^{\infty} \frac{1}{n^2}"
        r"\sum_{k=1}^{\infty} \frac{1}{k^4} - \sum_{k=1}^{4} k"
    ).expr
    with precision():
        v = number(e)
        assert v is not None
        low, high = enclosures.ends(v)
    with mpmath.workdps(40):
        x = 2 + zeta(2) * zeta(4) - 10
        assert low <= x <= high
        assert high - low < 1e-17


def test_a_divergent_part_has_no_number() -> None:
    e = parse_latex(r"1 + \sum_{n=1}^{\infty} \frac{1}{n}").expr
    with precision(), pytest.raises(UnsupportedError):
        number(e)


# -- expansions with a bound -----------------------------------------------------------------
@pytest.mark.parametrize(
    "latex",
    [
        r"\frac{1}{n^2+1}",
        r"\frac{\sqrt{n+1}}{n^2-n+3}",
        r"\ln\left(1+\frac{1}{n}\right)",
        r"\sin\frac{1}{n}",
        r"\arctan n",
        r"e^{1/n}\cos\frac{2}{n}",
        r"\frac{\ln(n+1)}{n^2+\sqrt{n}}",
        r"\frac{1}{2^n+n}",
        r"\left(1+\frac{1}{n}\right)^n",
        r"\frac{n!}{n^n}",
        r"\binom{2n}{n}",
        r"\tanh n",
        r"\sqrt[3]{n^3+n}-n",
        r"\left(\frac{n}{2n+1}\right)^n",
    ],
)
@pytest.mark.parametrize("terms", [4, 10])
def test_the_error_of_an_expansion_stays_below_its_bound(latex: str, terms: int) -> None:
    e = parse_latex(latex).expr
    n = next(iter(e.free_symbols()))
    with precision():
        x, _ = expander(n, terms, 60)
        s: Series = x.of(e)
        for k in (60, 61, 77, 150, 400):
            here = Start(k)
            exact = number(e, n, k)
            assert exact is not None
            total = sum((enclosed(c) * here.value(m) for c, m in s.terms), iv.mpf(0))
            most = s.size * here.value(s.rest) if s.rest is not None else iv.mpf(0)
            assert abs(exact - total).a <= most.b * (1 + mpf(10) ** -20) + abs(exact).b * mpf(
                10
            ) ** (-40)
