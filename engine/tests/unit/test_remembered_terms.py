"""Terms of sums and products are worked out once in a comparison: the values
are the ones without it."""

from __future__ import annotations

from fractions import Fraction

import mpmath
import pytest

from incal.ir.nodes import Domain, Sym
from incal.parse import parse_latex
from incal.verify.evaluate import exact_value, mp_value, remembered_terms

N, M, X = Sym("n", Domain.INTEGER), Sym("m", Domain.INTEGER), Sym("x")

SOURCES = [
    r"\sum_{k=m}^{n} x k^2",
    r"\prod_{k=m}^{n} \frac{x+k}{k}",
    r"\prod_{k=m}^{n} \frac{k}{k-5}",
    r"\sum_{k=m}^{n} \sum_{j=1}^{k} (j+x)",
    r"\sum_{j=m}^{n} j\sum_{k=1}^{3} x j^k",
    r"\sum_{k=m}^{n} x k^2+\sum_{k=m}^{n} (k-x)",
    r"\left(\sum_{k=1}^{n} k\right)\sum_{k=m}^{n} k^x",
]


@pytest.mark.parametrize("source", SOURCES)
def test_the_same_values(source: str) -> None:
    e = parse_latex(source).expr
    points = [
        {M: Fraction(m), N: Fraction(n), X: Fraction(x)}
        for x in (2, 3)
        for m in (1, 2, 4)
        for n in (4, 7, 9)
    ]

    def values() -> list[object]:
        out: list[object] = []
        for p in points:
            out.append(exact_value(e, p))
            for digits in (20, 50):
                with mpmath.workdps(digits):
                    out.append(mp_value(e, {s: mpmath.mpf(int(v)) for s, v in p.items()}))
        return out

    plain = values()
    with remembered_terms():
        assert values() == plain
        with remembered_terms():
            assert values() == plain
    assert values() == plain
    assert any(v is not None for v in plain)
