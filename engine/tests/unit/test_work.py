"""The deterministic work meter (incal.core.work) and the integral
search's algebra budget."""

from __future__ import annotations

import pytest

from incal.algebra.simplify import simplified
from incal.core.rules import Context
from incal.core.work import charge, metered, spent
from incal.ir.build import sym
from incal.parse import parse_latex
from incal.solvers.integral import integrate
from incal.solvers.integral import search as integral_search


def test_meter_is_shared_and_context_local() -> None:
    charge()  # no meter: nothing happens
    assert spent() == 0
    with metered() as outer:
        charge(2)
        with metered() as inner:
            assert inner is outer
            charge()
        assert spent() == 3 == outer.spent
    assert spent() == 0


def test_algebra_charges_the_same_units_every_time() -> None:
    e = parse_latex(r"(a+bx)^3(c+kx)^2 - (a+bx)^2").expr
    runs = []
    for _ in range(2):
        with metered() as m:
            simplified(e)
        runs.append(m.spent)
    assert runs[0] == runs[1] > 0


def test_the_search_stops_at_its_algebra_budget(monkeypatch: pytest.MonkeyPatch) -> None:
    goal = parse_latex(r"\int \frac{(a+bx)^2}{(c+kx)^4}\,dx").expr
    ctx = Context(variable=sym("x"))
    assert integrate(goal, ctx) is not None
    monkeypatch.setattr(integral_search, "ALGEBRA_BUDGET", 100)
    assert integrate(goal, ctx) is None  # cut short, never by the clock
