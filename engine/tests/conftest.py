"""Test configuration: no network for any test (CLAUDE.md: the engine never
uses the network), and the reference oracles for expected antiderivatives."""

from __future__ import annotations

import shutil
import socket
from collections.abc import Callable, Iterator

import pytest

from incal import oracle
from incal.ir.nodes import Expr, Sym
from incal.oracle.engine import Candidate, Task
from incal.oracle.engines import GiacEngine, MaximaEngine
from incal.oracle.errors import OracleError
from incal.solvers.integral import realify

REFERENCE_SECONDS = 40.0
"""Time for a reference oracle (SymPy is slow on CI runners under coverage)."""

Reference = Callable[[Expr, Sym], list[Expr]]


class NetworkAccessError(RuntimeError):
    """Raised when a test tries to open a network connection."""


@pytest.fixture(autouse=True)
def _no_network(monkeypatch: pytest.MonkeyPatch) -> Iterator[None]:
    def refuse(*_args: object, **_kwargs: object) -> None:
        raise NetworkAccessError("tests must not use the network")

    monkeypatch.setattr(socket.socket, "connect", refuse)
    monkeypatch.setattr(socket.socket, "connect_ex", refuse)
    monkeypatch.setattr(socket, "create_connection", refuse)
    yield


def other_oracles(f: Expr, x: Sym) -> list[Expr]:
    """Antiderivatives of ``f`` from Giac and Maxima, where installed."""
    answers: list[Expr] = []
    for program, engine_type in (("giac", GiacEngine), ("maxima", MaximaEngine)):
        if shutil.which(program) is None:
            continue
        engine = engine_type()
        try:
            found = engine.solve(Task("integral.indefinite", f, x), REFERENCE_SECONDS / 2)
        finally:
            engine.close()
        if isinstance(found, Candidate):
            answers.append(found.answer)
    return answers


def _reference(f: Expr, x: Sym) -> list[Expr]:
    try:
        found = oracle.integrate(f, x, REFERENCE_SECONDS)
    except OracleError:
        # SymPy's integrator can depend on the hash seed (it gives up on, or
        # stalls over, some integrands under some seeds): ask the others.
        return other_oracles(f, x)
    return [found, realify(found)]


@pytest.fixture(scope="session")
def reference() -> Reference:
    """Antiderivatives to compare with, from SymPy, else Giac and Maxima;
    a test skips the comparison when none of them answers."""
    return _reference
