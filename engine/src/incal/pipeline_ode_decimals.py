r"""Answers of linear differential equations with rounded numbers (ADR-0020 §4, P5.13), when the
characteristic equation has no simple roots."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import replace
from typing import Final

from incal.core.steps import Derivation, Verification, VStatus
from incal.solvers.odes.common import Question, Solution
from incal.solvers.odes.decimal_roots import decimal_roots
from incal.verify.check import worst_status
from incal.verify.intervals import UnsupportedError
from incal.verify.ode_decimals import solves_about
from incal.verify.ode_steps import verify_ode_steps

_SHOWN: Final = (VStatus.PASSED, VStatus.NUMERIC)


def decimal_answers(q: Question) -> Iterator[tuple[Solution, Derivation, Verification]]:
    """The answers with rounded numbers that pass every check"""
    for found in decimal_roots(q):
        (said,) = found.parts
        assert found.short is not None
        try:
            checks = [solves_about(q.ode, e, found.conditions) for e in (said, found.short)]
        except UnsupportedError:
            continue
        d = Derivation(q.ode.equations[0], said, found.steps, 0.0)
        d = verify_ode_steps(d, q.ode, found.conditions)
        if all(s in _SHOWN for s in (worst_status(d.steps), *(c.status for c in checks))):
            method = f"every step; {checks[0].method}"
            yield found, replace(d, result=said), Verification(VStatus.NUMERIC, method)


__all__ = ["decimal_answers"]
