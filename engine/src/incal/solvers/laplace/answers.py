r"""An inverse transform in the form that an answer has: one bracket for each step function,
``\sin(\sqrt{\frac{k}{m}}\,t)`` with short roots, the powers of ``t`` last."""

from __future__ import annotations

from incal.ir.nodes import Expr
from incal.solvers.laplace.common import Found, Work, step
from incal.solvers.laplace.forms import into_roots, short_surds, time_last, whole_answer
from incal.solvers.laplace.inverse import invert


def in_short(w: Work, value: Expr) -> Expr:
    """The form that an answer has."""
    value = whole_answer(into_roots(value, w.is_positive_now), w.t)
    return time_last(short_surds(value), w.t)


def answer_of(w: Work, f: Expr) -> Found:
    """``\\mathcal{L}^{-1}\\{F\\}`` with its steps, written as an answer."""
    found = invert(w, f)
    value = in_short(w, found.value)
    if value != found.value and found.steps and found.steps[-1].rule_id == "laplace.simplify":
        last = found.steps[-1]
        found = Found(found.start, last.before, found.steps[:-1])
    return found.then(value, lambda a, b: step("simplify", a, b, {}))


__all__ = ["answer_of", "in_short"]
