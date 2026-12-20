"""SymPy as an :class:`~incal.oracle.engine.Engine` (in process).

It wraps :func:`incal.oracle.integrate`,
:func:`incal.oracle.integrate_definite` and :func:`incal.oracle.limit`
(Gruntz), which build SymPy objects from IR and read results back with
:func:`incal.oracle.from_sympy` (no strings). Time limits use ``SIGALRM``
(:func:`incal.oracle.time_limit`): they are enforced only in the main
thread, so the portfolio calls this engine from the calling thread.

A limit SymPy says does not exist (:class:`~incal.oracle.errors.NoLimitError`:
the one-sided limits differ, the values oscillate) is
``NoAnswer("no_limit")``; a limit it cannot find is ``unsupported``.
"""

from __future__ import annotations

import time

from incal.oracle.engine import TASK_IDS, Candidate, NoAnswer, NoAnswerReason, Task, TaskId
from incal.oracle.errors import NoLimitError, OracleError, OracleTimeoutError
from incal.oracle.sympy_adapter import integrate, integrate_definite, limit
from incal.oracle.sympy_adapter import version as sympy_version


class SympyEngine:
    """SymPy's ``integrate`` and ``limit`` behind the engine contract."""

    name = "sympy"

    def version(self) -> str | None:
        """``sympy <version>`` (SymPy is a dependency: always installed)."""
        return sympy_version()

    def capabilities(self) -> frozenset[TaskId]:
        """Indefinite and definite integrals, and limits."""
        return frozenset(TASK_IDS)

    def solve(self, task: Task, seconds: float) -> Candidate | NoAnswer:
        """Answer ``task``; SymPy's refusals and errors become NoAnswer."""
        start = time.monotonic()

        def no(reason: NoAnswerReason, detail: str) -> NoAnswer:
            return NoAnswer(self.name, reason, detail, time.monotonic() - start)

        try:
            if task.id == "limit":
                assert task.point is not None
                answer = limit(task.expr, task.var, task.point, task.side, seconds)
            elif task.id == "integral.definite":
                assert task.lower is not None and task.upper is not None
                answer = integrate_definite(task.expr, task.var, task.lower, task.upper, seconds)
            else:
                answer = integrate(task.expr, task.var, seconds)
        except OracleTimeoutError:
            return no("timeout", f"no answer within {seconds:g} s")
        except NoLimitError as err:
            return no("no_limit", f"sympy: {err}")
        except OracleError as err:
            reason = "unsupported" if task.id == "limit" else _reason(str(err))
            return no(reason, f"sympy: {err}")
        except RecursionError:
            return no("error", "sympy: recursion limit")
        except (ValueError, TypeError, ArithmeticError, NotImplementedError, AttributeError) as err:
            return no("error", f"sympy: {type(err).__name__}: {err}")
        return Candidate(self.name, answer, seconds=time.monotonic() - start, raw="")

    def close(self) -> None:
        """Nothing to stop (in process)."""


def _reason(message: str) -> NoAnswerReason:
    if "has no value" in message:
        return "divergent"  # nan or complex infinity for a real integral
    if "cannot integrate" in message:
        return "unevaluated"
    return "unsupported"  # cases on parameters, results we cannot convert


__all__ = ["SympyEngine"]
