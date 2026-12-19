"""SymPy as an :class:`~incal.oracle.engine.Engine` (in process).

It wraps :func:`incal.oracle.integrate` and
:func:`incal.oracle.integrate_definite`, which build SymPy objects from IR
and read results back with :func:`incal.oracle.from_sympy` (no strings).
Time limits use ``SIGALRM`` (:func:`incal.oracle.time_limit`): they are
enforced only in the main thread, so the portfolio calls this engine from
the calling thread.
"""

from __future__ import annotations

import time

from incal.oracle.engine import TASK_IDS, Candidate, NoAnswer, NoAnswerReason, Task, TaskId
from incal.oracle.errors import OracleError, OracleTimeoutError
from incal.oracle.sympy_adapter import integrate, integrate_definite
from incal.oracle.sympy_adapter import version as sympy_version


class SympyEngine:
    """SymPy's ``integrate`` behind the engine contract."""

    name = "sympy"

    def version(self) -> str | None:
        """``sympy <version>`` (SymPy is a dependency: always installed)."""
        return sympy_version()

    def capabilities(self) -> frozenset[TaskId]:
        """Indefinite and definite integrals."""
        return frozenset(TASK_IDS)

    def solve(self, task: Task, seconds: float) -> Candidate | NoAnswer:
        """Answer ``task``; SymPy's refusals and errors become NoAnswer."""
        start = time.monotonic()

        def no(reason: NoAnswerReason, detail: str) -> NoAnswer:
            return NoAnswer(self.name, reason, detail, time.monotonic() - start)

        try:
            if task.id == "integral.definite":
                assert task.lower is not None and task.upper is not None
                answer = integrate_definite(task.expr, task.var, task.lower, task.upper, seconds)
            else:
                answer = integrate(task.expr, task.var, seconds)
        except OracleTimeoutError:
            return no("timeout", f"no answer within {seconds:g} s")
        except OracleError as err:
            return no(_reason(str(err)), f"sympy: {err}")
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
