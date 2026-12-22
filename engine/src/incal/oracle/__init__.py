"""Answer engines ("oracles") behind adapters (docs/02, docs/13, ADR-0012).

SymPy runs in process; FriCAS, Giac and Maxima run as subprocesses
(:mod:`incal.oracle.engines`, Phase 2).
Nothing outside this package may import SymPy.
"""

from incal.oracle.errors import NoLimitError, OracleError, OracleTimeoutError
from incal.oracle.limits import time_limit
from incal.oracle.sympy_adapter import (
    differentiate,
    evaluate_task,
    from_sympy,
    implicit_derivative,
    integrate,
    integrate_definite,
    irreducible_degrees,
    limit,
    line,
    solve_real,
    solve_system,
    symbolic_equal,
    to_sympy,
    version,
)

__all__ = [
    "NoLimitError",
    "OracleError",
    "OracleTimeoutError",
    "differentiate",
    "evaluate_task",
    "from_sympy",
    "implicit_derivative",
    "integrate",
    "integrate_definite",
    "irreducible_degrees",
    "limit",
    "line",
    "solve_real",
    "solve_system",
    "symbolic_equal",
    "time_limit",
    "to_sympy",
    "version",
]
