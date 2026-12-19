"""Answer engines ("oracles") behind adapters (docs/02, docs/13, ADR-0012).

Phase 0 has SymPy only; FriCAS, Giac and Maxima adapters arrive in Phase 2.
Nothing outside this package may import SymPy.
"""

from incal.oracle.sympy_adapter import (
    OracleError,
    differentiate,
    evaluate_task,
    from_sympy,
    implicit_derivative,
    line,
    symbolic_equal,
    to_sympy,
    version,
)

__all__ = [
    "OracleError",
    "differentiate",
    "evaluate_task",
    "from_sympy",
    "implicit_derivative",
    "line",
    "symbolic_equal",
    "to_sympy",
    "version",
]
