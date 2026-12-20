"""Errors of the oracles (shared by every engine adapter)."""

from __future__ import annotations


class OracleError(ValueError):
    """The oracle cannot answer: the expression cannot be handed to it, it
    returned something we cannot read, or it gave up."""


class OracleTimeoutError(OracleError):
    """The oracle ran out of time."""


class NoLimitError(OracleError):
    """The oracle says the limit does not exist: the one-sided limits
    differ, or the values oscillate (SymPy answers with an interval)."""


__all__ = ["NoLimitError", "OracleError", "OracleTimeoutError"]
