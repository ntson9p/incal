"""Errors of the oracles (shared by every engine adapter)."""

from __future__ import annotations


class OracleError(ValueError):
    """The oracle cannot answer: the expression cannot be handed to it, it
    returned something we cannot read, or it gave up."""


class OracleTimeoutError(OracleError):
    """The oracle ran out of time."""


__all__ = ["OracleError", "OracleTimeoutError"]
