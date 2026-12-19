"""incal: deterministic step-by-step math solver backend.

LaTeX in, verified answer and human-style steps out. No LLM, no network at
runtime (ADR-0001, ADR-0010).
"""

__version__ = "0.1.0.dev0"
"""Version of the engine package."""

RULES_VERSION = "2026.12.0"
"""Version of the rule base; part of every solution and of the cache key."""


def engine_version() -> str:
    """Return the engine version string recorded in every solution."""
    return f"{__version__}+rules.{RULES_VERSION}"
