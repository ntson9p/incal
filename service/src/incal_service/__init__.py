"""incal_service: the HTTP API of incal (docs/09 §1, ADR-0014).

A thin layer over the ``incal`` library: request validation, a pool of warm
solver processes with time and memory limits, a SQLite cache, the unsolved
log and feedback. Importing this package is cheap; the web stack loads with
:mod:`incal_service.app`, the engine's SymPy side only in worker processes.
"""

__version__ = "0.1.0.dev0"
"""Version of the service package."""
