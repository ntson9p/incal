"""A deterministic measure of work (docs/06 §2, docs/07 §4).

The integral search bounds how many integrals it attempts, but one attempt
can cost anything from microseconds to seconds of algebra (expanding
``(a + b x)^6`` with symbolic coefficients). Wall-clock limits would make
the output depend on the machine and its load, which the determinism gate
forbids. Instead the algebra **charges work units**: one per factor it
collects (:func:`incal.algebra.terms` ``_collect``, the innermost loop of
normalization). A search reads the meter and stops where a problem has cost
too much; the same input always stops at the same place.

The meter is context-local (a :class:`~contextvars.ContextVar`): nested
:func:`metered` blocks share the outermost meter, and code that runs
without one (a unit test calling the algebra directly) charges nothing.
"""

from __future__ import annotations

from collections.abc import Iterator
from contextlib import contextmanager
from contextvars import ContextVar


class Meter:
    """Work units spent so far."""

    __slots__ = ("spent",)

    def __init__(self) -> None:
        self.spent = 0


_METER: ContextVar[Meter | None] = ContextVar("incal_work_meter", default=None)


def charge(units: int = 1) -> None:
    """Add ``units`` to the current meter, if any."""
    meter = _METER.get()
    if meter is not None:
        meter.spent += units


def spent() -> int:
    """Units spent on the current meter (0 without one)."""
    meter = _METER.get()
    return 0 if meter is None else meter.spent


@contextmanager
def metered() -> Iterator[Meter]:
    """The current meter, or a new one for the duration of the block."""
    current = _METER.get()
    if current is not None:
        yield current
        return
    meter = Meter()
    token = _METER.set(meter)
    try:
        yield meter
    finally:
        _METER.reset(token)


__all__ = ["Meter", "charge", "metered", "spent"]
