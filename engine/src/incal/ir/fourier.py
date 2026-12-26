r"""Names around Fourier series (ADR-0022): the tasks, which the parser needs too."""

from __future__ import annotations

from typing import Final

FULL: Final = "fourier_series"
SINE: Final = "fourier_sine_series"
COSINE: Final = "fourier_cosine_series"
COMPLEX: Final = "complex_fourier_series"
SERIES_TASKS: Final = (FULL, SINE, COSINE, COMPLEX)

__all__ = ["COMPLEX", "COSINE", "FULL", "SERIES_TASKS", "SINE"]
