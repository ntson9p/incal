"""The oracle portfolio (docs/13 §3, ADR-0012): answer engines behind one
contract, every answer verified, the best verified answer chosen.

* :mod:`.process` — warm subprocess pools with framing and hard limits;
* :mod:`.syntax` — our own grammar for the engines' 1-D output;
* :mod:`.giac`, :mod:`.maxima`, :mod:`.fricas` — the subprocess adapters
  (printer, reader, normalization table);
* :mod:`.sympy_engine` — SymPy in process;
* :mod:`.portfolio` — runs a task on every capable engine, verifies,
  ranks and selects.

Engines that are not installed are skipped: without them ``incal`` runs on
SymPy alone.
"""

from incal.oracle.engines.fricas import FricasEngine
from incal.oracle.engines.giac import GiacEngine
from incal.oracle.engines.maxima import MaximaEngine
from incal.oracle.engines.portfolio import (
    Portfolio,
    PortfolioResult,
    Rejected,
    Verified,
    close,
    default_portfolio,
    solve,
)
from incal.oracle.engines.sympy_engine import SympyEngine

__all__ = [
    "FricasEngine",
    "GiacEngine",
    "MaximaEngine",
    "Portfolio",
    "PortfolioResult",
    "Rejected",
    "SympyEngine",
    "Verified",
    "close",
    "default_portfolio",
    "solve",
]
