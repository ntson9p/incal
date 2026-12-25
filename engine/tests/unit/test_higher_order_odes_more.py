"""The other half of the list in ``test_higher_order_odes.py``, with the same check."""

from __future__ import annotations

from typing import Any

import pytest
from test_higher_order_odes import ROWS, has_the_solutions


@pytest.mark.parametrize("row", ROWS[1::2], ids=[r["equation"] for r in ROWS[1::2]])
def test_the_answer_has_the_solutions_found_by_numbers(row: dict[str, Any]) -> None:
    has_the_solutions(row)
