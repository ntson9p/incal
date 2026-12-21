"""The frozen v1 contract (docs/09 §1.3): the OpenAPI document of the API
and the JSON Schema of the solution document (``incal.solution/1``).

Both are committed under ``service/contract/``, and the tests compare them
with what the code generates, so a change to the API shows up as a diff of
these files and is made on purpose. Within v1 the contract only grows
(docs/09 §1.3). To regenerate after an intended change::

    python -m incal_service.contract          # writes service/contract/

and record the change in ``CHANGELOG.md``.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any

from pydantic import TypeAdapter

from incal.present.schema import SCHEMA_ID, SolutionDoc
from incal_service.app import create_app
from incal_service.config import Settings

CONTRACT_DIR = Path(__file__).resolve().parents[2] / "contract"
"""``service/contract/`` in a source checkout."""
OPENAPI_FILE = "openapi.json"
SOLUTION_SCHEMA_FILE = "solution.schema.json"


def openapi_document() -> dict[str, Any]:
    """The OpenAPI document (it does not depend on the settings)."""
    return create_app(Settings(db_path=":memory:")).openapi()


def solution_schema() -> dict[str, Any]:
    """The JSON Schema (2020-12) of the solution document. Clients must
    ignore properties they do not know: v1 may add some."""
    schema = TypeAdapter(SolutionDoc).json_schema()
    return {
        "$schema": "https://json-schema.org/draft/2020-12/schema",
        "$id": SCHEMA_ID,
        **schema,
    }


def render(document: dict[str, Any]) -> str:
    """The committed form: two-space indentation, a final newline."""
    return json.dumps(document, indent=2, ensure_ascii=False) + "\n"


def documents() -> dict[str, str]:
    """File name → content, as committed."""
    return {
        OPENAPI_FILE: render(openapi_document()),
        SOLUTION_SCHEMA_FILE: render(solution_schema()),
    }


def main(argv: list[str] | None = None) -> int:
    """Write the contract files (to ``argv[0]``, else ``service/contract/``)."""
    args = sys.argv[1:] if argv is None else argv
    target = Path(args[0]) if args else CONTRACT_DIR
    target.mkdir(parents=True, exist_ok=True)
    for name, text in documents().items():
        (target / name).write_text(text, encoding="utf-8")
        print(target / name)
    return 0


if __name__ == "__main__":
    sys.exit(main())
