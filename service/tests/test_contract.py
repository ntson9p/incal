"""The v1 contract (docs/09 §1.3) is frozen in ``service/contract/``: the
OpenAPI document and the JSON Schema of the solution document. These tests
fail when the API changes without those files changing with it, so every
change to the contract is a reviewed diff (and a CHANGELOG.md entry).

The shape of the documents the engine produces is checked against the same
types by the engine's tests (``tests/unit/test_solution_contract.py``); the
service hands them over unchanged (``test_engines.py``).
"""

from __future__ import annotations

import json

from incal_service import contract

V1_OPERATIONS = {
    ("post", "/v1/parse"),
    ("post", "/v1/solve"),
    ("get", "/v1/jobs/{job_id}"),
    ("get", "/v1/tasks"),
    ("post", "/v1/feedback"),
    ("get", "/v1/health"),
    ("get", "/v1/version"),
    ("get", "/v1/source"),
}
"""Every operation of v1: none may go before v2 (docs/09 §1.3)."""

SOLUTION_KEYS = {
    "schema",
    "status",
    "engine_version",
    "problem",
    "assumptions",
    "answer",
    "conditions",
    "verification",
    "steps",
}
"""The keys every solution document has (v1 may add optional ones only)."""


def test_the_committed_contract_is_what_the_code_generates() -> None:
    for name, text in contract.documents().items():
        committed = (contract.CONTRACT_DIR / name).read_text(encoding="utf-8")
        assert committed == text, (
            f"service/contract/{name} differs from the code: if the change is"
            " intended (docs/09 §1.3 says which are allowed in v1), run"
            " `python -m incal_service.contract` and add it to CHANGELOG.md"
        )


def test_every_v1_operation_is_there() -> None:
    paths = json.loads((contract.CONTRACT_DIR / contract.OPENAPI_FILE).read_text())["paths"]
    operations = {(method, path) for path, ops in paths.items() for method in ops}
    assert operations == V1_OPERATIONS
    assert all(path.startswith("/v1/") for _, path in operations)


def test_the_solution_schema_names_its_version_and_required_keys() -> None:
    schema = json.loads((contract.CONTRACT_DIR / contract.SOLUTION_SCHEMA_FILE).read_text())
    assert schema["$id"] == "incal.solution/1"
    assert schema["properties"]["schema"]["const"] == "incal.solution/1"
    assert set(schema["required"]) == SOLUTION_KEYS
    # clients must ignore what they do not know: v1 may add optional keys
    assert "additionalProperties" not in schema
    statuses = set(schema["properties"]["status"]["enum"])
    assert statuses == {
        "full_steps",
        "partial_steps",
        "answer_only",
        "unsolved",
        "invalid_input",
        "timeout",
    }
