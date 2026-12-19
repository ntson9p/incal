# ADR-0014: HTTP service (`incal_service`) and its dependencies

**Status:** Accepted (2026-12-19)

## Context
Phase 1 delivers the API of [docs/09](../09-api-cli-and-report.md) §1. The
engine (`engine/`, package `incal`) must stay free of network code and of
web frameworks: it is a library with two runtime dependencies
([ADR-0013](0013-phase-0-dependencies.md)). The service needs an HTTP
framework with request validation and a generated OpenAPI schema, a
process pool that can stop runaway solves, a cache and a log of unsolved
problems.

## Decision
A separate package `incal_service` in `service/`, with its own
`pyproject.toml`, depending on `incal`:

| Dependency | License | Why |
|---|---|---|
| FastAPI | MIT | routing, validation, OpenAPI generated from Pydantic models (docs/09 §1) |
| Pydantic v2 | MIT | request/response models (comes with FastAPI) |
| Uvicorn | BSD-3 | ASGI server |
| httpx (tests only) | BSD-3 | FastAPI's `TestClient` |
| SQLite (`sqlite3`, standard library) | public domain | cache keyed by engine version + task + locale + input; unsolved log |
| `concurrent.futures` / `multiprocessing` (standard library) | PSF | worker processes with time and memory limits (`resource.setrlimit`) |

- Solving runs in worker processes, never in the event loop. A solve that
  exceeds its time budget is answered with `status: "timeout"` and its
  worker is replaced; memory is capped per worker.
- The cache key includes `engine_version`, so a rule-base change never
  serves stale solutions.
- Problems that end `unsolved`, `answer_only` or `partial_steps` are logged
  (hash, family, input, status) to drive the backlog (docs/02 §
  observability).
- `GET /v1/source` points to the exact source of the running version
  (AGPL-3.0 §13).

The policy gate for `engine/` (no network imports) is unchanged; the
service is outside it by design.

## Consequences
- + The engine stays a pure library; the CLI, tests and corpus runs never
  load a web stack.
- + OpenAPI lets any future client generate an SDK.
- − Two packages to version; the service pins a compatible `incal` range.
