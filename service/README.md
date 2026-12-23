# incal-service

The HTTP API of incal ([docs/09](../docs/09-api-cli-and-report.md) §1,
[ADR-0014](../docs/adr/0014-service-dependencies.md)): LaTeX in, the
engine's Solution document out. A thin layer over the `incal` library —
validation, a pool of warm solver processes with time and memory limits, a
SQLite cache, the unsolved log and feedback. **No LLM and no network calls at
runtime**; the service only answers requests.

License: AGPL-3.0-or-later. A running service links to its own source at
`GET /v1/source` (AGPL-3.0 §13).

## Install

`incal` is not on a package index yet, so install the engine first, then the
service (Python 3.13: the engine requires it, although the service's own code
also runs on 3.12):

```bash
cd service
python3 -m venv .venv
.venv/bin/pip install -e ../engine        # the engine (path install)
.venv/bin/pip install -e '.[dev]'         # the service + pytest, httpx, mypy, ruff
```

Runtime dependencies (allowlisted by ADR-0014): FastAPI `~=0.168.3`, Pydantic
`~=2.14.4`, Uvicorn `~=0.58.0` and `incal >=0.1.0.dev0,<0.2`. Development:
httpx `~=0.29.0` (FastAPI's `TestClient`), pytest `~=9.2.0`, mypy `~=2.5.0`,
ruff `~=0.17.8`.

## Run

```bash
.venv/bin/incal-service                 # or: .venv/bin/python -m incal_service
INCAL_PORT=9000 INCAL_WORKERS=4 .venv/bin/incal-service
curl -s localhost:8000/v1/solve -H 'content-type: application/json' \
     -d '{"latex": "\\frac{d}{dx}\\left(3x^2+5x-7\\right)"}'
```

The server is one Uvicorn process (the worker pool is the scaling knob). Put
TLS, rate limiting and any API key in a reverse proxy in front of it
(docs/02 §5.1).

## Configuration

All settings are environment variables; empty or unset means the default.
A malformed value stops the service at start-up with a message naming it.

| Variable | Default | Meaning |
|---|---|---|
| `INCAL_HOST` | `127.0.0.1` | interface to listen on |
| `INCAL_PORT` | `8000` | port |
| `INCAL_DB_PATH` | `incal-service.sqlite3` | SQLite file (cache, unsolved log, feedback); parent directories are created |
| `INCAL_WORKERS` | `2` | solver worker processes |
| `INCAL_QUEUE_LIMIT` | `8` | jobs that may wait for a worker; beyond `workers + queue_limit` the API answers 503 |
| `INCAL_SYNC_BUDGET_S` | `3` | how long `POST /v1/solve` waits before answering `202 {job_id}` |
| `INCAL_TIME_LIMIT_S` | `10` | hard wall-clock limit per solve; the worker is killed and replaced, the result is `status: "timeout"` |
| `INCAL_MEMORY_LIMIT_MB` | `1024` | address-space cap per worker (`RLIMIT_AS`); `0` disables; skipped where unsupported. A warm worker takes about 220 MB of it |
| `INCAL_WORKER_MAX_JOBS` | `500` | recycle a worker after this many jobs (bounds cache growth inside SymPy); `0` = never |
| `INCAL_WORKER_START_METHOD` | `forkserver` (POSIX), else `spawn` | how workers are started; `fork` is not allowed |
| `INCAL_WORKER_STARTUP_TIMEOUT_S` | `60` | how long a new worker may take to import the engine and warm up |
| `INCAL_JOB_TTL_S` | `600` | how long a finished asynchronous job can still be polled |
| `INCAL_JOBS_RETAINED` | `1000` | most finished jobs kept for polling (oldest dropped first) |
| `INCAL_MAX_BODY_BYTES` | `16384` | request body limit (413 beyond it) |
| `INCAL_RETRY_AFTER_S` | `5` | `Retry-After` sent with 503 |
| `INCAL_CORS_ORIGINS` | *(empty: CORS off)* | comma-separated allowed origins |
| `INCAL_SOURCE_COMMIT` | *(empty)* | git commit of the running source, shown by `/v1/source` (set it in the image build) |
| `INCAL_LOG_LEVEL` | `INFO` | `DEBUG`, `INFO`, `WARNING`, `ERROR` or `CRITICAL` |

## API

JSON over HTTP; the OpenAPI schema is at `GET /v1/openapi.json` (generated
from the Pydantic models and the engine's `SolutionDoc`). The interactive
`/docs` pages are off because they load third-party scripts.

The v1 contract is committed: `contract/openapi.json` and the JSON Schema
of the solution document, `contract/solution.schema.json`
(`incal.solution/1`). `tests/test_contract.py` fails when the code no
longer generates them; after an intended change (docs/09 §1.3 says which
are allowed within v1), regenerate them with
`.venv/bin/python -m incal_service.contract` and add the change to
`../CHANGELOG.md`.

| Method & path | Answers |
|---|---|
| `POST /v1/parse` | `200` with `status` `ok` (interpretation as LaTeX and text, localized assumptions with ids, the routed problem with its hash), `invalid_input` (error `key`, `message`, `span`) or `unsupported` (routing error); `422` for a malformed request. Never `500` for bad LaTeX. |
| `POST /v1/solve` | `200` Solution document (also for `invalid_input` and `timeout`); `202 {job_id, state, poll}` with `Location` when the sync budget passes; `422` invalid request; `413` body too large; `500` the solver failed (engine exception, crash, out of memory); `503` queue full, with `Retry-After`. |
| `GET /v1/jobs/{id}` | `200 {job_id, state, solution, error}` with `state` ∈ `pending`, `done`, `timeout`, `error`; `404` unknown or expired. |
| `GET /v1/tasks` | `200`: tasks (read from `incal.router.TASKS` at runtime), locales, options and whether each has an effect yet, limits. |
| `POST /v1/feedback` | `201 {status: "stored"}`; `422` invalid. Stores problem hash, step id, kind (`wrong`, `unclear`, `too_long`, `other`), comment (≤ 2000 chars), engine version, time. |
| `GET /v1/health` | `200` `ok` or `degraded` (a worker is being replaced); `503` `unavailable` (no worker or no database). |
| `GET /v1/version` | `200`: service, engine and rule-base versions; answer engines with their versions, by name, as the workers report them (SymPy always; FriCAS, Giac and Maxima where installed). |
| `GET /v1/source` | `200`: repository URL, license, commit (from `INCAL_SOURCE_COMMIT`) or else the version. |

Request body of `/v1/solve` and `/v1/parse` (docs/09 §1.1):

```json
{
  "latex": "\\frac{d}{dx} x^2 e^x",
  "task": null,
  "locale": "en",
  "options": {"detail": "normal", "alternatives": false, "overrides": {},
              "settings": {}, "timings": false}
}
```

- `latex`: at most 4096 characters (`incal.parse.MAX_LENGTH`).
- `task`: `null` (= `auto`) or a name from `/v1/tasks`; `locale`: from `/v1/tasks`.
- `options.overrides`: assumption id → reading. Passed to the engine only
  when it supports them (detected at runtime); until then a non-empty value
  is refused with 422 rather than silently ignored.
- `options.detail`, `alternatives`, `settings`: accepted and validated, no
  effect yet (reserved for the engine; `/v1/tasks` says so).
- `options.timings`: adds `timings_ms` (engine phases, `queue`, `worker`,
  `total`) and, on a fresh solve, the engine's `work_units`. Timings are the
  only part of an answer that is not deterministic; neither is cached.

Errors always look like `{"error": {"key": "...", "message": "...", ...}}`
(`span` for parse errors, `details` for 422) and never contain a stack trace.

## Process model

Solving never runs in the event loop. The API process keeps a small pool of
long-lived worker processes (`incal_service.pool`):

- Workers are started with `forkserver` (or `spawn`), never `fork`. The fork
  server preloads the engine and SymPy once, so a new worker costs a fork
  and one tiny warm-up solve (~0.1 s) and the ~200 ms SymPy import is never
  paid per request. The API process itself never imports SymPy (parsing is
  SymPy-free and runs there, in a thread).
- A job takes an idle worker; a pool thread sends the request over the
  worker's pipe and waits at most `INCAL_TIME_LIMIT_S`. On overrun it kills
  that one process (SIGKILL) and a replacement is started in the
  background; the job ends as `timeout`. A crash or a `MemoryError` under
  the `RLIMIT_AS` cap is handled the same way.
- Each worker starts the answer engines that are installed (FriCAS, Giac,
  Maxima; `INCAL_ORACLE_ENGINES=fricas,giac` chooses some) as processes of
  its own, warm for the first request, and reports their versions. Each
  engine process caps itself at 2 GiB of memory (address space; resident
  memory for FriCAS, whose GCL 2.7 build reserves 6.5 GB of address space
  at start-up) and 20 CPU minutes, apart from the worker's
  `INCAL_MEMORY_LIMIT_MB`: budget up to three of them per worker. Engines run in sessions of their own, so a worker is
  always killed together with the processes it started (Linux: found in
  `/proc`); otherwise an engine stopped mid-request would compute on
  unattended.
- Why not `ProcessPoolExecutor`: it cannot stop a single task, and killing
  one of its processes breaks the whole executor. Why not one process per
  job: it pays a start-up per request and keeps nothing warm; recycling
  after `INCAL_WORKER_MAX_JOBS` bounds memory growth instead.
- Admission is bounded: at most `workers + queue_limit` jobs; beyond that
  `503` with `Retry-After`. Identical requests in flight share one job.

## Storage, determinism, logging

- One SQLite file in WAL mode (`incal_service.store`), accessed through one
  locked connection from a thread (`asyncio.to_thread`); each statement is a
  single indexed read or write.
- **Cache**: key = sha256 of canonical JSON `[engine_version, task, locale,
  overrides, latex]` → the Solution JSON without `timings_ms`. `timeout` is
  never cached; entries of other engine versions are dropped at start-up.
- **Unsolved log**: problems ending `unsolved`, `answer_only`,
  `partial_steps`, `timeout` or `error`, one row per problem with a count
  (cache hits count too): hash, task, family (when the engine reports one),
  input, status, engine version, first and last seen. This ranked list is the
  rule backlog (docs/02 §5.3).
- **Feedback**: see the API table. No IP address, user agent or other
  personal data is stored by the service.
- The same request returns byte-identical JSON: a Solution is serialized in
  one place, and the cached text is exactly what a fresh solve produces.
- Logs at `INFO`: problem hash, task, status and timings only — never the
  input. Uvicorn's access log and FastAPI's built-in telemetry are off.

## Checks (as in CI)

```bash
.venv/bin/ruff check src tests && .venv/bin/ruff format --check src tests
.venv/bin/mypy
.venv/bin/pytest
```

Tests start real worker processes. Failure paths (slow solves, crashes,
memory exhaustion) use test-only solve functions in `tests/fakes.py`,
injected with `create_app(settings, solve_fn=...)`; the engine is never
patched in its worker code paths.
