"""The FastAPI application (docs/09 §1).

``create_app(settings)`` builds the app; its lifespan opens the database
and starts the worker pool (workers are warm before the first request is
accepted) and stops both at shutdown.

Endpoints: ``POST /v1/parse``, ``POST /v1/solve``, ``GET /v1/jobs/{id}``,
``GET /v1/tasks``, ``POST /v1/feedback``, ``GET /v1/health``,
``GET /v1/version``, ``GET /v1/source``; the OpenAPI schema is at
``/v1/openapi.json`` (the interactive docs pages are off: they load
third-party scripts).

Errors always have the shape ``{"error": {"key", "message", …}}`` and never
carry a stack trace.
"""

from __future__ import annotations

import asyncio
import json
import logging
import time
from collections.abc import AsyncIterator, Callable, Mapping
from contextlib import asynccontextmanager
from typing import Annotated, Any, Literal

from fastapi import Depends, FastAPI, Request
from fastapi.exceptions import RequestValidationError
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import JSONResponse, Response
from starlette.exceptions import HTTPException as StarletteHTTPException
from starlette.types import ASGIApp, Message, Receive, Scope, Send

from incal.present.schema import SolutionDoc
from incal_service import __version__
from incal_service.config import Settings
from incal_service.engine import (
    MAX_LATEX_LENGTH,
    engine_package_version,
    engine_version,
    locales,
    oracle_versions,
    parse_takes_overrides,
    rules_version,
    service_message,
    solve_takes_overrides,
    tasks,
)
from incal_service.models import (
    ErrorBody,
    ErrorResponse,
    FeedbackRequest,
    FeedbackResponse,
    HealthResponse,
    JobAccepted,
    JobResponse,
    JobsHealth,
    Limits,
    OptionInfo,
    OracleInfo,
    ParseResponse,
    SolveRequest,
    SourceResponse,
    TaskInfo,
    TasksResponse,
    VersionResponse,
    WorkersHealth,
)
from incal_service.pool import PoolConfig, WorkerPool
from incal_service.reading import interpret
from incal_service.service import (
    Cached,
    Job,
    QueueFullError,
    SolverService,
    dumps,
    render,
    solution_body,
)
from incal_service.store import Store
from incal_service.worker import EngineRequest, SolveFn, engine_solve

log = logging.getLogger("incal_service")

REPOSITORY = "https://github.com/ntson9p/incal"
LICENSE = "AGPL-3.0-or-later"


# -- errors ---------------------------------------------------------------------------


class InvalidRequestError(Exception):
    """A well-formed request the service cannot accept (422)."""

    def __init__(self, field: str, message: str) -> None:
        super().__init__(message)
        self.field = field
        self.message = message


def error_response(
    status: int,
    key: str,
    message: str,
    *,
    details: list[dict[str, Any]] | None = None,
    headers: Mapping[str, str] | None = None,
) -> JSONResponse:
    body = ErrorResponse(error=ErrorBody(key=key, message=message, details=details))
    return JSONResponse(
        body.model_dump(mode="json", exclude_none=True), status_code=status, headers=headers
    )


_HTTP_KEYS = {404: "not-found", 405: "method-not-allowed", 413: "too-large"}


async def _on_http_error(_: Request, exc: Exception) -> Response:
    if not isinstance(exc, StarletteHTTPException):  # pragma: no cover - registered for it
        return await _on_unexpected(_, exc)
    key = _HTTP_KEYS.get(exc.status_code, f"http-{exc.status_code}")
    return error_response(exc.status_code, key, str(exc.detail), headers=exc.headers)


async def _on_validation_error(_: Request, exc: Exception) -> Response:
    errors = exc.errors() if isinstance(exc, RequestValidationError) else []
    details: list[dict[str, Any]] = []
    parts: list[str] = []
    for err in errors:
        loc = [str(p) for p in err.get("loc", ())]
        field = ".".join(loc[1:] if len(loc) > 1 and loc[0] == "body" else loc) or "body"
        msg = str(err.get("msg", "invalid value"))
        if err.get("type") == "json_invalid":  # loc ends in a character offset
            field = "body"
            reason = (err.get("ctx") or {}).get("error")
            msg = f"{msg} ({reason})" if reason else msg
        details.append({"loc": loc, "msg": msg, "type": str(err.get("type", ""))})
        parts.append(f"{field}: {msg}")
    return error_response(422, "invalid-request", "; ".join(parts), details=details)


async def _on_invalid_request(_: Request, exc: Exception) -> Response:
    if not isinstance(exc, InvalidRequestError):  # pragma: no cover - registered for it
        return await _on_unexpected(_, exc)
    detail = {"loc": ["body", *exc.field.split(".")], "msg": exc.message, "type": "unsupported"}
    return error_response(422, "invalid-request", f"{exc.field}: {exc.message}", details=[detail])


async def _on_unexpected(_: Request, exc: Exception) -> Response:
    log.error("internal error: %s", type(exc).__name__)
    return error_response(500, "internal-error", "Internal server error.")


# -- request body limit -----------------------------------------------------------------


class BodyLimit:
    """Refuse request bodies over ``max_bytes`` with 413, by the
    ``Content-Length`` header or while streaming (chunked bodies)."""

    def __init__(self, app: ASGIApp, max_bytes: int) -> None:
        self.app = app
        self.max_bytes = max_bytes

    async def __call__(self, scope: Scope, receive: Receive, send: Send) -> None:
        if scope["type"] != "http":
            await self.app(scope, receive, send)
            return
        for name, value in scope.get("headers", ()):
            if name == b"content-length" and (not value.isdigit() or int(value) > self.max_bytes):
                await self._refuse(send)
                return
        seen = 0

        async def limited() -> Message:
            nonlocal seen
            message = await receive()
            if message["type"] == "http.request":
                seen += len(message.get("body", b""))
                if seen > self.max_bytes:
                    # FastAPI passes HTTPExceptions raised while reading the
                    # body on to the exception handlers (→ 413 envelope).
                    raise StarletteHTTPException(413, self._message())
            return message

        await self.app(scope, limited, send)

    def _message(self) -> str:
        return f"The request body is larger than {self.max_bytes} bytes."

    async def _refuse(self, send: Send) -> None:
        response = error_response(413, "too-large", self._message())
        await send({"type": "http.response.start", "status": 413, "headers": response.raw_headers})
        await send({"type": "http.response.body", "body": response.body})


# -- helpers ----------------------------------------------------------------------------


def _ms(since: float) -> float:
    return round((time.perf_counter() - since) * 1000, 1)


def _solution(text: str, cache: str) -> Response:
    return Response(text, media_type="application/json", headers={"X-Incal-Cache": cache})


def _job_error(job: Job) -> ErrorBody:
    key = job.error_key or "service-engine-error"
    return ErrorBody(key=key, message=service_message(job.request["locale"], key))


def pool_config(settings: Settings) -> PoolConfig:
    return PoolConfig(
        size=settings.workers,
        queue_limit=settings.queue_limit,
        time_limit_s=settings.time_limit_s,
        memory_limit_bytes=settings.memory_limit_mb * 1024 * 1024 or None,
        max_jobs_per_worker=settings.worker_max_jobs or None,
        start_method=settings.start_method,
        startup_timeout_s=settings.worker_startup_timeout_s,
    )


def _service(request: Request) -> SolverService:
    service: SolverService = request.app.state.service
    return service


ServiceDep = Annotated[SolverService, Depends(_service)]

_ERRORS: dict[int | str, dict[str, Any]] = {
    422: {"model": ErrorResponse, "description": "Invalid request"},
}


# -- the application --------------------------------------------------------------------


def create_app(settings: Settings | None = None, *, solve_fn: SolveFn | None = None) -> FastAPI:
    """Build the API. ``solve_fn`` replaces the engine call inside the
    workers; it exists for tests only and is not reachable from the
    environment."""
    cfg = settings if settings is not None else Settings.from_env()

    @asynccontextmanager
    async def lifespan(app: FastAPI) -> AsyncIterator[None]:
        store = await asyncio.to_thread(Store, cfg.db_path)
        purged = await asyncio.to_thread(store.purge_other_versions, engine_version())
        if purged:
            log.info("cache: dropped %d entries of other engine versions", purged)
        pool = WorkerPool(pool_config(cfg), solve_fn or engine_solve)
        try:
            await pool.start()
        except BaseException:
            store.close()
            raise
        service = SolverService(cfg, store, pool)
        app.state.service = service
        log.info(
            "incal-service %s ready: engine %s, %d workers (%s)",
            __version__,
            engine_version(),
            cfg.workers,
            cfg.start_method,
        )
        try:
            yield
        finally:
            await service.close()
            store.close()

    app = FastAPI(
        title="incal",
        summary="Step-by-step math solver API. No LLM at runtime.",
        version=__version__,
        license_info={"name": LICENSE, "identifier": LICENSE},
        lifespan=lifespan,
        openapi_url="/v1/openapi.json",
        docs_url=None,
        redoc_url=None,
        # FastAPI's native OpenTelemetry would record routes, timings and, with
        # "logs", exception messages and tracebacks, and can export them when
        # FASTAPI_OTEL_AUTO_CONFIGURE is set. The service records only hash,
        # task, status and timings, and sends nothing anywhere.
        telemetry={
            "tracing": False,
            "metrics": False,
            "logs": False,
            "operation_spans": False,
            "auto_configure": False,
        },
    )
    app.add_exception_handler(StarletteHTTPException, _on_http_error)
    app.add_exception_handler(RequestValidationError, _on_validation_error)
    app.add_exception_handler(InvalidRequestError, _on_invalid_request)
    app.add_exception_handler(Exception, _on_unexpected)
    app.add_middleware(BodyLimit, max_bytes=cfg.max_body_bytes)
    if cfg.cors_origins:
        app.add_middleware(
            CORSMiddleware,
            allow_origins=list(cfg.cors_origins),
            allow_methods=["GET", "POST"],
            allow_headers=["Content-Type"],
            expose_headers=["Location", "Retry-After", "X-Incal-Cache"],
        )

    def overrides_of(body: SolveRequest, supported: Callable[[], bool]) -> dict[str, str]:
        overrides = dict(body.options.overrides)
        if overrides and not supported():
            raise InvalidRequestError(
                "options.overrides", service_message(body.locale, "service-overrides-unsupported")
            )
        return overrides

    @app.post(
        "/v1/parse",
        response_model=ParseResponse,
        responses=_ERRORS,
        summary="How the input is read, before solving",
    )
    def parse(body: SolveRequest) -> ParseResponse:
        # A sync endpoint: FastAPI runs it in a thread, off the event loop.
        overrides = overrides_of(body, parse_takes_overrides)
        try:
            return interpret(body.latex, body.task_name, body.locale, overrides)
        except Exception as exc:  # an engine bug must not become a 500 for odd input
            log.warning("parse failed task=%s error=%s", body.task_name, type(exc).__name__)
            return ParseResponse(
                status="invalid_input",
                engine_version=engine_version(),
                input=body.latex,
                error=ErrorBody(
                    key="service-parse-failed",
                    message=service_message(body.locale, "service-parse-failed"),
                ),
            )

    @app.post(
        "/v1/solve",
        response_class=Response,
        responses={
            200: {"model": SolutionDoc, "description": "Solved within the sync budget"},
            202: {"model": JobAccepted, "description": "Still running: poll the job"},
            **_ERRORS,
            500: {"model": ErrorResponse, "description": "The solver failed"},
            503: {"model": ErrorResponse, "description": "Queue full; see Retry-After"},
        },
        summary="Solve a problem",
    )
    async def solve(body: SolveRequest, service: ServiceDep) -> Response:
        started = time.perf_counter()
        request = EngineRequest(
            latex=body.latex,
            task=body.task_name,
            locale=body.locale,
            overrides=overrides_of(body, solve_takes_overrides),
        )
        try:
            result = await service.submit(request, timings=body.options.timings)
        except QueueFullError:
            return error_response(
                503,
                "service-saturated",
                service_message(body.locale, "service-saturated"),
                headers={"Retry-After": str(cfg.retry_after_s)},
            )
        if isinstance(result, Cached):
            if not body.options.timings:
                return _solution(result.text, "hit")
            return _solution(render(json.loads(result.text), {"total": _ms(started)}), "hit")
        job = result
        await service.wait(job, cfg.sync_budget_s)
        if job.state == "pending":
            accepted = JobAccepted(job_id=job.id, poll=f"/v1/jobs/{job.id}")
            return JSONResponse(
                accepted.model_dump(mode="json"),
                status_code=202,
                headers={"Location": accepted.poll, "Retry-After": "1"},
            )
        if job.doc is None:
            error = _job_error(job)
            return error_response(500, error.key, error.message)
        timings = None
        if body.options.timings:
            timings = {**job.doc.get("timings_ms", {}), **job.worker_ms, "total": _ms(started)}
        return _solution(render(job.doc, timings), "miss")

    @app.get(
        "/v1/jobs/{job_id}",
        response_model=JobResponse,
        responses={404: {"model": ErrorResponse, "description": "Unknown or expired job"}},
        summary="Poll an asynchronous solve",
    )
    async def get_job(job_id: str, service: ServiceDep) -> Response:
        job = service.get_job(job_id)
        if job is None:
            return error_response(404, "job-not-found", "No such job (it may have expired).")
        content: dict[str, Any] = {"job_id": job.id, "state": job.state, "solution": None}
        if job.doc is not None:
            timings = job.solution_timings()
            content["solution"] = solution_body(job.doc, timings)
        content["error"] = (
            _job_error(job).model_dump(mode="json", exclude_none=True)
            if job.state == "error"
            else None
        )
        text = dumps(content)
        return Response(text, media_type="application/json")

    @app.get("/v1/tasks", response_model=TasksResponse, summary="Supported tasks and options")
    async def get_tasks() -> TasksResponse:
        return TasksResponse(
            tasks=[TaskInfo(name=t) for t in tasks()],
            default_task="auto",
            locales=list(locales()),
            options=[
                OptionInfo(
                    name="detail",
                    supported=False,
                    values=["brief", "normal", "full"],
                    default="normal",
                ),
                OptionInfo(name="alternatives", supported=False, default=False),
                OptionInfo(name="overrides", supported=solve_takes_overrides(), default={}),
                OptionInfo(name="settings", supported=False, default={}),
                OptionInfo(name="timings", supported=True, default=False),
            ],
            limits=Limits(
                max_latex_length=MAX_LATEX_LENGTH,
                sync_budget_s=cfg.sync_budget_s,
                time_limit_s=cfg.time_limit_s,
            ),
        )

    @app.post(
        "/v1/feedback",
        status_code=201,
        response_model=FeedbackResponse,
        responses=_ERRORS,
        summary="Report a wrong or unclear step",
    )
    async def feedback(body: FeedbackRequest, service: ServiceDep) -> FeedbackResponse:
        await asyncio.to_thread(
            service.store.add_feedback,
            problem_hash=body.problem_hash,
            step_id=body.step_id,
            kind=body.kind,
            comment=body.comment,
            engine_version=engine_version(),
        )
        return FeedbackResponse()

    @app.get(
        "/v1/health",
        response_model=HealthResponse,
        responses={503: {"model": HealthResponse, "description": "No worker or no database"}},
        summary="Liveness and capacity",
    )
    async def health(service: ServiceDep) -> Response:
        pool = service.pool
        db_ok = await asyncio.to_thread(service.store.ping)
        status: Literal["ok", "degraded", "unavailable"]
        if pool.ready == 0 or not db_ok:
            status = "unavailable"
        elif pool.ready < cfg.workers:
            status = "degraded"
        else:
            status = "ok"
        report = HealthResponse(
            status=status,
            database="ok" if db_ok else "error",
            workers=WorkersHealth(
                configured=cfg.workers,
                ready=pool.ready,
                idle=pool.idle,
                timeouts=pool.stats.timeouts,
                crashes=pool.stats.crashes,
                recycled=pool.stats.recycled,
                replaced=pool.stats.replaced,
            ),
            jobs=JobsHealth(
                in_flight=pool.in_flight, capacity=pool.capacity, retained=len(service.jobs)
            ),
        )
        return JSONResponse(
            report.model_dump(mode="json"), status_code=503 if status == "unavailable" else 200
        )

    @app.get("/v1/version", response_model=VersionResponse, summary="Versions")
    async def version(service: ServiceDep) -> VersionResponse:
        # The workers report the answer engines they can use; package
        # metadata (SymPy alone) stands in until one has.
        oracles = service.pool.oracles or tuple(oracle_versions())
        return VersionResponse(
            service_version=__version__,
            engine_version=engine_version(),
            engine_package_version=engine_package_version(),
            rules_version=rules_version(),
            oracles=[OracleInfo(name=n, version=v) for n, v in oracles],
        )

    @app.get("/v1/source", response_model=SourceResponse, summary="Source code (AGPL-3.0 §13)")
    async def source() -> SourceResponse:
        commit = cfg.source_commit
        return SourceResponse(
            license=LICENSE,
            repository=REPOSITORY,
            commit=commit,
            version=__version__,
            url=f"{REPOSITORY}/tree/{commit}" if commit else REPOSITORY,
        )

    return app


__all__ = ["create_app", "error_response", "pool_config"]
