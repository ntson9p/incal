"""Service configuration, read from ``INCAL_*`` environment variables.

A frozen dataclass and a table of variables; no extra dependency
(ADR-0014). :meth:`Settings.from_env` rejects malformed values with a
:class:`ConfigError` that names the variable, so a bad deployment fails at
start-up rather than on the first request.
"""

from __future__ import annotations

import multiprocessing
import os
import re
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from typing import Literal, cast

StartMethod = Literal["forkserver", "spawn"]


class ConfigError(ValueError):
    """An environment variable has a value the service cannot use."""


def default_start_method() -> StartMethod:
    """``forkserver`` where the platform has it (POSIX), else ``spawn``.

    ``fork`` is never used: the API process runs threads, and forking a
    threaded process can deadlock the child.
    """
    return "forkserver" if "forkserver" in multiprocessing.get_all_start_methods() else "spawn"


@dataclass(frozen=True, slots=True)
class Settings:
    """Everything the service can be configured with (see README.md)."""

    host: str = "127.0.0.1"
    port: int = 8000
    db_path: str = "incal-service.sqlite3"
    workers: int = 2
    queue_limit: int = 8
    sync_budget_s: float = 3.0
    time_limit_s: float = 10.0
    memory_limit_mb: int = 1024
    worker_max_jobs: int = 500
    start_method: StartMethod = field(default_factory=default_start_method)
    worker_startup_timeout_s: float = 60.0
    job_ttl_s: float = 600.0
    jobs_retained: int = 1000
    max_body_bytes: int = 16 * 1024
    retry_after_s: int = 5
    cors_origins: tuple[str, ...] = ()
    source_commit: str | None = None
    log_level: str = "INFO"

    def __post_init__(self) -> None:
        _check_settings(self)

    @classmethod
    def from_env(cls, env: Mapping[str, str] | None = None) -> Settings:
        """Settings from ``INCAL_*`` variables; unset or empty ones keep
        their defaults."""
        source = os.environ if env is None else env
        values: dict[str, object] = {}
        for name, (attr, parse) in ENV_VARS.items():
            raw = source.get(name, "").strip()
            if not raw:
                continue
            try:
                values[attr] = parse(raw)
            except ValueError as err:
                raise ConfigError(f"{name}={raw!r}: {err}") from None
        try:
            return cls(**values)  # type: ignore[arg-type]  # values are typed by ENV_VARS
        except ConfigError as err:
            raise ConfigError(f"{err} (from the environment)") from None


def _positive_int(raw: str) -> int:
    value = int(raw)
    if value < 0:
        raise ValueError("must not be negative")
    return value


def _positive_float(raw: str) -> float:
    value = float(raw)
    if not value > 0:  # also rejects NaN
        raise ValueError("must be a positive number of seconds")
    return value


def _start_method(raw: str) -> StartMethod:
    if raw not in ("forkserver", "spawn"):
        raise ValueError("must be 'forkserver' or 'spawn'")
    return cast(StartMethod, raw)


def _origins(raw: str) -> tuple[str, ...]:
    return tuple(o.strip() for o in raw.split(",") if o.strip())


def _text(raw: str) -> str:
    return raw


ENV_VARS: dict[str, tuple[str, Callable[[str], object]]] = {
    "INCAL_HOST": ("host", _text),
    "INCAL_PORT": ("port", _positive_int),
    "INCAL_DB_PATH": ("db_path", _text),
    "INCAL_WORKERS": ("workers", _positive_int),
    "INCAL_QUEUE_LIMIT": ("queue_limit", _positive_int),
    "INCAL_SYNC_BUDGET_S": ("sync_budget_s", _positive_float),
    "INCAL_TIME_LIMIT_S": ("time_limit_s", _positive_float),
    "INCAL_MEMORY_LIMIT_MB": ("memory_limit_mb", _positive_int),
    "INCAL_WORKER_MAX_JOBS": ("worker_max_jobs", _positive_int),
    "INCAL_WORKER_START_METHOD": ("start_method", _start_method),
    "INCAL_WORKER_STARTUP_TIMEOUT_S": ("worker_startup_timeout_s", _positive_float),
    "INCAL_JOB_TTL_S": ("job_ttl_s", _positive_float),
    "INCAL_JOBS_RETAINED": ("jobs_retained", _positive_int),
    "INCAL_MAX_BODY_BYTES": ("max_body_bytes", _positive_int),
    "INCAL_RETRY_AFTER_S": ("retry_after_s", _positive_int),
    "INCAL_CORS_ORIGINS": ("cors_origins", _origins),
    "INCAL_SOURCE_COMMIT": ("source_commit", _text),
    "INCAL_LOG_LEVEL": ("log_level", str.upper),
}
"""Environment variable → (``Settings`` field, parser). README.md documents
each one; a test checks that the two agree."""

_COMMIT = re.compile(r"^[0-9a-f]{7,40}$")
_LOG_LEVELS = ("CRITICAL", "ERROR", "WARNING", "INFO", "DEBUG")


def _check_settings(s: Settings) -> None:
    if not 0 < s.port < 65536:
        raise ConfigError(f"port {s.port} is out of range")
    if s.workers < 1:
        raise ConfigError("workers must be at least 1")
    if s.queue_limit < 0 or s.worker_max_jobs < 0 or s.memory_limit_mb < 0:
        raise ConfigError("queue_limit, worker_max_jobs and memory_limit_mb must be >= 0")
    for name in ("sync_budget_s", "time_limit_s", "worker_startup_timeout_s", "job_ttl_s"):
        if not getattr(s, name) > 0:
            raise ConfigError(f"{name} must be positive")
    if s.max_body_bytes < 1024:
        raise ConfigError("max_body_bytes must be at least 1024")
    if s.retry_after_s < 1 or s.jobs_retained < 1:
        raise ConfigError("retry_after_s and jobs_retained must be at least 1")
    if s.start_method not in ("forkserver", "spawn"):
        raise ConfigError("start_method must be 'forkserver' or 'spawn'")
    if s.start_method not in multiprocessing.get_all_start_methods():
        raise ConfigError(f"start method {s.start_method!r} is not available here")
    if s.source_commit is not None and not _COMMIT.match(s.source_commit):
        raise ConfigError("source_commit must be a 7–40 digit lowercase hex git commit id")
    if s.log_level not in _LOG_LEVELS:
        raise ConfigError(f"log_level must be one of {', '.join(_LOG_LEVELS)}")
    if not s.db_path:
        raise ConfigError("db_path must not be empty")


def env_var_names() -> tuple[str, ...]:
    """All variables :meth:`Settings.from_env` reads, in table order."""
    return tuple(ENV_VARS)
