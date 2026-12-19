"""Facts about the engine the API process needs, in one place.

Everything here is cheap and SymPy-free: task and locale lists, feature
detection, message lookup and versions. Reading input lives in
:mod:`incal_service.reading`; solving happens only in worker processes
(:mod:`incal_service.worker`).

Engine features still being built are detected, not assumed:
``parse_latex(overrides=…)`` and ``solve(overrides=…)``.
"""

from __future__ import annotations

import inspect
from collections.abc import Callable, Mapping
from functools import cache
from importlib import metadata, resources

import incal
from incal import router
from incal.parse import MAX_LENGTH, parse_latex
from incal.pipeline import solve
from incal.present.messages import Bundle, MessageError, Value, parse_ftl

MAX_LATEX_LENGTH = MAX_LENGTH
"""Longest accepted input, in characters (the parser's own limit)."""

ORACLE_PACKAGES = (("SymPy", "sympy"),)
"""Answer engines the engine can use, by display name and distribution.
Versions come from package metadata: the API process never imports SymPy."""


# -- tasks, locales, capabilities -------------------------------------------


def tasks() -> tuple[str, ...]:
    """Task names the engine accepts, read at call time from
    ``incal.router.TASKS`` (new tasks need no service change)."""
    return tuple(router.TASKS)


@cache
def locales() -> tuple[str, ...]:
    """Locales with engine messages (``incal/locales/<name>/*.ftl``)."""
    root = resources.files("incal").joinpath("locales")
    found = [
        entry.name
        for entry in root.iterdir()
        if entry.is_dir() and any(f.name.endswith(".ftl") for f in entry.iterdir())
    ]
    return tuple(sorted(found))


def _accepts(fn: Callable[..., object], parameter: str) -> bool:
    try:
        return parameter in inspect.signature(fn).parameters
    except (TypeError, ValueError):  # pragma: no cover - builtins only
        return False


@cache
def parse_takes_overrides() -> bool:
    """Whether ``incal.parse.parse_latex`` accepts ``overrides``."""
    return _accepts(parse_latex, "overrides")


@cache
def solve_takes_overrides() -> bool:
    """Whether ``incal.pipeline.solve`` accepts ``overrides``."""
    return _accepts(solve, "overrides")


# -- messages ----------------------------------------------------------------


def localized(
    bundle: Bundle, key: str, fallback: str, params: Mapping[str, Value] | None = None
) -> str:
    """``key`` rendered in ``bundle``, or ``fallback`` when the message is
    missing or needs other parameters (as ``incal.pipeline`` does)."""
    try:
        return bundle.format(key, params or {}) if bundle.has(key) else fallback
    except MessageError:
        return fallback


@cache
def service_bundle(locale: str) -> Bundle:
    """The service's own messages (``incal_service/locales``), with the
    engine's Fluent subset; falls back to English."""
    root = resources.files("incal_service").joinpath("locales")
    folder = root.joinpath(locale)
    if not folder.is_dir():
        folder = root.joinpath("en")
    messages = {}
    for entry in sorted(folder.iterdir(), key=lambda e: e.name):
        if entry.name.endswith(".ftl"):
            messages.update(parse_ftl(entry.read_text("utf-8"), entry.name))
    return Bundle(locale, messages)


def service_message(locale: str, key: str, params: Mapping[str, Value] | None = None) -> str:
    """A service message, e.g. ``service-timeout``."""
    return service_bundle(locale).format(key, params or {})


# -- versions --------------------------------------------------------------------


def engine_version() -> str:
    """The engine version recorded in every solution and cache key."""
    return incal.engine_version()


def rules_version() -> str:
    return incal.RULES_VERSION


def engine_package_version() -> str:
    return incal.__version__


def oracle_versions() -> list[tuple[str, str]]:
    """``(name, version)`` of each answer engine installed."""
    found = []
    for name, dist in ORACLE_PACKAGES:
        try:
            found.append((name, metadata.version(dist)))
        except metadata.PackageNotFoundError:  # pragma: no cover - SymPy is required
            continue
    return found
