"""Version, source, health, tasks, OpenAPI, configuration."""

from __future__ import annotations

import shutil
import subprocess
import sys
from dataclasses import replace
from importlib import metadata
from pathlib import Path

import pytest
from fastapi.testclient import TestClient

import incal
from incal.parse import MAX_LENGTH
from incal.router import TASKS
from incal_service import __version__
from incal_service.app import create_app
from incal_service.config import ConfigError, Settings, env_var_names
from tests.conftest import BASE

README = Path(__file__).resolve().parents[1] / "README.md"


def test_version(client: TestClient) -> None:
    r = client.get("/v1/version")
    assert r.status_code == 200
    body = r.json()
    assert body["service_version"] == __version__
    assert body["engine_version"] == incal.engine_version()
    assert body["engine_package_version"] == incal.__version__
    assert body["rules_version"] == incal.RULES_VERSION
    # SymPy always; FriCAS, Giac and Maxima where installed, as the workers
    # report them, by name
    oracles = body["oracles"]
    assert {"name": "SymPy", "version": metadata.version("sympy")} in oracles
    names = [o["name"] for o in oracles]
    assert names == sorted(names)
    installed = {"FriCAS": "fricas", "Giac": "giac", "Maxima": "maxima"}
    assert set(names) - {"SymPy"} == {n for n, exe in installed.items() if shutil.which(exe)}
    assert all(o["version"] for o in oracles)


def test_source_without_commit(client: TestClient) -> None:
    body = client.get("/v1/source").json()
    assert body == {
        "license": "AGPL-3.0-or-later",
        "repository": "https://github.com/ntson9p/incal",
        "commit": None,
        "version": __version__,
        "url": "https://github.com/ntson9p/incal",
    }


def test_source_with_commit() -> None:
    commit = "0123456789abcdef0123456789abcdef01234567"
    app = create_app(replace(BASE, source_commit=commit))
    body = TestClient(app).get("/v1/source").json()  # no lifespan needed
    assert body["commit"] == commit
    assert body["url"] == f"https://github.com/ntson9p/incal/tree/{commit}"


def test_health(client: TestClient) -> None:
    r = client.get("/v1/health")
    assert r.status_code == 200
    body = r.json()
    assert body["status"] == "ok"
    assert body["database"] == "ok"
    assert body["workers"]["configured"] == body["workers"]["ready"] == BASE.workers
    assert body["jobs"]["capacity"] == BASE.workers + BASE.queue_limit


def test_tasks_come_from_the_engine(client: TestClient) -> None:
    body = client.get("/v1/tasks").json()
    assert [t["name"] for t in body["tasks"]] == list(TASKS)
    assert body["default_task"] == "auto"
    assert body["locales"] == ["en"]
    assert body["limits"]["max_latex_length"] == MAX_LENGTH
    names = [o["name"] for o in body["options"]]
    assert names == ["detail", "alternatives", "overrides", "settings", "timings"]


def test_openapi_lists_every_endpoint(client: TestClient) -> None:
    schema = client.get("/v1/openapi.json").json()
    assert set(schema["paths"]) == {
        "/v1/parse",
        "/v1/solve",
        "/v1/jobs/{job_id}",
        "/v1/tasks",
        "/v1/feedback",
        "/v1/health",
        "/v1/version",
        "/v1/source",
    }
    assert "SolutionDoc" in schema["components"]["schemas"]
    assert schema["info"]["license"]["identifier"] == "AGPL-3.0-or-later"
    assert client.get("/docs").status_code == 404  # no third-party scripts


def test_unknown_route_has_the_error_shape(client: TestClient) -> None:
    r = client.get("/v1/nothing")
    assert r.status_code == 404
    assert r.json() == {"error": {"key": "not-found", "message": "Not Found"}}


def test_api_process_does_not_import_sympy() -> None:
    code = (
        "import sys\n"
        "from incal_service.app import create_app\n"
        "from incal_service.config import Settings\n"
        "create_app(Settings(db_path=':memory:'))\n"
        "assert 'sympy' not in sys.modules, 'SymPy loaded in the API process'\n"
    )
    subprocess.run([sys.executable, "-c", code], check=True, timeout=60)


# -- configuration ---------------------------------------------------------------


def test_settings_from_env() -> None:
    s = Settings.from_env(
        {
            "INCAL_WORKERS": "3",
            "INCAL_SYNC_BUDGET_S": "1.5",
            "INCAL_CORS_ORIGINS": "https://a.example, https://b.example",
            "INCAL_WORKER_START_METHOD": "spawn",
            "INCAL_LOG_LEVEL": "debug",
            "INCAL_PORT": "",
        }
    )
    assert s.workers == 3
    assert s.sync_budget_s == 1.5
    assert s.cors_origins == ("https://a.example", "https://b.example")
    assert s.start_method == "spawn"
    assert s.log_level == "DEBUG"
    assert s.port == 8000


@pytest.mark.parametrize(
    ("name", "value"),
    [
        ("INCAL_WORKERS", "0"),
        ("INCAL_WORKERS", "two"),
        ("INCAL_TIME_LIMIT_S", "-1"),
        ("INCAL_TIME_LIMIT_S", "nan"),
        ("INCAL_WORKER_START_METHOD", "fork"),
        ("INCAL_SOURCE_COMMIT", "main; rm -rf /"),
        ("INCAL_LOG_LEVEL", "LOUD"),
        ("INCAL_MAX_BODY_BYTES", "10"),
    ],
)
def test_bad_settings_are_refused(name: str, value: str) -> None:
    with pytest.raises(ConfigError):
        Settings.from_env({name: value})


def test_readme_documents_every_variable() -> None:
    text = README.read_text("utf-8")
    missing = [name for name in env_var_names() if f"`{name}`" not in text]
    assert not missing
