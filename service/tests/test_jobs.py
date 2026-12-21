"""Asynchronous jobs: 202, polling, hard time limit, saturation."""

from __future__ import annotations

import os
import time
from pathlib import Path

import pytest

from tests.conftest import ClientFactory, service_of, wait_job, wait_until


def test_slow_solve_becomes_a_job(make_client: ClientFactory) -> None:
    client = make_client(sync_budget_s=0.2, job_ttl_s=1.0)
    r = client.post("/v1/solve", json={"latex": "SLEEP:0.6"})
    assert r.status_code == 202
    accepted = r.json()
    job_id = accepted["job_id"]
    assert accepted == {"job_id": job_id, "state": "pending", "poll": f"/v1/jobs/{job_id}"}
    assert r.headers["location"] == f"/v1/jobs/{job_id}"
    job = wait_job(client, job_id)
    assert job["state"] == "done"
    assert job["error"] is None
    assert job["solution"]["schema"] == "incal.solution/1"
    assert "timings_ms" not in job["solution"]
    again = client.get(f"/v1/jobs/{job_id}")
    assert again.json() == job
    # The finished job answers later requests from the cache.
    hit = client.post("/v1/solve", json={"latex": "SLEEP:0.6"})
    assert hit.status_code == 200
    assert hit.headers["x-incal-cache"] == "hit"
    assert hit.json() == job["solution"]
    # Finished jobs expire.
    time.sleep(1.1)
    assert client.get(f"/v1/jobs/{job_id}").status_code == 404


def test_identical_requests_share_a_job(make_client: ClientFactory) -> None:
    client = make_client(sync_budget_s=0.1)
    first = client.post("/v1/solve", json={"latex": "SLEEP:0.5"})
    second = client.post("/v1/solve", json={"latex": "SLEEP:0.5"})
    assert first.status_code == second.status_code == 202
    assert first.json()["job_id"] == second.json()["job_id"]
    assert service_of(client).pool.in_flight <= 1
    wait_job(client, first.json()["job_id"])


def test_timeout_kills_and_replaces_the_worker(make_client: ClientFactory) -> None:
    client = make_client(workers=1, sync_budget_s=0.2, time_limit_s=1.0)
    service = service_of(client)
    (old,) = service.pool.pids()
    r = client.post("/v1/solve", json={"latex": "SLEEP:30"})
    assert r.status_code == 202
    job = wait_job(client, r.json()["job_id"], timeout=10)
    assert job["state"] == "timeout"
    doc = job["solution"]
    assert doc["status"] == "timeout"
    assert doc["answer"] is None
    assert "(1 s)" in doc["error"]
    # The overrunning process is gone and a fresh one serves.
    with pytest.raises(ProcessLookupError):
        os.kill(old, 0)
    wait_until(lambda: service.pool.ready == 1)
    assert service.pool.pids() != (old,)
    health = client.get("/v1/health").json()
    assert health["status"] == "ok"
    assert health["workers"]["timeouts"] == 1
    assert health["workers"]["replaced"] == 1
    assert client.post("/v1/solve", json={"latex": r"\frac{d}{dx}x^2"}).status_code == 200
    # Timeouts are logged, never cached.
    rows = service.store.unsolved()
    assert [(row["input"], row["status"]) for row in rows] == [("SLEEP:30", "timeout")]
    retry = client.post("/v1/solve", json={"latex": "SLEEP:30"})
    assert retry.status_code == 202  # solved again, not served from the cache
    wait_job(client, retry.json()["job_id"], timeout=10)


def _live_members(group: int) -> list[int]:
    """Processes of process group ``group`` that have not exited."""
    found = []
    for entry in os.listdir("/proc"):
        if not entry.isdigit():
            continue
        try:
            stat = Path(f"/proc/{entry}/stat").read_bytes()
        except OSError:
            continue
        state, _ppid, pgrp = stat[stat.rfind(b")") + 2 :].split()[:3]
        if int(pgrp) == group and state != b"Z":
            found.append(int(entry))
    return found


@pytest.mark.skipif(not Path("/proc/self/stat").exists(), reason="needs /proc (Linux)")
def test_timeout_kills_the_processes_the_worker_started(
    make_client: ClientFactory, tmp_path: Path
) -> None:
    """An answer engine runs in a session of its own; when its worker is
    killed mid-request it must go too, not compute on unattended."""
    client = make_client(workers=1, sync_budget_s=5.0, time_limit_s=1.0)
    started = tmp_path / "group"
    r = client.post("/v1/solve", json={"latex": f"SPAWN:{started}"})
    assert r.status_code == 200
    assert r.json()["status"] == "timeout"
    group = int(started.read_text())
    wait_until(lambda: not _live_members(group), timeout=5)


def test_timeout_within_the_sync_budget_is_a_200(make_client: ClientFactory) -> None:
    client = make_client(workers=1, sync_budget_s=5.0, time_limit_s=0.5)
    r = client.post("/v1/solve", json={"latex": "SLEEP:30"})
    assert r.status_code == 200
    assert r.json()["status"] == "timeout"


def test_saturation_is_503_with_retry_after(make_client: ClientFactory) -> None:
    client = make_client(
        workers=1, queue_limit=1, sync_budget_s=0.1, time_limit_s=1.0, retry_after_s=7
    )
    cached = {"latex": r"\frac{d}{dx}x^3"}
    assert client.post("/v1/solve", json=cached).status_code == 200
    running = client.post("/v1/solve", json={"latex": "SLEEP:30"})
    queued = client.post("/v1/solve", json={"latex": "SLEEP:29"})
    assert running.status_code == queued.status_code == 202
    refused = client.post("/v1/solve", json={"latex": "SLEEP:28"})
    assert refused.status_code == 503
    assert refused.headers["retry-after"] == "7"
    assert refused.json()["error"]["key"] == "service-saturated"
    # Cache hits are still served while the pool is full.
    assert client.post("/v1/solve", json=cached).headers["x-incal-cache"] == "hit"
    for r in (running, queued):
        assert wait_job(client, r.json()["job_id"], timeout=10)["state"] == "timeout"
    pool = service_of(client).pool
    wait_until(lambda: pool.ready == 1 and pool.in_flight == 0)
    assert client.post("/v1/solve", json={"latex": r"\frac{d}{dx}x^4"}).status_code == 200


def test_unknown_job_is_404(make_client: ClientFactory) -> None:
    client = make_client(workers=1)
    r = client.get("/v1/jobs/does-not-exist")
    assert r.status_code == 404
    assert r.json()["error"]["key"] == "job-not-found"


def test_pool_refuses_to_start_with_a_broken_engine(make_client: ClientFactory) -> None:
    from incal_service.pool import WorkerStartError  # noqa: PLC0415
    from tests.fakes import broken_warmup  # noqa: PLC0415

    with pytest.raises(WorkerStartError):
        make_client(workers=1, solve_fn=broken_warmup)


def test_spawn_start_method(make_client: ClientFactory) -> None:
    client = make_client(workers=1, start_method="spawn")
    r = client.post("/v1/solve", json={"latex": r"\frac{d}{dx}x^2"})
    assert r.status_code == 200
    assert r.json()["schema"] == "incal.solution/1"
