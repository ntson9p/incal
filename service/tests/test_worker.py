"""The worker's memory cap counts memory in use, not reserved heaps."""

from __future__ import annotations

import multiprocessing
import sys
import threading
from multiprocessing.connection import Connection
from types import SimpleNamespace

import pytest

from incal_service.worker import limit_arenas, limit_memory, oracle_versions
from tests.conftest import ClientFactory, service_of

MB = 1024 * 1024
THREADS = 8

linux = pytest.mark.skipif(sys.platform != "linux", reason="reads /proc")


def _address_space_mb() -> int:
    with open("/proc/self/status", encoding="ascii") as f:
        for line in f:
            if line.startswith("VmSize:"):
                return int(line.split()[1]) // 1024
    raise AssertionError("no VmSize")


def _grow(conn: Connection) -> None:
    """Child: cap the memory, then start idle threads that each allocate."""
    capped = limit_memory(2048 * MB)
    before = _address_space_mb()
    done = threading.Event()
    ready = threading.Barrier(THREADS + 1)

    def idle() -> None:
        kept = bytearray(1000)
        ready.wait()
        done.wait()
        del kept

    threads = [threading.Thread(target=idle) for _ in range(THREADS)]
    for t in threads:
        t.start()
    ready.wait()
    grown = _address_space_mb() - before
    done.set()
    for t in threads:
        t.join()
    conn.send((capped, limit_arenas(), grown))


@linux
def test_idle_threads_do_not_use_up_the_memory_cap() -> None:
    ctx = multiprocessing.get_context("spawn")
    parent, child = ctx.Pipe()
    process = ctx.Process(target=_grow, args=(child,))
    process.start()
    child.close()
    capped, arenas, grown = parent.recv()
    process.join(10)
    assert capped
    if not arenas:
        pytest.skip("not glibc: its threads reserve no heaps")
    # an 8 MB stack each (the usual limit), and one more 64 MB heap for all;
    # with a heap each it was 8 * 72 MB
    assert grown < THREADS * 20 + 80, f"{THREADS} idle threads took {grown} MB"


@linux
@pytest.mark.parametrize("cap", [312, 324, 384, 396, 456, 512])
def test_a_worker_starts_under_a_low_cap(make_client: ClientFactory, cap: int) -> None:
    """With a heap reserved per thread, a worker could not start when the
    reservations ended within one thread's stack of the cap: which caps
    depends on the machine (312, 324 and 456 MB on one with 4 cores, 512 MB
    on the CI runner), so several are tried."""
    client = make_client(workers=1, memory_limit_mb=cap)
    assert service_of(client).pool.ready == 1
    r = client.post("/v1/solve", json={"latex": r"\frac{d}{dx}x^2"})
    assert r.status_code == 200


def test_a_thread_that_cannot_start_leaves_its_engine_out(monkeypatch: pytest.MonkeyPatch) -> None:
    """``oracle_versions`` never raises: the worker reports fewer engines."""
    engines = [
        SimpleNamespace(name="giac", version=lambda: "giac 1.9"),
        SimpleNamespace(name="maxima", version=lambda: "maxima 5.46"),
    ]
    monkeypatch.setattr(
        "incal.oracle.engines.default_portfolio", lambda: SimpleNamespace(engines=engines)
    )
    assert oracle_versions() == [("Giac", "1.9"), ("Maxima", "5.46")]
    start = threading.Thread.start
    rooms = iter([True, False])

    def one_room(self: threading.Thread) -> None:
        if not next(rooms):
            raise RuntimeError("can't start new thread")
        start(self)

    monkeypatch.setattr(threading.Thread, "start", one_room)
    assert oracle_versions() == [("Giac", "1.9")]
