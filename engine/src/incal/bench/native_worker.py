"""Helper process of the parity runner: the native rules alone, one problem
at a time (``python -m incal.bench.native_worker [memory limit in bytes]``).

Protocol: the parent writes one JSON string (a problem's LaTeX) per line;
the helper answers with one JSON object per line, ``{"status": …,
"answer": …}``. The parent kills the helper when an answer is late.
"""

from __future__ import annotations

import json
import resource
import sys

DEFAULT_MEMORY = 4 << 30


def main() -> None:
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_MEMORY
    resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
    from incal.pipeline import solve  # noqa: PLC0415 - after the memory limit

    for line in sys.stdin:
        latex = json.loads(line)
        record: dict[str, str | None]
        try:
            doc = solve(latex, use_oracle=False)
            answer = doc["answer"]["latex"] if doc["answer"] is not None else None
            record = {"status": doc["status"], "answer": answer}
        except MemoryError:
            record = {"status": "memory", "answer": None}
        except Exception as err:  # reported to the parent, not hidden
            record = {"status": "crash", "answer": None, "detail": repr(err)[:200]}
        sys.stdout.write(json.dumps(record) + "\n")
        sys.stdout.flush()


if __name__ == "__main__":
    main()
