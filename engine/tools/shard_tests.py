"""Split the test files into shards of about equal time (docs/12 §3).

The whole suite takes over 20 minutes in one process with coverage, close
to the CI job's limit, so CI runs it as several jobs side by side. Every
test file belongs to exactly one shard: the files are found on disk, so a
new file is always in some shard, also when it is not in :data:`SECONDS`.

Usage: ``pytest $(python tools/shard_tests.py 1/4)`` runs the first of four
shards; run all four for the whole suite.
"""

from __future__ import annotations

import sys
from pathlib import Path

ENGINE = Path(__file__).resolve().parent.parent
TESTS = ENGINE / "tests"

SECONDS = {
    "test_expansion_list": 260,
    "test_higher_order_odes": 230,
    "test_first_order_odes": 220,
    "test_taylor_list": 175,
    "test_integrals": 90,
    "test_series_convergence": 85,
    "test_wrong_ode_steps": 84,
    "test_applications": 78,
    "test_ode_systems": 62,
    "test_wrong_ode_system_steps": 60,
    "test_series_value_list": 58,
    "test_generating": 49,
    "test_improper": 45,
    "test_integrals_rationalizing": 40,
    "test_sums_by_recurrence": 40,
    "test_optimize": 32,
    "test_taylor": 30,
    "test_analysis_asymptotes": 30,
    "test_ode_messages": 29,
    "test_solve_odes": 29,
    "test_integrals_pieces": 22,
    "test_numeric_roots": 22,
    "test_analysis_chart": 21,
    "test_analysis_concavity": 20,
    "test_more_sums": 20,
    "test_analysis_range": 18,
    "test_verify_odes": 18,
    "test_expansions": 17,
    "test_series_methods": 17,
    "test_limit_series": 15,
    "test_inequalities": 14,
    "test_recurrence_list": 14,
    "test_verify_series": 14,
    "test_condition_equations": 13,
    "test_expansion_pipeline": 13,
    "test_engines_live": 13,
    "test_verify_generating": 13,
    "test_identities": 12,
    "test_several": 11,
    "test_verify_telescoping": 11,
    "test_exp_log_equations": 11,
    "test_integrals_special": 10,
    "test_verify_positive": 10,
    "test_trig_equations": 9,
    "test_parameters": 9,
    "test_parse_roundtrip": 9,
    "test_portfolio": 9,
    "test_recurrences": 9,
    "test_undefined": 9,
    "test_products": 8,
    "test_sequence_limits": 8,
    "test_sums": 7,
    "test_series_corpora": 6,
    "test_series_contracts": 5,
    "test_real_values": 5,
}
"""Measured seconds of the slow files (2026-12-25, without coverage). Only
the balance depends on them, never which files run."""
OTHER_SECONDS = 2
"""The weight of every other file."""


def test_files(root: Path = TESTS) -> list[Path]:
    """Every test file, in a fixed order."""
    return sorted(root.rglob("test_*.py"))


def shards(files: list[Path], count: int) -> list[list[Path]]:
    """``files`` in ``count`` groups: the slowest first, each to the group
    with the least time so far."""
    if count < 1:
        raise ValueError("at least one shard")
    groups: list[list[Path]] = [[] for _ in range(count)]
    times = [0] * count
    for f in sorted(files, key=lambda f: (-SECONDS.get(f.stem, OTHER_SECONDS), str(f))):
        i = times.index(min(times))
        groups[i].append(f)
        times[i] += SECONDS.get(f.stem, OTHER_SECONDS)
    return [sorted(g) for g in groups]


def main(argv: list[str]) -> int:
    """Print the files of shard ``i/n``, relative to ``engine/``."""
    try:
        (which,) = argv
        i, n = (int(part) for part in which.split("/"))
        group = shards(test_files(), n)[i - 1] if 1 <= i <= n else None
    except ValueError:
        group = None
    if group is None:
        print("usage: python tools/shard_tests.py I/N  (1 <= I <= N)", file=sys.stderr)
        return 2
    print("\n".join(str(f.relative_to(ENGINE)) for f in group))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
