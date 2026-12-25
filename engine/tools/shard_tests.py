"""Split the test files into shards of about equal time (docs/12 §3).

The whole suite takes about 135 minutes in one process with coverage, far
over the CI job's limit, so CI runs it as ten jobs side by side. Every
test file belongs to exactly one shard: the files are found on disk, so a
new file is always in some shard, also when it is not in :data:`SECONDS`.

Usage: ``pytest $(python tools/shard_tests.py 1/10)`` runs the first of ten
shards; run all ten for the whole suite.
"""

from __future__ import annotations

import sys
from pathlib import Path

ENGINE = Path(__file__).resolve().parent.parent
TESTS = ENGINE / "tests"

SECONDS = {
    "test_wrong_ode_steps": 815,
    "test_taylor_list": 662,
    "test_first_order_odes": 635,
    "test_series_odes": 571,
    "test_higher_order_odes": 549,
    "test_higher_order_odes_more": 495,
    "test_expansion_list": 399,
    "test_wrong_series_steps": 313,
    "test_ode_messages": 277,
    "test_ode_systems": 246,
    "test_power_series_list": 192,
    "test_integrals": 157,
    "test_applications": 144,
    "test_series_convergence": 142,
    "test_wrong_ode_system_steps": 138,
    "test_series_value_list": 134,
    "test_verify_odes": 107,
    "test_generating": 106,
    "test_ode_parametric": 83,
    "test_integrals_rationalizing": 78,
    "test_sums_by_recurrence": 76,
    "test_ode_corpora": 73,
    "test_taylor": 71,
    "test_analysis_asymptotes": 64,
    "test_analysis_chart": 56,
    "test_improper": 55,
    "test_analysis_concavity": 52,
    "test_optimize": 52,
    "test_decimal_root_odes": 51,
    "test_infinite_sums": 51,
    "test_analysis_range": 46,
    "test_numeric_roots": 46,
    "test_verify_generating": 44,
    "test_solve_odes": 42,
    "test_recurrence_list": 41,
    "test_recurrences": 38,
    "test_expansions": 37,
    "test_integrals_pieces": 35,
    "test_open_integral_odes": 35,
    "test_more_sums": 32,
    "test_power_series": 31,
    "test_series_methods": 31,
    "test_exponents": 29,
    "test_expansion_pipeline": 26,
    "test_verify_telescoping": 24,
    "test_inequalities": 23,
    "test_lagrange": 23,
    "test_products": 23,
    "test_verify_series": 23,
    "test_limit_series": 22,
    "test_several": 22,
    "test_sums": 22,
    "test_verify_integrals": 22,
    "test_sequence_limits": 21,
    "test_systems": 20,
    "test_identities": 19,
    "test_parse_roundtrip": 19,
    "test_input_robustness": 17,
    "test_solution_contract": 17,
    "test_integrals_special": 15,
    "test_ode_tables": 15,
    "test_condition_equations": 14,
    "test_derivative_rules": 14,
    "test_limit_standard": 14,
    "test_series_corpora": 14,
    "test_integrals_of_odes": 13,
    "test_limit_parameters": 13,
    "test_portfolio": 13,
    "test_work": 13,
    "test_analysis_basic": 12,
    "test_parameters": 12,
    "test_real_values": 12,
    "test_verify_positive": 11,
    "test_condition_certificates": 10,
    "test_algebra_terms": 9,
    "test_exp_log_equations": 9,
    "test_undefined": 9,
    "test_zeilberger": 8,
}
"""Seconds of the slow files in CI (2026-12-25, from the times in the logs of its
jobs). Only the balance depends on them, never which files run."""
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
