"""Split the test files into shards of about equal time (docs/12 §3).

The whole suite takes about 145 minutes in one process with coverage, far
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
    "test_higher_order_odes": 843,
    "test_first_order_odes": 821,
    "test_taylor_list": 645,
    "test_wrong_ode_steps": 615,
    "test_series_odes": 612,
    "test_wrong_series_steps": 381,
    "test_expansion_list": 375,
    "test_ode_messages": 319,
    "test_ode_systems": 286,
    "test_verify_odes": 271,
    "test_wrong_ode_system_steps": 247,
    "test_series_value_list": 189,
    "test_power_series_list": 188,
    "test_series_convergence": 163,
    "test_ode_parametric": 154,
    "test_applications": 146,
    "test_integrals": 104,
    "test_sums_by_recurrence": 96,
    "test_improper": 90,
    "test_optimize": 88,
    "test_analysis_concavity": 86,
    "test_integrals_rationalizing": 84,
    "test_solve_odes": 78,
    "test_generating": 74,
    "test_analysis_asymptotes": 71,
    "test_open_integral_odes": 64,
    "test_taylor": 62,
    "test_numeric_roots": 58,
    "test_recurrence_list": 57,
    "test_analysis_range": 55,
    "test_expansions": 47,
    "test_decimal_root_odes": 42,
    "test_more_sums": 42,
    "test_analysis_chart": 40,
    "test_ode_corpora": 40,
    "test_recurrences": 38,
    "test_verify_series": 38,
    "test_several": 37,
    "test_parse_roundtrip": 35,
    "test_integrals_pieces": 34,
    "test_power_series": 33,
    "test_verify_generating": 33,
    "test_sequence_limits": 32,
    "test_condition_equations": 26,
    "test_identities": 26,
    "test_sums": 26,
    "test_expansion_pipeline": 25,
    "test_limit_series": 25,
    "test_verify_positive": 25,
    "test_series_methods": 24,
    "test_infinite_sums": 23,
    "test_lagrange": 21,
    "test_exponents": 20,
    "test_integrals_of_odes": 20,
    "test_limit_parameters": 20,
    "test_parameters": 19,
    "test_exp_log_equations": 18,
    "test_integrals_special": 18,
    "test_inequalities": 17,
    "test_solution_contract": 17,
    "test_systems": 17,
    "test_input_robustness": 16,
    "test_products": 16,
    "test_analysis_basic": 15,
    "test_verify_telescoping": 15,
    "test_limit_standard": 14,
    "test_undefined": 14,
    "test_algebra_terms": 13,
    "test_real_values": 12,
    "test_derivative_rules": 11,
    "test_ode_tables": 11,
    "test_portfolio": 11,
    "test_series_corpora": 11,
    "test_condition_certificates": 10,
    "test_verify_integrals": 9,
    "test_analysis_corpora": 8,
    "test_engines_live": 8,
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
