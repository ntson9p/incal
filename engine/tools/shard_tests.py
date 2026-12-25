"""Split the test files into shards of about equal time (docs/12 §3).

The whole suite takes 100 to 120 minutes in one process with coverage, far
over the CI job's limit, so CI runs it as eight jobs side by side. Every
test file belongs to exactly one shard: the files are found on disk, so a
new file is always in some shard, also when it is not in :data:`SECONDS`.

Usage: ``pytest $(python tools/shard_tests.py 1/8)`` runs the first of eight
shards; run all eight for the whole suite.
"""

from __future__ import annotations

import sys
from pathlib import Path

ENGINE = Path(__file__).resolve().parent.parent
TESTS = ENGINE / "tests"

SECONDS = {
    "test_higher_order_odes": 800,
    "test_expansion_list": 541,
    "test_first_order_odes": 430,
    "test_taylor_list": 417,
    "test_wrong_ode_steps": 380,
    "test_series_odes": 295,
    "test_wrong_series_steps": 285,
    "test_power_series_list": 215,
    "test_ode_messages": 180,
    "test_series_convergence": 172,
    "test_ode_systems": 167,
    "test_integrals": 149,
    "test_applications": 134,
    "test_series_value_list": 128,
    "test_wrong_ode_system_steps": 112,
    "test_sums_by_recurrence": 110,
    "test_improper": 89,
    "test_generating": 88,
    "test_integrals_rationalizing": 86,
    "test_taylor": 83,
    "test_open_integral_odes": 75,
    "test_optimize": 73,
    "test_analysis_asymptotes": 56,
    "test_recurrence_list": 53,
    "test_solve_odes": 53,
    "test_decimal_root_odes": 50,
    "test_verify_odes": 50,
    "test_integrals_pieces": 48,
    "test_analysis_concavity": 43,
    "test_analysis_chart": 42,
    "test_more_sums": 40,
    "test_expansions": 39,
    "test_analysis_range": 38,
    "test_limit_series": 35,
    "test_infinite_sums": 34,
    "test_expansion_pipeline": 32,
    "test_power_series": 32,
    "test_numeric_roots": 31,
    "test_identities": 29,
    "test_inequalities": 29,
    "test_recurrences": 29,
    "test_series_methods": 29,
    "test_verify_generating": 29,
    "test_parse_roundtrip": 28,
    "test_sequence_limits": 28,
    "test_verify_telescoping": 28,
    "test_condition_equations": 25,
    "test_exp_log_equations": 25,
    "test_ode_tables": 23,
    "test_undefined": 22,
    "test_several": 21,
    "test_sums": 21,
    "test_verify_series": 21,
    "test_verify_positive": 20,
    "test_lagrange": 19,
    "test_input_robustness": 18,
    "test_integrals_special": 18,
    "test_limit_parameters": 18,
    "test_trig_equations": 18,
    "test_products": 17,
    "test_parameters": 15,
    "test_engines_live": 14,
    "test_portfolio": 14,
    "test_systems": 14,
    "test_limit_standard": 13,
    "test_derivative_rules": 12,
    "test_exponents": 12,
    "test_series_corpora": 12,
    "test_real_values": 11,
    "test_solution_contract": 10,
    "test_analysis_corpora": 9,
    "test_limit_forms": 9,
    "test_system_cases": 9,
    "test_verify_integrals": 9,
    "test_condition_certificates": 8,
    "test_ode_numbers": 8,
}
"""Measured seconds of the slow files (2026-12-25, with coverage as in CI). Only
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
