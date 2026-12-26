"""Split the test files into shards of about equal time (docs/12 §3).

The whole suite takes about 150 minutes in one process with coverage, far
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
    "test_wrong_ode_steps": 764,
    "test_higher_order_odes": 740,
    "test_first_order_odes": 730,
    "test_taylor_list": 664,
    "test_series_odes": 520,
    "test_mellin_transforms": 500,
    "test_expansion_list": 463,
    "test_higher_order_odes_more": 456,
    "test_wrong_series_steps": 398,
    "test_ode_messages": 273,
    "test_ode_systems": 228,
    "test_power_series_list": 188,
    "test_wrong_z_transforms": 185,
    "test_series_convergence": 164,
    "test_verify_odes": 164,
    "test_applications": 161,
    "test_optimize": 160,
    "test_fourier_series": 150,
    "test_integrals": 146,
    "test_z_transforms": 145,
    "test_wrong_mellin_transforms": 145,
    "test_wrong_ode_system_steps": 140,
    "test_laplace_random": 127,
    "test_series_value_list": 126,
    "test_z_recurrences": 122,
    "test_mellin_transform_messages": 120,
    "test_sums_by_recurrence": 112,
    "test_generating": 101,
    "test_ode_parametric": 91,
    "test_integrals_rationalizing": 88,
    "test_verify_telescoping": 80,
    "test_taylor": 72,
    "test_solve_odes": 67,
    "test_recurrence_list": 64,
    "test_analysis_asymptotes": 63,
    "test_verify_series": 63,
    "test_analysis_concavity": 62,
    "test_ode_corpora": 58,
    "test_z_transform_messages": 58,
    "test_improper": 57,
    "test_fourier_transforms": 55,
    "test_expansions": 54,
    "test_laplace_equations": 53,
    "test_analysis_chart": 50,
    "test_wrong_fourier_series": 50,
    "test_infinite_sums": 49,
    "test_decimal_root_odes": 48,
    "test_open_integral_odes": 46,
    "test_numeric_roots": 42,
    "test_analysis_range": 41,
    "test_expansion_pipeline": 40,
    "test_integrals_pieces": 39,
    "test_more_sums": 39,
    "test_power_series": 38,
    "test_verify_generating": 36,
    "test_recurrences": 34,
    "test_series_methods": 34,
    "test_limit_series": 32,
    "test_laplace_transforms": 30,
    "test_identities": 29,
    "test_sequence_limits": 29,
    "test_sums": 26,
    "test_lagrange": 25,
    "test_exponents": 24,
    "test_limit_parameters": 24,
    "test_match": 24,
    "test_products": 22,
    "test_inequalities": 21,
    "test_several": 21,
    "test_derivative_rules": 20,
    "test_integrals_special": 20,
    "test_limit_standard": 20,
    "test_ode_tables": 20,
    "test_parse_roundtrip": 20,
    "test_systems": 20,
    "test_integrals_of_odes": 18,
    "test_solution_contract": 18,
    "test_wrong_laplace_steps": 18,
    "test_fourier_series_inputs": 17,
    "test_condition_equations": 16,
    "test_gosper": 16,
    "test_verify_integrals": 16,
    "test_verify_positive": 16,
    "test_analysis_basic": 14,
    "test_input_robustness": 14,
    "test_portfolio": 14,
    "test_wrong_laplace_answers": 14,
    "test_laplace_inverses": 13,
    "test_undefined": 13,
    "test_wrong_fourier_transforms": 12,
    "test_laplace_stars_and_values": 12,
    "test_parameters": 12,
    "test_real_values": 12,
    "test_algebra_terms": 11,
    "test_series_corpora": 11,
    "test_conditions": 10,
    "test_exp_log_equations": 10,
    "test_laplace_equation_forms": 10,
    "test_work": 10,
    "test_zeilberger": 10,
    "test_mellin_transform_inputs": 10,
    "test_limit_lhopital": 8,
}
"""Seconds of the slow files in CI (the mean of two runs of 2026-12-25 and 2026-12-26, from
the times in the logs of its jobs; its machines are not equally fast). Only the balance
depends on them, never which files run."""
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
