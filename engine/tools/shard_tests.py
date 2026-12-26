"""Split the test files into shards of about equal time (docs/12 §3).

The whole suite takes about 215 minutes in one process with coverage, far
over the CI job's limit, so CI runs it as fourteen jobs side by side. Every
test file belongs to exactly one shard: the files are found on disk, so a
new file is always in some shard, also when it is not in :data:`SECONDS`.

Usage: ``pytest $(python tools/shard_tests.py 1/14)`` runs the first of fourteen
shards; run all of them for the whole suite.
"""

from __future__ import annotations

import sys
from pathlib import Path

ENGINE = Path(__file__).resolve().parent.parent
TESTS = ENGINE / "tests"

SECONDS = {
    "test_wrong_ode_steps": 394,
    "test_mellin_inverses": 386,
    "test_higher_order_odes": 370,
    "test_expansion_list": 365,
    "test_series_odes": 324,
    "test_first_order_odes": 319,
    "test_higher_order_odes_more": 308,
    "test_mellin_transforms": 245,
    "test_wrong_z_transforms": 231,
    "test_fourier_series": 229,
    "test_taylor_list": 207,
    "test_z_transforms": 187,
    "test_wrong_series_steps": 179,
    "test_z_recurrences": 143,
    "test_ode_messages": 142,
    "test_mellin_transform_messages": 136,
    "test_wrong_mellin_transforms": 135,
    "test_fourier_transforms": 127,
    "test_laplace_random": 127,
    "test_ode_systems": 121,
    "test_integrals": 117,
    "test_power_series_list": 97,
    "test_series_convergence": 95,
    "test_applications": 88,
    "test_z_transform_messages": 84,
    "test_wrong_ode_system_steps": 82,
    "test_wrong_fourier_series": 70,
    "test_integrals_rationalizing": 67,
    "test_series_value_list": 62,
    "test_verify_odes": 57,
    "test_improper": 52,
    "test_laplace_equations": 52,
    "test_ode_corpora": 48,
    "test_ode_parametric": 47,
    "test_sums_by_recurrence": 47,
    "test_generating": 45,
    "test_ode_readable": 45,
    "test_analysis_asymptotes": 43,
    "test_open_integral_odes": 36,
    "test_fourier_series_inputs": 35,
    "test_laplace_transforms": 35,
    "test_taylor": 35,
    "test_wrong_laplace_steps": 35,
    "test_solve_odes": 34,
    "test_sequence_limits": 33,
    "test_optimize": 32,
    "test_transform_corpora": 30,
    "test_analysis_concavity": 29,
    "test_recurrence_list": 29,
    "test_integrals_pieces": 28,
    "test_limit_series": 28,
    "test_analysis_chart": 26,
    "test_analysis_range": 26,
    "test_decimal_root_odes": 24,
    "test_numeric_roots": 23,
    "test_wrong_laplace_answers": 23,
    "test_expansions": 22,
    "test_conditions": 20,
    "test_more_sums": 19,
    "test_verify_series": 19,
    "test_expansion_pipeline": 18,
    "test_infinite_sums": 18,
    "test_laplace_inverses": 18,
    "test_integrals_letters": 17,
    "test_limit_parameters": 17,
    "test_series_methods": 17,
    "test_parse_roundtrip": 16,
    "test_verify_telescoping": 16,
    "test_power_series": 15,
    "test_condition_equations": 14,
    "test_engines_live": 14,
    "test_inequalities": 14,
    "test_several": 14,
    "test_trig_equations": 14,
    "test_input_robustness": 13,
    "test_ode_tables": 13,
    "test_verify_positive": 13,
    "test_identities": 12,
    "test_recurrences": 12,
}
"""Seconds of the slow files (a full run of 2026-12-26 on the development container, without
coverage; CI takes about twice as long, and its machines are not equally fast). Only the
balance depends on them, never which files run."""
OTHER_SECONDS = 3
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
