"""The CI split of the test suite: every test file runs, once."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path
from types import ModuleType

import pytest

ENGINE = Path(__file__).resolve().parents[2]


def _tool() -> ModuleType:
    spec = importlib.util.spec_from_file_location("shard_tests", ENGINE / "tools/shard_tests.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


tool = _tool()


@pytest.mark.parametrize("count", [1, 2, 7, 10])
def test_every_file_is_in_exactly_one_shard(count: int) -> None:
    files = tool.test_files()
    groups = tool.shards(files, count)
    assert len(groups) == count
    assert sorted(f for g in groups for f in g) == files
    assert len(files) == len(set(files))


def test_the_files_are_the_ones_pytest_collects() -> None:
    found = {p for p in (ENGINE / "tests").rglob("*.py") if p.name.startswith("test_")}
    assert set(tool.test_files()) == found
    assert Path(__file__).resolve() in found


def test_a_new_file_is_in_a_shard(tmp_path: Path) -> None:
    (tmp_path / "unit").mkdir()
    new = tmp_path / "unit" / "test_brand_new.py"
    new.write_text("")
    assert [new] in tool.shards(tool.test_files(tmp_path), 3)


def test_the_weights_name_real_files_and_balance() -> None:
    stems = {f.stem for f in tool.test_files()}
    assert set(tool.SECONDS) <= stems
    times = [
        sum(tool.SECONDS.get(f.stem, tool.OTHER_SECONDS) for f in g)
        for g in tool.shards(tool.test_files(), 10)
    ]
    assert max(times) <= 1.1 * min(times)


@pytest.mark.parametrize("which", ["0/4", "5/4", "1", "a/b", "1/0"])
def test_a_wrong_shard_is_refused(which: str, capsys: pytest.CaptureFixture[str]) -> None:
    assert tool.main([which]) == 2  # an empty list would run the whole suite or nothing
    assert capsys.readouterr().out == ""


def test_the_workflow_runs_every_shard() -> None:
    workflow = (ENGINE.parent / ".github/workflows/ci.yml").read_text(encoding="utf-8")
    assert "shard: [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]" in workflow
    assert "shard_tests.py ${{ matrix.shard }}/10" in workflow
    assert "-eq 10" in workflow  # the coverage gate waits for every part
