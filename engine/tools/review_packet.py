r"""Review packet: random solutions of a phase for a person to rate.

A development tool, not engine code. It prepares the human rating of
docs/07 §3 (correct · clear · appropriate method · not too long) and the
Phase 3 exit review of docs/10 ("the developer, optionally with a teacher,
rates 50 random calculus solutions ≥ 4/5"):

1. **Sample.** The corpora of the phase (``--phase 3``: derivatives, integrals and
   limits; ``--phase 5``: sums, series, differential equations and transforms) get seats in
   proportion to their size (largest remainder; ties go to the earlier
   corpus), and each corpus fills its seats with a simple random sample of
   its problems sorted by id. The generator is :class:`random.Random` seeded
   with the first 8 bytes of SHA-256 of ``--label``, so the same label and
   corpora always give the same sample. The sample is then shuffled with the
   same generator, so that the families are mixed in the rating order.
   Every drawn problem stays in, whatever its status: the review rates what
   a user would see.
2. **Solve.** :func:`incal.corpus.run_corpus` with ``complete=True`` (the
   oracle portfolio waits for every engine, so answers do not depend on
   timing).
3. **Write** a folder with the rating page:

   * ``index.html``: ``tools/review_page.html`` with the packet's facts
     (label, seed, engine commit) in a JSON script element;
   * ``items.json``: the solutions as data, one record per line. The page
     builds its elements with ``textContent`` and renders the math with
     KaTeX, as ``incal.report`` does; nothing in the data is markup.

   The page loads KaTeX from cdnjs, pinned to the version vendored in
   ``incal.report`` with integrity hashes; the tool checks that the hashes
   are those of the vendored files, so the math renders as in the report.

   and a Markdown manifest of the sample (``--manifest``), and with ``--text`` one plain
   text file for each solution, with everything that a user reads and nothing else.

Usage (from ``engine/``)::

    PYTHONPATH=src python tools/review_packet.py --out OUT_DIR \
        --manifest ../docs/reviews/phase3-exit.md
"""

from __future__ import annotations

import argparse
import base64
import hashlib
import json
import random
import subprocess
import sys
import tomllib
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from datetime import date
from pathlib import Path
from typing import Any, Final

from incal.corpus import CorpusProblem, load_corpus, run_corpus
from incal.present.schema import SolutionDoc, StepDoc
from incal.report.diff import iter_steps

ENGINE: Final = Path(__file__).resolve().parent.parent
PHASES: Final[Mapping[int, tuple[str, ...]]] = {
    3: ("derivatives", "integrals", "limits"),
    5: (
        *("sums", "series", "expansions", "recurrences"),
        *("ode_first", "ode_higher", "ode_systems", "ode_series", "ode_tables"),
        *("laplace", "fourier_series", "fourier_transforms", "z_transforms", "mellin"),
    ),
}
PAGE_TEMPLATE: Final = ENGINE / "tools/review_page.html"
KATEX: Final = ENGINE / "src/incal/report/vendor/katex"
KATEX_CDN: Final = "https://cdnjs.cloudflare.com/ajax/libs/KaTeX/"
KATEX_FILES: Final = ("katex.min.css", "katex.min.js", "contrib/auto-render.min.js")
META_SLOT: Final = "{{PACKET_META}}"
DEFAULT_SIZE: Final = 50


@dataclass(frozen=True)
class Drawn:
    """One sampled problem with the corpus fields the page shows."""

    key: str
    problem: CorpusProblem
    extra: Mapping[str, Any]


def seed_of(label: str) -> int:
    """The generator seed: the first 8 bytes of SHA-256 of ``label``."""
    return int.from_bytes(hashlib.sha256(label.encode()).digest()[:8], "big")


def seats(sizes: Sequence[int], total: int) -> list[int]:
    """Seats in proportion to ``sizes`` (largest remainder; on equal
    remainders the earlier group wins)."""
    whole = sum(sizes)
    quotas = [total * s / whole for s in sizes]
    out = [int(q) for q in quotas]
    order = sorted(range(len(sizes)), key=lambda i: (-(quotas[i] - out[i]), i))
    for i in order[: total - sum(out)]:
        out[i] += 1
    return out


def key_of(problem: CorpusProblem) -> str:
    """A key unique across corpora (ids repeat between them), usable in a
    URL hash: family, a hyphen, the id; letters, digits and hyphens only."""
    raw = f"{problem.family}-{problem.id}".lower()
    return "".join(c if c.isascii() and c.isalnum() else "-" for c in raw)


def _extras(path: Path) -> dict[str, dict[str, Any]]:
    with path.open("rb") as f:
        data = tomllib.load(f)
    return {str(p["id"]): p for p in data.get("problem", [])}


def draw(corpora: Sequence[Path], size: int, label: str) -> list[Drawn]:
    """The stratified random sample, in rating order (see the module doc)."""
    rng = random.Random(seed_of(label))
    loaded = [(load_corpus(path), _extras(path)) for path in corpora]
    counts = seats([len(c.problems) for c, _ in loaded], size)
    sample: list[Drawn] = []
    for (corpus, extras), count in zip(loaded, counts, strict=True):
        pool = sorted(corpus.problems, key=lambda p: p.id)
        for p in rng.sample(pool, count):
            sample.append(Drawn(key=key_of(p), problem=p, extra=extras[p.id]))
    rng.shuffle(sample)
    keys = [d.key for d in sample]
    if len(set(keys)) != len(keys):
        raise SystemExit("duplicate keys in the sample")
    return sample


# --------------------------------------------------------------------------- #
# Records for the page


def _step(step: StepDoc) -> dict[str, Any]:
    return {
        "id": step["id"],
        "rule": step["rule_id"],
        "kind": step["kind"],
        "level": step["level"],
        "title": step["title"],
        "expl": step["explanation"],
        "note": step["method_note"],
        "before": step["before"],
        "after": step["after"],
        "bindings": [[name, value] for name, value in step["bindings"].items()],
        "conditions": list(step["conditions"]),
        "check": dict(step["verification"]),
        "children": [_step(c) for c in step["children"]],
    }


def _reference(drawn: Drawn) -> dict[str, Any] | None:
    extra = drawn.extra
    answer = extra.get("oracle_answer")
    if not isinstance(answer, str):
        return None
    ref: dict[str, Any] = {"latex": answer, "source": str(extra.get("oracle", ""))}
    confirmed = extra.get("confirmed_by")
    if isinstance(confirmed, list):
        ref["confirmed_by"] = [str(c) for c in confirmed]
    if "left" in extra and "right" in extra:
        ref["left"] = str(extra["left"])
        ref["right"] = str(extra["right"])
    return ref


def record(n: int, drawn: Drawn, doc: SolutionDoc) -> dict[str, Any]:
    """Everything the page shows for one problem, as plain data."""
    problem = doc["problem"]
    answer = doc["answer"]
    return {
        "n": n,
        "key": drawn.key,
        "id": drawn.problem.id,
        "family": drawn.problem.family,
        "category": str(drawn.extra.get("category", "")),
        "difficulty": str(drawn.extra.get("difficulty", "")),
        "input": problem["input"],
        "latex": problem["latex"],
        "task": problem["task"],
        "status": doc["status"],
        "answer": None if answer is None else answer["latex"],
        "note": "" if answer is None else str(answer.get("note") or ""),
        "error": str(doc.get("error") or ""),
        "conditions": [c["latex"] for c in doc["conditions"]],
        "assumptions": [a["message"] for a in doc["assumptions"]],
        "check": dict(doc["verification"]),
        "reference": _reference(drawn),
        "step_count": sum(1 for _ in iter_steps(doc["steps"])),
        "steps": [_step(s) for s in doc["steps"]],
    }


# --------------------------------------------------------------------------- #
# Output


def _commit() -> str:
    out = subprocess.run(
        ["git", "rev-parse", "HEAD"], cwd=ENGINE, capture_output=True, text=True, check=False
    )
    return out.stdout.strip() if out.returncode == 0 else "unknown"


def _json_for_script(value: object) -> str:
    # JSON inside <script>: every "<" is written as \u003c.
    return json.dumps(value, ensure_ascii=False, sort_keys=True).replace("<", "\\u003c")


def check_katex(page: str) -> None:
    """The page must load the vendored KaTeX version, each file with the
    integrity hash of its vendored copy."""
    version = (KATEX / "VERSION").read_text(encoding="utf-8").strip()
    for name in KATEX_FILES:
        digest = base64.b64encode(hashlib.sha512((KATEX / name).read_bytes()).digest())
        url = f'"{KATEX_CDN}{version}/{name}" integrity="sha512-{digest.decode()}"'
        if page.count(url) != 1:
            raise SystemExit(f"{PAGE_TEMPLATE}: load {name} once as {url}")


def write_page(out: Path, records: Sequence[Mapping[str, Any]], meta: Mapping[str, Any]) -> None:
    """The page folder: index.html and items.json."""
    out.mkdir(parents=True, exist_ok=True)
    page = PAGE_TEMPLATE.read_text(encoding="utf-8")
    if page.count(META_SLOT) != 1:
        raise SystemExit(f"{PAGE_TEMPLATE} must hold {META_SLOT} exactly once")
    check_katex(page)
    (out / "index.html").write_text(
        page.replace(META_SLOT, _json_for_script(meta)), encoding="utf-8"
    )
    lines = [json.dumps(r, ensure_ascii=False, sort_keys=True) for r in records]
    (out / "items.json").write_text("[\n" + ",\n".join(lines) + "\n]\n", encoding="utf-8")


def _plain(latex: str | None) -> str:
    """Without the colours of the page: ``\\htmlClass{hl-1}{x}`` is ``x``."""
    out = latex or ""
    while (at := out.find(r"\htmlClass{")) >= 0:
        start = out.index("}{", at) + 2
        depth, end = 1, start
        while depth:
            depth += {"{": 1, "}": -1}.get(out[end], 0) if out[end - 1] != "\\" else 0
            end += 1
        out = out[:at] + out[start : end - 1] + out[end:]
    return out


def as_text(r: Mapping[str, Any]) -> str:
    """What a user reads: the problem, the steps with their substeps, and the answer."""
    out = [f"PROBLEM (task: {r['task']})", f"  {r['input']}", ""]
    if r["assumptions"]:
        out += ["HOW THE PROBLEM WAS READ", *(f"  {a}" for a in r["assumptions"]), ""]
    out.append("SOLUTION")

    def write(steps: Sequence[Mapping[str, Any]], number: str) -> None:
        for i, step in enumerate(steps, 1):
            place = "    " * (number.count(".") + 1)
            out.append(f"{place}{number}{i}. {step['title']}")
            out.extend(f"{place}   {t}" for t in (step["expl"], step["note"]) if t)
            before, after = _plain(step["before"]), _plain(step["after"])
            if after and after != before:
                out.extend((f"{place}   FROM  {before}", f"{place}   TO    {after}"))
            elif after:
                out.append(f"{place}   {after}")
            if step["conditions"]:
                out.append(f"{place}   IF    {', '.join(step['conditions'])}")
            write(step["children"], f"{number}{i}.")

    write(r["steps"], "")
    out += ["", "ANSWER", f"  {r['answer'] or 'none: ' + r['error']}"]
    if r["conditions"]:
        out.append(f"  for {', '.join(r['conditions'])}")
    if r["note"]:
        out.append(f"  Note: {r['note']}")
    return "\n".join(out) + "\n"


def _cell(latex: str) -> str:
    # A code span in a GitHub table: "|" must be escaped, backticks avoided.
    return "`" + latex.replace("`", "'").replace("|", "\\|") + "`"


def manifest(records: Sequence[Mapping[str, Any]], meta: Mapping[str, Any]) -> str:
    """The sample as Markdown, for docs/reviews."""
    families = meta["families"]
    head = [
        f"# {meta['title']}",
        "",
        f"Drawn {meta['date']} by `engine/tools/review_packet.py` with the label "
        f"`{meta['label']}` (seed `{meta['seed']}`), solved at commit "
        f"`{meta['commit']}`. Seats in proportion to corpus size: "
        + ", ".join(f"{f['seats']} of {f['size']} in `{f['corpus']}`" for f in families)
        + ". Rubric (docs/07 §3): correct · clear · appropriate method · not too long; "
        "1 = wrong or useless … 5 = as good as a teacher's. Target: mean ≥ 4.",
        "",
        "| # | Key | Category | Problem | Status | Steps | Check |",
        "|---:|---|---|---|---|---:|---|",
    ]
    rows = [
        f"| {r['n']} | `{r['key']}` | {r['category']} | {_cell(r['input'])} | "
        f"{r['status'].replace('_', ' ')} | {r['step_count']} | {r['check']['status']} |"
        for r in records
    ]
    tail = [
        "",
        "To make the same packet again (same label, same corpora, same commit): "
        f"`PYTHONPATH=src python tools/review_packet.py --phase {meta['phase']} "
        "--out build/review-packet` "
        "from `engine/`. The page shows each solution's answer, the corpus "
        "reference, the answer check and the step tree as `incal.report` does.",
        "",
        "## Results",
        "",
        "Not rated yet.",
        "",
    ]
    return "\n".join([*head, *rows, *tail])


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0] if __doc__ else None)
    parser.add_argument("--out", type=Path, required=True, help="folder for the page")
    parser.add_argument("--manifest", type=Path, help="Markdown file for the sample")
    parser.add_argument("--text", type=Path, help="folder for the solutions as plain text")
    parser.add_argument("--phase", type=int, choices=sorted(PHASES), default=3)
    parser.add_argument("--label", help="default: incal phase N exit review")
    parser.add_argument("--size", type=int, default=DEFAULT_SIZE)
    parser.add_argument("--title", help="default: Phase N exit review: SIZE solutions")
    args = parser.parse_args(argv)
    args.label = args.label or f"incal phase {args.phase} exit review"
    args.title = args.title or f"Phase {args.phase} exit review: {args.size} solutions"

    corpora = [ENGINE / f"tests/corpora/{name}_v1.toml" for name in PHASES[args.phase]]
    sample = draw(corpora, args.size, args.label)
    entries = run_corpus([d.problem for d in sample], complete=True)
    records = [
        record(n, drawn, entry["solution"])
        for n, (drawn, entry) in enumerate(zip(sample, entries, strict=True), start=1)
    ]
    sizes = [len(load_corpus(path).problems) for path in corpora]
    families = [
        {
            "family": load_corpus(path).problems[0].family,
            "corpus": path.stem,
            "size": size,
            "seats": count,
        }
        for path, size, count in zip(corpora, sizes, seats(sizes, args.size), strict=True)
    ]
    meta = {
        "title": args.title,
        "label": args.label,
        "phase": args.phase,
        "seed": str(seed_of(args.label)),  # a 64-bit integer: text, for JavaScript
        "commit": _commit(),
        "engine": entries[0]["solution"]["engine_version"] if entries else "",
        "date": date.today().isoformat(),
        "families": families,
        "size": len(records),
    }
    write_page(args.out, records, meta)
    if args.manifest is not None:
        args.manifest.parent.mkdir(parents=True, exist_ok=True)
        args.manifest.write_text(manifest(records, meta), encoding="utf-8")
    if args.text is not None:
        args.text.mkdir(parents=True, exist_ok=True)
        for r in records:
            (args.text / f"{r['n']:02d}.txt").write_text(as_text(r), encoding="utf-8")
    statuses: dict[str, int] = {}
    for r in records:
        statuses[r["status"]] = statuses.get(r["status"], 0) + 1
    print(
        f"{len(records)} problems: "
        + ", ".join(f"{f['seats']} {f['corpus']}" for f in families)
        + "; "
        + ", ".join(f"{n} {s}" for s, n in sorted(statuses.items()))
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
