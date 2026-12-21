r"""Fuzz the public input path: parse and solve odd LaTeX (v1.0 hardening).

A development tool, not engine code. It feeds :func:`incal.parse.parse_latex`
and :func:`incal.pipeline.solve` inputs a user could send:

* **token soup**: random runs of LaTeX fragments (commands, brackets,
  operators, numbers, the problem prefixes of docs/04);
* **mutations** of corpus problems: a span deleted or doubled, a fragment
  inserted, two characters swapped, a number made huge;
* **stress shapes**: nesting near the parser's depth limit, long sums near
  the length limit, huge integers and exponents, power towers.

The contract checked: ``parse_latex`` returns or raises
:class:`~incal.parse.ParseError`, nothing else; ``solve`` returns a Solution
document whose status is one of the schema's statuses, and does so within
``--timeout`` seconds and the memory limit. A document that says the solver
ran out of recursion depth or memory (``error_key`` in
:data:`incal.pipeline.RESOURCE_ERRORS`) keeps the contract but is reported
too: it marks a solver that should be fixed. Each solve runs in a worker
process (killed and replaced on a timeout), so a hang or a crash is recorded
instead of stopping the run. Findings are grouped by exception and the
innermost ``incal`` frame, each with its shortest input.

The inputs come from :class:`random.Random` seeded with the first 8 bytes of
SHA-256 of ``--label``, so a run can be repeated exactly.

Usage (from ``engine/``)::

    PYTHONPATH=src python tools/fuzz_input.py --cases 3000 --solve 600
"""

from __future__ import annotations

import argparse
import hashlib
import json
import multiprocessing as mp
import random
import sys
import time
import traceback
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from multiprocessing.connection import Connection
from pathlib import Path
from typing import Any, Final, get_args

from incal.corpus import load_corpus
from incal.parse import MAX_DEPTH, MAX_DIGITS, MAX_LENGTH, ParseError, parse_latex
from incal.pipeline import RESOURCE_ERRORS
from incal.present.schema import SolutionStatus

ENGINE: Final = Path(__file__).resolve().parent.parent
CORPORA: Final = tuple(
    ENGINE / "tests/corpora" / name
    for name in ("derivatives_v1.toml", "integrals_v1.toml", "limits_v1.toml")
)
STATUSES: Final = frozenset(get_args(SolutionStatus))
DEFAULT_LABEL: Final = "incal input fuzz"

FRAGMENTS: Final[tuple[str, ...]] = (
    # atoms
    "x",
    "y",
    "t",
    "n",
    "a",
    "b",
    "k",
    "0",
    "1",
    "2",
    "3",
    "10",
    "-1",
    "0.5",
    ".5",
    "1.",
    r"\pi",
    "e",
    r"\infty",
    "i",
    r"\alpha",
    r"\theta",
    "f(x)",
    "y'",
    "f'(x)",
    # operators and relations
    "+",
    "-",
    r"\cdot",
    r"\times",
    "/",
    "^",
    "_",
    "!",
    "=",
    ",",
    "|",
    r"\pm",
    "<",
    ">",
    r"\le",
    r"\ge",
    r"\neq",
    r"\to",
    r"\cdots",
    r"\ldots",
    "'",
    # brackets and groups
    "(",
    ")",
    "[",
    "]",
    "{",
    "}",
    r"\{",
    r"\}",
    r"\left(",
    r"\right)",
    r"\left|",
    r"\right|",
    r"\left.",
    r"\right|_{x=1}",
    r"\left[",
    r"\right]",
    r"\right.",
    # constructions
    r"\frac{",
    r"\dfrac{",
    r"\tfrac{",
    "}{",
    r"\sqrt{",
    r"\sqrt[3]{",
    r"\sqrt[n]{",
    r"\binom{n}{k}",
    r"\operatorname{",
    r"\mathrm{",
    r"\text{foo}",
    r"\mathbb{R}",
    r"\vec{v}",
    r"\overline{x}",
    r"\begin{matrix}",
    r"\end{matrix}",
    "&",
    r"\\",
    # functions
    r"\sin",
    r"\cos",
    r"\tan",
    r"\sec",
    r"\csc",
    r"\cot",
    r"\arcsin",
    r"\arccos",
    r"\arctan",
    r"\sinh",
    r"\cosh",
    r"\tanh",
    r"\ln",
    r"\log",
    r"\log_{2}",
    r"\log_",
    r"\exp",
    r"\operatorname{arsinh}",
    r"\sin^{-1}",
    r"\sin^2",
    r"\lfloor",
    r"\rfloor",
    r"\max",
    r"\min",
    r"\gcd",
    r"\det",
    # problem prefixes (docs/04 §4)
    r"\int",
    r"\int_{0}^{1}",
    r"\int_{-\infty}^{\infty}",
    r"\int_{a}^{b}",
    "dx",
    r"\,dx",
    "dt",
    r"\mathrm{d}x",
    r"\iint",
    r"\oint",
    r"\lim_{x\to 0}",
    r"\lim_{x\to\infty}",
    r"\lim_{x\to 0^{+}}",
    r"\lim_{x\to -\infty}",
    r"\lim_{n\to\infty}",
    r"\lim",
    r"\frac{d}{dx}",
    r"\frac{d^2}{dx^2}",
    r"\frac{d^{3}}{dx^{3}}",
    r"\frac{\partial}{\partial x}",
    r"\frac{dy}{dx},\ ",
    r"\sum_{k=1}^{n}",
    r"\prod_{k=1}^{n}",
    # spacing, odd characters, stray syntax
    " ",
    r"\,",
    r"\;",
    r"\!",
    r"\quad",
    "~",
    r"\displaystyle",
    r"\%",
    "%",
    "#",
    "$",
    "\\",
    "\t",
    "\n",
    "\u00b2",
    "\u221a",
    "\u03c0",
    "\u2212",
    "\u00d7",
    "\x00",
    "99999999999999999999",
    "1e5",
    "0^0",
    "0/0",
    "1/0",
)


def seed_of(label: str) -> int:
    """The generator seed: the first 8 bytes of SHA-256 of ``label``."""
    return int.from_bytes(hashlib.sha256(label.encode()).digest()[:8], "big")


# --------------------------------------------------------------------------- #
# Inputs


def soup(rng: random.Random) -> str:
    """A random run of fragments."""
    return "".join(rng.choice(FRAGMENTS) for _ in range(rng.randint(1, 24)))


def mutate(rng: random.Random, text: str) -> str:
    """One to three random edits of ``text``."""
    for _ in range(rng.randint(1, 3)):
        if not text:
            return rng.choice(FRAGMENTS)
        i = rng.randrange(len(text))
        j = min(len(text), i + rng.randint(1, 6))
        kind = rng.randrange(6)
        if kind == 0:
            text = text[:i] + text[j:]
        elif kind == 1:
            text = text[:j] + text[i:j] + text[j:]
        elif kind == 2:
            text = text[:i] + rng.choice(FRAGMENTS) + text[i:]
        elif kind == 3 and len(text) > 1:
            k = rng.randrange(len(text))
            chars = list(text)
            chars[i], chars[k] = chars[k], chars[i]
            text = "".join(chars)
        elif kind == 4:
            digits = [p for p, c in enumerate(text) if c.isdigit()]
            if digits:
                p = rng.choice(digits)
                size = rng.choice((20, MAX_DIGITS, MAX_DIGITS + 1, 3000))
                text = text[:p] + "9" * size + text[p + 1 :]
        else:
            text = rng.choice((r"\frac{", r"\sqrt{", "(")) + text + rng.choice(("}{x}", "}", ")"))
    return text


def _nth_derivative(k: int) -> str:
    return rf"\frac{{d^{{{k}}}}}{{dx^{{{k}}}}}\sin x"


def stress(rng: random.Random) -> str:
    """Inputs at the edges of the limits."""
    depth = rng.choice((10, 50, MAX_DEPTH - 1, MAX_DEPTH, MAX_DEPTH + 1, 2 * MAX_DEPTH))
    shapes: tuple[Callable[[], str], ...] = (
        lambda: r"\frac{d}{dx}" + r"\sin(" * depth + "x" + ")" * depth,
        lambda: r"\int " + r"\sqrt{" * depth + "x" + "}" * depth + r"\,dx",
        lambda: r"\lim_{x\to 0}" + "(" * depth + "x" + ")" * depth,
        lambda: "x^{" * depth + "2" + "}" * depth,
        lambda: r"\frac{d}{dx}" + r"\frac{1}{" * depth + "x" + "}" * depth,
        lambda: r"\frac{d}{dx}\left(" + "+".join(["x"] * ((MAX_LENGTH - 30) // 2)) + r"\right)",
        lambda: r"\int " + "+".join(f"x^{{{k}}}" for k in range(1, 400)) + r"\,dx",
        lambda: "9" * (MAX_LENGTH - 10),
        lambda: r"\frac{d}{dx}x^{" + "9" * rng.choice((30, MAX_DIGITS, 3000)) + "}",
        lambda: r"\int x^{" + "9" * rng.choice((30, MAX_DIGITS)) + r"}\,dx",
        lambda: r"\int \frac{x}{x^2+" + "9" * rng.choice((16, MAX_DIGITS)) + r"x+5}\,dx",
        lambda: r"\int \frac{e^x}{e^{" + "9" * rng.choice((3, MAX_DIGITS)) + r"x}+2e^x+2}\,dx",
        lambda: _nth_derivative(rng.choice((10, 11, 99))),
        lambda: r"\lim_{x\to\infty}\left(1+\frac{1}{x}\right)^{" + "9" * 50 + "x}",
        lambda: r"\frac{d}{dx}" + "x^{x^{x^{x^{x^{x^{x^{x}}}}}}}",
        lambda: "2^{2^{2^{2^{2^{2^{2}}}}}}",
        lambda: r"\frac{d^{" + str(rng.choice((50, 500, 5000))) + r"}}{dx^{" + "5000}}" + r"\sin x",
        lambda: r"\int_{0}^{" + "9" * MAX_DIGITS + r"}e^{-x}\,dx",
        lambda: r"\lim_{x\to 0}\frac{\sin(" + "9" * 100 + r"x)}{x}",
        lambda: "x" * MAX_LENGTH + "x",
        lambda: "{" * depth + "}" * depth,
    )
    return rng.choice(shapes)()


def inputs(label: str, count: int) -> list[str]:
    """``count`` inputs: a third each of soup, mutations and stress shapes
    (stress capped at one in ten), deduplicated, in a fixed order."""
    rng = random.Random(seed_of(label))
    corpus = sorted(
        {p.latex for path in CORPORA for p in load_corpus(path).problems},
    )
    out: list[str] = []
    seen: set[str] = set()
    while len(out) < count:
        roll = rng.random()
        if roll < 0.45:
            text = soup(rng)
        elif roll < 0.9:
            text = mutate(rng, rng.choice(corpus))
        else:
            text = stress(rng)
        if text not in seen:
            seen.add(text)
            out.append(text)
    return out


# --------------------------------------------------------------------------- #
# Checks


@dataclass
class Finding:
    """One group of failures: same kind, exception and innermost frame."""

    kind: str
    where: str
    message: str
    inputs: list[str] = field(default_factory=list)

    @property
    def shortest(self) -> str:
        return min(self.inputs, key=lambda s: (len(s), s))


def _where(exc: BaseException) -> str:
    frames = [f for f in traceback.extract_tb(exc.__traceback__) if "/incal/" in f.filename]
    if not frames:
        return "?"
    f = frames[-1]
    return f"{Path(f.filename).name}:{f.lineno} {f.name}"


def check_parse(text: str) -> tuple[str, str, str] | None:
    """``None`` if the parser keeps its contract, else (kind, where, message)."""
    try:
        parse_latex(text)
    except ParseError:
        return None
    except Exception as exc:  # the contract allows only ParseError
        return ("parse-exception", f"{type(exc).__name__} at {_where(exc)}", str(exc)[:200])
    return None


def _solve_worker(conn: Connection, memory_mb: int, use_oracle: bool) -> None:
    try:
        import resource  # noqa: PLC0415

        limit = memory_mb * 1024 * 1024
        resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
    except (ImportError, ValueError, OSError):  # pragma: no cover - platform
        pass
    from incal.pipeline import solve  # noqa: PLC0415

    while True:
        try:
            text = conn.recv()
        except EOFError:
            return
        t0 = time.perf_counter()
        try:
            doc = solve(text, use_oracle=use_oracle)
            status = doc.get("status")
            key = doc.get("error_key", "")
            reply: tuple[Any, ...] = ("ok", status, time.perf_counter() - t0, key)
        except MemoryError:
            reply = ("error", "MemoryError", "", "")
        except Exception as exc:
            reply = ("error", type(exc).__name__, _where(exc), str(exc)[:200])
        conn.send(reply)


class Solver:
    """A worker process for ``solve``, replaced after a timeout or a crash."""

    def __init__(self, timeout: float, memory_mb: int, use_oracle: bool) -> None:
        self.timeout = timeout
        self.memory_mb = memory_mb
        self.use_oracle = use_oracle
        self._start()

    def _start(self) -> None:
        parent, child = mp.Pipe()
        self.conn = parent
        self.proc = mp.Process(
            target=_solve_worker, args=(child, self.memory_mb, self.use_oracle), daemon=True
        )
        self.proc.start()

    def _restart(self) -> None:
        self.proc.kill()
        self.proc.join()
        self._start()

    def check(self, text: str) -> tuple[str, str, str] | None:
        """``None`` if ``solve`` keeps its contract, else (kind, where, message)."""
        self.conn.send(text)
        if not self.conn.poll(self.timeout):
            self._restart()
            return ("solve-timeout", f"over {self.timeout:.0f} s", "")
        try:
            reply = self.conn.recv()
        except EOFError:
            self._restart()
            return ("solve-crash", "the worker died", "")
        if reply[0] == "error":
            if reply[1] == "MemoryError":
                self._restart()
            return ("solve-exception", f"{reply[1]} at {reply[2]}", reply[3])
        if reply[1] not in STATUSES:
            return ("solve-status", f"status {reply[1]!r}", "")
        if reply[3] in RESOURCE_ERRORS:
            return ("solve-resource", reply[3], "")
        return None

    def close(self) -> None:
        self.proc.kill()
        self.proc.join()


def run(
    texts: Sequence[str], solve_count: int, timeout: float, memory_mb: int, use_oracle: bool
) -> list[Finding]:
    """Parse every input and solve the first ``solve_count``."""
    groups: dict[tuple[str, str], Finding] = {}

    def note(text: str, found: tuple[str, str, str] | None) -> None:
        if found is not None:
            kind, where, message = found
            group = groups.setdefault((kind, where), Finding(kind, where, message))
            group.inputs.append(text)

    for text in texts:
        note(text, check_parse(text))
    solver = Solver(timeout, memory_mb, use_oracle)
    try:
        for i, text in enumerate(texts[:solve_count], start=1):
            note(text, solver.check(text))
            if i % 100 == 0:
                print(f"  solved {i} of {solve_count}", file=sys.stderr, flush=True)
    finally:
        solver.close()
    return sorted(groups.values(), key=lambda g: (g.kind, g.where))


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0] if __doc__ else None)
    parser.add_argument("--label", default=DEFAULT_LABEL)
    parser.add_argument("--cases", type=int, default=3000, help="inputs to parse")
    parser.add_argument("--solve", type=int, default=600, help="of those, inputs to solve")
    parser.add_argument("--timeout", type=float, default=30.0, help="seconds per solve")
    parser.add_argument("--memory-mb", type=int, default=2048)
    parser.add_argument("--oracle", action="store_true", help="let solve consult the oracles")
    parser.add_argument("--json", type=Path, help="write the findings as JSON")
    args = parser.parse_args(argv)

    texts = inputs(args.label, args.cases)
    findings = run(texts, args.solve, args.timeout, args.memory_mb, args.oracle)
    for f in findings:
        print(f"{f.kind}: {f.where} ({len(f.inputs)}x) {f.message}")
        print(f"    shortest input: {f.shortest!r}")
    print(
        f"{len(texts)} inputs parsed, {min(args.solve, len(texts))} solved: "
        f"{len(findings)} finding group(s)"
    )
    if args.json is not None:
        payload = [
            {"kind": f.kind, "where": f.where, "message": f.message, "inputs": f.inputs}
            for f in findings
        ]
        args.json.write_text(json.dumps(payload, indent=1, ensure_ascii=False) + "\n", "utf-8")
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main())
