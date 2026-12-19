"""The Rubi integration test suite (MIT; docs/13 §6): reading its files,
and turning one entry into an incal problem.

A file of the suite (``MathematicaSyntaxTestSuite``) holds entries
``{integrand, x, steps, optimal}`` between ``(* comments *)``: ``steps`` is
the number of Rubi rule applications and ``optimal`` the optimal
antiderivative (the reference for answer form, docs/13 §1).

An entry becomes a problem by renaming the symbols our LaTeX would read
differently (``e`` is Euler's number, ``i`` the imaginary unit, ``d`` the
start of a differential, ``f g h F G`` function names before a bracket)
to unused letters, the same in the integrand and in the optimal answer.
"""

from __future__ import annotations

import hashlib
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path

from incal.bench.mathematica import MathematicaError, names, read, to_ir
from incal.ir.nodes import Expr, Sym

__all__ = [
    "Entry",
    "Prepared",
    "SuiteError",
    "entries",
    "entry_key",
    "prepare",
    "read_file",
    "strip_comments",
]

RISKY = frozenset({"d", "e", "f", "g", "h", "i", "j", "D", "E", "F", "G", "I", "O"})
"""Symbol names our LaTeX reads as something else (or that look alike)."""
SAFE = tuple("abcklmnpqrstuvwyzABCKLMNPQRSTUVWYZ")
"""Replacement names, in order of preference."""


class SuiteError(ValueError):
    """An entry that cannot become a problem, and why."""


@dataclass(frozen=True)
class Entry:
    """One test-suite entry, as written."""

    path: str
    """The file, relative to the suite's root."""
    index: int
    """1-based position among the file's entries."""
    line: int
    integrand: str
    var: str
    steps: int
    optimal: str


def strip_comments(text: str) -> str:
    """``text`` with ``(* … *)`` comments (which nest) replaced by spaces;
    newlines are kept so that line numbers stay right."""
    out: list[str] = []
    depth = 0
    i = 0
    n = len(text)
    while i < n:
        two = text[i : i + 2]
        if two == "(*":
            depth += 1
            out.append("  ")
            i += 2
        elif two == "*)" and depth:
            depth -= 1
            out.append("  ")
            i += 2
        else:
            ch = text[i]
            out.append(ch if depth == 0 or ch == "\n" else " ")
            i += 1
    return "".join(out)


def _top_level(text: str) -> Iterator[tuple[int, str]]:
    """The top-level ``{…}`` groups of ``text`` with their start offsets."""
    depth = 0
    start = 0
    for k, ch in enumerate(text):
        if ch == "{":
            if depth == 0:
                start = k
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                yield start, text[start + 1 : k]
            if depth < 0:
                raise SuiteError(f"unbalanced braces at offset {k}")


def _split(text: str) -> list[str]:
    """Split at commas outside brackets."""
    parts: list[str] = []
    depth = 0
    last = 0
    for k, ch in enumerate(text):
        if ch in "[({":
            depth += 1
        elif ch in "])}":
            depth -= 1
        elif ch == "," and depth == 0:
            parts.append(text[last:k].strip())
            last = k + 1
    parts.append(text[last:].strip())
    return parts


def entries(text: str, path: str) -> list[Entry]:
    """The entries of one test-suite file (malformed ones are skipped)."""
    clean = strip_comments(text)
    out: list[Entry] = []
    for start, body in _top_level(clean):
        parts = _split(body)
        if len(parts) < 4 or not parts[2].isdigit():
            continue
        line = clean.count("\n", 0, start) + 1
        out.append(
            Entry(
                path=path,
                index=len(out) + 1,
                line=line,
                integrand=" ".join(parts[0].split()),
                var=parts[1],
                steps=int(parts[2]),
                optimal=" ".join(parts[3].split()),
            )
        )
    return out


def read_file(root: Path, path: Path) -> list[Entry]:
    """The entries of ``path`` (a file under ``root``)."""
    return entries(path.read_text("utf-8"), path.relative_to(root).as_posix())


def entry_key(e: Entry) -> str:
    """A stable sort key for sampling: a hash of the file and integrand."""
    return hashlib.sha256(f"{e.path}\n{e.integrand}".encode()).hexdigest()


@dataclass(frozen=True)
class Prepared:
    """An entry as an incal problem."""

    entry: Entry
    var: Sym
    integrand: Expr
    rename: tuple[tuple[str, str], ...]
    """``(suite name, incal name)`` for every renamed symbol."""
    optimal: Expr | None
    """``None`` when the optimal answer has no IR form."""
    optimal_note: str = ""
    """Why the optimal answer has no IR form."""


def renaming(used: set[str], var: str) -> dict[str, str]:
    """New names for the risky symbols among ``used`` (and for names that
    are not single letters)."""
    taken = set(used)
    out: dict[str, str] = {}
    for name in sorted(used):
        if name in RISKY or len(name) != 1 or not name.isalpha():
            new = next((s for s in SAFE if s not in taken and s != var), None)
            if new is None:
                raise SuiteError("no letter left to rename a symbol to")
            taken.add(new)
            out[name] = new
    return out


def prepare(e: Entry) -> Prepared:
    """Read an entry (raises :class:`SuiteError` when its integrand has no
    IR form)."""
    try:
        integrand = read(e.integrand)
        var_node = read(e.var)
    except MathematicaError as err:
        raise SuiteError(f"integrand: {err}") from err
    var_names = names(var_node)
    if len(var_names) != 1:
        raise SuiteError(f"the variable {e.var!r} is not a symbol")
    (var,) = var_names
    used = names(integrand) | {var}
    try:
        optimal_node = read(e.optimal)
        used |= names(optimal_node)
    except MathematicaError as err:
        optimal_node = None
        optimal_error = str(err)
    rename = renaming(used, var)
    symbols = {n: Sym(rename.get(n, n)) for n in sorted(used)}
    try:
        f = to_ir(integrand, symbols)
    except MathematicaError as err:
        raise SuiteError(f"integrand: {err}") from err
    optimal: Expr | None = None
    note = ""
    if optimal_node is None:
        note = optimal_error
    else:
        try:
            optimal = to_ir(optimal_node, symbols)
        except MathematicaError as err:
            note = str(err)
    return Prepared(
        entry=e,
        var=symbols[var],
        integrand=f,
        rename=tuple(sorted(rename.items())),
        optimal=optimal,
        optimal_note=note,
    )
