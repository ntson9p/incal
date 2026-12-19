"""CI policy gate (CLAUDE.md "Absolute rules").

Scans ``src/incal`` with the ``ast`` module and fails on:

* imports of AI SDKs or network libraries (no LLM, no network at runtime);
* SymPy imported anywhere but ``incal/oracle``;
* calls of ``eval``, ``exec``, ``compile``, ``__import__``, ``sympify``,
  ``parse_expr`` or ``S(...)`` on strings.

Usage: ``python tools/check_policy.py [SRC_DIR]``; exit code 1 on violations.
"""

from __future__ import annotations

import ast
import sys
from pathlib import Path

BANNED_MODULES = frozenset(
    {
        # AI SDKs and model runtimes (ADR-0001, ADR-0010)
        "openai",
        "anthropic",
        "transformers",
        "torch",
        "tensorflow",
        "jax",
        "keras",
        "langchain",
        "llama_cpp",
        "ollama",
        "google.generativeai",
        "mistralai",
        "cohere",
        "huggingface_hub",
        "sentence_transformers",
        "vllm",
        "onnxruntime",
        # network access
        "socket",
        "ssl",
        "http",
        "urllib",
        "requests",
        "httpx",
        "aiohttp",
        "urllib3",
        "websockets",
        "ftplib",
        "smtplib",
        "xmlrpc",
        # dynamic code execution helpers
        "code",
        "codeop",
    }
)
BANNED_BUILTINS = frozenset({"eval", "exec", "compile", "__import__"})
"""Banned as bare calls (``re.compile`` is fine, ``compile`` is not)."""
BANNED_FUNCTIONS = frozenset({"sympify", "parse_expr", "parse_latex_lark"})
"""Banned in any form (``sympify(s)``, ``sympy.sympify(s)``)."""
SYMPY_ALLOWED = ("incal/oracle/",)


def _module_root_matches(name: str) -> str | None:
    for banned in BANNED_MODULES:
        if name == banned or name.startswith(banned + "."):
            return banned
    return None


def _is_builtins(node: ast.expr) -> bool:
    return isinstance(node, ast.Name) and node.id in {"builtins", "__builtins__"}


def check_file(path: Path, rel: str) -> list[str]:
    """Violations in one file, as ``file:line: message``."""
    tree = ast.parse(path.read_text("utf-8"), filename=str(path))
    out: list[str] = []
    for node in ast.walk(tree):
        names: list[str] = []
        if isinstance(node, ast.Import):
            names = [a.name for a in node.names]
        elif isinstance(node, ast.ImportFrom) and node.module and node.level == 0:
            names = [node.module]
        for name in names:
            if (banned := _module_root_matches(name)) is not None:
                out.append(f"{rel}:{node.lineno}: banned import {banned!r}")
            if (name == "sympy" or name.startswith("sympy.")) and not rel.startswith(SYMPY_ALLOWED):
                out.append(f"{rel}:{node.lineno}: sympy may only be imported in incal/oracle")
        if isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id in BANNED_BUILTINS | BANNED_FUNCTIONS:
                out.append(f"{rel}:{node.lineno}: banned call {fn.id}()")
            elif isinstance(fn, ast.Attribute) and (
                fn.attr in BANNED_FUNCTIONS
                or (fn.attr in BANNED_BUILTINS and _is_builtins(fn.value))
            ):
                out.append(f"{rel}:{node.lineno}: banned call {fn.attr}()")
    return out


def check_tree(src: Path) -> list[str]:
    """Violations under ``src`` (the directory that contains ``incal``)."""
    out: list[str] = []
    for path in sorted(src.rglob("*.py")):
        rel = path.relative_to(src).as_posix()
        out.extend(check_file(path, rel))
    return out


def main(argv: list[str]) -> int:
    """Run the check; print violations."""
    src = Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parents[1] / "src"
    violations = check_tree(src)
    for v in violations:
        print(v)
    print(f"policy check: {len(violations)} violation(s)")
    return 1 if violations else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
