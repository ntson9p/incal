# ADR-0013: Phase 0 dependency set

**Status:** Accepted (2026-12-19)

## Context
CLAUDE.md requires an ADR for every new dependency. Phase 0 needs a CAS for
the oracle, high-precision arithmetic for the verifier, localized messages,
math rendering in the HTML report and the usual development tools. Every
runtime dependency must be compatible with AGPL-3.0-or-later
([ADR-0006](0006-open-source-gpl.md)) and must not use the network or any AI
model at runtime ([ADR-0001](0001-deterministic-rule-based-core.md)).

## Decision

Runtime (the `incal` package):

| Dependency | Version | License | Why |
|---|---|---|---|
| SymPy | `>=1.14,<1.16` | BSD-3 | oracle ([ADR-0003](0003-python-sympy-core.md)); imported only in `incal.oracle` |
| mpmath | `>=1.3,<1.5` | BSD-3 | 50-digit evaluation in `incal.verify`, independent of SymPy |
| Python standard library | 3.13 | PSF | `tomllib` for corpus files, `json`, `hashlib`, `importlib.resources` |

Not added, built in-house instead:

- **Fluent messages:** a strict FTL subset loader (`incal.present.messages`,
  about 200 lines) instead of `fluent.runtime` (+ Babel, pytz). The subset
  (messages, attributes, `{ $var }`, string literals) covers Phase 0–1; files
  stay valid Fluent so standard translation tools work. Selectors (plurals)
  are rejected at load time; when a locale needs them we either extend the
  loader or adopt `fluent.runtime` with a new ADR.
- **YAML corpora:** corpora are TOML (`tomllib`, standard library) instead of
  YAML (PyYAML). docs/09 examples that say `.yaml` mean the corpus format.

Vendored (shipped as files, not installed):

- **KaTeX** (MIT), in `incal/report/vendor/katex` with fonts inlined, so the
  HTML report works offline. Upgrades are a reviewed file change.

Development only (`[dev]` extra, never imported by `incal`): pytest,
pytest-cov, hypothesis, ruff, mypy.

## SymPy version
ADR-0003 asks for SymPy ≥ 1.15 because of `manualintegrate` (Phase 2). In
Phase 0 only differentiation and `simplify` are used, which 1.14 handles,
and 1.15 had no final release when Phase 0 started. The floor is raised to
1.15 in Phase 2, when the integral adapter arrives; CI runs with the newest
allowed release.

## Consequences
- + Two runtime dependencies, both pure Python and permissively licensed;
  install is fast and offline-capable from a wheel cache.
- + The message loader and the report have no third-party code paths at
  runtime besides KaTeX in the browser.
- − We maintain a small FTL parser. Its tests and the message-coverage test
  (every rule's message key exists, every parameter is supplied) keep it
  honest.
