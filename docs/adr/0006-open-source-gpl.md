# ADR-0006: Open source under AGPL-3.0-or-later; GPL components allowed

**Status:** Accepted (product owner, 2026-12-19)

## Context
Several strong CAS engines are copyleft: Giac (GPL-3.0-or-later), Maxima
(GPL-2.0-or-later), Symja (LGPL/GPL modules). The product owner chose to
publish `incal` as open source and accepts GPL components. Because `incal`
runs as a network service, plain GPL would let anyone run a modified copy as a
website without sharing their changes.

## Decision
- `incal` is licensed **AGPL-3.0-or-later** ([LICENSE](../../LICENSE)). Anyone
  who offers a modified version over a network must offer its source.
- Use **Giac** as a second, independent oracle (cross-checking, and answers
  when SymPy fails or times out), run as a separate process/service.
- **FriCAS** (BSD) as an optional heavy integration oracle in CI/offline jobs.
- **Symja** (Java) is a candidate Rubi step provider (Phase-2 spike).
- Permissive dependencies (SymPy, mpmath, Rubi rules; KaTeX for the HTML
  report) are compatible with AGPL-3.0.

## Consequences
- + Protects the project from closed SaaS forks; compatible with Giac
  (GPLv3 §13 allows combination with AGPLv3).
- + More oracles → better verification and coverage.
- − Some companies avoid AGPL code, which may reduce corporate contributions
  and embedding.
- − Obligations: keep license notices; the running service must link to its
  source (a `/v1/source` endpoint or a link in API responses' metadata).

## Alternatives
- GPL-3.0-or-later (SaaS loophole).
- Permissive engine with copyleft services kept separate (maximal adoption,
  but competitors can close their forks).
