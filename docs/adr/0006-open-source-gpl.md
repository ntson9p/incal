# ADR-0006: Open source; GPL components allowed; Giac as second oracle

**Status:** Accepted (product owner, 2026-12-19). Project license: **Proposed**.

## Context
Several strong CAS engines are copyleft: Giac (GPL-3.0-or-later), Maxima
(GPL-2.0-or-later), Symja (LGPL/GPL modules). The product owner chose to
publish `incal` as open source and accepts GPL components.

## Decision
- Use Giac as a **second, independent oracle** (cross-checking, and answers
  when SymPy fails or times out), run as a separate service.
- FriCAS (BSD) as an optional heavy integration oracle in CI/offline jobs.
- Symja (Java) is a candidate Rubi step provider (Phase-2 spike).
- Permissive components (SymPy, mpmath, Rubi rules, MathLive, KaTeX) remain
  compatible with any GPL-family license.

## Open question: license of `incal` itself
- **AGPL-3.0-or-later** (recommended): anyone running a modified copy as a
  web service must publish their changes; compatible with Giac's GPL-3.0+.
- **GPL-3.0-or-later**: copyleft only when distributing binaries; a SaaS fork
  could keep changes private.
- **Permissive (Apache-2.0/MIT) engine + copyleft services kept separate**:
  maximal adoption; competitors may build closed products on it.

## Consequences
- + More oracles → better verification and coverage.
- − Copyleft obligations (license notices, source availability); copyleft
  pieces kept as separate services so they stay replaceable.
