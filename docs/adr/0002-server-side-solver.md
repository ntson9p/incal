# ADR-0002: Server-side solver behind an API

**Status:** Accepted (product owner, 2026-12-19); front end deferred by
[ADR-0009](0009-backend-only-scope.md)

## Context
Options were: server API + web; server now with a browser/offline mode later;
fully on-device.

## Decision
The solver runs on servers behind a versioned JSON API. Any future client
(web, mobile, third-party) uses that API. The math engine stays a pure Python
library so an offline mode (Pyodide/desktop) remains possible later without a
rewrite.

## Consequences
- + One code base, heavy CAS allowed, instant updates.
- + Caching by canonical problem hash amortizes cost across users.
- − Needs internet; server cost grows with traffic; hard problems need
  sandboxing and timeouts.

## Alternatives
- In-browser via Pyodide (15–30 MB download, slow first load, rule base exposed).
- Native on-device CAS (forces a different language; much smaller ecosystem).
