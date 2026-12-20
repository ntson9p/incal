# 02 · System architecture

## 1. The central idea: two engines and a verifier

Every successful commercial solver that has published details (Wolfram|Alpha,
Photomath, Maple's `ShowSolution`) works the same way, and so does this design
([research](research/03-step-generation-methods.md)):

- An **answer engine** (a full computer-algebra system, "the oracle") computes
  *what* the answer is, using whatever algorithm is strongest (Risch
  integration, Gruntz limits, …). These algorithms are not human-readable.
- A **step engine** computes *how a human would get there*, using rules and
  strategies written for teaching (substitution, parts, L'Hôpital, …).
- A **verifier** checks every step and the final answer numerically and
  against the oracle. Nothing reaches the user as "verified" unless it passes.

```mermaid
flowchart LR
    A[LaTeX + optional task] --> P[Parse & interpret]
    P -->|Problem IR + assumptions| C[Classify / route]
    C --> S[Step engine<br/>rules + strategies]
    C --> O["Answer engines (portfolio)<br/>SymPy · FriCAS · Giac · Maxima · PARI/GP"]
    S -->|step tree| V[Verifier]
    O -->|reference answer| V
    V -->|verified step tree| R[Presenter<br/>LaTeX · i18n text · highlights]
    R --> J[Solution JSON]
```

Why this split is the right one:

1. **Coverage and pedagogy are different problems.** The oracle gives breadth
   on day one; the step engine is grown problem family by problem family.
2. **Graceful degradation.** If the step engine fails, the user still gets a
   verified answer plus the steps that did work (requirement F8).
3. **Correctness without AI.** Two independent derivations that agree (plus
   numeric checks) is the strongest guarantee available, because exact zero
   testing is undecidable in general (Richardson's theorem).

## 2. Component view

```mermaid
flowchart TB
    subgraph Entry["Entry points (v1: no GUI, ADR-0009)"]
      CLI[CLI<br/>incal solve · incal explain]
      API[/HTTP JSON API v1<br/>FastAPI/]
      LIB[Python library<br/>import incal]
    end

    CQ[(Solution cache<br/>in-process LRU + SQLite)]
    REP[Static HTML report<br/>KaTeX, for step review]

    subgraph Workers["Solver worker processes (sandboxed)"]
      direction TB
      PARSE[incal.parse<br/>LaTeX → AST → IR]
      ROUTE[incal.router<br/>task inference]
      SOLV[incal.solvers.*<br/>derivative · integral · limit · …]
      CORE[incal.core<br/>IR · rules · strategies · search]
      VER[incal.verify]
      PRES[incal.present<br/>LaTeX · i18n · highlight]
      ORA[incal.oracle<br/>adapters]
    end

    subgraph Sidecars["Oracle portfolio (ADR-0012)"]
      SYM["SymPy, mpmath, python-flint<br/>(in process)"]
      GIAC[Giac pool]
      FRI[FriCAS pool]
      MAX["Maxima pool<br/>(+ maxima-share)"]
      PARI["PARI/GP pool<br/>(Phase 7)"]
      RUBI["Rubi rules<br/>(measured; not at runtime, ADR-0016)"]
    end

    LOG[(SQLite<br/>unsolved log · feedback · stats)]

    CLI & API & LIB --> CQ
    CQ -- miss --> Workers
    PARSE --> ROUTE --> SOLV --> CORE
    SOLV --> VER --> PRES
    SOLV --> ORA
    VER --> ORA
    ORA --> SYM & GIAC & FRI & MAX & PARI & RUBI
    Workers --> LOG
    PRES --> REP
```

### 2.1 Packages (one Python library + thin service)

The math engine is a **pure Python library** (`incal`) with no web
dependencies. The CLI and the HTTP service are thin wrappers. This keeps the
engine testable, reusable from notebooks, and portable to Pyodide or a desktop
app later (requirement N9). There is no graphical front end in v1
([ADR-0009](adr/0009-backend-only-scope.md)); the API's output is designed so a
future client needs no engine change.

| Package | Responsibility | Key dependencies |
|---|---|---|
| `incal.ir` | Immutable expression tree with **no automatic evaluation**; paths for highlighting; structural hashing; pattern matching. See [03](03-math-core-ir.md). | none (pure Python) |
| `incal.parse` | LaTeX tokenizer → Pratt parser → raw AST → semantic interpretation → IR + assumption list. See [04](04-latex-input.md). | none |
| `incal.router` | Decide the task (`integrate`, `limit`, `solve`, …) from the IR and the explicit task, and pick the solver plug-in. | `ir` |
| `incal.core` | Rule and strategy framework, search, the step-tree model. See [05](05-step-engine.md). | `ir` |
| `incal.algebra` | The shared "workhorse" rules: simplify, expand, factor, fractions, exponents/logs, trig identities. Used as sub-steps by every solver. | `core` |
| `incal.solvers.<family>` | One plug-in per problem family (derivative, integral, limit, equation, ODE, series, matrix, …). See [06](06-solvers-by-domain.md). | `core`, `algebra`, `oracle` |
| `incal.oracle` | The **engine portfolio** ([13](13-wolfram-alpha-parity.md), [ADR-0012](adr/0012-oracle-portfolio.md)): one adapter per engine (printer, reader grammar, normalization), warm subprocess pools, budgets, stop rule, candidate ranking. | SymPy ≥ 1.15, mpmath; FriCAS, Giac, Maxima, PARI/GP binaries |
| `incal.verify` | Per-step and final-answer verification. See [07](07-verification-and-quality.md). | mpmath, `oracle` |
| `incal.present` | Step tree → solution document: LaTeX with highlight markup, localized text from message keys, collapsible levels, alternate forms, decimal values. | Fluent (i18n) |
| `incal.report` | Static, self-contained HTML rendering of solutions and corpus runs (KaTeX), for reviewing step quality. | KaTeX (bundled) |
| `incal.cli` | `incal solve`, `incal explain`, `incal corpus`, `incal stats`. | — |
| `incal_service` | FastAPI app, request validation, caching, worker pool, limits, logging. | FastAPI, SQLite |

### 2.2 Request lifecycle

```mermaid
sequenceDiagram
    participant U as Client (CLI / HTTP)
    participant A as API
    participant C as Cache
    participant W as Worker
    participant O as Oracle(s)
    U->>A: POST /v1/solve {latex, task?, locale, options}
    A->>A: validate size/depth limits
    A->>W: parse (fast, in API process or worker)
    W-->>A: Problem IR + assumptions + canonical hash
    A->>C: GET solution:{hash}:{engine_version}:{locale}
    alt cache hit
        C-->>A: solution
    else miss
        A->>W: solve(problem) with time/memory budget
        par
            W->>W: step engine search
        and
            W->>O: candidates from the engines for this task (parallel, budgets)
        end
        W->>W: verify candidates, rank them, verify steps against the chosen answer
        W->>W: present (LaTeX, text, highlights)
        W-->>A: solution
        A->>C: SET (TTL)
    end
    A-->>U: 200 Solution JSON
```

Notes:

- **Parsing is cheap and done first** so the cache key is the canonical
  *problem* (`\int x^2 dx` and `\int x^{2}\,\mathrm{d}x` share one entry), not
  the raw string.
- The step engine and the oracle run **concurrently** within the worker's
  budget. If the oracle is slow, the step engine's result can still be shown,
  verified numerically (marked accordingly).
- **Hard problems run asynchronously**: if solving exceeds ~3 s, the API
  returns `202 {job_id}` and the client polls or uses Server-Sent Events.

## 3. Deployment view

```mermaid
flowchart LR
    subgraph C1["v1: one container (or one VM)"]
      API[FastAPI<br/>uvicorn] --> POOL[Worker pool<br/>N sandboxed processes]
      POOL --> G["Engine pools<br/>FriCAS · Giac · Maxima · PARI/GP"]
      API & POOL --> DB[(SQLite file:<br/>cache · unsolved log)]
    end
    U[Clients] --> API
```

Later, only if traffic requires it: several API/worker containers behind a load
balancer, Redis for a shared cache and job queue, PostgreSQL for the logs.

- **Start simple:** one Docker image (API + worker pool + engine binaries
  from the distribution packages `fricas`, `xcas`, `maxima`, `maxima-share`,
  `pari-gp`, about 500 MB) and a SQLite file. This is enough for development, corpus runs and a public API with
  modest traffic, and it is operable by one person.
- **Workers** are long-lived Python processes (SymPy import and rule
  compilation are paid once). Each job runs in a child process with
  `RLIMIT_AS` (memory), `RLIMIT_CPU`, a wall-clock kill, no network access,
  and a recycled process after N jobs (protects against memory growth inside
  SymPy caches).
- **Scaling knob:** number of worker processes. Python's GIL is irrelevant
  because each job is a separate process.
- **Cache:** solution JSON in an in-process LRU backed by SQLite, keyed by
  `hash(canonical problem) + engine_version + locale + options`. Solver
  traffic is very heavy-tailed (textbook problems repeat), so the hit rate
  should be high; popular problems can be pre-computed nightly.

## 4. Technology choices (summary)

| Layer | Choice | Why | Alternatives considered |
|---|---|---|---|
| Engine language | **Python 3.13** | Largest permissive CAS ecosystem; fastest path to breadth; easy for mathematicians to contribute rules. ([ADR-0003](adr/0003-python-sympy-core.md)) | Rust/C++ CAS from scratch (years of work); TypeScript + CortexJS (weak at integrals/limits/ODEs) |
| Main CAS / oracle | **SymPy ≥ 1.15** (BSD) | Risch + heuristics + Meijer-G integration, Gruntz limits, `dsolve` with ~50 hints, factoring, series; `manualintegrate` gives full textbook step trees for 81/81 test integrals ([spike](../research/spikes/README.md)). | — |
| Oracle portfolio | **FriCAS** (BSD), **Giac** (GPL-3+), **Maxima** (GPL-2) and later **PARI/GP** (GPL-2+), each as a warm subprocess pool ([ADR-0012](adr/0012-oracle-portfolio.md)) | No single open engine is close to Mathematica; their union is (98.3% vs 97.4% of 106,812 integrals with Rubi). Independent code bases also strengthen cross-checking. | SymPy only (42%); Sage as a framework (replaces our IR); Wolfram Engine (proprietary) |
| Breadth of integration steps | **Native rules** grown from the parity dashboard's failures; other answers get an L1 check derivation. No Rubi provider at runtime for now ([ADR-0016](adr/0016-no-runtime-rubi-provider.md)). | The Phase 2 spike measured all three Rubi candidates: each adds 2–3% answers to the portfolio, and each is costly (a JVM sidecar, a slow pre-alpha port, or 195–390 person-days for our own compiler). | Symja sidecar, `rubi-integrate`, own rule compiler; a narrow compiled pack is to be revisited after the groundwork |
| Numerics | **mpmath** (BSD), optionally python-flint/Arb (LGPL) for interval checks | High-precision evaluation for verification. | — |
| LaTeX parsing | **Own Pratt parser** | SymPy's parsers mis-read `e`/`i`, evaluate eagerly and (ANTLR) fail silently ([spike](../research/spikes/README.md)). ([ADR-0005](adr/0005-own-latex-parser.md)) | SymPy Lark backend; CortexJS Compute Engine (TypeScript) |
| API | **FastAPI** + Pydantic | Typed, OpenAPI schema generated for clients. | Flask, Django |
| Worker pool | `concurrent.futures.ProcessPoolExecutor`-style pool with per-job child processes and resource limits | No extra infrastructure. | Redis + `arq`/RQ (later, for multi-machine) |
| Cache / storage | **SQLite** (cache, unsolved log, feedback, stats) | Zero operations for a solo developer. | Redis + PostgreSQL (later) |
| Front end | **None in v1** ([ADR-0009](adr/0009-backend-only-scope.md)). A static HTML report rendered with **KaTeX** for reviewing steps. | Effort goes into the engine. | A future client can use MathLive (input) + KaTeX (rendering), both MIT |
| i18n | **Project Fluent** message files | Handles plurals/gender/grammar better than string formatting. | ICU MessageFormat |

## 5. Cross-cutting concerns

### 5.1 Security

- **Never call `sympify`, `eval` or `parse_expr` on user input** — SymPy's
  string parsing uses Python `eval`. User input only ever goes through our
  own parser, which builds IR objects.
- Input limits before parsing: length (e.g. 4 kB), nesting depth, number of
  nodes; numeric limits after parsing (exponent towers such as `10^{10^{10}}`,
  factorials of huge numbers, matrix sizes).
- Workers run with no network, read-only file system, resource limits, and
  are recycled regularly.
- The API has rate limiting and an optional API key, since it is the only
  public surface.

### 5.2 Determinism and versioning

- Rule order and tie-breaks are stable; random verification points come from
  a seed derived from the problem hash.
- `engine_version` (semver of the rule base + pinned versions of every
  engine) is part of every solution and of the cache key; each solution also
  lists `engines_answered`. Corpus and CI runs use `--complete` mode, so the
  candidate set does not depend on timing
  ([13 §3.4](13-wolfram-alpha-parity.md#34-scheduling)).

### 5.3 Observability and the improvement loop

- Every request logs: problem hash, family, outcome (`full_steps`,
  `partial_steps`, `answer_only`, `unsolved`, `timeout`, `verification_failed`),
  timings per stage, rules used.
- `incal stats` ranks unsolved and partially solved problems by frequency. This
  ranked list **is** the rule-development backlog: write the missing rules for
  the most frequent gaps first.
- API clients can flag a step as wrong or confusing (`POST /v1/feedback`);
  flagged problems become test cases after review.

### 5.4 Licensing layout (open source)

- `incal` itself: **AGPL-3.0-or-later** ([ADR-0006](adr/0006-open-source-gpl.md)); the
  running service links to its source code, as AGPL §13 requires.
- SymPy (BSD), mpmath (BSD), Rubi rules (MIT), KaTeX (MIT): compatible.
- Giac (GPL-3.0-or-later), Maxima (GPL-2) and PARI/GP (GPL-2.0-or-later) run
  as separate processes connected by pipes. This keeps the licence boundary
  clear (no GPL-2-only code is linked into the AGPL engine), keeps engines
  replaceable and isolates their crashes. FriCAS is BSD.

## 6. Repository layout (proposed)

```
incal/
├── engine/                  # pure Python library: pip install incal
│   ├── src/incal/
│   │   ├── ir/              # expression tree, printer, matcher
│   │   ├── parse/           # LaTeX → IR
│   │   ├── router/
│   │   ├── core/            # rules, strategies, search, step model
│   │   ├── algebra/         # shared rewrite rules
│   │   ├── solvers/         # derivative/, integral/, limit/, …
│   │   ├── oracle/          # portfolio.py, engines/{sympy,fricas,giac,maxima,pari}.py
│   │   ├── verify/
│   │   ├── present/         # latex, highlight, i18n
│   │   ├── report/          # static HTML report (KaTeX)
│   │   ├── cli/
│   │   └── locales/         # en/*.ftl (more languages later)
│   └── tests/
│       ├── unit/
│       ├── golden/          # approved step trees (snapshot tests)
│       └── corpora/         # runners for Rubi suite, textbook sets
├── service/                 # FastAPI app, worker pool, Dockerfile
├── engines/                 # Dockerfile layer + smoke tests for FriCAS, Giac, Maxima, PARI/GP
├── docs/                    # this design
└── research/                # spikes and experiments
```
