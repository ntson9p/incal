# 11 · Risks and mitigations

| # | Risk | Likelihood | Impact | Mitigation |
|---|---|---|---|---|
| R1 | Steps are correct but **not human-like** (too long, odd methods, ugly intermediate forms) | High | High — this is the product | Teaching-oriented rules with costs; search tuned on teacher-written golden solutions; target-directed simplification; monthly teacher review; "wrap first, own later" for the most used methods |
| R2 | **Long tail** of problems without steps | Certain | Medium | Oracle answer with honest `gap` steps; unsolved log ranked by frequency drives rule work; Rubi provider for integration breadth |
| R3 | **Wrong answers** shown as correct | Medium (CAS and rule bugs exist — the spike found one in SymPy 1.14) | Very high (trust) | Mandatory verification of every step and answer; two independent engines; numeric quadrature for definite integrals; incident logging; release gates |
| R4 | **Performance**: Python/SymPy slowness, pathological inputs hanging workers | High | Medium | Process isolation, CPU/memory/time limits, async jobs, memoization, caching by canonical hash, pre-computing popular problems; profile and move hot paths (numeric checks, matching) to faster libraries (python-flint, SymEngine) if needed |
| R5 | **Upstream API churn** (SymPy's rule classes changed from dataclasses to slots between 1.14 and 1.15, breaking the spike's walker) | High | Low–medium | Pin versions; all SymPy access through `incal.oracle` adapters; corpora gate upgrades; contribute fixes upstream |
| R6 | **Misread input** (ambiguous LaTeX) | Medium | High (wrong problem solved) | Explicit ambiguity rules; assumptions shown with one-click alternatives; live "We read this as …" preview while typing |
| R7 | **Rubi integration** costs more than expected | Medium | Medium | Time-boxed spike with three candidates; provider interface; T1 (SymPy `manualintegrate`) already covers textbook problems |
| R8 | **Small or single-maintainer dependencies** (`rubi-integrate` pre-alpha; MathLive and CortexJS effectively one maintainer; Giac a small team) | Medium | Medium | Isolate behind interfaces; pin versions; keep fallbacks (MathQuill fork for input; SymPy alone if Giac is unavailable) |
| R9 | **License compliance** in an open-source GPL project | Low | Medium | `LICENSE`/`NOTICE` files listing each dependency's license; run copyleft components (Giac, Symja) as separate services; decide GPL vs AGPL for `incal` itself ([ADR-0006](adr/0006-open-source-gpl.md)) |
| R10 | **Scope creep** (trying all families at once) | High | High | Calculus-first phases with exit criteria; the problem catalog is the backlog, not the plan |
| R11 | **Denial of service** via expensive expressions | Medium | Medium | Input size/depth limits, numeric-size guards (`10^{10^{10}}`, huge factorials), rate limiting, worker recycling |
| R12 | **Competition and expectations** (Symbolab, Wolfram|Alpha are mature) | Certain | Medium | Differentiate on openness, verified answers, transparent assumptions, alternative methods, and no-LLM determinism |
