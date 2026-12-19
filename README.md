# incal

A step-by-step math solver (in the spirit of Symbolab) whose core is
**deterministic and rule-based**: no LLM API calls and no locally hosted LLM.

- **Input:** LaTeX (antiderivatives, definite integrals, limits, derivatives,
  equations, ODEs, series, matrices, …), entered with a visual math editor or
  sent to the API.
- **Output:** a verified result plus a human-style step-by-step solution with
  highlighted changes, explanations, alternative methods and graphs.

## Status

**Design phase.** The architecture, research and feasibility experiments are
complete; implementation starts with Phase 0 of the [roadmap](docs/10-roadmap.md).

- Start here: [executive summary](docs/00-executive-summary.md)
- All design documents: [docs/](docs/README.md)
- Experiments: [research/spikes/](research/spikes/README.md)

## Architecture at a glance

```
LaTeX ─► own parser ─► expression IR ─► router ─┬─► step engine (rules, strategies, search)
                                                └─► answer engines (SymPy, Giac, FriCAS)
                                                          │
                              verifier (every step + answer) ◄┘
                                          │
                                presenter ─► Solution JSON ─► web (MathLive + KaTeX)
```

Engine: Python 3.13 + SymPy ≥ 1.15 · Service: FastAPI, Redis, PostgreSQL ·
Front end: TypeScript, MathLive, KaTeX, function-plot.
