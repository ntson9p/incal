# incal

The backend core of a step-by-step math solver that aims to be as good as
Symbolab **and Wolfram|Alpha** in mathematics, or better. It is
**deterministic and rule-based**: no LLM API calls and no locally hosted LLM.

- **Input:** LaTeX plus an optional task (antiderivatives, definite
  integrals, limits, derivatives, equations, ODEs, sums, series, transforms,
  matrices, number theory, …) via an HTTP API or a CLI.
- **Output:** a verified result plus a human-style step-by-step solution:
  before/after expressions with highlighted changes, explanations, conditions,
  alternative methods, as JSON (and as a static HTML report for review).

## Status

**Design phase.** Architecture, research and feasibility experiments are
complete; implementation starts with Phase 0 of the [roadmap](docs/10-roadmap.md).

- Start here: [executive summary](docs/00-executive-summary.md)
- All design documents: [docs/](docs/README.md)
- Decision records: [docs/adr/](docs/adr/README.md)
- Experiments: [research/spikes/](research/spikes/README.md)

## Architecture at a glance

```
LaTeX ─► own parser ─► expression IR ─► router ─┬─► step engine (rules, strategies, search)
                                                └─► answer-engine portfolio (SymPy, FriCAS, Giac, Maxima, PARI/GP)
                                                          │
                              verifier (every step + answer) ◄┘
                                          │
                     presenter ─► Solution JSON (API / CLI) ─► static HTML review report
```

Engine: Python 3.13 + SymPy ≥ 1.15 · Service: FastAPI + SQLite · Rendering of
reports: KaTeX. No graphical front end in v1.

## License

[GNU Affero General Public License v3.0 or later](LICENSE).
