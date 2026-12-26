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

Phases 0 to 4 of the [roadmap](docs/10-roadmap.md) are implemented, and Phase 5
is in progress on the branch `phase-5`. The engine in
[`engine/`](engine/README.md) solves, with steps that are each verified:

- derivatives, integrals (indefinite, definite, improper) and limits;
- equations, inequalities, systems, and function analysis with optimization,
  areas, volumes and arc lengths, and proofs of trigonometric identities;
- sums, products and series: values, convergence, power series, Taylor and
  other expansions, recurrences and generating functions;
- differential equations of the first and of a higher order, and systems of two linear
  ones, with starting and boundary values; by power series and decimal values when there is
  no simple formula, and by Euler's and the Runge–Kutta method;
- Laplace transforms and their inverses, also of functions in pieces, step functions and
  impulses, and the differential and integral equations that they solve;
- Fourier series; Fourier, Z and Mellin transforms and their inverses, with the region or strip
  to which they belong, and recurrences with an input such as `y[n]-\frac12y[n-1]=u[n]`.

Next are linear algebra and functions of several variables. The [changelog](CHANGELOG.md) has the
details, and [`service/`](service/README.md) serves the engine over HTTP.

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
