# Feasibility spikes

Small, throw-away experiments that test the riskiest assumptions behind the
architecture. Each script writes a Markdown results file next to it.

```bash
python -m venv .venv && .venv/bin/pip install "sympy==1.15.0rc3" lark "antlr4-python3-runtime==4.11.1"
.venv/bin/python integral_steps_spike.py > integral_steps_results_sympy115rc3.md
.venv/bin/python latex_parse_spike.py   > latex_parse_results_sympy115rc3.md
```

Results were produced on 2026-12-19 with SymPy 1.14.0 (latest stable) and
SymPy 1.15.0rc3 (release candidate, 2026-11-17).

## Spike 1: can SymPy's `manualintegrate` give textbook integration steps?

Script: [`integral_steps_spike.py`](integral_steps_spike.py). Corpus: 81
first/second-year calculus antiderivatives in 8 textbook sections (basic,
u-substitution, parts, trig integrals, trig substitution, partial fractions,
rationalizing/misc, non-elementary).

| | SymPy 1.14.0 | SymPy 1.15.0rc3 |
|---|---|---|
| Complete step tree (no `DontKnowRule`) | 70 / 81 (86%) | **81 / 81 (100%)** |
| Antiderivative verified by differentiation | 69 symbolic, **1 wrong** | 80 symbolic + 1 numeric only |
| Time for the whole corpus | 49 s (slowest 20 s, 1 timeout) | **13.7 s** (slowest 4.7 s) |

Full tables: [1.14](integral_steps_results.md), [1.15rc3](integral_steps_results_sympy115rc3.md).

**Findings**

1. **SymPy ≥ 1.15 is a good base for integration steps.** Every textbook
   problem got a full derivation (u-substitution, parts, cyclic parts, trig
   substitution, partial fractions, rewrites), mostly the method a teacher
   would use. Pin `sympy>=1.15`.
2. **Results must be verified independently.** SymPy 1.14 returned
   `Piecewise((sqrt(x**2-1) - acos(1/x), (x > -1) & (x < 1)))` for
   `∫ sqrt(x²-1)/x dx`: defined only where the integrand is *not* real. The
   derivative check caught it. `integrate()` returned a complex-valued
   `Piecewise` for the same problem, which is correct but useless to a
   student. Verification and "student-friendly form" checks are therefore
   first-class pipeline stages, not tests.
3. **Representation matters.** 1.14 failed `∫ 1/cos²x dx` but knows
   `∫ sec²x dx`: SymPy auto-canonicalizes `sec²x` to `cos(x)**-2`. The step
   engine needs its own expression tree with *no automatic evaluation* and
   its own normalization rules, using SymPy only behind an adapter.
4. **Symbolic `simplify()` is not a reliable zero test** (`sin 3x cos 5x`
   needed the numeric fallback). Use high-precision random-point evaluation
   as the main check, with symbolic simplification as a bonus.
5. **Latency is acceptable for a server**, but the long tail needs per-request
   timeouts and process isolation (1.14 hit a 20 s timeout on one problem).

## Spike 2: is SymPy's `parse_latex` usable as the input parser?

Script: [`latex_parse_spike.py`](latex_parse_spike.py). Corpus: 40 valid
LaTeX inputs typical of a solver UI plus 2 invalid ones. A human scored each
output against the intended meaning.

| Outcome on the 40 valid inputs | ANTLR (1.14 and 1.15) | Lark 1.14 | Lark 1.15rc3 |
|---|---|---|---|
| Intended reading | 26 | 18 | **25** |
| Ambiguity reported (all readings returned) | 0 | 6 | 4 |
| Silently wrong, or evaluated away | **12** | 8 | 7 |
| Rejected with an error | 2 | 8 | 4 |
| Invalid input `x -` | **accepted as `x`** | rejected | rejected |

Full tables: [1.14](latex_parse_results.md), [1.15rc3](latex_parse_results_sympy115rc3.md).

**Findings**

1. **No backend treats `e` as Euler's number or `i` as the imaginary unit**
   (`e^{i\pi}` → `e**(pi*i)` with two free symbols). For a solver this is a
   wrong problem, not a cosmetic issue.
2. **Eager evaluation destroys the problem before we can explain it:**
   Lark turns `\log_2 8` into `3`, `\det[…]` into `-2`, `2\frac12` into `1`.
   A step-by-step product must parse into an *unevaluated* tree.
3. **ANTLR fails silently** (`x -` → `x`; `(x^3+2x)'` drops the prime;
   `\operatorname{sech}` becomes a product of letters). Unacceptable.
4. Lark 1.15 is much better and reports ambiguity (`\sin x y`, `f(x+1)`,
   `a(b+c)`), but still lacks `\partial`, `\iint`, primes for derivatives and
   ODE notation (`y''`).
5. **Decision:** write our own LaTeX parser (Pratt parser + semantic
   disambiguation pass) that outputs our own unevaluated AST and an explicit
   list of assumptions. Keep both SymPy backends (and CortexJS Compute Engine)
   as *differential-testing oracles* in CI.
