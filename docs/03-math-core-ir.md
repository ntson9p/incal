# 03 · The math core: expression IR

Everything in `incal` (parser output, rules, steps, verification, rendering)
operates on one **intermediate representation (IR)**: an immutable expression
tree that we own. SymPy is used *behind an adapter*, never as the step
representation.

## 1. Why not use SymPy expressions directly?

| Problem with SymPy objects as step representation | Evidence |
|---|---|
| **Automatic evaluation / canonicalization.** `x + x` becomes `2*x`, `sec(x)**2` becomes `cos(x)**(-2)`, `log(8, 2)` becomes `3`. The problem changes before we can explain it. | Spike: SymPy 1.14 could integrate `sec²x` but not the identical `1/cos²x`; the Lark parser turned `\log_2 8` into `3`. ([spike](../research/spikes/README.md)) |
| `evaluate=False` is leaky: many operations silently re-evaluate. | Well-known SymPy behaviour. |
| Term order and form are SymPy's, not the student's (`x - 1` is stored as `Add(-1, x)`; `a/b` as `Mul(a, Pow(b, -1))`). Steps would look unlike what the student wrote. | — |
| No stable addresses for sub-expressions, which are needed to highlight "this part changed". | — |

A thin, owned IR costs a few weeks and removes all of these problems. SymPy
remains the workhorse for heavy computation through `incal.oracle`.

## 2. Node types

All nodes are frozen dataclasses (hash-consed: identical sub-trees share one
object, so structural equality and hashing are cheap and memoization is easy).

| Group | Nodes | Notes |
|---|---|---|
| Numbers | `Int(n)`, `Rat(p, q)`, `Dec("2.50")`, `Approx(mpf)` | Exact by default. `Dec` keeps the user's digits. `Approx` only for numeric results, always labelled. |
| Atoms | `Sym(name, domain)`, `Const(E \| PI \| I \| INF \| NEG_INF \| UNDEFINED)` | `domain`: complex/real/positive/negative/integer/…; default real for single-letter variables in calculus tasks; positive or negative where the question says so (`a > 0`, docs/04 §4.2). |
| Arithmetic | `Add(terms…)`, `Mul(factors…)`, `Neg(x)`, `Frac(num, den)`, `Pow(base, exp)`, `Root(x, n)` | n-ary `Add`/`Mul` keep the **written order**. Subtraction is `Add(a, Neg(b))`; written division is `Frac`, not `Mul(…, Pow(…, -1))`. `Root` keeps `\sqrt{}` / `\sqrt[n]{}` distinct from fractional powers. |
| Functions | `Apply(fn, args…)` with `fn ∈ {sin, cos, …, ln, log(base), exp, abs, floor, …}` or a user function `f` | `Abs` is `Apply(abs, x)`; `\sin^2 x` is `Pow(Apply(sin, x), 2)` with a printing hint to render as `\sin^2 x`. |
| Calculus | `Derivative(expr, (var, order)…)`, `Integral(expr, var, lower?, upper?)`, `Limit(expr, var, point, side)`, `Sum(expr, var, lo, hi)`, `Product(…)` | Unevaluated "task" nodes and also intermediate results (an integral still to be done is an `Integral` node). |
| Relations & logic | `Eq`, `Ne`, `Lt`, `Le`, `Gt`, `Ge`, chained relations, `And`, `Or`, `Not` | Chained `a < x < b` kept as one node. |
| Sets | `Interval`, `FiniteSet`, `Union`, `Reals`, `Complement`, `EmptySet` | For domains and solution sets. |
| Transforms | `Transform(kind, expr, var, target)` with `kind` one of `laplace`, `fourier` (three definitions), `z_transform`, `mellin` and their inverses; `Apply(step, x)`, `Apply(impulse, x, order)` | `\mathcal{L}\{f(t)\}(s)` binds `t` in `expr`; `target` is `s`. The step function keeps its written name (`u`, `H`, `\theta`, `u_2`) as a printing hint ([ADR-0021](adr/0021-integral-transforms.md)). |
| Structures | `Tuple`, `Matrix(rows)`, `Vector`, `Piecewise((expr, cond)…)` | `Piecewise` since P5.15, in transforms and differential equations; the condition `otherwise` is a `Claim`. |
| Special | `ConstOfIntegration(C, index)`, `Hole` (placeholder used in templates) | |

Implemented so far (Phase 4, [ADR-0017](adr/0017-equations-and-solution-sets.md) §1): `And(items)`,
`Or(items)` (two items or more), `In(element, set)`, `FiniteSet(items)`
(empty: `∅`, `EMPTY_SET`), `Interval(lo, hi, left_open, right_open)` (an
infinite end is open), `Union(items)` and `NamedSet(REALS | INTEGERS)`
(`ℝ`, `ℤ`). Chained relations, `Not` and `Complement` come with
inequalities. Statements print with the words *and* / *or*
(`x = 2 \text{ or } x = 3`).

**Special functions.** Besides the elementary functions, `Apply` knows the
special functions that engine and Rubi answers use. Their values are
mpmath's (the verifier's reference, principal branches), and every engine
reader maps its own convention to these, pinned by live tests
(`test_engines_live`).

| IR function | Meaning | LaTeX |
|---|---|---|
| `erf`, `erfc`, `erfi`, `Si`, `Ci`, `Shi`, `Chi`, `Ei`, `li`, `FresnelS`, `FresnelC`, `Gamma` | as in mpmath; `FresnelS(x) = ∫₀ˣ sin(πt²/2) dt` | `\operatorname{erf}(x)`, …, `\Gamma(x)` |
| `polylog(s, z)` | Li_s(z) | `\operatorname{Li}_{s}(z)` |
| `EllipticF(φ, m)`, `EllipticE(φ, m)`, `EllipticPi(n, φ, m)` | incomplete elliptic integrals of the first, second and third kind, amplitude φ, **parameter m = k²** (mpmath, SymPy, Mathematica); quasi-periodic in φ | `\operatorname{F}(\varphi \mid m)`, `\operatorname{E}(\varphi \mid m)`, `\Pi(n; \varphi \mid m)` |
| `EllipticK(m)`, `EllipticE(m)`, `EllipticPi(n, m)` | complete elliptic integrals | `\operatorname{K}(m)`, `\operatorname{E}(m)`, `\Pi(n \mid m)` |
| `hyp2f1(a, b, c, z)` | Gauss's ₂F₁(a, b; c; z) | `{}_{2}F_{1}(a, b; c; z)` |
| `uppergamma(a, x)` | upper incomplete gamma Γ(a, x) = ∫ₓ^∞ t^{a−1}e^{−t} dt (the lower one is `Gamma(a) − uppergamma(a, x)`) | `\Gamma(a, x)` |
| `expint(n, x)` | generalized exponential integral Eₙ(x) = ∫₁^∞ e^{−xt}t^{−n} dt | `E_{n}(x)` |
| `digamma(x)`, `polygamma(n, x)` | ψ(x) = Γ′(x)/Γ(x) and ψ⁽ⁿ⁾(x) | `\psi(x)`, `\psi^{(n)}(x)` |

`Apply` checks the number of arguments of these (`ARITIES` in
`incal.ir.nodes`). Appell's F₁ is left out: mpmath needs seconds per value,
too slow for the verifier.

Each node can carry **metadata** that does not affect equality: source span
(for parser errors), print hints (`\sin^2 x` vs `(\sin x)^2`, `\frac` vs `/`,
`\mathrm{d}x`), and highlight tags.

## 3. Paths and rewriting

- A **path** is a tuple of child indices from the root, e.g. `(0, 1)` = second
  child of the first child.
- `expr.at(path)` reads, `expr.replace_at(path, new)` returns a new tree
  (structure sharing keeps this cheap).
- Every step records the paths it changed in the *before* and the *after*
  tree. The presenter uses them to colour the matching parts (Symbolab-style
  highlighting) — see [05](05-step-engine.md).

## 4. Normal forms are explicit functions, not automatic

The IR never simplifies on construction. Instead `incal.ir.normal` provides
explicit transformations that rules and the verifier call when they want them:

| Function | Purpose |
|---|---|
| `flatten` | merge nested `Add`/`Mul` |
| `to_matching_form` | `a - b → a + (-1)·b`, `a/b → a·b⁻¹`, `\sqrt{x} → x^{1/2}`; used internally by the pattern matcher so one rule matches all written forms |
| `canonical_key` | order-independent key (sorted AC operands, normalized numbers) used for the cache key and memoization |
| `numeric_fold` | evaluate purely numeric sub-trees exactly (`2·3 → 6`) |

Rules use `to_matching_form` for matching but build their *results* in a
readable form, so the student sees `\frac{1}{x}` rather than `x^{-1}` unless
the step is precisely "rewrite as a power".

## 5. Pattern matching

Rules are written against patterns, for example:

```python
# ∫ c·f(x) dx  →  c · ∫ f(x) dx       (c free of x)
pattern  = Integral(Mul(c_, f_), x_)   # c_ := FreeOf(x_)
# derivative-divides / u-substitution candidate
pattern  = Integral(Mul(g_(u_), du_), x_)  # guard: du_ ∝ d/dx u_
```

Requirements:

1. **Wildcards with guards**: `c_` with `FreeOf(x)`, `n_` with `IsInteger`,
   `IsPositive`, `Not(Eq(n, -1))`, …
2. **Associative–commutative (AC) matching** for `Add` and `Mul`: `x·e^{x²}`
   must match a pattern written as `e^{u}·u'` regardless of factor order, and
   a pattern can match a *subset* of the terms (`rest_` collects the others).
3. **Optional wildcards with defaults** (Mathematica's `a_.`): needed if we
   port Rubi rules (`(a + b x)^m` must also match `x^m` with `a = 0, b = 1`).
4. **Fast rule selection**: rules are indexed in a *discrimination tree* keyed
   by the head symbols of the pattern, so only plausible rules are tried. This
   matters once thousands of Rubi rules are loaded.

Implementation: a small, own matcher in `incal.ir.match` (a few hundred lines
for 1–2; 3–4 added for the Rubi port). MatchPy / its fork OmniMatch (MIT) is
a reference implementation for AC matching and can be benchmarked against.

## 6. Conversion to and from SymPy (`incal.oracle.sympy_adapter`)

- `to_sympy(ir)` builds SymPy objects (with evaluation, since the oracle wants
  canonical math) — used for oracle answers, polynomial algorithms
  (factorization, GCD, partial fractions, roots), series, `dsolve`.
- `from_sympy(expr, style=READABLE)` converts back and applies
  **readability normalizations** that undo SymPy's internal forms:
  `x**-1 → \frac{1}{x}`, `Mul(-1, a) → -a`, `cos(x)**-2 → \frac{1}{\cos^2 x}`
  (or `\sec^2 x` depending on the rule), ordering terms by degree.
- A property test checks `to_sympy(from_sympy(e)) == e` mathematically on
  random expressions.

## 7. The evaluation context

Rules and the verifier receive a `Context`:

```python
@dataclass(frozen=True)
class Context:
    variable: Sym | None            # the main variable (x in d/dx, ∫…dx, lim x→a)
    domains: Mapping[Sym, Domain]   # real by default; positive/integer when declared
    assumptions: tuple[Condition]   # conditions introduced so far (x ≠ 0, x > 1, …)
    locale: str                     # affects notation choices such as \log, decimal comma
    settings: Settings              # e.g. "use ln|x|", "show + C", angle unit
```

Steps that introduce a condition (dividing by `x`, squaring both sides,
substituting `x = \sec θ` with `θ ∈ [0, π/2)`) add it to the context, and it
is displayed in the step and carried into the final answer when relevant.

## 8. LaTeX printer (`incal.present.latex`)

- Precedence-aware with minimal parentheses; `\left( \right)` only for tall
  content.
- Honors print hints from the parser so the problem is shown the way the user
  wrote it.
- Emits highlight markup for changed paths:
  `\htmlClass{hl-1}{…}` (KaTeX with `trust` limited to `\htmlClass`), so the
  HTML report (and any future client) can colour or link a highlighted part to
  its explanation.
  A plain `\color{…}` fallback is available for static exports.
- Long expressions: emits `aligned` environments with break points, because
  KaTeX does not line-break display math on narrow (mobile) screens.
- Also emits a plain-text form (for copy/paste, accessibility, and the API).
