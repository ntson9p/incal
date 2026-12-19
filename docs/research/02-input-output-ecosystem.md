# Math input/output ecosystem survey (checked 2026-12-19)

**How this was checked:** versions, dates and licenses come from the npm, PyPI, crates.io and Hugging Face registry APIs, queried today. Other claims come from the docs and repo pages linked below. The GitHub API was blocked from my sandbox, so star counts come from the repo pages themselves.

## 1. LaTeX → expression-tree parsers

| Parser | Lang / license | Status | Assessment |
|---|---|---|---|
| **SymPy `parse_latex`** | Python, BSD | SymPy 1.14.0 (Apr 2025) is still the latest on PyPI | The docs call it "experimental". The default ANTLR backend "may fail to fully parse an expression, yet not throw a warning": `x -` silently returns `x`. It also needs a pinned `antlr4` runtime. The **Lark** backend raises errors instead of recovering, can flag an ambiguous `f(x)`, and lets you change the grammar at runtime. It does **not** support matrices, higher-order or partial derivatives, or double/triple integrals. A March 2026 GSoC thread names ambiguity (#25482) and context-sensitive `dx` (#23551) as "the main hurdle to deprecating" ANTLR. [docs](https://docs.sympy.org/latest/modules/parsing.html), [thread](https://groups.google.com/g/sympy/c/Sf6jwO2bics) |
| **latex2sympy2_extended** | Python, MIT | 1.11.0 (Jan 2026), a fork hosted by Hugging Face. Its upstream OrangeX4/latex2sympy2 released 2.0.0 on 2026-12-10 | ANTLR-based. It is the parser inside HF [Math-Verify](https://github.com/huggingface/Math-Verify), so it is well tested on grading final *answers*, not on parsing calculus *problems*. It does "irreversible calculations" for determinants and transposes, which is bad for step-by-step work. [repo](https://github.com/huggingface/latex2sympy2_extended) |
| **CortexJS Compute Engine** | TypeScript, MIT | 0.227.0 published 2026-12-18. Still pre-1.0 with several releases a week; about 495 stars; effectively one maintainer | The strongest semantic LaTeX parser I found. Features: `form:'raw'` vs canonical output, a `strict` flag, ambiguity `diagnostics`, `onAmbiguity` to turn an ambiguity into an error, and a `resolveApplication` hook. `f(x)` is a function call only if `f` is declared or in the library, so `\pi(3+n)` is a product. `\int\frac{dx}{x}` → `Integrate(1/x, x)`, and `\mathrm{d}` is accepted. `\frac{d}{dx}`, `\partial` and `f'(x)` all map to `D`. A free `i` is the imaginary unit unless something shadows it. A one-sided `\left(…\right.` is accepted. `\sin^2 x` and the `\lim_{x\to0^+}` syntax are not documented (**unverified**). Its docs have moved to epsil.dev; Epsil is a new language built on the engine. [guide](https://epsil.dev/compute-engine/guides/latex-syntax/), [calculus](https://epsil.dev/reference/calculus/), [repo](https://github.com/cortex-js/compute-engine) |
| mathlex (Rust) | Apache-2.0 | 0.4.2, first published Jan 2026, one author | Parses LaTeX and plain text to an AST. Immature. [docs](https://docs.rs/mathlex) |
| Symja (Java) | GPL-3 / LGPL-3 | active | LaTeX input is not documented (**unverified**). [repo](https://github.com/axkr/symja_android_library) |
| unified-latex (JS, MIT), pylatexenc (Python, MIT) | — | active | Syntax-only LaTeX trees (macros, groups). Useful as a tokenizer or macro layer; they do not understand math. |

I found no serious Go parser.

**Ambiguity problems.** LaTeX describes how math looks, not what it means. The standard hard cases:
- `f(x)` and `a(b+c)`: function call or multiplication?
- `\sin 2x`, `\sin x\cos x`, `\sin x y`: where does the function argument end?
- `\sin^2x` (a power) vs `\sin^{-1}x` (an inverse); `f^2(x)`.
- `dx`: a differential or `d·x`, and which integral it closes; `\frac{dy}{dx}`.
- `e`, `i`, `\pi`: constants or variables (`i` is often a summation index).
- `x'`; letter runs such as `abc`; `x^2y`; `|a|b|c|`; mixed numbers like `2\frac12`.
- The `0^+` inside `\to`; comma decimals in some locales; the base of a bare `\log`.

How mature systems resolve them:
- a table of known functions plus functions the user declares (Compute Engine, SymPy Lark);
- a context-sensitive second pass over a raw tree (SymPy's planned "two-pass" approach; Compute Engine's canonicalization step);
- showing the assumption to the user and letting them switch it, the way Wolfram|Alpha does ("Assuming… / use… instead");
- an input editor that emits less ambiguous LaTeX (`\operatorname`, `\mathrm{d}`, `\left(`).

## 2. Input editors
- **MathLive**: MIT; npm 0.111.4 (2026-10-31); about 2.2k stars. A web component supporting "800 LaTeX commands", with a customizable virtual keyboard that works on mobile. It exports LaTeX, MathML, ASCIIMath, Typst and MathJSON, has math-to-speech and ARIA support, and has React and Svelte guides. It is designed to pair with Compute Engine. [repo](https://github.com/arnog/mathlive), [site](https://mathlive.io/mathfield/)
- **MathQuill**: MPL-2.0 (copyleft at the file level, so changes to its files must be shared; commercial use is fine); about 2.9k stars. The README says it is "resuming active development", but the npm package was last published in 2016 (0.10.1-a), so you would build from source or a fork. It outputs LaTeX only and has no built-in virtual keyboard. [repo](https://github.com/mathquill/mathquill)
- **What Symbolab uses:** I fetched Symbolab's page today. Its source contains `mathquill-editable` and `mathquill-embedded-latex` classes and loads KaTeX 0.13.18 and 0.16.8 from jsDelivr. So Symbolab uses a MathQuill-based editor (probably forked) with its own keypad, and renders with KaTeX.

## 3. Renderers

| | KaTeX | MathJax 4 | Temml |
|---|---|---|---|
| License | MIT | Apache-2.0 | MIT |
| Latest | 0.19.1 (2026-10-23) | 4.1.3 (2026-07-03); 4.0 shipped Aug 2025 | 0.14.1 (2026-12-09) |
| Speed | Renders synchronously with no page reflow; "fastest" is the vendor's claim | Asynchronous and heavier (I found no independent 2026 benchmark) | Very small; emits MathML only |
| Line breaking | Inline only; display mode turns it off | Automatic, inline and display | Left to the browser |
| Accessibility | Hidden MathML (default `htmlAndMathml` output) | Speech Rule Engine, braille, expression explorer on by default | Native MathML |
| Server-side rendering | `renderToString`; same output everywhere | Node package | Yes |

Sources: [KaTeX](https://katex.org/), [KaTeX options](https://katex.org/docs/options), [MathJax 4.0 announcement](https://www.mathjax.org/MathJax-v4.0.0-available/), [MathJax 4.0 what's new](https://docs.mathjax.org/en/v4.0/upgrading/whats-new-4.0.html)

## 4. Other input formats
Effort is in engineer-weeks, assuming a canonical AST and a shared disambiguation pass already exist for LaTeX.

| Format | Who produces it (demand) | Libraries | Effort |
|---|---|---|---|
| **Plain text / calculator syntax** (`int x^2 dx`, `sqrt(x)`, `lim x->0 …`) | **High**: people typing on phones, URL and SEO pages, API clients, text pasted from forums | SymPy `parse_expr` transformations (`implicit_multiplication_application`, `convert_xor`, `split_symbols`, `function_exponentiation`) have no `int`/`lim`/`dx`. math.js (Apache-2.0, 15.3.0) has no calculus syntax either. You need your own Pratt parser | **3–4** |
| **MathJSON** | Developers and API clients | Compute Engine | **0.5–1** (if the AST is MathJSON-compatible) |
| **Presentation MathML** | **Medium**: copied from Wikipedia, MathType, MathJax's "Copy MathML", Google Docs | Write a DOM walker to the AST (the structure is explicit, but it is as ambiguous as LaTeX). [mml2tex](https://github.com/transpect/mml2tex) XSLT (BSD-2 per an aggregator, **unverified**). [texmath](https://hackage.haskell.org/package/texmath) (GPL-2, 0.13.5, 2026-12-16; presentation MathML only) | **2–3** |
| **OMML (Word)** | Medium, but Word itself now offers a LaTeX linear format ([MS support](https://support.microsoft.com/en-us/word/linear-format-equations-using-unicodemath-and-latex-in-word)) | texmath reads OMML; it is GPL, so run pandoc as a separate process. Redistribution terms of Microsoft's OMML2MML.XSL are **unverified** | **1–2** after MathML (.docx upload) |
| **UnicodeMath** | Low (Office power users) | [MurrayIII/UnicodeMathML](https://github.com/MurrayIII/UnicodeMathML) (MIT, JS, converts to MathML 4) | **1–2** after MathML |
| AsciiMath | Low (AsciiDoc, some learning platforms) | asciimath2tex (Apache-2.0, last release 2024); MathJax's AsciiMath input | **1** |
| Content MathML | Very low (CAS exports) | MathJax v3+ has no content-MathML support ([docs](https://docs.mathjax.org/en/latest/input/mathml.html)); texmath is presentation-only | 1–2; skip |
| **Image OCR (printed)** | **High**: the camera is the core mobile feature for Photomath and Symbolab | Self-hosted options: [TexTeller](https://github.com/OleehyO/TexTeller) (Apache-2.0 code and weights; 80M training pairs; ONNX option); [PP-FormulaNet_plus](https://huggingface.co/PaddlePaddle/PP-FormulaNet_plus-S) (Apache-2.0; reports 92.22 En-BLEU vs UniMERNet's 85.91 on its own test set); UniMERNet (Apache-2.0); pix2text-mfr (MIT); [pix2tex](https://github.com/lukas-blecher/LaTeX-OCR) (MIT; BLEU 0.88; looks stale). **Nougat's weights are CC-BY-NC-4.0, so no commercial use** ([card](https://huggingface.co/facebook/nougat-base)). Hosted option: [Mathpix](https://mathpix.com/pricing/api) at **$0.002 per image** below 1M/month, $0.0015 above, plus a $19.99 setup fee | **3–5** (includes a crop UI, a "confirm the recognized LaTeX" step, and an evaluation set) |
| **Handwriting (ink strokes)** | Medium (tablets, styluses) | Mathpix `v3/strokes` at $0.002 per request. [MyScript iink](https://developer.myscript.com/doc/interactive-ink/4.5/web/overview/introduction/) (math recognition with LaTeX/MathML export; price by quote only). Or rasterize the strokes and run TexTeller, which has supported handwriting since 3.0 | **2–4** |

**OCR hosting cost:** I found no published latency figures, so self-hosted cost per image is **unverified**. TexTeller runs on CPU via ONNX; use a GPU for throughput. At Mathpix prices, 100k images a month costs about $200. My guess, **unverified**, is that self-hosting breaks even somewhere in the 150k–350k images/month range, assuming one GPU instance at roughly $300–700 a month.

## 5. Plotting
- **function-plot**: MIT; 1.26.1 (2026-12-07), with 2.0 in alpha; built on D3. It uses interval arithmetic to decide where to sample ([site](https://mauriciopoppe.github.io/function-plot/)). Best fit for "graph f(x)" inside a step.
- **JSXGraph**: MIT or LGPL-3.0; 1.14.4 (2026-12-04). Interactive geometry with sliders and tangents. Its Riemann-sum element was not re-checked, so treat that as **unverified**. Good for illustrating integrals and limits.
- **Plotly.js**: MIT; 4.3.1. A heavy bundle; use it only for 3D multivariable surfaces.
- **Desmos API**: needs an API key. Commercial use goes through paid partnerships, and only partners may self-host ([api](https://www.desmos.com/api), [partners](https://desmos.com/partners)). The fees and full terms are not public, so avoid it as a core dependency.

## Recommendation
- **Formats at launch:**
  - LaTeX, entered through **MathLive**;
  - **plain-text calculator syntax**, which feeds the same disambiguation pass;
  - **MathJSON**, for the API.
- **Phase 2:**
  - **Image OCR.** Start with the Mathpix API to test demand, then self-host TexTeller or PP-FormulaNet as volume grows. Always show the recognized LaTeX for the user to edit before solving.
  - **Presentation MathML** paste.
- **Phase 3:** handwriting, OMML/.docx, UnicodeMath.
- **Skip:** Content MathML. AsciiMath only if users ask for it.
- **Parser, build vs reuse:** don't rely on SymPy `parse_latex`. It is experimental, ANTLR drops input silently, and Lark is missing features.
  - If the engine is TypeScript, start from Compute Engine's raw parse plus its diagnostics, behind your own AST adapter. Pin the version: it is pre-1.0, changes fast, and has one maintainer.
  - Otherwise, write your own Pratt parser plus a disambiguation pass (about 6–8 engineer-weeks). Use Compute Engine and latex2sympy2_extended as test oracles and borrow their test corpora.
  - Either way, record which assumptions you made (for example "f treated as a function") so the UI can offer "use … instead".
- **Rendering:** KaTeX with `htmlAndMathml` output, as Symbolab does. Your step generator must insert `aligned` line breaks itself, because KaTeX does not break long display lines on mobile. Optionally offer MathJax 4 as an accessibility mode.
- **Graphs:** function-plot for 2D, JSXGraph for interactive illustrations.

**Extra cost per input format (engineer-weeks):**

| Format | Weeks |
|---|---|
| Plain text | 3–4 |
| MathJSON | 0.5–1 |
| Presentation MathML | 2–3 |
| OMML | +1–2 |
| UnicodeMath | +1–2 |
| AsciiMath | 1 |
| Content MathML | 1–2 |
| Image OCR (API) | 3 |
| Image OCR (self-hosted) | +2 |
| Handwriting | 2–4 |
