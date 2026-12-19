# 08 · Input formats beyond LaTeX: value and cost

You asked to process only LaTeX, and to be told if other formats are worth it
and what they cost. Short answer: **LaTeX is the right core format**. One
extra format, **plain-text calculator syntax**, has the best value for its
cost; the rest should wait for a concrete demand.

> **Decision (2026-12-19):** v1 accepts **LaTeX only**
> ([ADR-0009](adr/0009-backend-only-scope.md)). The table below stays as the
> reference for adding formats later.

## 1. Key point: end users never need to type LaTeX

v1 has no graphical front end, so its callers (developers, the CLI, other
programs) send LaTeX directly. When a client is built later, it can use the
**MathLive** editor (MIT): users click or type into a visual math field with a
virtual keyboard, and the editor produces LaTeX. So "LaTeX-only" in the engine
never forces end users to write LaTeX by hand. Symbolab works the same way (a
MathQuill-style editor producing LaTeX, rendered with KaTeX).

## 2. All formats compared

Effort is in engineer-weeks **on top of** the LaTeX parser, because every
adapter feeds the same raw-AST → interpretation pass
([04](04-latex-input.md)), so disambiguation is written only once.
Figures come from the [input/output research](research/02-input-output-ecosystem.md);
they are estimates.

| Format | Who produces it (real demand) | Effort | Running cost | Recommendation |
|---|---|---|---|---|
| **LaTeX** (typed or from MathLive) | the editor, power users, copy from papers, StackExchange, Overleaf | core (6–8 wk parser) | none | **Launch** |
| **Plain-text calculator syntax** (`int x^2 dx`, `sqrt(x)`, `lim x->0 sin(x)/x`, `x^2-5x+6=0`) | **High**: people typing in a search box or on a phone, shareable URLs, SEO pages, API clients, text pasted from forums | **3–4 wk** (own Pratt grammar; SymPy's `parse_expr` has no `int`/`lim`/`dx` and uses `eval`) | none | **Add early** (Phase 1–2) |
| **MathJSON** (CortexJS format) | developers and API clients; MathLive can emit it | 0.5–1 wk | none | Add when a third-party API user asks |
| **Presentation MathML** | medium: copied from Wikipedia, MathType, MathJax "Copy MathML", Google Docs; LMS integrations | 2–3 wk (DOM walker into the raw AST; it is as ambiguous as LaTeX) | none | Later, on partner demand |
| **OMML** (Microsoft Word equations, `.docx`) | medium, but Word can already export LaTeX | +1–2 wk after MathML (convert OMML→MathML) | none | Later |
| **UnicodeMath** (Word's linear format) | low | +1–2 wk after MathML | none | Skip unless asked |
| **AsciiMath** | low (AsciiDoc, a few learning platforms) | ~1 wk | none | Skip unless asked |
| **Content MathML** | very low (CAS exports) | 1–2 wk | none | Skip |
| **Photo of printed math (OCR)** | **High on mobile** (the core feature of Photomath and Symbolab's app) | 3 wk with a hosted API; +2 wk to self-host a model; includes crop UI and a "confirm the recognized LaTeX" step | hosted (Mathpix): ≈ $0.002/image (≈ $200 per 100k images); self-hosted (TexTeller / PP-FormulaNet, Apache-2.0): one GPU instance, roughly $300–700/month (unverified) | Phase 6+, together with a mobile app |
| **Handwriting** (pen strokes) | medium (tablets, styluses) | 2–4 wk | Mathpix strokes ≈ $0.002/request, or MyScript (price on quote), or rasterize + self-hosted OCR | After photo OCR |

## 3. OCR and the "no AI" constraint

Math OCR uses neural networks (vision encoder–decoder models such as
TexTeller or PP-FormulaNet). They are **not LLMs** and sit **outside** the
solving core: they turn a picture into LaTeX, which the user confirms before
anything is solved. The step-by-step engine stays fully deterministic. Calling
a hosted OCR API (Mathpix) is a call to an external AI service, though, so if
the constraint is meant strictly, use a self-hosted open model. This is a
product decision to take when the mobile app is planned.

## 4. Recommendation and decision

1. **v1 (decided):** LaTeX only, through the API and the CLI.
2. **First addition after v1, if wanted:** plain-text calculator syntax
   (3–4 wk). It reuses the interpretation pass, so it is cheap relative to its
   reach, and it enables shareable URLs such as `/solve?q=int x^2 dx`.
3. **With a mobile app, if one is ever built:** photo OCR with a self-hosted
   model.
4. **On demand only:** MathJSON, Presentation MathML, OMML, handwriting.
5. **Skip:** Content MathML, AsciiMath, UnicodeMath.

Design consequence (already in the architecture): every input adapter
produces the parser's **raw AST**, never IR directly, so all formats share
one set of disambiguation rules and one set of assumption messages.
