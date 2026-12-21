# Phase 3 exit review: 50 solutions

Drawn 2026-12-21 by `engine/tools/review_packet.py` with the label `incal phase 3 exit review` (seed `12955790039377079720`), solved at commit `84d3665bd6045f346050a531e18d00ebff006e37`. Seats in proportion to corpus size: 12 of 500 derivatives, 25 of 1009 integrals, 13 of 531 limits. Rubric (docs/07 §3): correct · clear · appropriate method · not too long; 1 = wrong or useless … 5 = as good as a teacher's. Target: mean ≥ 4.

| # | Key | Category | Problem | Status | Steps | Check |
|---:|---|---|---|---|---:|---|
| 1 | `limit-inf012` | infinite | `\lim_{x\to 2^{-}}\frac{x^2+1}{x^2-4}` | full steps | 1 | numeric |
| 2 | `limit-side003` | one-sided | `\lim_{x\to 0}\frac{\|x\|}{x}` | full steps | 9 | numeric |
| 3 | `integral-sub054` | u-substitution | `\int \frac{\sin(\ln x)}{x}\,dx` | full steps | 5 | numeric |
| 4 | `limit-side030` | one-sided | `\lim_{x\to 1}\frac{\|x-1\|}{x^{2}-1}` | full steps | 13 | numeric |
| 5 | `derivative-mix027` | mixed | `\frac{d}{dx}(\frac{x}{2}\sqrt{4-x^2}+2\arcsin\frac{x}{2})` | full steps | 37 | passed |
| 6 | `limit-conj020` | conjugate | `\lim_{x\to 0}\frac{\sqrt{1+3x}-1}{\sqrt{4+x}-2}` | full steps | 46 | numeric |
| 7 | `limit-conj001` | conjugate | `\lim_{x\to 4}\frac{\sqrt{x}-2}{x-4}` | full steps | 5 | numeric |
| 8 | `derivative-abs001` | abs-piecewise-free | `\frac{d}{dx}\|x\|` | full steps | 1 | numeric |
| 9 | `integral-parts077` | by-parts | `\int \ln\left(x+\sqrt{x^2+1}\right)dx` | full steps | 21 | numeric |
| 10 | `derivative-itrig013` | inverse-trig | `\frac{d}{dx}\left(\arcsin x\right)^2` | full steps | 5 | passed |
| 11 | `limit-trig021` | trig-standard | `\lim_{x\to\pi}\frac{\sin x}{x-\pi}` | full steps | 14 | numeric |
| 12 | `integral-pow035` | power | `\int \left(x^{\frac{3}{2}}-2x^{\frac{1}{2}}+x^{-\frac{1}{2}}\right)dx` | full steps | 7 | numeric |
| 13 | `derivative-hyp009` | hyperbolic | `\frac{d}{dx}(\cosh^2 x-\sinh^2 x)` | full steps | 16 | passed |
| 14 | `limit-explog020` | exp-log-standard | `\lim_{x\to\infty}x\left(e^{1/x}-1\right)` | full steps | 3 | numeric |
| 15 | `integral-pf065` | partial-fractions | `\int \frac{x^3-x+1}{x^2-4}\,dx` | full steps | 14 | numeric |
| 16 | `limit-lh009` | lhopital | `\lim_{x\to 0}\frac{\tan x-x}{x-\sin x}` | full steps | 24 | numeric |
| 17 | `limit-grow015` | growth | `\lim_{x\to\infty}xe^{-x^2}` | full steps | 14 | numeric |
| 18 | `integral-explog047` | exp-log | `\int \frac{\ln x}{x(1+\ln x)}\,dx` | full steps | 8 | numeric |
| 19 | `integral-rat034` | rationalizing | `\int \frac{dx}{3+5\sin x}` | full steps | 15 | numeric |
| 20 | `integral-sub010` | u-substitution | `\int (1-x)^{10}\,dx` | full steps | 2 | numeric |
| 21 | `derivative-quot012` | quotient | `\frac{d}{dx}\frac{x}{\ln x}` | full steps | 7 | passed |
| 22 | `derivative-point008` | at-a-point | `\frac{d}{dx}\frac{x}{x+1}\bigg\|_{x=1}` | full steps | 17 | passed |
| 23 | `integral-parts067` | by-parts | `\int e^{-x}\cos 2x\,dx` | full steps | 30 | numeric |
| 24 | `derivative-impl003` | implicit | `xy+y^2=1` | full steps | 21 | numeric |
| 25 | `integral-pf068` | partial-fractions | `\int \frac{x^5}{x^2+1}\,dx` | full steps | 12 | numeric |
| 26 | `integral-explog024` | exp-log | `\int \frac{dx}{x(1+\ln^2 x)}` | full steps | 5 | numeric |
| 27 | `integral-trig046` | trig-powers | `\int \cos^2(2t)\,dt` | full steps | 7 | numeric |
| 28 | `limit-explog019` | exp-log-standard | `\lim_{x\to 0}\frac{\log_2(1+x)}{x}` | answer only | 0 | numeric |
| 29 | `derivative-quot021` | quotient | `\frac{d}{dx}\frac{\ln x}{x^2}` | full steps | 9 | passed |
| 30 | `integral-trig050` | trig-powers | `\int \cos^3(4x)\,dx` | full steps | 11 | numeric |
| 31 | `limit-invhyp005` | inverse-hyperbolic | `\lim_{x\to-\infty}\arctan x` | full steps | 1 | numeric |
| 32 | `integral-sub093` | u-substitution | `\int \frac{\ln x}{x\sqrt{1+\ln^2 x}}\,dx` | full steps | 5 | numeric |
| 33 | `derivative-mix016` | mixed | `\frac{d}{dx}\left(e^x\left(\sin x-\cos x\right)\right)` | full steps | 16 | passed |
| 34 | `limit-lh005` | lhopital | `\lim_{x\to 1}\frac{x\ln x}{x^2-1}` | full steps | 5 | numeric |
| 35 | `integral-abs001` | absolute-value | `\int_{-1}^{1}\|x\|\,dx` | full steps | 18 | numeric |
| 36 | `limit-seq024` | sequences | `\lim_{n\to\infty}\frac{2^{n}+n}{2^{n}-n}` | full steps | 6 | numeric |
| 37 | `integral-defsub023` | definite-substitution | `\int_{1}^{e}\frac{\sqrt{1+\ln x}}{x}\,dx` | full steps | 11 | numeric |
| 38 | `integral-tab020` | basic-table | `\int \left(\frac{1}{2}\right)^x dx` | full steps | 2 | numeric |
| 39 | `integral-spec018` | special-functions | `\int e^{x}\ln x\,dx` | full steps | 7 | numeric |
| 40 | `derivative-impl002` | implicit | `\frac{dy}{dx},\ x^3+y^3=6xy` | full steps | 25 | numeric |
| 41 | `integral-pow070` | power | `\int (3x-2)(2x+3)(x-1)\,dx` | full steps | 11 | numeric |
| 42 | `integral-tab029` | basic-table | `\int \frac{1}{x\sqrt{x^2-1}}\,dx` | full steps | 5 | numeric |
| 43 | `integral-parts001` | by-parts | `\int x e^x\,dx` | full steps | 8 | numeric |
| 44 | `derivative-chain055` | chain | `\frac{d}{dx}\cos^3\left(\sqrt{x}\right)` | full steps | 11 | passed |
| 45 | `integral-tab038` | basic-table | `\int e^{x+2}\,dx` | full steps | 2 | numeric |
| 46 | `integral-def037` | definite-basic | `\int_{1}^{4}\frac{(\sqrt{x}+1)^2}{\sqrt{x}}\,dx` | full steps | 11 | numeric |
| 47 | `integral-sub038` | u-substitution | `\int 3x^2\sqrt{x^3+2}\,dx` | full steps | 9 | numeric |
| 48 | `integral-tab040` | basic-table | `\int \frac{2^x}{3^x}\,dx` | full steps | 3 | numeric |
| 49 | `derivative-point005` | at-a-point | `\left.\frac{d}{dx}\ln\left(x^2+1\right)\right\|_{x=1}` | full steps | 15 | passed |
| 50 | `integral-trig021` | trig-powers | `\int \sin^2 x\cos^2 x\,dx` | full steps | 14 | numeric |

To make the same packet again (same label, same corpora, same commit): `PYTHONPATH=src python tools/review_packet.py --out build/review-packet` from `engine/`. The page shows each solution's answer, the corpus reference, the answer check and the step tree as `incal.report` does.

## Results

Not rated yet.
