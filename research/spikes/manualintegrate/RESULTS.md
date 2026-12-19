# manualintegrate as an L2 step source: measured coverage

Question: where the native integral rules fail, does SymPy's
`manualintegrate` give step trees that we could translate into verified
steps (level L2, docs/13 §3.7)?

Method (`probe.py`, SymPy 1.14, run 2026-12-19):
1. Take every 4th of the Rubi-sample rows that the native rules did not
   solve in the parity baseline (`incal parity run`, progress log).
2. Run `integral_steps` on each with an 8 s limit.
3. Count the trees without a `DontKnowRule`.
4. Check each tree's answer with incal's antiderivative verifier.

```bash
PYTHONPATH=src python research/spikes/manualintegrate/probe.py parity.progress 120
```

| rows tried | complete trees | verified | timeouts | errors |
|---|---|---|---|---|
| 123 | 5 | 1 | 26 | 4 |

The one verified tree is a polynomial product,
∫(a+bx)³(A+Bx)(c+kx)⁴ dx. The native rules also solve it, but take 7 s to
expand it.

Decision: the adapter (about 60 rule-class templates) is deferred. Steps
for those rows come from the Rubi provider (L3) or from check derivations
(L1).
