# ADR-0015: Answers that hold for some values of the parameters

**Status:** Accepted (2026-12-19)

## Context
The antiderivative check (docs/13 §3.5) samples every symbol, parameters
included, at both signs, and accepts an answer only if it is real wherever
the integrand is real. For a problem with parameters this rejects every
standard closed form:

- `∫dx/(a + b x²) = arctan(x√(ab)/a)/√(ab)` is real only for `ab > 0`; the
  `ln` form only for `ab < 0`. No elementary formula without cases is
  real for both. Rubi's own optimal answers have the same property.
- FriCAS answers such integrals with a **list**, one antiderivative per
  case on the parameters, and does not print the cases' conditions.
  Until now the list was discarded as "unsupported".

On the 1,200-problem Rubi sample most problems have parameters, so this
policy, not the engines, decided many failures.

Options considered:

1. **Treat parameters as complex constants** (accept any answer whose
   derivative matches): Mathematica's convention. It would show complex
   formulas for real problems with no warning.
2. **Assume every parameter positive** and say so: simple, but wrong for
   `∫dx/(a − b x²)`-type answers and silent about the other cases.
3. **Derive the conditions from the answer and verify under them**
   (chosen).

## Decision
- An answer may be verified **under conditions on the parameters**,
  derived mechanically from it (`checks.parameter_conditions`): `u > 0`
  for every radicand of an even root and every logarithm argument `u`
  that has parameters but not the variable. The verifier then samples
  only points where the conditions hold. It is as strict there as
  before: derivatives agree, and the answer is real wherever the integrand
  is real.
- Conditions are tried only after the unconditional check (and the
  `ln|u|` repair) failed because the answer is not real. An unsatisfiable
  set of conditions leaves too few sample points and so is never verified.
- The conditions travel with the answer: `Verified.conditions` →
  `OracleAnswer.conditions` → the gap step's `conditions_added` and the
  solution document's `conditions` (for answer-only solutions too). Every
  check in the pipeline (gap step, agreement of steps and oracle, the
  final comparison) runs under them. Where the oracle's conditions clash
  with the steps' own, the steps are judged on their own.
- Ranking: an answer that holds for all values beats a conditional one
  (`PENALTY_CONDITION` per condition), and one whose conditions hold when
  every parameter is positive beats one whose conditions do not
  (`PENALTY_UNUSUAL_CASE`).
- FriCAS case lists are read whole: the first case is the candidate, the
  others `Candidate.alternatives`. Every case is verified, under its own
  conditions; the best verified case is kept.

## Consequences
- `∫dx/(a + b x²)` now has an answer, shown with "a·b > 0". The other case
  (`ab < 0`) is not shown yet; showing every case needs a piecewise answer
  in the IR and the document (backlog).
- Verification statements read "… where a*b > 0" in the log and the
  document, so the restriction is never silent.
- The native rules still have no case analysis on parameter signs
  (docs/06 §2); this ADR covers oracle answers only.
