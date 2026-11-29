# Relay notes for Erdos856.erdos_856 (prize: )


## Leg 2: fable  (07:53, 6 min, ended: exit)
File stats: proved lemmas 9, sorries 2, lines 207 (was 0 / 2 / 16)
# notes_fable — Erdos856.erdos_856 (relay leg 2, fable, 2026-11-29 07:47 start)

## Verdict
STALLED. Blocker is mathematical, not Lean: this is an ANSWER-TYPE target for an OPEN problem.
Target: `f k =Θ[atTop] erdos_856.answer k` for every k >= 3 (upstream `erdos_856.answer := sorry`).
We must supply an explicit closed form with the Theta-order of f_k(N). That order is NOT known:
- Tang-Zhang (arXiv:2512.20055): (log N)^{b_k - o(1)} <= f_k(N) <= (log N)^{c_k + o(1)}, b_k < c_k.
  k = 3: exponents log 1.551 = 0.4389 and 3/2^(2/3) - 1 = 0.8898 (sunflower-free capacity bounds, open).
- For k >= 4 even c_k < 1 is equivalent to the open Erdos-Szemeredi sunflower conjecture (problem 857).
So no explicit OMA.answer is provable today. Statement is faithful for k >= 3 (no degenerate reading).

## Do NOT do (rule violation; lint + a person check the answer)
Defining OMA.answer as the finite max / sSup / Finset.sup of the harmonic sum over tuple-free sets
(restating f without the name Erdos856.f) breaks the answer rule (no choice / infimum / supremum of the
quantity asked for; no Erdos856.* in the answer). Deliberately not done.

## File state: proofs/Erdos856.erdos_856.lean (compiles, direct lake env lean, 6 s; 2 sorries)
Lint (wt11 tools/lint.py): only error is forbidden sorry. No double quotes. Statement and first import untouched.
Proved (all compile):
- OMA.not_tuple_of_card_lt   : card A < k -> no k-tuple
- OMA.valueSet_bddAbove      : value set bounded by full harmonic sum
- OMA.sum_le_f               : local copy of upstream API lemma
- OMA.f_nonneg (k >= 1), OMA.one_le_f (k >= 2, N >= 1), OMA.f_le_harmonic, OMA.f_mono (monotone in N)
- OMA.isTheta_of_two_sided   : eventual c*g <= f <= C*g, g >= 0, f >= 0  ==>  f =Theta g   (the glue)
- OMA.erdos_upper            : f k N <= 6k * log N / log log N eventually (adapted from merged upstream
                               erdos_upper by Joshua Copeland; CREDIT header in file)
- OMA.solution               : proved FROM OMA.core via the glue (no sorry of its own)
Sorries (2):
- `OMA.answer : ℕ → ℕ → ℝ := sorry`  (the unknown explicit order)
- `OMA.core`: exists c > 0, C with eventually c*answer <= f <= C*answer and answer >= 0.

## Exact remaining gap
An explicit g_k(N) with f_k(N) = Theta(g_k(N)) for every k >= 3, plus its proof. Open research problem.
If a real answer ever appears (paper or Lean), plug it into OMA.answer and prove OMA.core; nothing else changes.

## Dead ends
- Site 'claimed' flag (status_overrides, claimant 'other') names no paper or Lean path; DEBRIEF repo
  Nervous-Machine/DEBRIEF-math-erdos856 is a tier-zero record of a claim, unreachable offline. Nothing to copy.
- Merged variants (erdos_upper, tang_zhang_lower, three_lower, three_upper) only sandwich f with different
  exponents; porting the 1000-line ones adds bulk and cannot give Theta.
- Do not run tools2/oma_check.sh on the sorry file (remote queue can eat the whole leg); use lint.py + lake env lean.
