# Relay notes for Erdos538.erdos_538 (prize: )


## Leg 2: fable  (07:42, 9 min, ended: exit)
File stats: proved lemmas 10, sorries 1, lines 115 (was 1 / 0 / 29)
# Erdos538.erdos_538 — notes_fable (leg 2, 2026-11-29, wt10)

## Target
Answer-type problem: give explicit `OMA.answer : ℕ → ℕ → ℝ` and prove
`∀ r, 2 ≤ r → maxMass r ~[atTop] OMA.answer r`. The asymptotic constant is an OPEN research problem
(erdosproblems.com/538 open). Only the order log N / log log N is known.

## State of proofs/Erdos538.erdos_538.lean
- The inherited file was a verbatim copy of the plby wrapper (import ErdosProblems.Erdos538.Proof, no
  OMA.solution, proves only the matching_order VARIANT). It never compiled here. Rewritten to the brief template.
- Now compiles by direct `lake env lean` (5.6 s) with ONE sorry: `OMA.core`
  (`maxMass r ~[atTop] OMA.answer r` for r ≥ 2). `OMA.solution` is `intro h; rw [h]; exact OMA.core`.
- Compiled helper lemmas (namespace OMA538, all sorry-free): admissible_empty, admissible_subset_Icc,
  mass_le_harmonic, bddAbove_masses, mass_le_maxMass, maxMass_le, maxMass_nonneg; and after OMA.answer:
  OMA538.answer_pos (0 < answer for r ≥ 2, N ≥ 3) and OMA538.core_of_bounds (GLUE, proved: eventual
  maxMass ≤ (1+ε)·answer and ≥ (1−ε)·answer for every ε > 0 give the IsEquivalent). So OMA.core is exactly
  the two one-sided asymptotic bounds; if the constant changes, only OMA.answer and answer_pos need editing.
- Lint trap: tools/lint.py rejects ANY line `open Erdos538` or `namespace Erdos538` in an answer-type file
  (reported as: OMA.answer may not use the problem's own definitions). Write Erdos538.X fully qualified.
- Lint now reports only: forbidden sorry.
- `OMA.answer r N = (r - 1) * log N / log (log N)` is a CANDIDATE ONLY (see below). Not submittable.

## Maths (paper only, nothing of this in Lean)
c_r := lim maxMass r N · log log N / log N, if it exists.
- Erdős: c_r ≤ r (double count (p, a), p ≤ P, against m = pa ≤ NP; take P = exp(log N / log log N)).
- New in this leg (sketch, believed correct): c_r ≤ r − 1. For a ∈ A and prime p, m = ap already has the child a,
  so at most r − 1 primes q | a, q ≠ p, have (a/q)p ∈ A. Sum 1/(ap) over a ∈ A, p ≤ N; with b = a/q and
  D_b = Σ_{q : bq ∈ A} 1/q: Σ_b D_b²/b ≤ (r−1)·mass·S(N) + mass·O(log log log N). Cauchy–Schwarz with
  Σ_b D_b/b = Σ_{a∈A} ω(a)/a and Σ_{b≤N} 1/b ≤ log N + 1, plus the large-deviation bound
  Σ_{a ≤ N, ω(a) < (1−ε) log log N} 1/a ≪ (log N)^{1−ε²/2}, gives mass ≤ (1+o(1))(r−1) log N / log log N.
  (So r = 1 has smaller order, matching the hypothesis r ≥ 2.)
- Lower bound known: only c·log N / log log N with c about 1/8192 (plby matching-order proof).
- Whether r − 1 is attained is unknown. The uniform analogue (k-graphs, every k+1 vertices span ≤ r edges,
  e.g. K4 minus an edge for k = 3, r = 2) has the same Cauchy–Schwarz bound and it is NOT sharp there.
  So the candidate answer may well be false. Existence of the limit is not known either.

## Exact remaining gap
`OMA.core`: the true asymptotic of maxMass. Needs (1) the right constant (open), (2) a sharp construction,
(3) the sharp upper bound in Lean (Mertens-type input; lemmas/src/Mertens.lean has explicit Mertens).

## Dead ends / do not repeat
- Porting plby Erdos538 (41 files, 6262 lines, 258 KB): proves only the variant with constants 2r and 1/8192;
  useless for the asymptotic. Do not port.
- Hash constructions (a ∈ A iff Σ g(p) ≡ 0 mod K, or log a in a window): number of children per parent is
  Poisson-distributed, so it cannot be capped at r without losing a constant; cannot give a sharp constant.
- answer := maxMass or any sSup/max over admissible sets: forbidden restatement.
- Reduction: impossible for answer-type targets (see memory answer-type-targets-no-reduction).
- tools2/oma_check.sh on a file with sorry only returns lint: forbidden sorry (may block on remote); use
  `cd /workspace/left-to-solve/repo/.oma/formal-conjectures && lake env lean <abs path>`.

RESULT: STALLED — blocker: the asymptotic constant of maxMass r N is an open problem.
