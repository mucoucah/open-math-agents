# Relay notes for wp-density-hypothesis-for-zeroes-of-the-riemann-zeta-function (prize: )


## Leg 2: fable  (05:25, 20 min, ended: no_progress_10m)
File stats: proved lemmas 44, sorries 1, lines 794 (was 0 / 1 / 10)
# notes_fable: wp-density-hypothesis-for-zeroes-of-the-riemann-zeta-function (leg 2, 29 Nov 05:09 CT)

STATUS: PARTIAL, compiles with exactly ONE sorry (dh_pointwise_open_core). Not accepted. Target is the
genuine (open) density hypothesis; do not expect a full proof from a relay leg.

## Approach
Inherited file was a bare sorry stub. Ported our own compiled work for the FC twin
DensityHypothesis.density_hypothesis_zeta_zeros (same statement; here zetaZeroCount is a Mathlib-only
finsum abbrev, defeq to a local OMA.DH2.zeroCountOn):
- N(T) = O(T log T) (xi growth + Jensen; credit @senamakel R1.H2) -> covers sigma <= 1/2 + eps/4.
- grid of mesh eps/4 + monotonicity in sigma -> uniform statement from pointwise-in-sigma statement.
- line Re s = 1 has no zeros -> sigma = 1 is free.

## What compiled (direct lake env lean, 10 s; all in namespace OMA.DH2)
zeroCountOn (def), analyticOrderNatAt_eq_zero_of_ne_zero, LogGrowth.*, Lambda0_logGrowth, xiZeta_growth,
zeroCountOn_le_of_jensen, analyticOrderNatAt_riemannZeta_eq_xiZeta, zeroCountOn_xiZeta_le,
zeroCountOn_riemannZeta_le_of_subset_strip (N(T) bound), zetaZeroSet_finite, dh_finite_zero_support,
dh_count_mono, dh_count_one, dh_pointwise (from core), dh_uniform, OMA.solution (= dh_uniform).

## Exact remaining gap (the only sorry)
theorem dh_pointwise_open_core :
  forall sigma, 1/2 < sigma -> sigma < 1 -> forall eps > 0, exists C > 0, forall T >= 2,
  (zeroCountOn riemannZeta {s | sigma <= s.re /\ s.re <= 1 /\ 0 < s.im /\ s.im <= T} : R)
    <= C * T ^ (2 * (1 - sigma) + eps)
This IS the density hypothesis at a fixed abscissa. Known only for sigma > 25/32 (Bourgain 2000),
open for 1/2 < sigma <= 25/32. Nothing in Mathlib gives any zero-density estimate.

## How to compile a partial (statement olean is not local)
python3 -I .oma/scratch/wpdh/build.py   # writes wpdh/full.lean (= proof file) and wpdh/compile.lean
cd /workspace/left-to-solve/repo/.oma/formal-conjectures && lake env lean /workspace/left-to-solve/wt11/.oma/scratch/wpdh/compile.lean
(compile.lean = statement text + proof body minus import; expect 2 sorry warnings: statement main + core)
Do NOT call oma_check.sh while a sorry remains (lint rejects, can block 15 min on the remote queue).

## Dead ends / do not repeat
- HINTS.md says copy an RH proof (leanprover-community/riemann-hypothesis, Alpoge). Not available
  locally, no network, unverified; even if real it would exceed the 512 KiB file cap. Under RH the core
  is trivial (no zeros with Re > 1/2), so that would be the only route to ACCEPTED.
- Splitting the core at 25/32 (as in FC twin R2) only raises the sorry count; both halves need
  large-value / zero-density machinery absent from Mathlib.

## Added 05:25 (leg ended at the 20 min cap)
- WARNING: a recursive grep over /workspace/left-to-solve/ext took 16 minutes (05:09 -> 05:25) and ate
  the rest of the leg. Never grep -r ext/ ; open known paths only.
- No local Lean proof of RiemannHypothesis found in ext/ (grep for a theorem of that type: no hits).
- UNEXAMINED lead: ext/openai-math/lean/ComparatorChallenges/QuasiRiemannHypothesis.lean (+ .json) and
  ext/openai-math/preprints/The-Quasi-Riemann-Hypothesis-*. Not read, not verified. If it really gives
  a zero-free half-plane Re s > theta with theta < 1, the core becomes trivial for sigma > theta
  (count = 0) but stays open on (1/2, theta]; it cannot close the target unless theta = 1/2.
- Proof file state: wpdh/full.lean == proofs file, one sorry at dh_pointwise_open_core, compiled 05:08.
