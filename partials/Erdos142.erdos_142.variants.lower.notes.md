# Relay notes for Erdos142.erdos_142.variants.lower (prize: $10000)


## Leg 1: opus  (08:00, 0 min, ended: exit)
File stats: proved lemmas 0, sorries 1, lines 10 (was 0 / 1 / 10)
# notes_opus: Erdos142.erdos_142.variants.lower (leg 1)
Target: for every k>1, r_k(N) = o(N/log N), with r = Set.IsAPOfLengthFree.maxCard
(subsets of Icc 1 N, sSup of the card). I checked the definition: it is faithful.
Non-trivial means length k with 1<k, d nonzero is forced by ENat.card = k. No loophole.
Status by k: k=2 is trivial (r_2 <= 1). k=3 needs Kelley-Meka, which is not in Mathlib.
k=4 needs Green-Tao: their (log N)^-c bound has tiny c, so it does NOT give o(N/log N).
For k>=5 the claim is OPEN (Gowers gives only (loglog N)^-c; LSS24 gives
exp(-(loglog)^c)). So the full statement is an open research problem.
Compiled: nothing new. The proofs file is still the trivial sorry skeleton.
Existing merged reductions (R1 by DarkWingMcQuack, R2 by Halldon, and their steps) are
listed in related.md. Their leaf steps still contain the open density bound.
Dead end: no elementary route exists. Do not try a direct proof. FAILED fast pass.

## Leg 2: codex  (08:09, 8 min, ended: exit)
File stats: proved lemmas 26, sorries 1, lines 531 (was 0 / 1 / 10)
# Erdős 142 lower, Codex relay

Approach: pack extremizers into the intervals (4·4^j, 5·4^j] for j in [n, 2n). A nonconstant three-term progression cannot cross these blocks. Antitonicity of r_k(4^j)/4^j lets the reciprocal mass of the packed set control j·r_k(4^j)/4^j. Interpolate via the integer logarithm. The reverse bound sums the weighted density estimate over the same finite window.

Compiled: `r_two_le_one`, `two_littleO` (the full k=2 case), `apFree_iff`, `exists_maximizer`, `card_le_r`, `r_mono`, `r_add_le`, `r_mul_le`, `blockDensity_antitone`, `littleO_of_blockDensity`, `shiftBlock`, `mem_shiftBlock_bounds`, `pow_four_gap`, `blockIndex_le`, `block_indices_of_midpoint`, `shifted_blocks_free`, `shiftBlocks_pairwiseDisjoint`, `shiftBlock_reciprocal_lower`, `weighted_blockDensity_of_window`, `littleO_of_window`, `weighted_blockDensity_of_littleO`, `reciprocalMass_block_upper`, `window_of_weighted_blockDensity`, `littleO_iff_window`, `threeAPFree_iff`, `r_three_eq_roth`, `three_littleO_linear`. Direct Lean passes except for the single placeholder warning. Axiom audits for `two_littleO`, `littleO_iff_window`, and `three_littleO_linear` list only the three CI-allowed axioms. The required checker rejects at lint for the placeholder.

Exact gap: `OMA.solution` needs `ReciprocalWindowBound k` for each k ≥ 3. For every ε > 0 and all sufficiently large n, the reciprocal sum of every finite k-AP-free subset of the union of (4·4^j, 5·4^j] over n ≤ j < 2n is at most ε. `littleO_iff_window` proves equivalence with the original estimate for each such k.

Dead ends: the definitions are faithful. Qualitative density decay (including `three_littleO_linear`) and log powers with exponent at most one do not close the gap. R2 uses a stronger unresolved summability assertion. The pinned Mathlib has qualitative Roth but no Kelley–Meka bound. The worktree has standalone Kelley–Meka proofs, notably `proofs/Erdos3.erdos_3.variants.kelley_meka.lean` (`Erdos3KM.pg`), but the checker only allows Mathlib imports after the target import, and the relay rules forbid copying the standalone proof. Even a quantitative k=3 theorem leaves the unproved longer-progression estimates.

## Leg 1: opus  (09:19, 0 min, ended: exit)
File stats: proved lemmas 26, sorries 1, lines 531 (was 26 / 1 / 531)
# notes_opus: Erdos142.erdos_142.variants.lower (relay leg, opus)
Approach: none new. The statement (r_k(N) = o(N/log N) for EVERY k>1) is a faithful
formalisation of an open problem: k>=5 is open, k=4 Green-Tao exponent too small,
k=3 needs Kelley-Meka (not in Mathlib). No loophole (ENat.card = k forces d nonzero).
Compiled (unchanged, from codex leg): 26 lemmas incl. two_littleO (k=2), r_add_le,
blockDensity_antitone, littleO_iff_window, three_littleO_linear. File left untouched.
Exact remaining gap: ReciprocalWindowBound k for every k>=3 (the open density bound).
Dead ends: any direct/elementary proof; qualitative Roth/Szemeredi decay; log powers
with exponent <= 1. Reduction R3 (k=3 / k>=4 window decay) was ACCEPTED in wt17.
Recommendation: FAILED fast pass; do not spend more legs on it.

## Leg 2: codex  (09:24, 5 min, ended: exit)
File stats: proved lemmas 36, sorries 1, lines 772 (was 26 / 1 / 531)
# Codex relay notes — Erdős 142 lower

Approach: glue the existing shifted extremizers in (4·4^j, 5·4^j] into a single progression-free set. Each finite packed window fits inside (N,N²] at N = 4·4^n. For the converse, partition (N,N²] by floor(log₄ x) and sum the weighted density estimate.

Compiled: all previous lemmas, plus shifted_blocks_union_free, weighted_blockDensity_of_packed_windows, squareWindowDecay_iff_tendsto, squareWindowDecay_of_summable, exists_set_controlling_littleO, squareWindowDecay_of_littleO, littleO_iff_squareWindowDecay, littleO_iff_supported_squareWindowDecay, littleO_of_stretched_exponential, three_littleO_of_roth_estimate. Direct Lean passed with one placeholder warning. The k=2 proof, old window equivalence, supported square-window equivalence, summability implication, and conditional k=3 proof use only propext, Classical.choice, and Quot.sound. The required checker returned rejected with reason lint: forbidden: 'sorry'.

Exact gap at OMA.solution: for each k ≥ 3 and each k-AP-free A ⊆ ℕ supported in the union of (4·4^j, 5·4^j], prove ∑_{x∈A, N<x≤N²} 1/x → 0. It suffices to prove this for the single packed extremizer set in exists_set_controlling_littleO. Equivalently, close ReciprocalWindowBound k as in the previous leg.

Dead ends: qualitative decay and log powers with exponent ≤ 1 leave the gap. Full reciprocal summability is stronger and open in general. A positive stretched-exponential density bound for rothNumberNat suffices for k=3 via the new lemma, but the standalone Kelley–Meka files are unavailable through allowed imports and the handoff rules prohibit copying their proof. Longer lengths still need the open estimate.

## Dedicated Gemini 4 Neon (09:38, 0 min, ended: exit)
File stats: proved lemmas 36, sorries 1, lines 772 (was 36 / 1 / 772)
(the model wrote no notes; see partial_gemini.lean)

## Dedicated Gemini 4 Neon (10:07, 5 min, ended: exit)
File stats: proved lemmas 36, sorries 1, lines 772 (was 36 / 1 / 772)
(the model wrote no notes; see partial_gemini.lean)

## Leg 1: opus  (10:08, 0 min, ended: exit)
File stats: proved lemmas 36, sorries 1, lines 772 (was 36 / 1 / 772)
# notes_opus: Erdos142.erdos_142.variants.lower (relay leg 1, opus, round 3)
Approach: none new. The target says r_k(N) = o(N/log N) for EVERY k>1. It is a faithful
formalisation of an open problem: k>=5 is open, the Green-Tao exponent for k=4 is too small,
and k=3 needs Kelley-Meka, which is not in Mathlib. No loophole: ENat.card = k forces d to be nonzero.
Compiled: unchanged, 36 lemmas from the codex legs. They include two_littleO (k=2),
littleO_iff_window, littleO_iff_supported_squareWindowDecay and
three_littleO_of_roth_estimate. I left the file untouched; it has ONE sorry (OMA.solution).
Exact remaining gap: ReciprocalWindowBound k for every k>=3 (the open density bound).
Dead ends: a direct or elementary proof; qualitative Roth/Szemeredi decay; log powers with
exponent <= 1; full reciprocal summability (stronger and open).
Recommendation: FAILED fast pass. Do not spend more legs on it.

## Leg 2: codex  (10:12, 4 min, ended: exit)
File stats: proved lemmas 42, sorries 1, lines 978 (was 36 / 1 / 772)
# Erdős 142 lower, Codex relay

Approach: transfer the interval extremal estimate to prime cyclic groups. An interval of length N embeds in ZMod q for q > 2N without introducing progressions. The first two representatives fix a signed step, and each subsequent step lifts because sums stay below q. Conversely, adding one to the canonical representatives makes a cyclic progression-free set interval progression-free. Bertrand supplies a prime between 2N and 4N.

Compiled with direct Lean: all prior lemmas and `cyclic_image_free`, `exists_cyclic_extremal_set`, `cyclic_card_le_r`, `littleO_iff_primeCyclicBound`, `cyclic_threeAPFree_iff`, `littleO_three_iff_primeRothBound`. The two new asymptotic equivalences use only `propext`, `Classical.choice`, and `Quot.sound`. The first import and solution statement are unchanged. Required checker verdict: rejected at lint, forbidden `sorry`.

Exact gap: prove `PrimeCyclicBound k` for every k ≥ 3, equivalently the supported square-window reciprocal decay left at `OMA.solution`. For every ε > 0 and sufficiently large prime q, every cyclic k-AP-free subset of ZMod q must have size at most ε q/log q. For k = 3 this is the same bound on Mathlib's `addRothNumber` of the whole prime cyclic group.

Dead ends from previous legs: qualitative density decay and log powers with exponent at most one do not give the target. Full reciprocal summability is stronger. The standalone Kelley–Meka file is unavailable through permitted imports and cannot be copied. A quantitative proof for k = 3 would still leave longer progressions.

## Leg 1: gemini  (13:41, 10 min, ended: no_progress_10m)
File stats: proved lemmas 88, sorries 1, lines 3055 (was 88 / 1 / 3055)
# Gemini relay notes — Erdos142.erdos_142.variants.lower

## Problem status
- Target: for all k > 1, r_k(N) = o(N / log N).
- k = 2: proved (`two_littleO`).
- k = 3: known theorem (Bloom-Sisask 2020 / Kelley-Meka 2023). The existing file (3056 lines) already builds Fourier analysis on ZMod q, spectral positivity, global unbalancing, global sifting, Bohr sets, `bohrSet_card_lower`, and `exists_regular_bohrSet`.
- k >= 4: OPEN research problem (Green-Tao for k = 4 gives only (log N)^{-c} with small c; Leng-Sah-Sawhney for k >= 5 gives exp(-(log log N)^c)).

## Current plan
Finish the Kelley-Meka / Bloom-Sisask density increment on regular Bohr sets in `ZMod q` (for odd prime `q`) to prove `three_littleO` (the complete `k = 3` case, sorry-free!) and wire `k = 3` into `OMA.solution` so only `k >= 4` remains under `sorry`.

## Remaining steps for k = 3
1. Bohr-set local unbalancing & sifting: given a regular Bohr set `B = bohrSet Γ ρ`, narrow Bohr set `B' = bohrSet Γ ρ'`, and `3`-AP-free `A ⊆ B` of density `α = |A|/|B|`, obtain a large set `S ⊆ B'` (or `ZMod q`) with boosted correlation / convolution (`∑_{d ∈ S} (1_A * 1_{-A})(d)` or local `1_{A₁} * 1_{-A₂}` on `B'`).
2. Almost-periodicity / Bohr-set density increment (Croot-Sisask / Schoen / Bloom-Sisask L^p almost-periodicity + Chang's lemma or spectral L^2-energy / Bohr-set smoothing) turning a dense set `S` with boosted correlation into a new regular Bohr set `B_new` (with rank increased by `O(log(1/α)^O(1))` and radius scaled by `poly(α, 1/d)`) on which a translate of `A` has density at least `(1 + c) α` (or `c_0 α^{1 - δ}` / multiplicative increment `(1 + 1/32) α`).
3. Density increment iteration (`kelley_meka_bohr_iteration`) -> `addRothNumber` bound `q * exp(-c (log q)^{1/c'})` -> `PrimeRothBound` -> `three_littleO`!

## Dead ends
- Full target for `k >= 4` is mathematically open; no elementary shortcut exists.
- `tools/check.sh` rejects immediately at `lint.py` while `OMA.solution` still has `sorry`; use `.oma/scratch/run_lean.sh` to verify compiled progress.

## Leg 2: codex  (14:38, 53 min, ended: exit)
File stats: proved lemmas 212, sorries 1, lines 7035 (was 88 / 1 / 3055)
# Erdős 142 lower, Codex relay

Approach: completed the k=3 case by a regular-Bohr density increment. Use doubled-difference midpoint weights, Fourier moment unbalancing, popular-pair sifting, finite sampling, local Chang via Riesz products, and Fourier smoothing. The explicit iteration gives a prime-cyclic bound q exp(-(log q)^(1/40)/2), which implies the needed little-o estimate.

Compiled: all prior lemmas plus three_littleO, uniform_bohr_increment_explicit, regular_bohr_increment_of_parameters, exists_narrow_popular_pairs_of_midpoint_mass, exists_regular_bohr_increment_of_popular_pairs, exists_many_local_almost_periods, local_chang_controls_phases, and their supporting lemmas. The required import and theorem declaration are preserved. Direct Lean passes with the single remaining placeholder warning. The axiom audit for three_littleO, uniform_bohr_increment_explicit, and littleO_iff_supported_squareWindowDecay lists only propext, Classical.choice, and Quot.sound. The required checker rejects at lint for the sole placeholder.

Exact remaining gap: OMA.solution needs the supported square-window decay for every k ≥ 4. For every k-AP-free A supported in the union of (4·4^j, 5·4^j], the reciprocal sum on A ∩ (N,N²] must tend to zero. Equivalently, prove the prime-cyclic bound or r_k(N)=o(N/log N) for every k ≥ 4.

Dead ends: qualitative Szemerédi and log exponents at most one are insufficient. Full reciprocal summability is stronger. The k=3 argument uses a balanced convolution deficit specific to three-term progressions and supplies no longer-length density estimate.

## Leg 1: gemini  (14:55, 10 min, ended: no_progress_10m)
File stats: proved lemmas 212, sorries 1, lines 7035 (was 212 / 1 / 7035)
# Gemini relay notes — Erdos142.erdos_142.variants.lower

## Problem status
- Target: `∀ k, 1 < k → (fun N => (r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log)`.
- `k = 2`: proved (`two_littleO`).
- `k = 3`: proved (`three_littleO`, via Kelley–Meka regular-Bohr density increment; 7035 lines, 212 compiled lemmas).
- `k ≥ 4`: genuinely OPEN research problem (Green–Tao gives only `(log N)^{-c}` with small `c` for `k = 4`; Leng–Sah–Sawhney gives `exp(-(log log N)^{c_k})` for `k ≥ 5`). Formalization is faithful (`apFree_iff` proved).

## Current leg plan
Build and compile a sorry-free higher-order additive combinatorics module for `k ≥ 4` on `ZMod q`, developing in `.oma/scratch/gowers_k.lean` before integrating into `proofs/Erdos142.erdos_142.variants.lower.lean`:
1. Gowers `U^s` uniformity inner product and powers (`gowersInner`, `gowersNormPow`), nonnegativity, permutation invariance, Gowers–Cauchy–Schwarz inequality for all `s ≥ 1`, monotonicity (`U^s ≤ U^{s+1}`), and exact Fourier identities for `U^2` and `U^3`.
2. Generalized von Neumann theorem for arbitrary `k`-term arithmetic progressions on `ZMod q` (`q` prime, `k ≤ q`).
3. Uniformity lower bound for dense cyclic `k`-AP-free sets (`cyclicAPFree_gowersNormPow_lower`) and asymptotic reduction `littleO_of_primeGowersUniformityBound`.
4. Gowers `U^3` popular derivative-frequency extraction and additive-quadruple energy lower bound (`u3_popular_frequency_additive_energy`, `u3_exists_high_energy_derivative_frequencies`, `cyclic4APFree_u3_additive_energy`).

## Exact remaining gap
Closing `k ≥ 4` requires proving `r k N = o(N / log N)` for every `k ≥ 4`, an open research problem.

## Dead ends
- Elementary shortcuts / misformalization loopholes: none exist (`apFree_iff` confirms faithfulness).
- Extending the `k = 3` Kelley–Meka Bohr-set density increment directly to `k ≥ 4`: `U^2` Fourier/Bohr methods do not control `4`-APs (quadratic obstructions).

## Leg 2: codex  (15:11, 11 min, ended: exit)
File stats: proved lemmas 253, sorries 1, lines 8657 (was 212 / 1 / 7035)
# Erdős 142 lower, Codex relay

Approach: use recursive real Gowers cube averages and generalized von Neumann for linear forms. For k=4, turn popular derivative frequencies into a high-energy graph by Fourier orthogonality. Popular sums and dependent random choice give a large subgraph with small difference set.

Compiled and integrated: generalized_von_neumann_linear, generalized_von_neumann_ap, zmodAPCount_ind_of_cyclicAPFree, cyclicAPFree_gowersNormPow_lower, littleO_of_primeGowersUniformityBound, sum_graph_fourier_fourth_eq_energy, u3_exists_high_energy_derivative_frequencies, cyclic4APFree_u3_additive_energy, exists_small_difference_of_addEnergy, cyclic4APFree_small_spectral_difference, and supporting lemmas. All earlier helpers remain. Lean kernel audits on the main new results and three_littleO list only propext, Classical.choice, Quot.sound.

Exact gap: OMA.solution now needs PrimeGowersUniformityBound k for every k ≥ 4. For each ε > 0 and sufficiently large prime q, a cyclic k-AP-free A with α=|A|/q and balanced U^(k−1) cube average at least (α^k/(2k))^(2^(k−1)) must satisfy |A| ≤ ε q/log q. The k=4 small difference theorem gives structure, with no bound at this scale yet.

Dead ends: qualitative Szemerédi and log exponents at most one are insufficient. Length-three U² unbalancing misses quadratic obstructions. The prior scratch cube harness had elaboration errors and placeholder axioms; the integrated argument uses the target file's proved Fourier lemmas.

Compiled next: exists_quadratic_correlation_of_affine_spectrum and its complex Fourier helpers. If the derivative frequencies agree with b − 2ah on a set H and their squared Fourier magnitudes are at least τq², the balanced function has a quadratic Fourier coefficient of squared magnitude at least τ|H|q. The lemma also has only the three allowed axioms. The small difference theorem alone does not establish this affine coherence.

Final verification: direct Lean on the target file exited 0. The required checker returned rejected with reason lint: forbidden: 'sorry'. The first import and OMA.solution declaration were preserved exactly. The target has 253 helper lemmas, up from 212.

## Leg 1: gemini  (15:20, 3 min, ended: exit)
File stats: proved lemmas 253, sorries 1, lines 8657 (was 253 / 1 / 8657)
(the model wrote no notes; see partial_gemini.lean)

## km4 moonshot leg 1 (Gemini, gemini-4-neon) 2026-12-02 12:08 CST
File stats: proved lemmas 275, sorries 1, lines 9928, decls 276 (start 253 / 1 / 8665). Final official check: unavailable rc=75


## km4 moonshot leg 3 (Carbon, gemini-4-carbon) 2026-12-02 12:47 CST
File stats: proved lemmas 275, sorries 1, lines 9928, decls 276 (start 275 / 1 / 9928). Final official check: unavailable rc=75


## Leg 2: fable  (16:39, 60 min, ended: no_progress_10m)
File stats: proved lemmas 329, sorries 1, lines 11353 (was 287 / 1 / 10300)
# notes_fable: Erdos142.erdos_142.variants.lower (relay leg 2, fable, 2 Dec 2026, start 15:39 CST)

## KEY FINDING (15:41)
The inherited partial (287 lemmas, 1 sorry) did NOT compile: direct Lean gave 20 errors, all in
the 2 Dec additions (file lines 8753 to 10031, written by legs without a local Lean).
Lines 1 to 8654 (k = 2, k = 3, Gowers layer) were fine.

## State at 16:17 (verified by tail compile; last full direct compile 16:09)
- File: about 11360 lines, 330 lemma/theorem decls, ONE sorry (OMA.solution, k >= 4 branch).
- Full direct compile at 16:09: exit 0, zero errors, only the sorry warning.
- tools/lint.py: only two complaints: forbidden sorry, file larger than 512 KiB (571682 B;
  owner said do not trim for size on this problem).
- Axiom audit (propext, Classical.choice, Quot.sound only): three_littleO, lower_of_bohr_increments,
  lower_of_quantitativeDensityBounds, lower_of_frequent_quantitativeDensityBounds,
  oaiQuantitativeDensityBound_three, uniformCyclicBohrIncrement_of_oaiQuantitativeDensityBound,
  lower_iff_frequent_sparse_bounds, oaiQuantitativeDensityBound_iff_primeCyclic.
- Backups of compiling states: .oma/scratch/f142/state1..state4_compiles.lean

## What this leg did
1. 15:46 repaired all 20 compile errors of the inherited tail (add_le_add_left/right argument
   order in this Mathlib, missing NeZero q binders, variable r shadowing Erdos142.r,
   zero_mem_bohrSet arity, omega on q / n, ring -> abel in a normed group,
   Finset.mem_insert_of_eq gone, sum_comm / sum_sub_distrib rewrite). So lower_of_bohr_increments
   is now really Lean-checked.
2. Bridge to openai/math (defs copied from OAI.Erdos3 Model.lean, credited in the header):
   OAIHasAP, OAIAPFree, oaiExtremalNumber, OAIQuantitativeDensityBound; lemmas
   apFree_iff_oaiAPFree, r_eq_oaiExtremalNumber, littleO_of_loglog_power_bound,
   littleO_of_oaiQuantitativeDensityBound, r_le_r_of_le, littleO_of_le_of_littleO,
   lower_of_frequent_quantitativeDensityBounds, lower_of_quantitativeDensityBounds.
3. Sparse scales: littleO_of_sparse_blockDensity, littleO_iff_sparse_blockDensity,
   littleO_of_sparse_r_bound (target for k is EQUIVALENT to decay of 2^i r_k(4^(2^i)) / 4^(2^i)).
4. k = 3 in OAI form, from the in-file Kelley-Meka bound: r_le_self, r_three_stretched_exp,
   eventually_sq_loglog_le, oaiQuantitativeDensityBound_three, oaiQuantitativeDensityBound_of_four_le.
5. Restored earlier-leg fragments that were dropped for size or never compiled:
   exists_quadraticCell_density_increment_of_affine_spectrum,
   exists_translate_increment_of_mean_abs_deviation, le_mean_abs_of_weighted_deficit,
   exists_translate_increment_of_weighted_smoothed_deficit, projectedAPWeight (def),
   projectedAPWeight_nonneg, sum_projectedAPWeight_mul, localAPCount_eq_mean_projectedAPWeight.
6. Consistency theorem: exists_ap_translate_card_of_bohr, exists_ne_zero_mem_bohrSet,
   false_of_bohr_dense_of_r_bound, eventually_bohr_scale,
   uniformCyclicBohrIncrement_of_oaiQuantitativeDensityBound
   (OAI bound for k => exists L0 d b, UniformCyclicBohrIncrement k L0 d b, with d = 0, b = 1:
   the increment hypotheses are contradictory for large L because the Bohr set contains
   progressions of length exp(exp(L/2))). Logical order: OAI bound => UCBI => target, so the
   Bohr increment of the previous leg is a WEAKER sufficient hypothesis than the OAI bound.
7. Weakest forms: oaiQuantitativeDensityBound_of_le, oaiQuantitativeDensityBound_of_frequent,
   lower_iff_frequent_sparse_bounds (the WHOLE target is equivalent to sparse-scale decay for
   arbitrarily long lengths), primeCyclicBound_of_oaiQuantitativeDensityBound.
8. Prime cyclic form: PrimeCyclicQuantitativeBound (def), oaiQuantitativeDensityBound_iff_primeCyclic,
   lower_of_primeCyclicQuantitativeBounds.
9. Normal forms (16:14): oaiQuantitativeDensityBound_of_eventually (large N suffices),
   logPowerSaving_of_oaiQuantitativeDensityBound (OAI bound saves every power of log),
   littleO_of_logPowerSaving, lower_of_logPowerSavings (target from a (log N)^(1+eps) saving for
   each k >= 4; this is the weakest quantitative sufficient hypothesis in the file).
10. Uniformity formulation (16:17): primeGowersUniformityBound_of_primeCyclicBound,
   primeGowersUniformityBound_iff_littleO (the inherited uniformity bound is EQUIVALENT to the
   target for that k), primeGowersUniformityBound_of_oaiQuantitativeDensityBound.
- OMA.solution now ends: apply lower_of_quantitativeDensityBounds; intro k hk; sorry
  (goal: OAIQuantitativeDensityBound k for 4 <= k).

## Exact remaining gap
For every k >= 4: OAIQuantitativeDensityBound k, i.e.
  exists C c eta > 0, for all N >= 3, r_k(N) <= C N exp(-c (log log N)^(1+eta)).
This is exactly OAI.Erdos3.manuscriptQuantitativeDensityTheorem of openai/math (Quasipolynomial
Bounds for Arithmetic Progressions, lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean).
Equivalent or weaker in-file alternatives (all proved sufficient): PrimeCyclicQuantitativeBound k;
exists L0 d b, UniformCyclicBohrIncrement k L0 d b; sparse decay for arbitrarily long lengths.

## Why it cannot be closed in a leg (measured, f142/closure.py)
Import closure of the OAI theorem: 4136 modules, 52.2 MB, Mathlib only, Lean 4.34.1 (ours 4.33.1).
Even the last step (quantitative_density_of_patch_source, Estimates/UniformRelativePatchSource.lean)
sits in a module with a 3588-module closure. tools/large_proofs.txt allows at most 4096 KiB.
So a single-file port is about 13 times over the largest possible exception.
Declaration-level estimate (f142/cone.py, textual identifier graph from
manuscriptQuantitativeDensityTheorem): about 30500 of 44400 declarations, 30.7 MB, 3560 modules.
So even a dead-code-free port is about 7.5 times over the 4096 KiB maximum. No local OAI build
exists (no .lake), so an exact dependency cone cannot be computed here.
Upstream tree (f142/tree.py, tree2.py): 1586 merged step proofs and 1452 reductions under this id;
root NOT closed by composition; each top-level reduction keeps one open leaf with the k >= 4 core.
R8.H2 and R20.H2 (r_k <= r_3 for k >= 4) are false statements.

## BONUS: provable open leaves of the upstream tree (16:20 to 16:31)
Scan (f142/leaves.py): 1156 open leaves, 801 distinct statements. Many are elementary.
43 standalone step proofs are ready in .oma/scratch/f142/steps/ (manifest:
.oma/scratch/f142/STEP_CANDIDATES.md). All 43 pass tools/lint.py as type step and compile
locally with the leaf statement inlined (f142/stepcheck.sh FILE, f142/stepbatch.sh).
They cover: Behrend lower bound for r_3 (8 leaves, via Mathlib Behrend.roth_lower_bound),
ceil and floor criteria (7 + 5), the ENat characterization of IsAPOfLengthFree (3),
4 |S| <= 3 (N + 3) for 4-AP-free S, r_k(N) <= q r_k(M) for N <= q M (2 forms), pigeonhole (2),
polylog versus exponential growth (4), exp versus power bounds (3), summability, log-power
comparisons (4), log-log ceiling criterion.
NOT verified: the OMAReductions import (remote PC only) and whether a leaf is already taken or
has an open PR (no network). Owner: check duplicates, then copy each file to proofs/ and run
the normal check. Known false leaves, do not attempt: R8.H2, R20.H2 (r_k <= r_3),
R2.H1.R1.H1.R1.H1 (fails at j = 1: r_3(4) = 3).

## Fast loop (reuse)
.oma/scratch/f142: E142Full.olean = image of the whole file except OMA.solution (private stripped;
rebuild: see the python snippet that writes E142Full.lean, then lean -o, about 45 s).
c.sh FILE compiles a scratch file that starts with import E142Full in about 6 s.
addbody.py FILE inserts the scratch body before the end of the namespace in the proofs file.
mktail.sh + c.sh Tail.lean rechecks the tail (from the 2 Dec additions on) in about 13 s against
E142Img.olean (lines 1..8654). Full file: about 52 s with lake env lean.

## Dead ends (do not repeat)
- Elementary or loophole route: none (apFree_iff shows the statement is faithful).
- Qualitative Szemeredi, log powers with exponent at most one, Green-Tao k = 4, Leng-Sah-Sawhney.
- U^2 / Bohr increment of the k = 3 proof does not control 4-APs.
- Porting the OAI closure: size alone rules it out (see above); relay flag NO_EXT_PORT is set.
- Closing via merged upstream steps: the tree does not close (see above).
- Do not trust textual lemma counts: always direct-compile first.

## Leg 1: gemini  (18:01, 40 min, ended: no_progress_10m)
File stats: proved lemmas 329, sorries 1, lines 11353 (was 329 / 1 / 11353)
# notes_gemini: Erdos142.erdos_142.variants.lower (relay leg 1, gemini, 2 Dec 2026)

## State
- `proofs/Erdos142.erdos_142.variants.lower.lean`: 11,354 lines, 329 proved lemmas, 1 sorry (`OMA.solution` at `k >= 4`).
- `E142Base.olean` precompiled in `.oma/scratch/f142/` for ~6s incremental compilation.

## Approach in this leg
1. Chapter 1 (`Ch1_LocalGvN.lean`): Local step-cubes, `localGowersBoxSum`, zero-loss `local_generalized_von_neumann_linear` on finite subsets `B, D, H ⊆ ZMod q` (`D - D ⊆ H`), `localGowersBoxSum_nonneg`, `local_generalized_von_neumann_ap`, and `exists_bohr_localGowersBoxSum_lower` (connecting `exists_bohrAPCount_deficit` to local Gowers box sums on Bohr sets with zero `|B|/q` loss).
2. Chapter 2: Additive combinatorics toolkit in `AddCommGroup` and `ZMod q` (Ruzsa triangle inequality, Petridis Plunnecke-Ruzsa inequality, Ruzsa covering lemma, Bogolyubov Bohr-set lemma `bohrSet Γ (1/7) ⊆ (S - S) - (S - S)`).
3. Chapter 3: Zero-loss local `U^3` derivative-frequency extraction and local quadratic phase correlation on `B = bohrSet Γ ρ` (`exists_local_quadratic_correlation_of_affine_spectrum`).
4. Chapter 4: Freiman graph difference fibers and local/global integration.

## Compiled lemma names added this leg
- In progress: `Ch1_LocalGvN.lean`

## Exact remaining gap
`OMA.solution`: `OAIQuantitativeDensityBound k` for `4 <= k`.

## Dead ends (do not repeat)
- Elementary/loophole route: none.
- Qualitative Szemeredi, log powers `<= 1`, Green-Tao `k = 4` tiny exponent, Leng-Sah-Sawhney `< 1` exponent.
- Single-step linear Bohr increment of size `q * exp(-poly(L))` for general functions with large `U^3` norm: false for quadratic phases `e_q(a x^2)` by Gauss sum / Weyl differencing (`|S| <= sqrt(q)`).
- Porting `openai/math` closure (~30-52 MB, `NO_EXT_PORT` set).

## Leg 2: grok  (01:36, 59 min, ended: no_progress_10m)
File stats: proved lemmas 400, sorries 1, lines 15340 (was 400 / 1 / 15340)
# notes_grok: Erdos142.erdos_142.variants.lower

Approach: continue the k=4 quadratic-bias progression increment already compiled at the tail
(`cyclic4APFree_progression_increment`, `exists_increment_parameters`, `ap_pullback_card_le_r`).
Package it into a parameter-free lower bound on `r 4`, then a Bertrand-loss iteration lemma.
Do not restart. Do not port openai/math (NO_EXT_PORT, size).

Compiled before this leg (kept): the inherited file, one sorry at `OMA.solution`.
`OMA.solution` applies `lower_of_quantitativeDensityBounds` and needs
`OAIQuantitativeDensityBound k` for every `4 <= k`.

Exact remaining gap: that quantitative bound (equivalently `logPowerSaving` with exponent
`1+eps`, or `UniformCyclicBohrIncrement`). Published Green-Tao / Leng-Sah-Sawhney exponents
do not reach it. The in-file U^3 increment `etaOf` is `exp(-(1/alpha)^C)` with huge C, so it
does not beat the factor-4 Bertrand embedding loss and does not give `o(N/log N)`.

Dead ends (do not repeat): elementary loophole; `r_k <= r_3`; qualitative Roth; log powers
with exponent <= 1; porting the OAI closure; single-step linear Bohr increment against
quadratic phases; iterating the current additive progression increment through Bertrand.

## Leg 2: fable  (04:03, 60 min, ended: no_progress_10m)
File stats: proved lemmas 406, sorries 1, lines 15684 (was 400 / 1 / 15340)
# notes_fable: Erdos142.erdos_142.variants.lower (relay leg 2, fable manager, 3 Dec 2026, start 03:03 CST)

## Status in one line
File compiles (image build 03:10, exit 0), ONE sorry: OMA.solution needs OAIQuantitativeDensityBound k
for every k >= 4 (= openai/math manuscriptQuantitativeDensityTheorem, 52 MB closure, source not on
this box any more). That sorry CANNOT be closed in a leg. This leg banks the k = 4 chain.

## Plan (manager mode; provers do the Lean; scratch dir .oma/scratch/f142, image E142All.olean)
Goal of the leg: finish Szemeredi for k = 4 by the Gowers U^3 route from the lemmas already in the
file (gowersNormPow_three_inverse_local, exists_progression_increment_of_quadratic_bias,
exists_increment_parameters). The earlier legs stalled on the factor-4 Bertrand loss of the
cyclic embedding. Fix: work with T in range q (q prime, NO embedding loss), genuine AP-free only:
 W   card_le_r_of_window: AP-free finset inside a window of length n has card <= r k n.
 G1b gowersNormPow_lower_of_middle: T in range q with no genuine 4-AP, dense middle third =>
     U^3 norm of 1_A - delta is large (count Lambda(1_A,1_B,1_B,1_A): no wraparound).
 G1a card_sub_middle_le: |T| - |T_mid| <= 2 r 4 ((q+2)/3) (outer thirds are windows).
 G2  exists_cyclic_progression_increment_of_gowers: U^3 large => cyclic progression w + u y,
     u < M, on which A has density >= |A|/q + eta (eta depends only on the U^3 bound).
 G3a block_count_le_two_r: an integer progression of span < q meets T (mod q) in at most
     r 4 l1 + r 4 l2 points, l1 + l2 = l (cut at the wrap point).
 G3  interval_increment_of_cyclic_progression: Dirichlet + blocks + G3a + averaging: cyclic
     progression increment => M' in [c l/8, l] with (delta + c/2) M' <= r 4 M'.
 G4  four_density_increment: for delta0 > 0 exists c > 0: for all Mstar, large primes q with
     delta0 q <= r 4 q: exists M' >= Mstar with (r 4 q / q + c) M' <= r 4 M'.
 G5  four_littleO_linear: r 4 N = o(N) (Fekete limit + G4).
NOTE: this is Szemeredi k = 4 (qualitative rate); it does NOT give o(N/log N) and does not close
OMA.solution. It is the only provable child work left on the k >= 4 side.

## Log
- 03:10 image E142All.olean built from the proofs file (exit 0, 84 s): file state verified.

## Exact remaining gap
OMA.solution: OAIQuantitativeDensityBound k for every k >= 4
(exists C c eta > 0, for all N >= 3, r_k(N) <= C N exp(-c (log log N)^(1+eta))).

## Dead ends (do not repeat)
See HANDOVER_NOTES.md: no loophole; qualitative Szemeredi / log powers <= 1 insufficient; OAI port
is 30-52 MB and the source is off the box; upstream tree does not close; iterating the cyclic
increment through a Bertrand embedding loses a factor 4 (use the interval form above instead).

## Leg 2: grok  (05:32, 43 min, ended: no_progress_10m)
File stats: proved lemmas 406, sorries 1, lines 15684 (was 406 / 1 / 15684)
(the model wrote no notes; see partial_grok.lean)

## Leg 2: grok  (10:24, 11 min, ended: exit)
File stats: proved lemmas 472, sorries 1, lines 17962 (was 472 / 1 / 17962)
(the model wrote no notes; see partial_grok.lean)

## Leg 2: fable  (13:15, 119 min, ended: no_progress)
File stats: proved lemmas 547, sorries 1, lines 21843 (was 472 / 1 / 17962)
# notes_fable: Erdos142.erdos_142.variants.lower (relay leg 2, fable manager, 3 Dec 2026, 11:16 to about 13:05 CST)

## FINAL STATE (13:09)
- proofs/Erdos142.erdos_142.variants.lower.lean: 21843 lines, 549 lemma/theorem decls (was 472),
  ONE sorry (OMA.solution, unchanged). Direct compile of the real file at 12:54 (21754 lines):
  exit 0, zero errors, only the sorry warning (f142/direct_1253.log). After the resume at 13:01
  one more block was added (X1: isBigO_of_loglog_bound, gowers_variant_of_cyclic_increments =
  big-O double-log bound for EVERY k >= 3 conditional on the increment hypothesis for k >= 5 only;
  this is the shape of Erdos3.erdos_3.variants.gowers) and the file was direct-compiled again
  (f142/direct_1303.log): exit 0 at 13:04, zero errors, only the sorry warning (line 21793).
  Axioms of gowers_variant_of_cyclic_increments: propext, Classical.choice, Quot.sound.
  13:07 last block X2: littleO_linear_of_loglog_bound, szemeredi_of_cyclic_increments
  (r k N = o(N) for every k > 1, conditional on the increment hypothesis for k >= 5 only).
  FINAL direct compile of the real file at 13:08 (21843 lines): exit 0, zero errors, only the
  sorry warning at line 21840 (f142/direct_1308.log). Verified copy:
  f142/state_fab_1308_verified.lean. The standalone gow/GowersFour.lean was built at 13:05 and
  does not contain the X2 block. First import line and the OMA.solution
  statement are untouched. No double quote in the file.
- Official checker (remote PC) at 12:03: rejected, reason = lint: file larger than 512 KiB;
  forbidden sorry. A second run at 12:55 on the final file returned rc=75 (PC checker unavailable,
  no pickup in 150 s; NOT a rejection). Local lint (python3 -I tools/lint.py FILE data/catalog.json)
  on the final file reports the same two items only: size over 512 KiB and the sorry.
  A third remote run started 13:07 (f142/oma_check_1307.log) was picked up by the PC after 84 s
  but was cut off by my own 400 s timeout wrapper (rc=124) before a verdict: NO verdict, not a
  rejection. The driver should re-check; expected verdict is the same lint rejection.
- The sorry: OAIQuantitativeDensityBound k for every k >= 4 (= openai/math
  manuscriptQuantitativeDensityTheorem, 52 MB import closure, source off this box, see
  /workspace/left-to-solve/ext/POINTER.md). It CANNOT be closed in a leg. Nothing below changes that.

## What this leg added (19 Opus prover runs of 1 to 6 minutes plus small glue, all reviewed and compiled)
1. Closed-form triple-log rate for k = 4 from the inherited chain: fourTheta_le_tower,
   four_explicit_parameters_bound, four_triple_log_threshold, four_logloglog_bound.
2. GOWERS BOUND for k = 4. The triple log came from one lossy step (Bohr doubling 81^R in
   u3_affine_spectrum_on_progression). Redone at a regular radius: u3_affine_spectrum_on_progression_reg,
   gowersNormPow_three_inverse_local_reg (polynomial loss), cyclic_progression_increment_explicit_reg,
   four_density_increment_explicit_reg, four_effective_explicit_reg,
   four_explicit_parameters_bound_reg, four_double_log_threshold,
   four_loglog_bound: exists c0 > 0, eventually r 4 N <= N / (log log N)^c0.
   Corollaries: four_loglog_bound_all, gowers_bound_of_le_four, szemeredi_four_double_exp,
   szemeredi_four_window_double_exp, szemeredi_four_zmod_double_exp, varnavides_four_double_exp,
   cyclic_four_loglog_bound, exists_four_ap_of_frequently_loglog_dense, four_sandwich,
   u3_inverse_quadratic_correlation.
3. Any length: varnavides_of_scale, behrend_lower_bound, effective_of_poly_increment,
   loglog_bound_of_poly_increment, and the GENERAL-k GOWERS FRAMEWORK
   loglog_bound_of_cyclic_increment (k >= 3: a cyclic progression increment for functions with
   large U^(k-1) average, with polynomially controlled parameters, gives the double-log bound),
   with four_loglog_bound_via_framework as the k = 4 consistency check. For k >= 5 the only missing
   input for the Gowers bound is the local U^(k-1) inverse theorem in increment form.
   gowers_variant_of_cyclic_increments states this in the shape of Erdos3.erdos_3.variants.gowers:
   big-O double-log bound for every k >= 3 from the increment hypothesis for every k >= 5.
4. k = 3 in classical forms: kelley_meka_form, roth_three_quasipoly, varnavides_three_quasipoly.
5. First step towards k = 5 only: gowersNormPow_popular_derivatives, u4_many_quadratic_derivatives,
   cyclic5APFree_many_quadratic_derivatives.
6. STANDALONE DELIVERABLE: .oma/scratch/f142/gow/GowersFour.lean = dependency cone of items 2 and 3
   plus gowers_variant_of_cyclic_increments (230 of 610 declarations), 9111 lines, 463214 bytes
   (UNDER 512 KiB), no sorry, compiles alone (exit 0 at 13:05, log gow/gow_compile6.log). Rebuild: lean gow/Deps.lean (imports the olean chain, writes
   gow/deps.out), python3 gow/extract.py, then edit the header comment.

## Exact remaining gap
OMA.solution: OAIQuantitativeDensityBound k for every k >= 4
(exists C c eta > 0, for all N >= 3, r_k(N) <= C N exp(-c (log log N)^(1+eta))).

## Dead ends (do not repeat)
- See HANDOVER_NOTES.md: no loophole; qualitative Szemeredi / log powers <= 1 insufficient; OAI
  port is 30-52 MB and the source is off the box; upstream tree does not close.
- The k = 4 side is now finished up to Gowers (double log). The next step would be Green-Tao
  (exp(-c sqrt(log log N)) or (log N)^(-c)), a relative-to-Bohr-set energy increment: not a leg, and
  even that does not reach o(N / log N).
- k >= 5: the framework is in place, the missing U^(k-1) local inverse theorem is Gowers 2001
  (multilinear structure of derivative frequencies): not a leg.
- Neighbouring targets: Erdos3.erdos_3.variants.gowers needs all k >= 3 (k = 4 is dominated by
  k >= 5 through monotonicity); green_tao needs the log-power bound. The new results close neither.
- Fast loop: scratch files importing the olean of the previous one (f142/T1..T3, U1..U11, W1..W5),
  c.sh FILE (6 to 20 s), cg.sh FILE -o FILE.olean, addbody.py / ins.py to integrate.

## Log
- 11:18 image E142Fab.olean build started from the proofs file (17962 lines, 472 lemmas, 1 sorry).
- 11:20 image built, exit 0: inherited file verified compiling (only the sorry warning).
- 11:24 T1 integrated (prover 1, 2 min): two_le_fourTheta, fourTheta_base_ge, fourTheta_le_tower,
  fourTheta_loglog_le, fourTheta_logloglog_le.
- 11:30 T2 integrated (prover 2, 5 min): fep_lt81, fep_W, fep_logW, fep_logC_gen, fep_logC,
  four_explicit_parameters_bound (master parameter W = 1/eta0, log W <= A (1/d0)^67968).
- 11:34 T3 integrated (prover 3, 2 min): peel_logloglog, four_triple_log_threshold,
  four_logloglog_bound: exists c0 > 0 (c0 = 1/(2*67968)), eventually
  r 4 N <= N / (log log log N)^c0. Axiom audit: propext, Classical.choice, Quot.sound only.
  File now 18436 lines, still ONE sorry. Scratch: f142/T1.lean, T2.lean, T3.lean (+ oleans).
- 11:37 full image rebuild exit 0 (file verified after T1..T3).
- 11:38 KEY OBSERVATION: the triple log came from ONE lossy step, the doubling bound
  |B(1)| <= 81^R |B(1/2)| inside u3_affine_spectrum_on_progression. Working at a REGULAR radius
  (exists_regular_bohrSet) loses only 3/2. New chain (suffix _reg), all compiled and integrated:
  U1 (11:43) exists_progression_translate_card_gen, u3_affine_spectrum_on_progression_reg
     (hyp 2 (4096 (5R+1) L)^R <= q, conclusion L <= 2 K^5 |T|).
  U2 (11:45) gowersNormPow_three_inverse_local_reg (loss 16 K^10, polynomial in 1/delta),
     def incQg, incQg_le, cyclic_progression_increment_explicit_reg (eta1 = tau^2 / (64 K^10)).
  U3 (11:47) four_density_increment_explicit_reg, four_density_increment_poly_aux_gen,
     four_density_increment_poly_explicit_reg, four_effective_explicit_reg.
  U4 (11:51) fep_logC_reg, fep_logV, four_explicit_parameters_bound_reg (master V polynomial
     in 1/d0).
  U5 (11:53) four_double_log_threshold, four_loglog_bound:
     exists c0 > 0, eventually r 4 N <= N / (log log N)^c0   (GOWERS BOUND for k = 4).
  Axiom audit of four_loglog_bound / four_double_log_threshold: propext, Classical.choice,
  Quot.sound only. File 19571 lines, ONE sorry (unchanged). Scratch f142/U1..U5.lean (+ oleans),
  backups f142/state_fab_1134.lean, state_fab_1155.lean.
- 11:56 full image rebuild (E142Fab3) exit 0, zero errors: whole file verified through U5.
- 11:58 U6 integrated: szemeredi_four_double_exp (density d set in [1,N] has a 4-AP once
  N >= exp(exp((2/d)^C))), four_loglog_bound_all (all N >= 3 with a constant),
  exists_four_ap_of_frequently_loglog_dense, cyclic_four_loglog_bound, behrend_lower_bound
  (r k N >= N exp(-4 sqrt(log N)) for k >= 3, from Mathlib Behrend). File 19709 lines, 506 lemma
  or theorem decls, ONE sorry. Official checker started 11:58 (log f142/oma_check_1158.log).
- 12:03 official checker verdict (remote PC): rejected, reason = lint: file larger than 512 KiB;
  forbidden sorry. Nothing else (as expected; no compile errors reported by local full builds).
- 12:02 U7 integrated: four_density_lt_of_double_exp, szemeredi_four_window_double_exp,
  szemeredi_four_zmod_double_exp, varnavides_four_of_scale, varnavides_four_double_exp,
  u3_inverse_quadratic_correlation (pointwise polynomial-loss U^3 inverse on a progression).
- 12:06 U8 integrated: good_ap_gen, good_pairs_le_gen, varnavides_of_scale (ANY length k: a scale
  m with r k m <= d m / 8 gives d^2 N^2 / (32 m^3) k-term progressions), three_aux_quasipoly,
  three_density_le_of_quasipoly, roth_three_quasipoly (3-AP once N >= exp((2 log(8/d))^40)),
  varnavides_three_quasipoly. File 20164 lines, ONE sorry. Backup f142/state_fab_1207.lean.
- 12:09 U9 integrated: poly_prime_step, poly_iterate_bound, effective_prime_of_poly_increment,
  effective_of_poly_increment, loglog_bound_of_poly_increment (GENERAL length k: a polynomial-scale
  density increment for r k with parameters controlled by a master parameter V, log V <=
  A (log(1/d0) + 1), gives r k N <= N / (log log N)^c0; the k = 4 theorem is an instance, and a
  future k >= 5 increment would plug in here). File 20342 lines, ONE sorry.
  Full image rebuild E142Fab4 started 12:11 (machine under load, slow).
- 12:13 image E142Fab4 exit 0, zero errors (whole file through U9).
- 12:15 U10 integrated: gowers_bound_of_le_four (big-O form with (log log N)^(-c), k = 3, 4),
  kelley_meka_form, four_sandwich. Axiom audit of 9 main new theorems: propext, Classical.choice,
  Quot.sound only. Summary comment block added at the end of the namespace.
- 12:17 DIRECT COMPILE of the real proofs file (with OMA.solution): exit 0, zero errors, the only
  sorry warning is OMA.solution (line 20395). 20398 lines. Log f142/direct_1217.log.
- 12:19 U11 integrated: gowersNormPow_popular_derivatives, u4_many_quadratic_derivatives,
  cyclic5APFree_many_quadratic_derivatives (ONLY the first step towards length five).
- 12:24 STANDALONE DELIVERABLE: .oma/scratch/f142/gow/GowersFour.lean = dependency cone of the
  Gowers k = 4 results (203 of 594 declarations), 7394 lines, 374886 bytes (UNDER 512 KiB),
  compiles alone: exit 0, zero errors, zero sorries (log gow/gow_compile2.log). Rebuild:
  lean gow/Deps.lean against the image (writes gow/deps.out), then python3 gow/extract.py
  (gow/extra.txt lists rfl lemmas used only by simp, currently gowersNormPow_zero).
  Scan of f142/leaves.json (2 Dec snapshot of open upstream leaves): no leaf is a Szemeredi-type or
  double-log statement, so the new theorems prove no open leaf of this tree.
- 12:30 to 12:53 GENERAL-k GOWERS FRAMEWORK (W1..W5, all compiled and integrated):
  W1 free_of_shift_gen, block_pos_gen, block_count_le_two_r_gen,
     interval_increment_of_cyclic_progression_gen, exists_range_maximizer_gen,
     zmodAPCount_sub_bound_of_diff (hybrid bound for two families differing slotwise by fA).
  W2 no_wrap_gen, gowersNormPow_lower_of_window (k >= 3: set in [0,q) without genuine k-APs and
     dense middle window of length w <= q/(2k-1) has large U^(k-1) average; no wraparound).
  W3 card_sub_window_le, density_increment_of_cyclic_increment (hypothesis hcyc = cyclic
     progression increment for functions with U^(k-1) average >= (d0^k/(32 k^3))^(2^(k-1))).
  W4 loglog_bound_of_cyclic_increment: for ANY k >= 3, such an increment with polynomially
     controlled parameters (eta, C0, E0 with master V, log V <= A (log(1/d0)+1)) gives
     r k N <= N / (log log N)^c0. So for k >= 5 the ONLY missing input for the Gowers bound is the
     local inverse theorem for U^(k-1) in increment form.
  W5 w5_logC, w5_logV, four_loglog_bound_via_framework: the k = 4 bound re-derived through W4
     (consistency check that the hypothesis is exactly what the k = 4 inverse theorem gives).
  File 21754 lines. Final direct compile started 12:53 (log f142/direct_1253.log).
- Checked neighbouring contest targets (Erdos3 gowers / green_tao trees in reductions/): their open
  leaves need all k >= 5 or the Green-Tao log-power bound; the k = 4 Gowers bound closes none.

## Exact remaining gap
OMA.solution: OAIQuantitativeDensityBound k for every k >= 4
(exists C c eta > 0, for all N >= 3, r_k(N) <= C N exp(-c (log log N)^(1+eta))).

## Dead ends (do not repeat)
See HANDOVER_NOTES.md: no loophole; qualitative Szemeredi / log powers <= 1 insufficient; OAI port
is 30-52 MB and the source is off the box; upstream tree does not close; the k = 4 Gowers chain
(U^3 inverse, progression increment) gives only a triple-log rate, far from o(N / log N).

## Leg 3: fable  (16:07, 120 min, ended: max60)
File stats: proved lemmas 662, sorries 1, lines 25858 (was 555 / 1 / 22101)
# notes_fable: Erdos142.erdos_142.variants.lower (relay leg 3, fable manager, 3 Dec 2026, start 14:07 CST)

## Status in one line (written 15:45, leg ends 16:07 at the latest)
proofs/Erdos142.erdos_142.variants.lower.lean: 25858 lines, 674 lemma/theorem decls (start of leg:
22101 lines, 557 decls), ONE sorry (OMA.solution, unchanged): it needs OAIQuantitativeDensityBound k
for every k >= 4 (= openai/math manuscriptQuantitativeDensityTheorem, 52 MB closure, source off the
box). That sorry CANNOT be closed in a leg (see HANDOVER_NOTES.md). Full direct compiles of the real
file: 14:46, 14:55, 15:16, 15:32, 15:45, 15:57 (final, 25858 lines) all exit 0 with only the sorry
warning. Official checker 15:00: rejected only for size + sorry.
This leg banked the GENERAL-DEGREE Weyl half of the Gowers argument (23 Opus prover runs, 1 to 6
minutes each, scratch chain f142/Z1..Z23 without Z6, each file imports the olean of the previous).

## What is new in the file (all compiled; names)
- Polynomial phases: polyPhase, polyPhaseDiff, polyPhase_diff, polyPhaseAffine, polyPhase_affine.
- Weyl, every degree: weyl_differencing_polyPhase, weyl_polyPhase_multiplier (bounds weylB, weylC
  <= (8K)^(weylE s)), exists_power_recurrence_unit / _sqrt / _rate, exists_cubic_recurrence_unit,
  exists_nat_pow_near_int, exists_polyPhase_recurrence, exists_nat_polynomial_near_int,
  exists_nat_polynomial_near_int_rate.
- Cells: exists_polyPhase_cells (cellLen, cellStep, cellLen_le), exists_polyPhase_cells_power.
- Increment, any degree: exists_progression_increment_of_polyPhase_bias, _of_polynomial_bias,
  _of_partition_bias, exists_long_progression_increment_of_polyPhase_bias,
  exists_partition_bias_of_translate_bias.
- Inverse theorem hypotheses (defs): PolyPhaseInverse, PolynomialInverse, PartitionInverse,
  PolyPhaseInverseBdd; implications polyPhaseInverse_of_polynomialInverse, polyPhaseInverse_of_bdd,
  partitionInverse_of_polyPhaseInverseBdd; instances polyPhaseInverse_three / _four,
  polyPhaseInverseBdd_three / _four, partitionInverse_three / _four.
- Conditional Gowers bounds for ANY k >= 3: loglog_bound_of_polyPhase_inverse,
  loglog_bound_of_polyPhaseInverse, _of_polynomialInverse, _of_partitionInverse,
  gowers_variant_of_polyPhaseInverse, gowers_variant_of_partitionInverse,
  szemeredi_of_polyPhaseInverse, szemeredi_double_exp_of_* , and the generic consequences of a
  double-log bound (density_lt_of_loglog_bound, loglog_bound_all_of_loglog_bound, window, ZMod,
  Varnavides versions). Consistency: three_loglog_bound_via_polyPhase,
  four_loglog_bound_via_polyPhase.
- Inverse theory: gowersNormPow_ge_of_polynomial_correlation (easy direction, every degree),
  u4_slice_additive_energy, u4_exists_biadditive_frequencies (first analytic step for U^4).
- Standalone: f142/gow/PolyWeyl.lean (342 KB, no sorry, compiles alone; rebuilt 15:46 through Z22,
  without the k = 4 chain).
NEXT STEP for the k >= 5 Gowers bound (NOT for the target): prove PolyPhaseInverse 5 (or
PartitionInverse 5), i.e. the local U^4 inverse theorem in correlation form (Gowers 2001, sections
9 to 17: multilinear structure of phi(h1,h2); needs complex-valued uniformity averages for the
inductive step). Far beyond a leg.

## Plan (manager mode; Opus provers do the Lean; scratch dir .oma/scratch/f142, image E142L3.olean)
Inherited state: the 13:15-14:07 resume added X2 (szemeredi_of_cyclic_increments) and Y1 (cubic Weyl
differencing lemmas, integrated). Y2.lean (exists_cubic_recurrence_unit, 630 lines) is an unfinished,
NOT compiling draft and is NOT in the proofs file. I replace the cubic special case by the
GENERAL-DEGREE chain below (subsumes Y2):
 P1 (Z1) polyPhase c s t = prod_{j<=s} c j ^ (t^j); polyPhaseDiff; polyPhase_diff (multiplicative
    derivative lowers the degree, top coefficient c(s+1)^((s+1)h)); weylB, weylC (recursive bounds);
    weyl_polyPhase_multiplier: a degree s+1 phase sum of size >= N/K forces 0 < m <= weylB s K with
    |c(s+1)^m - 1| <= weylC s K / N (induction on s: Weyl differencing + two pigeonholes);
    weylE, weylB_le, weylC_le: both bounds <= (8K)^(weylE s) (polynomial in K).
 P2 (Z2) exists_large_exp_sum_of_no_recurrence (Fejer argument for any exponent sequence);
    exists_power_recurrence_unit: for |w| = 1 some d <= N has |w^(d^(s+1)) - 1| small (all degrees).
 P3 (Z3) partition of [0,N) into progressions of length M on which a polynomial phase of degree s
    is nearly constant (induction on s using P2).
 P4 (Z4) exists_progression_increment_of_polynomial_bias (any degree; generalises the quadratic one).
 P5 (Z5) conditional Gowers bound for every k from a local U^(k-1) inverse theorem in polynomial
    phase correlation form, through loglog_bound_of_cyclic_increment.
NOTE: none of this reaches o(N / log N); it is the only provable child work left.

## Log
- 14:11 image E142L3.olean built from the proofs file (exit 0, 122 s): inherited file verified.
- 14:18 Z1 integrated (prover 1, 90 s): norm_pow_gap, div_bucket_sub_lt, exists_fiber_card_ge,
  polyPhase, polyPhaseDiff (defs), polyPhase_norm, polyPhaseDiff_norm, polyPhaseDiff_top,
  polyPhase_diff, weylB, weylC, weylE (defs + rfl lemmas), weyl_aux_pow, weyl_aux_sq, weylB_pos,
  weylB_le, weylC_le, exists_large_exp_sum_of_no_recurrence.
- 14:25 Z2 integrated (prover 2, 4.5 min): sum_range_pair_reindex, weyl_differencing_polyPhase,
  weyl_polyPhase_multiplier (Weyl: large degree s+1 phase sum => small multiplier of the top
  coefficient, all degrees, polynomial bounds), exists_power_recurrence_unit (some d <= N with
  |w^(d^(s+1)) - 1| small, every degree). File 22720 lines, 580 decls, ONE sorry (unchanged).
  Scratch chain: f142/Z1.lean (imports E142L3), Z2.lean (imports Z1), oleans built.
- 14:30 Z3 integrated (prover 3, 2.7 min): polyPhaseAffine (def), polyPhaseAffine_norm, _top,
  polyPhase_affine, polyPhase_succ, cellJ, cellD, cellLen, cellStep (defs), cellJ_pos, cellD_pos,
  cellLen_pos, cellStep_pos, cell_rho_bound, norm_phase_step, exists_polyPhase_cells (every
  polynomial phase of degree s is 1/R-constant on disjoint progressions of length M and step
  <= cellStep s M R covering all but N/R points of [0,N), as soon as N >= cellLen s M R).
- 14:35 Z4 integrated (prover 4, 2.4 min): exists_progression_increment_of_polyPhase_bias (ANY degree:
  bias against polynomial phases on translates of a progression => sub-progression increment),
  cellA, cellP, cellK (defs), cellP_pos, cellK_pos, cellD_le, cellLen_le
  (cellLen s M R <= (cellK s * M * R)^(cellP s)), cellStep_le_cellLen.
- 14:39 Z5 integrated (prover 5, 3 min): polyPhase_bal_abs_le, polyPhase_bal_mean,
  polyPhase_bal_increment, loglog_bound_of_polyPhase_inverse: for ANY k >= 3, a local inverse theorem
  for the U^(k-1) average in polynomial phase correlation form (degree k-2 phases on translates of a
  progression, parameters polynomial in 1/delta0) gives r_k(N) <= N/(log log N)^c0.
  So for k >= 5 the missing input is now the inverse theorem in CORRELATION form only (Weyl part done).
- 14:44 Z6 integrated (prover 6, 3 min): quadratic_zmodChar_eq_polyPhase,
  four_loglog_bound_via_polyPhase (k = 4 consistency check: the hypothesis of
  loglog_bound_of_polyPhase_inverse is met by gowersNormPow_three_inverse_local_reg, and the Gowers
  bound for r_4 is recovered through the new general-degree chain). File 23593 lines, 607 decls,
  ONE sorry (unchanged). Full direct compile of the real file started 14:45 (f142/direct_1445.log).
- 14:46 FULL DIRECT COMPILE of the real proofs file (23593 lines): exit 0, zero errors, the only
  sorry warning is OMA.solution (line 23590). Log f142/direct_1445.log. Verified copy:
  f142/state_l3_1446_verified.lean.
- 14:48 Z7 integrated IN PLACE OF the Z6 block (prover 7, 77 s): quadratic_zmodChar_eq_polyPhase,
  PolyPhaseInverse (def: the local inverse theorem for the U^(k-1) average in polynomial phase
  correlation form with constants A, B), loglog_bound_of_polyPhaseInverse, polyPhaseInverse_four
  (it HOLDS for k = 4), four_loglog_bound_via_polyPhase, gowers_variant_of_polyPhaseInverse,
  szemeredi_of_polyPhaseInverse (Gowers bound / Szemeredi for all k, conditional on
  PolyPhaseInverse k for k >= 5 only).
- 14:51 Z8 integrated (prover 8, 90 s): weylRate, weylRate_pos, exists_power_recurrence_sqrt,
  exists_power_recurrence_rate (every degree: some d <= N with
  |w^(d^(s+1)) - 1| <= 23 N^(-1/(2 weylRate s))).
- 14:53 Z9 integrated (prover 9, 52 s): linear_zmodChar_eq_polyPhase, polyPhaseInverse_three (holds
  for k = 3 via the U^2 Fourier inverse), three_loglog_bound_via_polyPhase. Summary comment block
  for the whole chain added at the end of the namespace. File 23877 lines, 617 lemma/theorem decls,
  ONE sorry (unchanged). Full direct compile started 14:54 (f142/direct_1454.log).
  Scratch chain: Z1 <- Z2 <- Z3 <- Z4 <- Z5 <- Z7 <- Z8 <- Z9 (Z6 is superseded by Z7).
- 14:55 FULL DIRECT COMPILE of the real proofs file (23877 lines, through Z9 + summary block):
  exit 0, zero errors, only the OMA.solution sorry warning. Log f142/direct_1454.log. Verified copy
  f142/state_l3_1455_verified.lean. Official checker started 14:56 (f142/oma_check_1456.log).
- 15:00 OFFICIAL CHECKER (remote PC, picked up after 101 s): verdict rejected, reason = lint: file
  larger than 512 KiB; forbidden sorry. Nothing else (f142/oma_check_1456.log).
- 15:02 Z10 integrated (prover 10, 6 min): zmodChar_sum_right, exists_polyPhase_of_polynomial (the
  phase of a polynomial over ZMod q along a progression is a polyPhase),
  exists_progression_increment_of_polynomial_bias (classical form of the increment lemma, any
  degree), PolynomialInverse (def: inverse theorem in classical polynomial form),
  polyPhaseInverse_of_polynomialInverse, loglog_bound_of_polynomialInverse.
  File 23970 lines, 622 lemma/theorem decls, ONE sorry (unchanged).
- 15:05 Z11 integrated (prover 11, 62 s): natDegree_comp_X_add_C_sub_le,
  gowersNormPow_ge_of_polynomial_correlation (easy direction of the inverse theorem, every degree:
  |E f e(P)|^(2^(s+1)) <= U^(s+1) average for deg P <= s). Summary block extended.
  File 24083 lines, 624 lemma/theorem decls, ONE sorry (unchanged).
- 15:07 Z12 integrated (prover 12, 49 s): weylRate_one, weylRate_two, exists_cubic_recurrence_unit
  (closes the old Y2 goal as a corollary), four_mul_abs_sub_round_le, exists_nat_pow_near_int
  (classical Weyl/Heilbronn: some 1 <= d <= N with alpha d^(s+1) within 6 N^(-1/(2 weylRate s)) of
  an integer, every degree).
- 15:12 Z13 integrated (prover 13, 3 min): zmodDeriv_abs_le_one, zmodDeriv_comm,
  u4_slice_additive_energy, u4_exists_biadditive_frequencies (first analytic step of the U^4
  inverse theorem: frequency function phi(h1,h2) of the second derivatives on a dense set B,
  somewhat additive in each variable separately). File 24348 lines, 633 decls, ONE sorry.
  Scratch chain: Z1 <- Z2 <- Z3 <- Z4 <- Z5 <- Z7 <- Z8 <- Z9 <- Z10 <- Z11 <- Z12 <- Z13.
- 15:16 FULL DIRECT COMPILE of the real proofs file (24340 lines, through Z13): exit 0, zero errors,
  only the OMA.solution sorry warning (line 24337). Log f142/direct_1515.log. Verified copy
  f142/state_l3_1516_verified.lean.
- 15:19 Z14 integrated (prover 14, 2 min): partition_cell_split, partition_total_mass,
  exists_progression_increment_of_partition_bias (increment from polynomial phase bias on a family of
  disjoint progressions covering ZMod q, arbitrary steps and lengths).
- 15:22 Z15 integrated (prover 15, 74 s): PartitionInverse (def: inverse theorem in partition form),
  loglog_bound_of_partitionInverse, gowers_variant_of_partitionInverse. So the Gowers bound for k >= 5
  now follows from the local U^(k-1) inverse theorem in ANY of three forms: PolyPhaseInverse
  (translates of one progression, unit-coefficient phases), PolynomialInverse (same with polynomials
  over ZMod q), PartitionInverse (partition into progressions). File 24704 lines, 638 decls.
- 15:23 STANDALONE DELIVERABLE: .oma/scratch/f142/gow/PolyWeyl.lean = dependency cone of the new
  general-degree chain (175 of 718 declarations: Weyl recurrence all degrees, cells, increment
  lemmas, the three conditional Gowers bounds, polyPhaseInverse_three, easy inverse direction,
  u4_exists_biadditive_frequencies), 5452 lines, about 281 KB (UNDER 512 KiB), no sorry, compiles
  alone (exit 0, log gow/polyweyl_compile2.log; a header comment was added after that compile).
  Rebuild: c.sh gow/Deps2.lean (imports Z15, writes gow/deps2.out), python3 gow/extract2.py.
  It does not contain the k = 4 chain (so not polyPhaseInverse_four) and proves no contest target.
- 15:25 Z16 integrated (prover 16, 68 s): szemeredi_double_exp_of_loglog_bound (generic k),
  szemeredi_double_exp_of_polyPhaseInverse / _polynomialInverse / _partitionInverse.
- 15:29 Z17 integrated (prover 17, 66 s): r_le_self_any, density_lt_of_loglog_bound,
  loglog_bound_all_of_loglog_bound, szemeredi_window_double_exp_of_loglog_bound,
  szemeredi_zmod_double_exp_of_loglog_bound, varnavides_double_exp_of_loglog_bound (general-k
  versions of the k = 4 corollaries; they apply to any length once a double-log bound is known).
  Scratch chain now ends ... <- Z13 <- Z14 <- Z15 <- Z16 <- Z17.
- 15:31 Z18 integrated (prover 18, 51 s): exists_cell_length, exists_polyPhase_cells_power,
  exists_long_progression_increment_of_polyPhase_bias (classical closed forms: cells and increment
  on progressions of length at least N^(1/cellP s) / (2 cellK s R)). File 25002 lines, 651 decls.
  Full direct compile started 15:31 (f142/direct_1531.log).
- 15:32 FULL DIRECT COMPILE of the real proofs file (25011 lines, through Z18 + extended summary
  block): exit 0, zero errors, only the OMA.solution sorry warning (line 25008). Log
  f142/direct_1531.log. Verified copy f142/state_l3_1533_verified.lean.
- 15:35 Z19 integrated (prover 19, 76 s): polyRecLen (def), polyRecLen_pos,
  exists_polyPhase_recurrence (every polynomial phase with unit coefficients returns within 1/R of
  its initial value at some 1 <= n <= polyRecLen s R), exists_nat_polynomial_near_int (classical
  Weyl recurrence for real polynomials without constant term). File 25109 lines, 656 decls.
- 15:37 Z20 integrated (prover 20, 57 s): polyRecE (def), polyRecE_pos, polyRecLen_le
  (polyRecLen s R <= (2048^s R)^(polyRecE s)), exists_nat_polynomial_near_int_rate (for s >= 1 and
  every N >= 1 some 1 <= n <= N brings alpha_1 n + ... + alpha_s n^s within
  2048^s N^(-1/polyRecE s) of an integer). File 25223 lines, 660 decls.
- 15:40 Z21 integrated (prover 21, 2.6 min): sum_offset_blocks_eq, natCast_mul_injOn_consecutive,
  sum_zmod_eq_range_mul, sum_filter_ge_sub, exists_partition_bias_of_translate_bias (bridge: bias on
  the translates of one progression of length N with 6 N <= eta q gives a partition of ZMod q into
  progressions of length >= N with total bias >= eta/2). File 25423 lines, 664 decls.
- 15:43 Z22 integrated (prover 22, 2.4 min): PolyPhaseInverseBdd (def), polyPhaseInverse_of_bdd,
  partitionInverse_of_polyPhaseInverseBdd, polyPhaseInverseBdd_three, partitionInverse_three,
  polyPhaseInverseBdd_four, partitionInverse_four. Summary block extended. File 25770 lines,
  670 lemma/theorem decls, ONE sorry (unchanged). FINAL full direct compile started 15:44
  (f142/direct_1544.log).
- 15:45 FINAL FULL DIRECT COMPILE of the real proofs file (25770 lines, through Z22): exit 0, zero
  errors, the only sorry warning is OMA.solution (line 25767). Log f142/direct_1544.log. Verified
  copy f142/state_l3_1546_verified.lean. Official checker started 15:46 (f142/oma_check_1546.log).
- 15:46 STANDALONE DELIVERABLE REBUILT: f142/gow/PolyWeyl.lean now = dependency cone through Z22
  (214 of 753 declarations), 6570 lines, 341542 bytes (UNDER 512 KiB), no sorry, compiles alone
  (exit 0, log gow/polyweyl_compile3.log, header included in that compile). It leaves out only the
  k = 4 chain (polyPhaseInverse_four, partitionInverse_four and what they need).
- 15:48 Z23 integrated (prover 23, 51 s): gowers_variant_of_polynomialInverse,
  szemeredi_of_polynomialInverse, szemeredi_of_partitionInverse,
  cyclic5APFree_biadditive_frequencies (U^4 frequency data for dense sets without 5-term
  progressions in ZMod q).
- 15:57 LAST FULL DIRECT COMPILE of the real proofs file (25858 lines, through Z23): exit 0, zero
  errors, the only sorry warning is OMA.solution (line 25855). Log f142/direct_1549.log (9 min, the
  machine was loaded). Verified copy f142/state_l3_1557_verified.lean. THIS IS THE FINAL STATE.
- Official checker run started 15:46 on the 25770-line state: NO VERDICT YET at 15:58 (remote PC had not answered; not a rejection).
  (f142/oma_check_1546.log). The 15:00 run on the earlier state was rejected for size + sorry only.

## Exact remaining gap
OMA.solution: OAIQuantitativeDensityBound k for every k >= 4
(exists C c eta > 0, for all N >= 3, r_k(N) <= C N exp(-c (log log N)^(1+eta))).

## Dead ends (do not repeat)
See HANDOVER_NOTES.md: no loophole; qualitative Szemeredi / log powers <= 1 insufficient; OAI port
is 30-52 MB and the source is off the box; upstream tree does not close; k = 4 is finished up to
the Gowers double-log bound; Y2.lean cubic draft does not compile (wrong inequalities near the end)
and is superseded by exists_cubic_recurrence_unit (corollary of the general-degree theorem).
From this leg:
- Do not redo degree two / three Weyl arguments by hand: weyl_polyPhase_multiplier covers all degrees.
- PolyPhaseInverse (no upper bound on N) does NOT give PartitionInverse; the bridge needs N <= 2 N0
  (PolyPhaseInverseBdd, partitionInverse_of_polyPhaseInverseBdd).
- The remaining input for the k >= 5 Gowers bound is the U^(k-1) inverse theorem itself
  (PolyPhaseInverse k, k >= 5). The in-file uniformity averages are REAL-valued; the inductive step
  of Gowers (twisting f by a polynomial phase) needs complex-valued ones first. Not a leg.
- None of the Gowers-type results can reach o(N / log N): do not expect this chain to close the sorry.
- Practical: Z6.lean is superseded by Z7.lean (do not import both). A full direct compile is normally
  2 minutes but took 9 minutes at 15:49 when other sessions loaded the box; plan the last
  verification early. The remote checker can sit unanswered for more than 10 minutes.

## Leg 2: grok  (17:41, 46 min, ended: exit)
File stats: proved lemmas 680, sorries 1, lines 27079 (was 662 / 1 / 25858)
# notes_grok: Erdos142.erdos_142.variants.lower

Approach: keep the compiled file. Next child of the U^4 inverse theorem, after
`u4_exists_biadditive_frequencies`: many vertical fibers of the second-derivative
frequency function have a large subset whose graph has small difference set
(Balog-Szemeredi via the in-file `exists_small_difference_of_addEnergy`).
This is the same extraction that `cyclic4APFree_small_spectral_difference` does
for one U^3 graph, lifted to many U^4 fibers. It does not reach
`OAIQuantitativeDensityBound`.

Compiled (inherited, one sorry at OMA.solution): the whole previous file,
including three_littleO, four_loglog_bound, u4_exists_biadditive_frequencies,
cyclic5APFree_biadditive_frequencies.

Exact remaining gap: `OAIQuantitativeDensityBound k` for every `4 <= k`
(exists C c eta > 0, for all N >= 3,
r k N <= C * N * exp(-c * (log log N)^(1+eta))).
Equivalently logPowerSaving with exponent 1+eps. Published Green-Tao (k=4)
and Leng-Sah-Sawhney (k>=5) exponents do not reach o(N/log N).

Compiled and inserted (full-file direct compile of the Z24 insertion: exit 0,
only the OMA.solution sorry warning):
`u4_many_small_difference_fibers`, `cyclic5APFree_small_difference_fibers`.
Second full-file direct compile (direct_grok25.log): exit 0, only the
OMA.solution sorry warning. Inserted and compiled:
`exists_popular_difference`, `u4_many_popular_differences`,
`cyclic5APFree_popular_differences`.
Each structured fiber has one difference of its frequency graph attained at least
`|H|^2 * γ^9 / (4096 q)` times, with `γ = (δ / 4)^4 * (δ^2 / 16) / 2`.
That count is a positive multiple of `q` depending only on `δ`.

Compiled and inserted (direct_grok26.log exit 0, only the OMA.solution sorry):
`graph_difference_fiber_card`, `u4_many_stable_increments`,
`cyclic5APFree_stable_increments`. The bijection is `Finset.card_bij`
(`Finset.card_congr` is not in this Mathlib). A popular graph difference
`(a, α)` is the set of `h` in `H` with `h + a` in `H` and
`ψ (h + a) - ψ h = α`. The quantitative lower bound is smaller than `|H|`,
so this single difference may be the diagonal `a = 0`; do not treat it as a
nontrivial increment by itself.

Compiled and inserted (direct_grok27.log and direct_grok28.log, each exit 0,
only the OMA.solution sorry): `u4_many_approx_hom_fibers`,
`cyclic5APFree_approx_hom_fibers`, `u4_many_additive_frequency_fibers`,
`cyclic5APFree_additive_frequency_fibers`. Each structured fiber has a Bohr set
on which the second-derivative frequency is exactly additive, and a positive
proportion of that Bohr set has a large Fourier coefficient at the translated
frequency.

Compiled and inserted (direct_grok29.log exit 0, only the OMA.solution sorry):
`natMul_mem_bohrSet_step`, `u4_fiber_affine_spectrum`,
`cyclic5APFree_fiber_affine_spectrum`. On many fibers the second derivative
has a large Fourier coefficient at a frequency affine in the step, on a
positive-density subset of a progression, when `2 * (32 * L) ^ R ≤ q`.

Compiled and inserted (direct_grok30.log exit 0, only the OMA.solution sorry
at the end of the file): `quadratic_bias_of_affine_spectrum`,
`u4_fiber_derivative_quadratic_bias`,
`cyclic5APFree_derivative_quadratic_bias`. For each such fiber `h₂`, the
derivative `zmodDeriv f h₂` (the product `f x * f (x + h₂)`) has quadratic
bias along that progression, with lower bound `(δ / 4) ^ 2 * q * |T| ^ 2 / 4`
on the sum of squared progression correlations.

Next child, not started: pass from quadratic bias of the derivative to a cubic
phase of `f`, then a density increment. `exists_progression_increment_of_quadratic_bias`
does not apply directly: it wants an L1 bias and mean zero, and
`zmodDeriv f h₂` is not mean zero. Do not lose a factor `1 / sqrt q` by a crude
Cauchy-Schwarz from the L2 bound; the length-four argument keeps the L2 form.

Official checker on the pre-Z26 snapshot: rejected, reason
`lint: file larger than 512 KiB; forbidden: 'sorry'`. That is the known size
lint plus the one remaining sorry. It is not a mathematical rejection.

Still open, and the blocker for `OMA.solution`: `OAIQuantitativeDensityBound k`
for every `4 ≤ k`. The U^4 inverse now reaches quadratic bias of many
derivatives. It does not reach a cubic phase, a length-5 density increment, or
`o(N / log N)`. The in-file Gowers bound remains only the double logarithm.
Published Green-Tao and Leng-Sah-Sawhney exponents do not reach the target.

Dead ends (do not repeat): elementary loophole; r_k <= r_3; qualitative Roth or
Szemeredi; log powers with exponent <= 1; porting the openai/math closure
(NO_EXT_PORT, tens of MB); iterating the k=4 Bohr or progression increment
through a Bertrand embedding; treating the Gowers double-log bound as the target.
