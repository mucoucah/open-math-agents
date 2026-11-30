# Relay notes for wp-rokhlin-s (prize: )


## Leg 2: fable  (19:55, 48 min, ended: no_progress_10m)
File stats: proved lemmas 305, sorries 1, lines 6099 (was 204 / 1 / 3896)
# notes_fable: wp-rokhlin-s relay leg 2 (29 Nov 2026, started 19:06 CT)

## Plan (manager)
Target = merged reduction tree R1 (H1 proved, H2 open) and R1.H2.R1 (H1, H2 proved; H3 has NO merged proof).
1. DONE 19:10: proofs/wp-rokhlin-s.lean = spine. Both reductions and the three merged leaf proofs are inlined,
   OMA.solution is assembled from them, exactly ONE sorry: OMAProof.step_R1_H2_R1_H3 (= upstream open step
   wp-rokhlin-s.R1.H2.R1.H3, finite-alphabet zero-entropy correlation cut). Direct compile: 0 errors, 22 s.
   Build: .oma/scratch/rokhlin/build_spine.py OUT ; check: .oma/scratch/rokhlin/direct.sh FILE LOG
   (statement text + body, since OMAStatements has no local olean).
2. IN PROGRESS: port H3 from the local openai/math clone /workspace/left-to-solve/ext/openai-math/lean
   (OAI/Dynamics/MultipleMixing). H3 = OAI.Rokhlin.finite_alphabet_correlation_zero (Tail.lean:233), which needs
   compact_zero_entropy_no_witness (WeakLimits.lean:391) and hence ALL of Foundations, Entropy, HilbertCodes, Arrays,
   Joinings, Tensors, ExactLines, FibreMeasures, OrbitCancellation, Saturation, WeakLimits (1.37 MB, Lean 4.34.1;
   ours is 4.33.1).
3. Known blocker for ACCEPTED: lint cap 512 KiB per proof file (tools/large_proofs.txt has no wp-rokhlin-s line);
   the full port is about 1.45 MB. Only Mathlib imports may follow the first import, so nothing can be imported.

## Compiled (spine, 19:10)
OMA.R_wp_rokhlin_s_R1.main, OMA.R_wp_rokhlin_s_R1_H2_R1.main, OMAProof.leaf_R1_H1, OMAProof.leaf_R1_H2_R1_H1,
preleg_ported_OMA_solution_1 (= R1.H2.R1.H2), OMAProof.step_R1_H2, OMA.solution (uses the one sorry leaf).

## Remaining gap
OMAProof.step_R1_H2_R1_H3 : OMA.R_wp_rokhlin_s_R1_H2_R1.H3

## Dead ends
- inherited leg-1 file did not compile as given (it referenced OMA.R_wp_rokhlin_s_R1_H2_R1.H2 without the reduction).

## 19:15 layer 1 installed (compiles, 0 errors, ONE sorry)
H3 is now PROVED from one core lemma: OAI.Rokhlin.compact_zero_entropy_no_witness_core (the only sorry) =
openai/math ArrayObjects.compact_zero_entropy_no_witness (WeakLimits.lean:391) restated with plain typeclasses
(X : Type, StandardBorelSpace, compact metrizable, T : X ≃ₜ X, μ : ProbabilityMeasure X). New compiled lemmas:
fullShift, fullShift_iterate, symbolicCode (+ _measurable, _time, _preserving, _rectangles, _integral, _entropy),
symbolicShift_preserving, symbolicShift_mixing, finite_alphabet_no_witness, exists_signed_subsequence,
prod_sign_one, finite_alphabet_correlation_zero, OMAProof.step_R1_H2_R1_H3.
Build: python3 -I .oma/scratch/rokhlin/build_layer1.py (writes h3_layer1.lean) then build_spine.py OUT h3_layer1.lean.
4.34.1 -> 4.33.1 fix needed so far: Measurable.of_eval -> measurable_pi_lambda _ .

## 19:31 installed: layer 1 + Arrays.lean definitional prefix (compiles, 0 errors, ONE sorry)
Added (compiled): ArrayObjects.StandardSpace, Index, Arr, amap, plane, planes, zeroEquiv, measurable_amap,
measurable_plane, measurable_planes, amap_id, amap_comp, plane_amap, InitialLaws, instIsProbabilityMeasureInitialLaws.
Still the one sorry = OAI.Rokhlin.compact_zero_entropy_no_witness_core.
IN PROGRESS layer 2: port WeakLimits.lean (editable copy .oma/scratch/rokhlin/weaklimits_port.lean, build with
build_layer2.py -> h3_layer2.lean -> build_spine.py cand2.lean h3_layer2.lean -> direct.sh). It moves the sorry to
ArrayObjects.initial_correlation_zero. First compile: 18 errors, all from ProbabilityMeasure.map having a different
signature in Mathlib 4.33.1 (takes the AEMeasurable proof, f implicit) and continuousPush built on it.

## 19:32 layer 2 installed (compiles, 0 errors, ONE sorry, 278 KB, lint clean except the sorry)
The one sorry is now OAI.Rokhlin.ArrayObjects.initial_correlation_zero (statement verbatim from openai/math
WeakLimits.lean:29, in terms of InitialLaws). compact_zero_entropy_no_witness_core is PROVED from it.
New compiled: all of WeakLimits.lean (firstDuplicate, continuousPush*, weakArrayLaw*, probability_pi_tendsto_of_rectangles,
weakInitialLaws*, compact_zero_entropy_no_witness). Only port fix: continuousPush := μ.map (f := f) hf.measurable.aemeasurable.
NEXT (layer 3): initial_correlation_zero = Object.Saturating.exists_saturated_extension (Saturation.lean, needs all of
Arrays.lean) + Object.Rolled.saturated_correlation_zero (OrbitCancellation.lean, needs Joinings, Tensors, ExactLines,
FibreMeasures: 828 KB, cannot fit the 512 KiB cap together with the rest).
