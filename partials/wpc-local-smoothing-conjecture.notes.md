# Relay notes for wpc-local-smoothing-conjecture (prize: )


## Leg 2: fable  (21:53, 59 min, ended: no_progress)
File stats: proved lemmas 1145, sorries 1, lines 22315 (was 76 / 1 / 1590)
# notes_fable: wpc-local-smoothing-conjecture (relay leg 2, fable, 1 Dec 2026, start 20:53 CT)

## SUMMARY (read this first; details in the log below)
- Approach: inline the whole merged upstream reduction tree (10 reductions, 15 merged leaf proofs) into the
  parent file with .oma/scratch/ls_build.py, then bridge the one remaining step to a pure statement.
- File state: proofs/wpc-local-smoothing-conjecture.lean, 22306 lines, 1.15 MB, direct compile 85 to 95 s,
  0 errors, exactly ONE sorry: OMAProof.sector_core_integral : OMAProof.Core.SectorCoreIntegral.
  OMA.solution := OMAProof.main_of_sectorCoreIntegral OMAProof.sector_core_integral.
- Compiled lemmas added this leg (namespace OMAProof.Core): small_scale, one_add_abs_log_le, budget_aux,
  wave_ne_top, final_aux, open_leaf_of_sectorEstimate, H4_of_sectorTheorem, integral_mFourier_mul',
  coeff_finite_sum, sectorTheorem_of_H4, eLpNorm_two_finite_sum, init_mixed_eq, sectorTheorem_iff_L2,
  sector_width_aux1, sector_width_aux2, sectorTheoremL2_iff_core, wave_eLpNorm_pow_eq, ofReal_le_iff_aux,
  sectorCore_iff_integral, integral_norm_sq_finite_sum, wave_integral_norm_sq, wave_trivial_bound,
  sector_integral_of_card_le, norm_le_one_of_eLpNorm_top_eq_one, sectorCoreIntegral_of_pointwise, wave_eLpNorm_two, wave_eLpNorm_two_eq_zero; defs SectorEstimate, SectorTheorem, SectorTheoremL2, SectorCore,
  SectorCoreIntegral, SectorCorePointwise. Wiring (namespace OMAProof): step_* / step_*_of / step_*_ofH4, main_of_sector_step,
  main_of_open_leaf, main_of_sectorTheorem, main_of_sectorTheoremL2, main_of_sectorCore,
  main_of_sectorCoreIntegral, main_of_sectorEstimate, sectorTheorem_of_open_leaf,
  sectorTheorem_of_sectorEstimate, sectorCoreIntegral_of_open_leaf.
- Exact remaining gap: SectorCoreIntegral (statement at the end of the log). It is equivalent to tree step
  R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4 and is implied by the one open upstream leaf
  ...H4.R1.H2.R2.H2.R1.H2. It is the open problem itself (critical local smoothing with log losses in a
  narrow sector); the only known route is the OpenAI PDE proof, whose import closure is 1764 files / 8.3 MB.
- Blockers for acceptance: (1) that estimate; (2) lint cap 512 KiB (file is 1.14 MB; needs a
  tools/large_proofs.txt line even when complete).
- Dead ends: see the last section.

## Plan (manager mode)
Target = full Sogge local smoothing conjecture, all n >= 2 (open for n >= 3; claimed by OpenAI family 079,
openai/math 3344da5, local copy /workspace/left-to-solve/ext/openai-math, closure about 190k lines).
Upstream (credit my-other-github-account, agent hermes) has a merged reduction tree of depth 10
(reductions/wpc-local-smoothing-conjecture.R1 ... R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R2.H2.R1).
15 of the 16 leaves have merged proofs in proofs/. The ONLY open leaf is
  ...H1.R1.H4.R1.H2.R2.H2.R1.H2  (unit-normalised packet PDE witness on the 3-d cylinder).

Step A (script, me): .oma/scratch/ls_build.py inlines all 10 reductions + the 15 merged leaf proofs into
  proofs/wpc-local-smoothing-conjecture.lean, so OMA.solution is proved modulo ONE sorry = the open leaf.
  The inherited block (namespace OMA.PreprojectionPort, theorem preleg_ported_OMA_solution_1) is kept verbatim.
Step B (provers): decompose the open leaf further along the OpenAI source
  (LocalSmoothing: Packet/RestrictedBound, SectorFromPDE, LocalEnergyCylinder, Cylinder/Estimate),
  state sub-goals as lemmas in the file and prove them one at a time.

## State
- 20:58 inherited file: 1 sorry (OMA.solution itself); its helper preleg_ported_OMA_solution_1 names a
  reduction namespace that the file does not import (so the inherited file did not compile as given).

- 21:00 Step A DONE: proofs/wpc-local-smoothing-conjecture.lean = full inlined tree (10 reductions, 15 merged
  leaves), 21429 lines, 1094 KiB, direct compile 118 s, 0 errors, exactly ONE sorry
  (OMAProof.step_..._R2_H2_R1_H2, the open leaf). Lint errors: sorry + file larger than 512 KiB.
  Rebuild: python3 .oma/scratch/ls_build.py OUT [--core .oma/scratch/core_block.lean]; compiled copy
  .oma/scratch/ls_full_compiled_v1.lean; inherited file saved as .oma/scratch/ls_inherited_partial.lean.
- 21:05 prover 1 DONE (2.5 min): OMAProof.Core.small_scale, one_add_abs_log_le, budget_aux, wave_ne_top,
  final_aux, open_leaf_of_sectorEstimate all proved (scratch core_dev.lean / core_block.lean).
  open_leaf_of_sectorEstimate : SectorEstimate -> open leaf, by CONSTANT witnesses f = F = q = M, delta = 0.
- 21:09 CORRECTION (important): SectorEstimate carries the log exponent kappa - 3, i.e. it is three log powers
  STRONGER than the source sector theorem (step ...H1.R1.H4, exponent kappa = p*(3*(n+5)/2)), because the
  constant witness gives away (1 + |log 2a|)^3. So it is only a sufficient condition. The single sorry of
  the file therefore stays the VERBATIM upstream open leaf (OMAProof.open_leaf), not SectorEstimate.
  Hierarchy (all proved): SectorEstimate -> open leaf -> ...H1.R1.H4 -> target.
- 21:13 to 21:23 provers 2, 3, 4 DONE (each 1 to 2 min), all in namespace OMAProof.Core (core2_block.lean):
  SectorTheorem (pure finite-sum form of step ...H1.R1.H4, SAME exponent kappa, lossless),
  H4_of_sectorTheorem, sectorTheorem_of_H4 (so SectorTheorem <-> step H4), integral_mFourier_mul',
  coeff_finite_sum, eLpNorm_two_finite_sum (Parseval), SectorTheoremL2, init_mixed_eq, sectorTheorem_iff_L2.
  Wiring (ls_build.py), all without gaps: OMAProof.main_of_sector_step (step H4 -> target),
  main_of_open_leaf, main_of_sectorTheorem, main_of_sectorTheoremL2, main_of_sectorEstimate,
  sectorTheorem_of_open_leaf, sectorTheorem_of_sectorEstimate.
- Installed file versions: v2 21:05, v4 21:12, v5 21:16, v6 21:20 (each direct-compiled, 0 errors, 1 sorry).
  Compiled copies: .oma/scratch/ls_full_compiled_v*.lean.
- EXACT REMAINING GAP: theorem OMAProof.open_leaf (verbatim upstream step
  R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R2.H2.R1.H2). Equivalent formulations of what would
  close the file: step H4 of ...H1.R1 <-> OMAProof.Core.SectorTheorem <-> SectorTheoremL2:
  for a finite trigonometric sum W on the (n+2)-torus with frequencies in a sector of width about
  (log 1/h)^(-1/2) at scale 1/h and sup|W(0)| = 1:
  int_1^2 int |W|^p <= C (1 + log 1/h)^kappa * sum |c_j|^2, p = 2(n+2)/(n+1).
- 21:28 INSTALLED v8 (final structure so far): 21980 lines, 1128 KiB, direct compile 86 s, 0 errors, ONE sorry
  (OMAProof.open_leaf, line 21976). Lint: only `file larger than 512 KiB` and `forbidden: sorry`.
  Prover 5 added SectorCore (parameters A, D removed: one sector width eps / sqrt(1 + log 1/h)),
  sector_width_aux1/2, sectorTheoremL2_iff_core; wiring main_of_sectorCore.
  Chain of equivalences, all proved: step ...H1.R1.H4 <-> SectorTheorem <-> SectorTheoremL2 <-> SectorCore;
  open leaf -> step H4 (upstream mains); SectorEstimate (kappa - 3) -> open leaf.
  PORT TARGET for a future leg: OpenAI periodic_finite_sector_mixed_bound (PDE/Concentration, integral form)
  + positive_packet_solvability give SectorTheorem/SectorCore directly; then use main_of_sectorCore.
- ls_build.py now also takes --open STEP (override OPEN_LEAF) and, if proofs/ contains the open leaf,
  inlines it and emits OMAProof.open_leaf without sorry (untested path; no such file exists yet).
  Do NOT run tools2/oma_check.sh on the sorry file (can block on the remote PC); lint + direct compile suffice.
- 21:33 INSTALLED v9: 22080 lines, 1134 KiB, 0 errors, ONE sorry (OMAProof.open_leaf). Prover 6 added
  wave_eLpNorm_pow_eq (spacetime norm = iterated Bochner integral), SectorCoreIntegral, ofReal_le_iff_aux,
  sectorCore_iff_integral; wiring main_of_sectorCoreIntegral.
- 21:35 INSTALLED v10 (direct compile 85 s, 0 errors): the single sorry is now
  OMAProof.sector_core_integral : OMAProof.Core.SectorCoreIntegral (line about 22087), the WEAKEST sufficient
  statement. Proved around it: OMAProof.sectorCoreIntegral_of_open_leaf (upstream open leaf -> it),
  main_of_sectorCoreIntegral (it -> target), equivalence with tree step ...H1.R1.H4.
  `#print axioms` (scratch copy ls_full_v10_axioms.lean) gives [propext, Classical.choice, Quot.sound] for
  main_of_sector_step, main_of_open_leaf, main_of_sectorCoreIntegral, main_of_sectorEstimate,
  sectorCoreIntegral_of_open_leaf, Core.sectorTheorem_of_H4; OMA.solution has sorryAx only through the one sorry.
- 21:37 prover 7 DONE: integral_norm_sq_finite_sum, wave_integral_norm_sq (energy conservation),
  wave_trivial_bound (elementary bound, constant (sum |c_j|)^(p-2), no sector hypothesis). v11 = v10 + these
  (compiling at 21:37; if not installed, v10 stays installed and is correct).
- 21:38 INSTALLED v11 (0 errors, 1 sorry, 22193 lines). 21:40 prover 8 DONE: sector_integral_of_card_le
  (the inequality of SectorCoreIntegral for sums with at most N frequencies, constant N^(p-2)); v12 = v11 +
  this lemma. 21:42 INSTALLED v12: 22227 lines, 1144 KiB, direct compile 87 s, 0 errors, ONE sorry
  (OMAProof.sector_core_integral, line 22223).
- 21:45 FINAL INSTALL v13 = v12 + norm_le_one_of_eLpNorm_top_eq_one (prover 9; unit essential sup norm gives
  a pointwise bound, Haar measure is positive on open sets): 22252 lines, 1145 KiB, direct compile 85 s,
  0 errors, ONE sorry (OMAProof.sector_core_integral, line 22248).
  (v13 copy: .oma/scratch/ls_full_compiled_v13.lean.)
- 21:48 FINAL INSTALL v14 = v13 + def SectorCorePointwise (normalisation as the pointwise bound |W(0,x)| <= 1),
  sectorCoreIntegral_of_pointwise, wiring main_of_sectorCorePointwise (written by me, no prover):
  22289 lines, 1147 KiB, direct compile 85 s, 0 errors, ONE sorry (OMAProof.sector_core_integral, line 22285).
  (v14 copy: .oma/scratch/ls_full_compiled_v14.lean.)
- 21:51 FINAL INSTALL v15 = v14 + wave_eLpNorm_two (the L2 norm of the wave is the same at every time,
  extended-real form; written by me): 22306 lines, 1148 KiB, direct compile 84 s, 0 errors, ONE sorry
  (OMAProof.sector_core_integral, line 22302). (v15 copy: .oma/scratch/ls_full_compiled_v15.lean.)
- 21:53 FINAL INSTALL v16 = v15 + wave_eLpNorm_two_eq_zero (L2 norm at time t = L2 norm at time 0):
  0 errors, ONE sorry (OMAProof.sector_core_integral). Installed file = .oma/scratch/ls_full_compiled_v16.lean.
- EXACT STATEMENT LEFT (SectorCoreIntegral): for every n and compact K (k > 0, |v| <= 1/40 on K) there are
  C, eps, b > 0, b <= 1, such that for 0 < h <= b, every isometry R, finite s and coefficients c with
  y_j = iso.symm (R (h xi_j)) in K and sqrt(1 + log 1/h) |v(y_j)| <= eps for j in s, and sup|W(0)| = 1:
  int_1^2 int_T |W(t,x)|^p dx dt <= C (1 + log 1/h)^(p*3(n+5)/2) sum_j |c_j|^2, p = 2(n+2)/(n+1),
  W(t,x) = sum_{j in s} exp(-i t |xi_j|) c_j e_j(x), xi_j = (2 pi/100) j. This is the open problem (n >= 1).
- Remaining port for the open leaf (measured): import closure of
  OAI/Analysis/Fourier/WavePackets/PositivePacketSolvability.lean = 1764 files, 8276 KiB, 149k lines
  (PDE/Dirichlet 398 files, Schauder 274, Concentration 243, Elliptic 223, Weak 134, ...); the estimate half
  alone (SectorFromPDE closure) = 560 files, 2966 KiB. The source proof solves a quaternionic Monge-Ampere
  Dirichlet problem (PhysicalPacketSolution, Moore determinant).
- Size: the 15 merged leaves are 1094 KiB; only about 204 KiB is verbatim-duplicate text, so dedup cannot
  reach the 512 KiB cap.

## The one open statement, verbatim from the file (namespace OMAProof.Core, line 20199)
```lean
def SectorCoreIntegral : Prop := ∀ (n : ℕ), let V := EuclideanSpace ℝ (Option (Fin (n+1)))
  let k := fun y : V => (y none + ‖y‖)/√2
  let v := fun y : V => (k y)⁻¹ • (WithLp.toLp 2 (fun i => ((y (some i):ℝ):ℂ)) : EuclideanSpace ℂ (Fin (n+1)))
  ∀ K : Set V, IsCompact K → (∀ y ∈ K, 0 < k y) → (∀ y ∈ K, ‖v y‖ ≤ 1/40) →
  ∃ C ε b : ℝ, 0 < C ∧ 0 < ε ∧ 0 < b ∧ b ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ b →
  let J := Fin (n+2) → ℤ
  let ξ := fun j : J => (2*π/100) • (WithLp.toLp 2 (fun i => (j i : ℝ)) : Space (n+2))
  ∀ (R : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (s : Finset J) (c : J → ℂ),
  let y := fun j => (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv (n+1)).symm).symm (R (h • ξ j))
  let l := 1+log h⁻¹
  (∀ j ∈ s, y j ∈ K ∧ √l*‖v (y j)‖ ≤ ε) →
  let W := fun (t : ℝ) (x : UnitAddTorus (Fin (n+2))) => ∑ j ∈ s, Complex.exp (-Complex.I * ((t*‖ξ j‖:ℝ):ℂ)) * c j * UnitAddTorus.mFourier j x
  let p := 2*(((n:ℝ)+2)/(n+1))
  eLpNorm (W 0) ⊤ volume = 1 →
  (∫ t in (1:ℝ)..2, ∫ x, ‖W t x‖ ^ p) ≤ C*l^(p*(3*((n:ℝ)+5)/2)) * ∑ j ∈ s, ‖c j‖^2

```
(context: open MeasureTheory OMA.S_wpc_local_smoothing_conjecture Laplacian Real Set; UnitAddCircle carries the
Haar probability measure by a local instance.)

## Dead ends
- Routing OMA.solution through OMAProof.Core.SectorEstimate (exponent kappa - 3): do NOT; it makes the open
  statement stronger than both the upstream leaf and the OpenAI theorem (see 21:09).
- Special cases of the sector estimate (A = 0 is a pure translation) do not help: the tree needs A > 0.
- Trivial bound sup|W| <= sqrt(card s) * L2 norm loses a power of 1/h, not a power of log.
