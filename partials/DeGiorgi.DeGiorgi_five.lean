import FormalConjectures.Paper.DeGiorgi
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Partial formalization of De Giorgi's conjecture in dimension 5

CREDIT:
- Monotonicity along e0 adapted from @RobertBeathard (reductions/DeGiorgi.DeGiorgi_ge_nine.R1.H1.R1.lean).
- Laplacian composition technique adapted from @Lettucrisp (proofs/DeGiorgi.DeGiorgi_ge_nine.R1.H2.lean).
- Weak maximum principle (`trace_lines`, `laplacian_min`, `radial_laplacian`, `weak_maximum`) adapted
  from @huurou (reductions/DeGiorgi.DeGiorgi_ge_nine.R2.lean).
- Global gradient bound via concave quadratic modulus adapted to dim 5 from @dk8827
  (proofs/DeGiorgi.DeGiorgi_two.R1.H1.lean, PR #1423).
- Weak linearized equation and derivative-quotient divergence-form equation adapted to dim 5 from
  @dk8827 (proofs/DeGiorgi.DeGiorgi_two.R1.H2.lean, PR #1380) and @ivillar
  (proofs/DeGiorgi.DeGiorgi_three.R1.H2.lean, PR #5926).
- `hyperplanes_of_constant_quotient` adapted to dim 5 from @dk8827 (PR #1171) and @Elnasri
  (reductions/DeGiorgi.DeGiorgi_three.R1.lean, PR #5218).

Proved unconditionally (no sorry) in this file for every bounded classical solution u : R^5 -> R
of Delta u + u - u^3 = 0 (with partial_0 u > 0 where indicated):
1. Strict monotonicity along e0, existence of limits u^+ and u^-, and e0-shift invariance.
2. Reflection symmetry x |-> -u(-x), reducing the two-sided limits +-1 to the one-sided sup_value.
3. Weak maximum principle on R^5 and sharp pointwise bounds |u(x)| <= 1 and |u(x)| < 1.
4. Universal global Lipschitz/gradient bound ||fderiv R u x|| <= 12 on R^5.
5. Weak linearized PDE for every directional derivative, weak divergence-form equation
   int (partial_0 u)^2 <grad (partial_i u / partial_0 u), grad eta> = 0, and the stability
   inequality 0 <= int (||grad phi||^2 + (3 u^2 - 1) phi^2) for all phi in C^1_c(R^5).
6. Constant derivative quotients imply hyperplane level sets in R^5.
7. Limit profile uPlus u: 12-Lipschitz, e0-invariant, weak solution of Allen-Cahn, stable on R^5,
   and constancy of uPlus implies sup_value (uPlus = 1), ruling out the unstable constant 0.
8. Alberti-Ambrosio-Cabre (2001) exact calibration identity for all C^1_c vertical shifts,
   unconditional minimality among all C^1 compact perturbations trapped between uMinus and uPlus,
   global Allen-Cahn energy minimality under +-1 limits, and the optimal O(R^4) energy growth bound
   on balls B_R in R^5.
9. Weighted Caccioppoli inequality for derivative quotients partial_i u / partial_0 u on balls and
   annuli in R^5, subquadratic gradient-energy Liouville theorem (hyperplane level sets whenever
   liminf R^{-2} int_{B_{2R} \ B_R} ||grad u||^2 = 0), exact Allen-Cahn stress-energy tensor
   conservation (div T = 0), inner-variation identity for all C^1_c vector fields, the exact
   5D Pohozaev radial monotonicity identity, and the 5D Allen-Cahn ball monotonicity formula
   (R_1^{-4} int_{B_{R_1}} e(u) <= R_2^{-4} int_{B_{R_2}} e(u) under Modica's pointwise bound).

Remaining isolated gaps (2 sorries):
- `uPlus_const`: open core in dimension 5 (limit profile uPlus u is constant).
- `savin_five_quotients`: Savin's 2009 theorem (Annals of Math. 169) in dimension 5.
-/

namespace DG5Aux

open ContDiff EuclideanGeometry InnerProductSpace MeasureTheory Metric Filter Set Finset
open scoped Gradient Laplacian Topology

abbrev Space := ℝ^5

noncomputable abbrev e0 : Space := EuclideanSpace.single (0 : Fin 5) (1 : ℝ)

/- ### Section 1: Monotonicity and limits along e0 -/

theorem strictMono_line {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (x : Space) :
    StrictMono (fun t : ℝ => u (x + t • e0)) := by
  apply strictMono_of_deriv_pos
  intro t
  have hderiv : HasDerivAt (fun s : ℝ => u (x + s • e0))
      (fderiv ℝ u (x + t • e0) e0) t :=
    (hu.regular.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (((hasDerivAt_id t).smul_const e0).const_add x))
  rw [hderiv.deriv, ← (hu.regular.differentiable (by norm_num) _).lineDeriv_eq_fderiv]
  exact hpos (x + t • e0)

theorem bddAbove_line {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u) (x : Space) :
    BddAbove (Set.range (fun t : ℝ => u (x + t • e0))) := by
  obtain ⟨C, hC⟩ := hu.bounded
  refine ⟨C, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (abs_le.mp (hC (x + t • e0))).2

theorem bddBelow_line {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u) (x : Space) :
    BddBelow (Set.range (fun t : ℝ => u (x + t • e0))) := by
  obtain ⟨C, hC⟩ := hu.bounded
  refine ⟨-C, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (abs_le.mp (hC (x + t • e0))).1

theorem tendsto_line_atTop {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (x : Space) :
    Tendsto (fun t : ℝ => u (x + t • e0)) atTop (𝓝 (⨆ t : ℝ, u (x + t • e0))) :=
  tendsto_atTop_ciSup (strictMono_line hu hpos x).monotone (bddAbove_line hu x)

theorem tendsto_line_atBot {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (x : Space) :
    Tendsto (fun t : ℝ => u (x + t • e0)) atBot (𝓝 (⨅ t : ℝ, u (x + t • e0))) :=
  tendsto_atBot_ciInf (strictMono_line hu hpos x).monotone (bddBelow_line hu x)

theorem iSup_line_shift (u : Space → ℝ) (x : Space) (s : ℝ) :
    (⨆ t : ℝ, u ((x + s • e0) + t • e0)) = ⨆ t : ℝ, u (x + t • e0) := by
  have h : (fun t : ℝ => u ((x + s • e0) + t • e0)) =
      (fun r : ℝ => u (x + r • e0)) ∘ (fun t : ℝ => s + t) := by
    funext t
    simp [add_assoc, add_smul]
  rw [h]
  exact (add_left_surjective s).iSup_comp (fun r : ℝ => u (x + r • e0))

theorem iInf_line_shift (u : Space → ℝ) (x : Space) (s : ℝ) :
    (⨅ t : ℝ, u ((x + s • e0) + t • e0)) = ⨅ t : ℝ, u (x + t • e0) := by
  have h : (fun t : ℝ => u ((x + s • e0) + t • e0)) =
      (fun r : ℝ => u (x + r • e0)) ∘ (fun t : ℝ => s + t) := by
    funext t
    simp [add_assoc, add_smul]
  rw [h]
  exact (add_left_surjective s).iInf_comp (fun r : ℝ => u (x + r • e0))

/- ### Section 2: Trace formula, reflection symmetry, and weak maximum principle -/

theorem trace_lines {n : ℕ} {f : ℝ^n → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ^n) :
    (Δ f) x = ∑ i, deriv (deriv (fun t : ℝ => f (x + t • (EuclideanSpace.basisFun (Fin n) ℝ i)))) 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin n) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  let d := EuclideanSpace.basisFun (Fin n) ℝ i
  have hl (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • d) d t := by
    simpa using (((hasDerivAt_id t).smul_const d).const_add x)
  have h1 (t : ℝ) := (hf.differentiable (by norm_num) (x + t • d)).hasFDerivAt.comp_hasDerivAt t (hl t)
  have h2 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h3 := ((h2.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 (hl 0)).clm_apply
    (hasDerivAt_const (0 : ℝ) d)
  have he : deriv (fun t : ℝ => f (x + t • d)) = fun t => fderiv ℝ f (x + t • d) d :=
    funext fun t => (h1 t).deriv
  change iteratedFDeriv ℝ 2 f x ![d, d] = deriv (deriv (fun t : ℝ => f (x + t • d))) 0
  rw [he, iteratedFDeriv_two_apply]
  simpa using h3.deriv.symm

noncomputable def negCLM : Space →L[ℝ] Space :=
  -ContinuousLinearMap.id ℝ Space

theorem negCLM_apply (x : Space) : negCLM x = -x := rfl

theorem laplacian_comp_neg {u : Space → ℝ} (hu : ContDiff ℝ 2 u) (x : Space) :
    (Δ (u ∘ negCLM) x) = Δ u (-x) := by
  have hL1 := laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ negCLM)
    (EuclideanSpace.basisFun (Fin 5) ℝ)
  have hL2 := laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 5) ℝ)
  rw [congrFun hL1 x, congrFun hL2 (-x)]
  have hcomp : ∀ w : Fin 2 → Space,
      iteratedFDeriv ℝ 2 (u ∘ negCLM) x w =
        iteratedFDeriv ℝ 2 u (-x) (negCLM ∘ w) := by
    intro w
    have h := negCLM.iteratedFDeriv_comp_right (i := 2) hu x (by norm_num)
    simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_def, negCLM_apply]
      using congrFun (congrArg DFunLike.coe h) w
  simp_rw [hcomp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hvec : (negCLM ∘ ![EuclideanSpace.basisFun (Fin 5) ℝ i,
      EuclideanSpace.basisFun (Fin 5) ℝ i]) =
      ![-(EuclideanSpace.basisFun (Fin 5) ℝ i), -(EuclideanSpace.basisFun (Fin 5) ℝ i)] := by
    ext k
    fin_cases k <;> simp [negCLM_apply]
  rw [hvec, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp

theorem laplacian_neg_fun {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (x : Space) :
    (Δ (fun y => -f y)) x = -(Δ f) x := by
  rw [trace_lines hf.neg, trace_lines hf, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : deriv (fun t : ℝ => -f (x + t • EuclideanSpace.basisFun (Fin 5) ℝ i)) =
      fun t => -deriv (fun s : ℝ => f (x + s • EuclideanSpace.basisFun (Fin 5) ℝ i)) t := by
    funext t
    exact deriv.neg
  rw [h1]
  exact deriv.neg

theorem laplacian_const_sub {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : Space) :
    (Δ (fun y => c - f y)) x = -(Δ f) x := by
  rw [trace_lines (contDiff_const.sub hf), trace_lines hf, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : deriv (fun t : ℝ => c - f (x + t • EuclideanSpace.basisFun (Fin 5) ℝ i)) =
      fun t => -deriv (fun s : ℝ => f (x + s • EuclideanSpace.basisFun (Fin 5) ℝ i)) t := by
    funext t
    exact deriv_const_sub c
  rw [h1]
  exact deriv.neg

theorem reflect_solution {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u) :
    DeGiorgi.IsBoundedSolution (fun x => -u (-x)) := by
  have hcomp : ContDiff ℝ 2 (u ∘ negCLM) := hu.regular.comp negCLM.contDiff
  refine ⟨hcomp.neg, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hu.bounded
    exact ⟨C, fun x => by simpa using hC (-x)⟩
  · intro x
    have hL : (Δ (fun y => -u (-y))) x = -(Δ u) (-x) := by
      change (Δ (fun y => -(u ∘ negCLM) y)) x = -(Δ u) (-x)
      rw [laplacian_neg_fun hcomp x, laplacian_comp_neg hu.regular x]
    rw [hL]
    have hsol := hu.solution (-x)
    linarith [show (-u (-x)) ^ 3 = -(u (-x)) ^ 3 by ring]

theorem reflect_pos {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) :
    DeGiorgi.HasPositiveDeriv (fun x => -u (-x)) := by
  intro x
  have hcomp : ContDiff ℝ 2 (u ∘ negCLM) := hu.regular.comp negCLM.contDiff
  have hvd : DifferentiableAt ℝ (fun y => -u (-y)) x :=
    (hcomp.neg.differentiable (by norm_num)) x
  rw [hvd.lineDeriv_eq_fderiv]
  have h1 : HasDerivAt (fun s : ℝ => x + s • e0) e0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add x)
  have hlin : HasDerivAt (fun s : ℝ => -(x + s • e0)) (-e0) 0 := h1.neg
  have hu_at : HasFDerivAt u (fderiv ℝ u (-x)) (-(x + (0 : ℝ) • e0)) := by
    simpa using (hu.regular.differentiable (by norm_num) (-x)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => -u (-(x + s • e0))) (fderiv ℝ u (-x) e0) 0 :=
    ((hu_at.comp_hasDerivAt (0 : ℝ) hlin).neg).congr_deriv (by simp)
  have hline2 : HasDerivAt (fun s : ℝ => -u (-(x + s • e0)))
      (fderiv ℝ (fun y => -u (-y)) x e0) 0 := by
    have hvd' : HasFDerivAt (fun y => -u (-y)) (fderiv ℝ (fun y => -u (-y)) x)
        (x + (0 : ℝ) • e0) := by
      simpa using hvd.hasFDerivAt
    exact hvd'.comp_hasDerivAt (0 : ℝ) h1
  rw [hline2.unique hline, ← (hu.regular.differentiable (by norm_num) (-x)).lineDeriv_eq_fderiv]
  exact hpos (-x)

theorem laplacian_min {n : ℕ} {f : ℝ^n → ℝ} (hf : ContDiff ℝ 2 f) {x : ℝ^n}
    (hm : ∀ y, f x ≤ f y) : 0 ≤ (Δ f) x := by
  rw [trace_lines hf]
  refine Finset.sum_nonneg fun i _ => ?_
  let g (t : ℝ) := f (x + t • (EuclideanSpace.basisFun (Fin n) ℝ i))
  have hmin : IsLocalMin g 0 :=
    Filter.Eventually.of_forall fun t => by simpa [g] using hm (x + t • _)
  by_contra! h
  have hc : Continuous g := hf.continuous.comp (by fun_prop)
  have hmax := isLocalMax_of_deriv_deriv_neg h hmin.deriv_eq_zero hc.continuousAt
  have eq : g =ᶠ[𝓝 0] fun _ => g 0 :=
    (hmin.and hmax).mono fun t ht => le_antisymm ht.2 ht.1
  have hz : deriv (deriv g) 0 = 0 := by simpa using eq.deriv.deriv_eq
  exact (not_lt_of_ge hz.ge) h

theorem radial_laplacian {n : ℕ} {g d dd : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (h1 : ∀ z, HasDerivAt g (d z) z) (h2 : ∀ z, HasDerivAt d (dd z) z) (x : ℝ^n) :
    (Δ (fun y : ℝ^n => g (‖y‖ ^ 2))) x = 4 * ‖x‖ ^ 2 * dd (‖x‖ ^ 2) + 2 * n * d (‖x‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hf : ContDiff ℝ 2 (fun y : ℝ^n => g (‖y‖ ^ 2)) := hg.comp (contDiff_norm_sq ℝ)
  rw [trace_lines hf]
  have term (i : Fin n) : deriv (deriv (fun t : ℝ => g (‖x + t • b i‖ ^ 2))) 0 =
      4 * (inner ℝ x (b i)) ^ 2 * dd (‖x‖ ^ 2) + 2 * d (‖x‖ ^ 2) := by
    let q (t : ℝ) := ‖x‖ ^ 2 + 2 * inner ℝ x (b i) * t + t ^ 2
    have eq (t : ℝ) : ‖x + t • b i‖ ^ 2 = q t := by
      rw [norm_add_sq_real, norm_smul, b.orthonormal.norm_eq_one, mul_one, Real.norm_eq_abs,
        sq_abs, real_inner_smul_right]
      dsimp [q]; ring
    have dq (t : ℝ) : HasDerivAt q (2 * inner ℝ x (b i) + 2 * t) t := by
      apply ((((hasDerivAt_id t).const_mul (2 * inner ℝ x (b i))).const_add (‖x‖ ^ 2)).add
        (hasDerivAt_pow 2 t)).congr_deriv
      simp
    have hfirst : deriv (fun t => g (q t)) = fun t => d (q t) * (2 * inner ℝ x (b i) + 2 * t) :=
      funext fun t => ((h1 _).comp t (dq t)).deriv
    simp_rw [eq]; rw [hfirst]
    have h := ((h2 _).comp 0 (dq 0)).mul
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * inner ℝ x (b i)))
    exact h.deriv.trans (by simp [q]; ring)
  change (∑ i, deriv (deriv (fun t : ℝ => g (‖x + t • b i‖ ^ 2))) 0) = _
  simp_rw [term]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, b.sum_sq_inner_left]
  simp; ring

theorem weak_maximum {n : ℕ} {v : ℝ^n → ℝ} (hv : ContDiff ℝ 2 v) {B c : ℝ}
    (hB : ∀ x, B ≤ v x) (hc : 0 < c) (hΔ : ∀ x, v x < 0 → (Δ v) x ≤ c * v x) :
    ∀ x, 0 ≤ v x := by
  intro x
  by_contra! hx
  let ε := -(c * v x) / (2 * n + c * ‖x‖ ^ 2 + 1)
  have hden : 0 < 2 * (n : ℝ) + c * ‖x‖ ^ 2 + 1 := by positivity
  have hε : 0 < ε := div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hc hx)) hden
  have heq : ε * (2 * n + c * ‖x‖ ^ 2 + 1) = -(c * v x) := div_mul_cancel₀ _ hden.ne'
  let P (z : ℝ^n) := ε * ‖z‖ ^ 2
  have hP : ContDiff ℝ 2 P := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hp : ∀ z, (Δ P) z = 2 * n * ε := by
    intro z
    have h := radial_laplacian (g := fun t => ε * t) (d := fun _ => ε) (dd := fun _ => 0)
      (contDiff_const.mul contDiff_id) (fun t => by simpa using (hasDerivAt_id t).const_mul ε)
      (fun t => hasDerivAt_const t ε) z
    simpa only [mul_zero, zero_add] using h
  obtain ⟨y, hm⟩ := (hv.add hP).continuous.exists_forall_le' x (by
    have hlim : Tendsto (fun z : ℝ^n => ε * ‖z‖ ^ 2) (cocompact _) atTop :=
      (tendsto_norm_cocompact_atTop.atTop_mul_atTop₀ tendsto_norm_cocompact_atTop |>.const_mul_atTop hε).congr
        (fun _ => by rw [pow_two])
    filter_upwards [hlim.eventually_ge_atTop (v x + P x - B)] with z hz
    change v x + P x ≤ v z + P z
    change _ ≤ P z at hz
    linarith [hB z])
  have hmin := laplacian_min (hv.add hP) hm
  change 0 ≤ (Δ (v + P)) y at hmin
  rw [hv.contDiffAt.laplacian_add hP.contDiffAt, hp] at hmin
  have hy : v y ≤ v x + ε * ‖x‖ ^ 2 := by
    have h := hm x
    change v y + ε * ‖y‖ ^ 2 ≤ v x + ε * ‖x‖ ^ 2 at h
    linarith [mul_nonneg hε.le (sq_nonneg ‖y‖)]
  have hs : c * (v x + ε * ‖x‖ ^ 2) + 2 * n * ε < 0 := by nlinarith only [heq, hε]
  have hneg : v y < 0 := by
    by_contra! h
    nlinarith only [mul_nonneg hc.le (h.trans hy), hs,
      mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hε.le]
  linarith [hΔ y hneg, mul_le_mul_of_nonneg_left hy hc.le]

/- ### Section 3: Sharp pointwise bounds |u(x)| <= 1 and |u(x)| < 1 -/

theorem le_one_of_isBoundedSolution {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u) :
    ∀ x, u x ≤ 1 := by
  obtain ⟨C, hC⟩ := hu.bounded
  let v : Space → ℝ := fun x => 1 - u x
  have hv : ContDiff ℝ 2 v := contDiff_const.sub hu.regular
  have hB : ∀ x, 1 - C ≤ v x := fun x => by
    dsimp [v]; linarith [(abs_le.mp (hC x)).2]
  have hΔ : ∀ x, v x < 0 → (Δ v) x ≤ 2 * v x := by
    intro x hneg
    have hux : 1 < u x := by dsimp [v] at hneg; linarith
    have hL : (Δ v) x = -(Δ u) x := laplacian_const_sub hu.regular 1 x
    have hsol := hu.solution x
    dsimp [v]
    nlinarith [sq_nonneg (u x - 1)]
  intro x
  have h0 := weak_maximum hv hB (by norm_num : (0 : ℝ) < 2) hΔ x
  dsimp [v] at h0
  linarith

theorem abs_le_one_of_isBoundedSolution {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u) :
    ∀ x, |u x| ≤ 1 := by
  intro x
  rw [abs_le]
  refine ⟨?_, le_one_of_isBoundedSolution hu x⟩
  have h := le_one_of_isBoundedSolution (reflect_solution hu) (-x)
  simp only [neg_neg] at h
  linarith

theorem abs_lt_one_of_posDeriv {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) : ∀ x, |u x| < 1 := by
  intro x
  rw [abs_lt]
  have hmono := strictMono_line hu hpos x
  have h1 : u (x + (0 : ℝ) • e0) < u (x + (1 : ℝ) • e0) := hmono (by norm_num)
  have h2 : u (x + (-1 : ℝ) • e0) < u (x + (0 : ℝ) • e0) := hmono (by norm_num)
  simp only [zero_smul, add_zero] at h1 h2
  have hb1 := (abs_le.mp (abs_le_one_of_isBoundedSolution hu (x + (1 : ℝ) • e0))).2
  have hb2 := (abs_le.mp (abs_le_one_of_isBoundedSolution hu (x + (-1 : ℝ) • e0))).1
  exact ⟨by linarith, by linarith⟩

theorem sup_bounds {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (x : Space) :
    u x < (⨆ t : ℝ, u (x + t • e0)) ∧ (⨆ t : ℝ, u (x + t • e0)) ≤ 1 := by
  constructor
  · have h1 : u x < u (x + (1 : ℝ) • e0) := by
      simpa using strictMono_line hu hpos x (by norm_num : (0 : ℝ) < 1)
    exact lt_of_lt_of_le h1 (le_ciSup (bddAbove_line hu x) (1 : ℝ))
  · exact ciSup_le fun t => (abs_le.mp (abs_le_one_of_isBoundedSolution hu (x + t • e0))).2

theorem inf_bounds {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (x : Space) :
    -1 ≤ (⨅ t : ℝ, u (x + t • e0)) ∧ (⨅ t : ℝ, u (x + t • e0)) < u x := by
  constructor
  · exact le_ciInf fun t => (abs_le.mp (abs_le_one_of_isBoundedSolution hu (x + t • e0))).1
  · have h1 : u (x + (-1 : ℝ) • e0) < u x := by
      simpa using strictMono_line hu hpos x (by norm_num : (-1 : ℝ) < 0)
    exact lt_of_le_of_lt (ciInf_le (bddBelow_line hu x) (-1 : ℝ)) h1

/- ### Section 4: Universal global gradient bound ||fderiv R u x|| <= 12 on R^5 -/

private noncomputable def second (u : Space → ℝ) (x d : Space) : ℝ :=
  (fderiv ℝ (fderiv ℝ u) x d) d

private theorem line_deriv {u : Space → ℝ} (hu : ContDiff ℝ 2 u) (x d : Space) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u (x + s • d)) (fderiv ℝ u (x + t • d) d) t :=
  (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
    (by simpa using (((hasDerivAt_id t).smul_const d).const_add x))

private theorem line_second {u : Space → ℝ} (hu : ContDiff ℝ 2 u) (x d : Space) :
    HasDerivAt (fun t : ℝ => fderiv ℝ u (x + t • d) d) (second u x d) 0 := by
  have hF : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hl : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x)
  have h := (hF.differentiable one_ne_zero (x + (0 : ℝ) • d)).hasFDerivAt.comp_hasDerivAt 0 hl
  have he := h.clm_apply (hasDerivAt_const (0 : ℝ) d)
  simpa [second] using he

private theorem second_neg_dir (u : Space → ℝ) (x d : Space) :
    second u x (-d) = second u x d := by simp [second]

private theorem sum_second {u : Space → ℝ} (b : OrthonormalBasis (Fin 5) ℝ Space) (x : Space) :
    (Δ u) x = ∑ i : Fin 5, second u x (b i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  rfl

private theorem quadratic_deriv (a b c t : ℝ) :
    HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) (b + 2 * c * t) t := by
  have h := (((hasDerivAt_id t).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 t).const_mul c)
  change HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) _ t at h
  simpa [mul_comm c, mul_assoc, mul_left_comm] using h

private theorem affine_deriv (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => a + b * s) b t := by
  simpa using (((hasDerivAt_id t).const_mul b).const_add a)

private theorem local_max_second_nonpos {f g : ℝ → ℝ} {s : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g s 0)
    (hm : IsLocalMax f 0) : s ≤ 0 := by
  by_contra! hs
  let p (t : ℝ) := f t - (0 + 0 * t + (s / 4) * t ^ 2)
  let d (t : ℝ) := g t - (0 + 2 * (s / 4) * t)
  have hp (t : ℝ) : HasDerivAt p (d t) t := (hf t).sub (quadratic_deriv 0 0 (s / 4) t)
  have hd : HasDerivAt d (s - 2 * (s / 4)) 0 :=
    hg.sub (affine_deriv 0 (2 * (s / 4)) 0)
  have hpd : deriv p = d := funext fun t => (hp t).deriv
  have hg0 : g 0 = 0 := (hf 0).deriv.symm.trans hm.deriv_eq_zero
  have hd0 : deriv p 0 = 0 := by simp [hpd, d, hg0]
  have hpmin : IsLocalMin p 0 := by
    apply isLocalMin_of_deriv_deriv_pos _ hd0 (hp 0).continuousAt
    rw [hpd, hd.deriv]
    linarith
  have hs' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), p 0 ≤ p t ∧ f t ≤ f 0 ∧ t ≠ 0 :=
    (hpmin.filter_mono nhdsWithin_le_nhds).and
      ((hm.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
  obtain ⟨t, ht₁, ht₂, ht₃⟩ := hs'.exists
  have hpos : 0 < (s / 4) * t ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero ht₃)
  dsimp [p] at ht₁
  linarith

private theorem basis_with_first (d : Space) (hd : ‖d‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 5) ℝ Space, b 0 = d := by
  let v : Fin 5 → Space := fun _ => d
  let s : Set (Fin 5) := {0}
  have hs : Orthonormal ℝ (s.domRestrict v) := by
    let : Subsingleton s := ⟨fun i j => Subtype.ext
      (Set.subsingleton_singleton (a := (0 : Fin 5)) i.property j.property)⟩
    rw [orthonormal_subsingleton_iff]
    exact fun _ => hd
  obtain ⟨b, hb⟩ := hs.exists_orthonormalBasis_extension_of_card_eq
    (by simp [Space])
  exact ⟨b, hb 0 (by simp [s])⟩

private noncomputable def modulus (L r : ℝ) : ℝ := L * (2 * r - r ^ 2)

private noncomputable def gap (u : Space → ℝ) (L ε : ℝ) (p : Space × Space) : ℝ :=
  u p.2 - u p.1 - modulus L ‖p.2 - p.1‖ - ε * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)

private theorem gap_continuous {u : Space → ℝ} (hu : Continuous u) (L ε : ℝ) :
    Continuous (gap u L ε) := by
  unfold gap modulus
  fun_prop

private theorem line_inequality {u : Space → ℝ} (hu : ContDiff ℝ 2 u)
    (L ε : ℝ) (x y d e : Space) (hd : ‖d‖ = 1) (he : ‖e‖ = 1)
    (k : ℝ)
    (hr : ∀ᶠ t : ℝ in 𝓝 0, ‖(y + t • e) - (x + t • d)‖ = ‖y - x‖ + k * t)
    (hm : IsLocalMax (fun t : ℝ => gap u L ε (x + t • d, y + t • e)) 0) :
    second u y e - second u x d ≤ 4 * ε - 2 * L * k ^ 2 := by
  let r := ‖y - x‖
  let a := modulus L r + ε * (‖x‖ ^ 2 + ‖y‖ ^ 2)
  let b := L * (2 * k - 2 * r * k) + ε * (2 * inner ℝ x d + 2 * inner ℝ y e)
  let c := 2 * ε - L * k ^ 2
  let F (t : ℝ) := u (y + t • e) - u (x + t • d) - (a + b * t + c * t ^ 2)
  let D (t : ℝ) := fderiv ℝ u (y + t • e) e - fderiv ℝ u (x + t • d) d - (b + 2 * c * t)
  have heq : (fun t : ℝ => gap u L ε (x + t • d, y + t • e)) =ᶠ[𝓝 0] F := by
    filter_upwards [hr] with t ht
    change u (y + t • e) - u (x + t • d) - modulus L ‖(y + t • e) - (x + t • d)‖ -
      ε * (‖x + t • d‖ ^ 2 + ‖y + t • e‖ ^ 2) = F t
    rw [ht, norm_add_sq_real, norm_add_sq_real]
    simp only [norm_smul, hd, he, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
    simp only [F, a, b, c, r, modulus]
    ring
  have hmF : IsLocalMax F 0 := hm.congr heq
  have hF (t : ℝ) : HasDerivAt F (D t) t :=
    ((line_deriv hu y e t).sub (line_deriv hu x d t)).sub (quadratic_deriv a b c t)
  have hD : HasDerivAt D (second u y e - second u x d - 2 * c) 0 :=
    ((line_second hu y e).sub (line_second hu x d)).sub
      (affine_deriv b (2 * c) 0)
  have hn := local_max_second_nonpos hF hD hmF
  dsimp [c] at hn
  linarith

private theorem gap_nonpos {u : Space → ℝ} (hu : ContDiff ℝ 2 u)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hBound : ∀ x, |u x| ≤ C) (hLap : ∀ x, |(Δ u) x| ≤ M)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (p : Space × Space) (hp : ‖p.2 - p.1‖ ≤ 1) :
    gap u (2 * C + M + 3) ε p ≤ 0 := by
  let L := 2 * C + M + 3
  have hL : 0 < L := by dsimp [L]; linarith
  by_contra! hpos
  let S : Set (Space × Space) := {p | ‖p.2 - p.1‖ ≤ 1 ∧ 0 ≤ gap u L ε p}
  have hmem : p ∈ S := ⟨hp, hpos.le⟩
  have hdiff (x y : Space) : u y - u x ≤ 2 * C := by
    linarith [(abs_le.mp (hBound x)).1, (abs_le.mp (hBound y)).2]
  have hSclosed : IsClosed S :=
    (isClosed_le (continuous_snd.sub continuous_fst).norm continuous_const).inter
      (isClosed_le continuous_const (gap_continuous hu.continuous L ε))
  let R := Real.sqrt (2 * C / ε)
  have hS : IsCompact S := by
    have hballs : IsCompact (closedBall (0 : Space) R ×ˢ closedBall (0 : Space) R) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    apply hballs.of_isClosed_subset hSclosed
    intro q hq
    rcases hq with ⟨hqd, hqg⟩
    have hr : 0 ≤ ‖q.2 - q.1‖ := norm_nonneg _
    have hmod : 0 ≤ modulus L ‖q.2 - q.1‖ :=
      mul_nonneg hL.le (by nlinarith)
    have hsum : ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ 2 * C / ε := by
      apply (le_div_iff₀ hε).2
      dsimp only [gap] at hqg
      linarith [hdiff q.1 q.2]
    change q.1 ∈ closedBall 0 R ∧ q.2 ∈ closedBall 0 R
    constructor <;> rw [mem_closedBall, dist_zero_right] <;>
      apply Real.le_sqrt_of_sq_le <;> linarith [sq_nonneg ‖q.1‖, sq_nonneg ‖q.2‖]
  obtain ⟨⟨x, y⟩, ⟨hxy, _⟩, hmax⟩ := hS.exists_isMaxOn ⟨p, hmem⟩
    (gap_continuous hu.continuous L ε).continuousOn
  have hpmax : 0 < gap u L ε (x, y) := hpos.trans_le (isMaxOn_iff.mp hmax p hmem)
  let r := ‖y - x‖
  have hr0 : 0 < r := by
    by_contra! hn
    have heq : y = x := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
    subst y
    have hpen : 0 ≤ ε * (‖x‖ ^ 2 + ‖x‖ ^ 2) := by positivity
    simp [gap, modulus, not_lt_of_ge hpen] at hpmax
  have hr1 : r < 1 := by
    by_contra! hn
    have hr1 : r = 1 := le_antisymm hxy hn
    have hmod : modulus L ‖y - x‖ = L := by
      change modulus L r = L
      norm_num [modulus, hr1]
    have hp' : 0 < u y - u x - L - ε * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      simpa only [gap, hmod] using hpmax
    have hpen : 0 ≤ ε * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by positivity
    dsimp [L] at hp'
    linarith [hdiff x y]
  have hlocal (d e : Space) :
      IsLocalMax (fun t : ℝ => gap u L ε (x + t • d, y + t • e)) 0 := by
    have hc : ContinuousAt (fun t : ℝ => ‖(y + t • e) - (x + t • d)‖) 0 := by fun_prop
    have hzero : ‖(y + (0 : ℝ) • e) - (x + (0 : ℝ) • d)‖ < 1 := by simpa using hr1
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, ‖(y + t • e) - (x + t • d)‖ < 1 :=
      hc (gt_mem_nhds hzero)
    change ∀ᶠ t : ℝ in 𝓝 0, gap u L ε (x + t • d, y + t • e) ≤
      gap u L ε (x + (0 : ℝ) • d, y + (0 : ℝ) • e)
    filter_upwards [hnear] with t ht
    simp only [zero_smul, add_zero]
    by_cases hg : 0 ≤ gap u L ε (x + t • d, y + t • e)
    · exact isMaxOn_iff.mp hmax _ ⟨ht.le, hg⟩
    · exact (lt_of_not_ge hg).le.trans hpmax.le
  let v : Space := r⁻¹ • (y - x)
  have hnv : ‖v‖ = 1 := by
    rw [show v = r⁻¹ • (y - x) by rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr0)]
    exact inv_mul_cancel₀ hr0.ne'
  have hvec : y - x = r • v := by
    simp [v, smul_smul, mul_inv_cancel₀ hr0.ne']
  obtain ⟨b, hb⟩ := basis_with_first v hnv
  have hrad : ∀ᶠ t : ℝ in 𝓝 0, ‖(y + t • v) - (x + t • (-v))‖ = r + 2 * t := by
    have hC' : ContinuousAt (fun t : ℝ => r + 2 * t) 0 := by fun_prop
    have hpos0 : 0 < r + 2 * (0 : ℝ) := by simpa using hr0
    filter_upwards [hC' (lt_mem_nhds hpos0)] with t ht
    have he : (y + t • v) - (x + t • (-v)) = (y - x) + (2 * t) • v := by module
    rw [he, hvec, ← add_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hnv, mul_one]
  have hL0 := line_inequality hu L ε x y (-v) v (by simpa using hnv) hnv
    2 hrad (hlocal (-v) v)
  rw [second_neg_dir, ← hb] at hL0
  have hLi (i : Fin 5) : second u y (b i) - second u x (b i) ≤ 4 * ε := by
    have hnormB : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
    have hparallel : ∀ᶠ t : ℝ in 𝓝 0, ‖(y + t • b i) - (x + t • b i)‖ = ‖y - x‖ + 0 * t :=
      Eventually.of_forall fun t => by simp [add_sub_add_right_eq_sub]
    have h := line_inequality hu L ε x y (b i) (b i) hnormB hnormB 0 hparallel (hlocal (b i) (b i))
    linarith
  have hsum : (∑ i : Fin 5, (second u y (b i) - second u x (b i))) ≤ 20 * ε - 8 * L := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5))]
    have hrest : (∑ i ∈ Finset.univ.erase (0 : Fin 5), (second u y (b i) - second u x (b i))) ≤
        ∑ _i ∈ Finset.univ.erase (0 : Fin 5), (4 * ε) :=
      Finset.sum_le_sum fun i _ => hLi i
    have hcard : (Finset.univ.erase (0 : Fin 5)).card = 4 := by decide
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat] at hrest
    norm_num at hL0
    linarith
  have htrace : (Δ u) y - (Δ u) x = ∑ i : Fin 5, (second u y (b i) - second u x (b i)) := by
    rw [sum_second b y, sum_second b x, Finset.sum_sub_distrib]
  have htraceLower : -2 * M ≤ (Δ u) y - (Δ u) x := by
    linarith [(abs_le.mp (hLap y)).1, (abs_le.mp (hLap x)).2]
  dsimp only [L] at hsum
  linarith

private theorem modulus_bound {u : Space → ℝ} (hu : ContDiff ℝ 2 u)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hBound : ∀ x, |u x| ≤ C) (hLap : ∀ x, |(Δ u) x| ≤ M)
    (x y : Space) (hxy : ‖y - x‖ ≤ 1) :
    u y - u x ≤ (2 * (2 * C + M + 3)) * ‖y - x‖ := by
  let L := 2 * C + M + 3
  have hL : 0 ≤ L := by dsimp [L]; linarith
  suffices h : u y - u x ≤ modulus L ‖y - x‖ by
    have hs : 0 ≤ L * ‖y - x‖ ^ 2 := by positivity
    unfold modulus at h
    change u y - u x ≤ 2 * L * ‖y - x‖
    linarith
  by_contra! hh
  let δ := u y - u x - modulus L ‖y - x‖
  let E := ‖x‖ ^ 2 + ‖y‖ ^ 2
  have hδ : 0 < δ := sub_pos.mpr hh
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let ε := min 1 (δ / (E + 1) / 2)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hεE : ε * E ≤ δ / 2 := by
    calc
      _ ≤ ε * (E + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ ≤ (δ / (E + 1) / 2) * (E + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = _ := by field_simp
  have h := gap_nonpos hu hC hM hBound hLap hε (min_le_left _ _) (x, y) hxy
  change δ - ε * E ≤ 0 at h
  linarith

theorem global_fderiv_bound {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u) :
    ∀ x, ‖fderiv ℝ u x‖ ≤ 12 := by
  have hC : ∀ x, |u x| ≤ 1 := abs_le_one_of_isBoundedSolution hu
  have hΔ : ∀ x, |(Δ u) x| ≤ 1 := by
    intro x
    have hPDE : (Δ u) x = u x ^ 3 - u x := by linarith [hu.solution x]
    rw [hPDE]
    have hx := abs_le.mp (hC x)
    have hsq : 0 ≤ 1 - u x ^ 2 := by nlinarith [hx.1, hx.2]
    have hfac : u x ^ 3 - u x = -(u x * (1 - u x ^ 2)) := by ring
    rw [hfac, abs_neg, abs_mul, abs_of_nonneg hsq]
    nlinarith [hC x, abs_nonneg (u x), sq_nonneg (u x)]
  intro x
  have h12 : (0 : ℝ) ≤ 12 := by norm_num
  apply norm_fderiv_le_of_lip' ℝ h12
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with y hy
  have hyx : ‖y - x‖ ≤ 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact hy.le
  have hxy : ‖x - y‖ ≤ 1 := by rwa [norm_sub_rev]
  have hp := modulus_bound hu.regular (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
    hC hΔ x y hyx
  have hn := modulus_bound hu.regular (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
    hC hΔ y x hxy
  rw [norm_sub_rev x y] at hn
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

theorem global_partial_bound {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (i : Fin 5) (x : Space) :
    |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ 12 := by
  calc
    |fderiv ℝ u x (EuclideanSpace.single i 1)|
        = ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ u x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := (fderiv ℝ u x).le_opNorm _
    _ ≤ 12 := by simpa using global_fderiv_bound hu x

/- ### Section 5: Weak linearized PDE, quotient equation, and stability inequality -/

noncomputable def partialDerivative (u : Space → ℝ) (e : Space) (x : Space) : ℝ :=
  fderiv ℝ u x e

private theorem partial_continuous {u : Space → ℝ} (h : ContDiff ℝ 1 u) (e : Space) :
    Continuous (partialDerivative u e) :=
  (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem partial_contDiff {u : Space → ℝ} (h : ContDiff ℝ 2 u) (e : Space) :
    ContDiff ℝ 1 (partialDerivative u e) :=
  (h.fderiv_right (by norm_num)).clm_apply contDiff_const

private theorem partial_compact {u : Space → ℝ} (h : HasCompactSupport u) (e : Space) :
    HasCompactSupport (partialDerivative u e) :=
  h.fderiv_apply ℝ e

private theorem integrate_compact_mul {a b : Space → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hs : HasCompactSupport a) :
    Integrable (fun x => a x * b x) :=
  (ha.mul hb).integrable_of_hasCompactSupport (hs.mul_right (f' := b))

private theorem translated_deriv {f : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (x e : Space) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • e)) (partialDerivative f e (x + t • e)) t :=
  (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
    (by simpa using (((hasDerivAt_id t).smul_const e).const_add x))

private theorem shifted_integral_deriv {a f : Space → ℝ}
    (ha : Continuous a) (hc : HasCompactSupport a) (hf : ContDiff ℝ 1 f) (e : Space) :
    HasDerivAt (fun t : ℝ => ∫ x, a x * f (x + t • e))
      (∫ x, a x * partialDerivative f e x) 0 := by
  let F := fun (t : ℝ) (x : Space) => a x * f (x + t • e)
  let D := fun (t : ℝ) (x : Space) => a x * partialDerivative f e (x + t • e)
  let S := tsupport a
  let T : Set ℝ := Set.Icc (-1) 1
  have hT : T ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hS : MeasurableSet S := (isClosed_tsupport a).measurableSet
  have hjoint : Continuous (fun p : ℝ × Space => D p.1 p.2) :=
    (ha.comp continuous_snd).mul
      ((partial_continuous hf e).comp (continuous_snd.add (continuous_fst.smul continuous_const)))
  have hTC : IsCompact T := isCompact_Icc
  obtain ⟨M, hM⟩ := (hTC.prod hc).exists_bound_of_continuousOn hjoint.continuousOn
  let bound := S.indicator fun _ => M
  have hBound : Integrable bound :=
    (integrableOn_const (μ := volume) (C := M)
      (hs := hc.measure_lt_top.ne)).integrable_indicator hS
  have hDom : ∀ᵐ x : Space ∂volume, ∀ t ∈ T, ‖D t x‖ ≤ bound x := by
    refine ae_of_all _ fun x t ht => ?_
    by_cases hx : x ∈ S
    · rw [show bound x = M from indicator_of_mem hx _]
      exact hM (t, x) ⟨ht, hx⟩
    · have he : a x = 0 := by
        by_contra h
        exact hx (subset_closure h)
      rw [show bound x = 0 from indicator_of_notMem hx _]
      simp [D, he]
  have hF (t : ℝ) : Continuous (F t) :=
    ha.mul (hf.continuous.comp (continuous_id.add continuous_const))
  have hD (t : ℝ) : Continuous (D t) :=
    ha.mul ((partial_continuous hf e).comp (continuous_id.add continuous_const))
  have hFint : Integrable (F 0) := integrate_compact_mul ha
    (hf.continuous.comp (continuous_id.add continuous_const)) hc
  have hd (x : Space) (t : ℝ) : HasDerivAt (F · x) (D t x) t :=
    (translated_deriv hf x e t).const_mul _
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hT
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) hFint
    (hD 0).aestronglyMeasurable hDom hBound
    (ae_of_all _ fun x t _ => hd x t)).2
  simpa only [F, D, zero_smul, add_zero] using h

private theorem derivative_of_partial {u : Space → ℝ} (hu : ContDiff ℝ 2 u)
    (e d x : Space) :
    partialDerivative (partialDerivative u e) d x =
      (fderiv ℝ (fderiv ℝ u) x d) e := by
  have hF : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  unfold partialDerivative
  rw [fderiv_clm_apply (hF.differentiable one_ne_zero x) (differentiableAt_const e)]
  simp

private theorem partial_comm {u : Space → ℝ} (hu : ContDiff ℝ 2 u)
    (x e d : Space) :
    partialDerivative (partialDerivative u e) d x =
      partialDerivative (partialDerivative u d) e x := by
  rw [derivative_of_partial hu, derivative_of_partial hu]
  exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)) d e

private theorem laplacian_as_partials {u : Space → ℝ} (hu : ContDiff ℝ 2 u)
    (b : OrthonormalBasis (Fin 5) ℝ Space) (x : Space) :
    (Δ u) x = ∑ i, partialDerivative (partialDerivative u (b i)) (b i) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  exact sum_congr rfl fun i _ => by
    rw [iteratedFDeriv_two_apply, derivative_of_partial hu]
    simp

private theorem inner_gradient_as_partials (u v : Space → ℝ)
    (b : OrthonormalBasis (Fin 5) ℝ Space) (x : Space) :
    inner ℝ (∇ u x) (∇ v x) =
      ∑ i, partialDerivative u (b i) x * partialDerivative v (b i) x := by
  rw [← b.sum_inner_mul_inner]
  apply sum_congr rfl
  intro i _
  have h (f : Space → ℝ) : inner ℝ (∇ f x) (b i) = partialDerivative f (b i) x := by
    rw [← toDual_apply_apply, toDual_gradient]
    rfl
  rw [h u, real_inner_comm (∇ v x) (b i), h v]

private theorem shifted_partial {g : Space → ℝ} (hg : ContDiff ℝ 1 g)
    (s d x : Space) :
    partialDerivative (fun y => g (y + s)) d x = partialDerivative g d (x + s) := by
  have hh := ((hg.differentiable one_ne_zero (x + s)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const s)).fderiv
  change fderiv ℝ (fun y : Space => g (y + s)) x =
    (fderiv ℝ g (x + s)).comp (ContinuousLinearMap.id ℝ Space) at hh
  rw [ContinuousLinearMap.comp_id] at hh
  exact congrArg (fun L : Space →L[ℝ] ℝ => L d) hh

private theorem integrate_shifted_by_parts {g η : Space → ℝ} (hg : ContDiff ℝ 1 g)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (s e : Space) :
    (∫ x, partialDerivative η e x * g (x + s)) =
      -∫ x, η x * partialDerivative g e (x + s) := by
  let g' := fun x => g (x + s)
  have hg' : ContDiff ℝ 1 g' := hg.comp (contDiff_id.add contDiff_const)
  have h1 := integrate_compact_mul hη.continuous (partial_continuous hg' e) hηc
  have h2 := integrate_compact_mul (partial_continuous hη e) hg'.continuous (partial_compact hηc e)
  have h3 := integrate_compact_mul hη.continuous hg'.continuous hηc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2 h1 h3
    (fun x _ => hη.differentiable one_ne_zero x)
    (fun x _ => hg'.differentiable one_ne_zero x)
  change (∫ x, η x * partialDerivative g' e x) =
    -∫ x, partialDerivative η e x * g' x at h
  simp only [g', shifted_partial hg] at h ⊢
  linarith

private theorem reaction_derivative {u : Space → ℝ} (hu : ContDiff ℝ 2 u)
    (e x : Space) :
    partialDerivative (fun y => u y ^ 3 - u y) e x =
      (3 * (u x) ^ 2 - 1) * partialDerivative u e x := by
  have h := (hu.differentiable (by norm_num) x).hasFDerivAt
  have he := congrArg (fun L : Space →L[ℝ] ℝ => L e) ((h.pow 3).sub h).fderiv
  unfold partialDerivative
  simp only [sub_apply, smul_apply, smul_eq_mul] at he
  change (fderiv ℝ (fun y => u y ^ 3 - u y) x) e =
    3 • u x ^ (3 - 1) * (fderiv ℝ u x) e - (fderiv ℝ u x) e at he
  rw [he]
  norm_num
  ring

theorem weak_partial {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (e : Space) {η : Space → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    (∫ x, inner ℝ (∇ (partialDerivative u e) x) (∇ η x)) +
      (∫ x, η x * ((3 * (u x) ^ 2 - 1) * partialDerivative u e x)) = 0 := by
  let b := EuclideanSpace.basisFun (Fin 5) ℝ
  let g (i : Fin 5) := partialDerivative u (b i)
  let a (i : Fin 5) := partialDerivative η (b i)
  let F (x : Space) := u x ^ 3 - u x
  let W (t : ℝ) := (∑ i, ∫ x, a i x * g i (x + t • e)) + ∫ x, η x * F (x + t • e)
  have hg (i : Fin 5) : ContDiff ℝ 1 (g i) := partial_contDiff hu.regular (b i)
  have ha (i : Fin 5) : Continuous (a i) := partial_continuous hη (b i)
  have hac (i : Fin 5) : HasCompactSupport (a i) := partial_compact hηc (b i)
  have hU : ContDiff ℝ 1 u := hu.regular.of_le (by norm_num)
  have hF : ContDiff ℝ 1 F := (hU.pow 3).sub hU
  have hW : W = fun _ => 0 := by
    funext t
    have hLi (i : Fin 5) : Integrable
        (fun x => η x * partialDerivative (g i) (b i) (x + t • e)) :=
      integrate_compact_mul hη.continuous
        ((partial_continuous (hg i) (b i)).comp (continuous_id.add continuous_const)) hηc
    have hsum : (∑ i, ∫ x, a i x * g i (x + t • e)) = -(∫ x, η x * F (x + t • e)) := by
      calc
        _ = ∑ i, -(∫ x, η x * partialDerivative (g i) (b i) (x + t • e)) :=
          sum_congr rfl fun i _ => integrate_shifted_by_parts (hg i) hη hηc _ _
        _ = -(∫ x, ∑ i, η x * partialDerivative (g i) (b i) (x + t • e)) := by
          rw [sum_neg_distrib, integral_finsetSum _ (fun i _ => hLi i)]
        _ = _ := by
          congr 1
          apply integral_congr_ae
          filter_upwards [] with x
          rw [← mul_sum]
          change η x * (∑ i, partialDerivative (partialDerivative u (b i)) (b i)
            (x + t • e)) = η x * F (x + t • e)
          rw [← laplacian_as_partials hu.regular b]
          congr 1
          have hpde := hu.solution (x + t • e)
          dsimp [F]
          linarith
    change (∑ i, ∫ x, a i x * g i (x + t • e)) + (∫ x, η x * F (x + t • e)) = 0
    rw [hsum, neg_add_cancel]
  have hsumdiff := HasDerivAt.fun_sum (u := (univ : Finset (Fin 5)))
    (fun i _ => shifted_integral_deriv (ha i) (hac i) (hg i) e)
  have hD : HasDerivAt W ((∑ i, ∫ x, a i x * partialDerivative (g i) e x) +
      ∫ x, η x * partialDerivative F e x) 0 :=
    hsumdiff.add (shifted_integral_deriv hη.continuous hηc hF e)
  have hz := hD.deriv
  rw [hW, deriv_const] at hz
  calc
    _ = (∑ i, ∫ x, a i x * partialDerivative (g i) e x) +
        (∫ x, η x * partialDerivative F e x) := ?_
    _ = 0 := hz.symm
  congr 1
  · have hIi (i : Fin 5) : Integrable
        (fun x => a i x * partialDerivative (g i) e x) :=
      integrate_compact_mul (ha i) (partial_continuous (hg i) e) (hac i)
    rw [← integral_finsetSum _ (fun i _ => hIi i)]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [inner_gradient_as_partials _ _ b]
    apply sum_congr rfl
    intro i _
    change partialDerivative (partialDerivative u e) (b i) x * a i x =
      a i x * partialDerivative (partialDerivative u (b i)) e x
    rw [partial_comm hu.regular, mul_comm]
  · apply integral_congr_ae
    filter_upwards [] with x
    change η x * ((3 * u x ^ 2 - 1) * partialDerivative u e x) =
      η x * partialDerivative (fun y => u y ^ 3 - u y) e x
    rw [reaction_derivative hu.regular]

private theorem gradient_product {f g : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (x : Space) :
    ∇ (fun y => f y * g y) x = f x • ∇ g x + g x • ∇ f x := by
  unfold gradient
  rw [fderiv_fun_mul (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
  simp only [map_add, map_smul]

private theorem gradient_continuous {h : Space → ℝ} (hh : ContDiff ℝ 1 h) :
    Continuous (∇ h) :=
  (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (hh.continuous_fderiv one_ne_zero)

private theorem inner_gradient_integrable {f g : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    Integrable (fun x => inner ℝ (∇ f x) (∇ g x)) := by
  apply ((gradient_continuous hf).inner (gradient_continuous hg)).integrable_of_hasCompactSupport
  apply hgc.mono'
  intro x hx
  apply support_fderiv_subset ℝ
  change fderiv ℝ g x ≠ 0
  intro he
  exact hx (by simp [gradient, he])

private theorem quotient_flux {v w η : Space → ℝ} (hv : ContDiff ℝ 1 v)
    (hw : ContDiff ℝ 1 w) (hη : ContDiff ℝ 1 η) (hne : ∀ x, v x ≠ 0) (x : Space) :
    (v x) ^ 2 * inner ℝ (∇ (fun y => w y / v y) x) (∇ η x) =
      inner ℝ (∇ w x) (∇ (fun y => v y * η y) x) -
      inner ℝ (∇ v x) (∇ (fun y => w y * η y) x) := by
  let q := fun y => w y / v y
  have hq : ContDiff ℝ 1 q := hw.div hv hne
  have hqv (y : Space) : v y * q y = w y := by
    dsimp [q]
    field_simp [hne y]
  have hwq : (fun y => v y * q y) = w := funext hqv
  have hgw := gradient_product hv hq x
  rw [hwq] at hgw
  change (v x) ^ 2 * inner ℝ (∇ q x) (∇ η x) = _
  rw [gradient_product hv hη, gradient_product hw hη]
  simp only [inner_add_right, real_inner_smul_right]
  rw [real_inner_comm (∇ w x) (∇ v x)]
  rw [hgw]
  simp only [inner_add_left, real_inner_smul_left]
  rw [← hqv x]
  ring

set_option maxHeartbeats 600000 in
theorem quotient_weak_eq {u : Space → ℝ} (i : Fin 5) (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) :
    let v := partialDerivative u e0
    let w := partialDerivative u (EuclideanSpace.single i 1)
    ∀ η : Space → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      (∫ x, (v x) ^ 2 * inner ℝ (∇ (fun y => w y / v y) x) (∇ η x)) = 0 := by
  intro v w η hη hηc
  have hv : ContDiff ℝ 1 v := partial_contDiff hu.regular _
  have hw : ContDiff ℝ 1 w := partial_contDiff hu.regular _
  have hv0 (x : Space) : v x ≠ 0 := by
    have h := hpos x
    rw [(hu.regular.differentiable (by norm_num) x).lineDeriv_eq_fderiv] at h
    exact h.ne'
  have hvη : ContDiff ℝ 1 (fun x => v x * η x) := hv.mul hη
  have hwη : ContDiff ℝ 1 (fun x => w x * η x) := hw.mul hη
  have hvηc : HasCompactSupport (fun x => v x * η x) := hηc.mul_left (f := v)
  have hwηc : HasCompactSupport (fun x => w x * η x) := hηc.mul_left (f := w)
  have hweakW := weak_partial hu (EuclideanSpace.single i 1) hvη hvηc
  have hweakV := weak_partial hu e0 hwη hwηc
  let reaction := fun x => 3 * (u x) ^ 2 - 1
  have hcancel : (∫ x, (v x * η x) * (reaction x * w x)) =
      (∫ x, (w x * η x) * (reaction x * v x)) :=
    integral_congr_ae (ae_of_all _ fun x => by ring)
  change (∫ x, inner ℝ (∇ w x) (∇ (fun y => v y * η y) x)) +
    (∫ x, (v x * η x) * (reaction x * w x)) = 0 at hweakW
  change (∫ x, inner ℝ (∇ v x) (∇ (fun y => w y * η y) x)) +
    (∫ x, (w x * η x) * (reaction x * v x)) = 0 at hweakV
  have hdiff : (∫ x, inner ℝ (∇ w x) (∇ (fun y => v y * η y) x)) =
      (∫ x, inner ℝ (∇ v x) (∇ (fun y => w y * η y) x)) := by
    rw [hcancel] at hweakW
    linarith
  calc
    _ = ∫ x, (inner ℝ (∇ w x) (∇ (fun y => v y * η y) x) -
        inner ℝ (∇ v x) (∇ (fun y => w y * η y) x)) :=
      integral_congr_ae (ae_of_all _ (quotient_flux hv hw hη hv0))
    _ = 0 := by
      rw [integral_sub (inner_gradient_integrable hw hvη hvηc)
        (inner_gradient_integrable hv hwη hwηc), hdiff, sub_self]

theorem stability_ineq {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    0 ≤ ∫ x, (‖∇ φ x‖ ^ 2 + (3 * (u x) ^ 2 - 1) * (φ x) ^ 2) := by
  let v := partialDerivative u e0
  have hv : ContDiff ℝ 1 v := partial_contDiff hu.regular e0
  have hv_pos (x : Space) : 0 < v x := by
    have h := hpos x
    rw [(hu.regular.differentiable (by norm_num) x).lineDeriv_eq_fderiv] at h
    exact h
  let η : Space → ℝ := fun x => (φ x) ^ 2 / v x
  have hη : ContDiff ℝ 1 η := (hφ.pow 2).div hv (fun x => (hv_pos x).ne')
  have hηc : HasCompactSupport η := by
    have heq : η = fun x => φ x * (φ x / v x) := by
      funext x; dsimp [η]; ring
    rw [heq]
    exact hφc.mul_right (f' := fun x => φ x / v x)
  have hweak := weak_partial hu e0 hη hηc
  change (∫ x, inner ℝ (∇ v x) (∇ η x)) +
    (∫ x, η x * ((3 * (u x) ^ 2 - 1) * v x)) = 0 at hweak
  have hpt_grad (x : Space) : inner ℝ (∇ v x) (∇ η x) ≤ ‖∇ φ x‖ ^ 2 := by
    have hmul : (fun y => v y * η y) = (fun y => φ y * φ y) := by
      funext y
      dsimp [η]
      field_simp [(hv_pos y).ne']
    have hg1 := gradient_product hv hη x
    have hg2 := gradient_product hφ hφ x
    rw [hmul] at hg1
    have hge : v x • ∇ η x + η x • ∇ v x = φ x • ∇ φ x + φ x • ∇ φ x := hg1.symm.trans hg2
    have hinner := congrArg (fun z => inner ℝ (∇ v x) z) hge
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hinner
    have hsq : 0 ≤ ‖∇ φ x - (φ x / v x) • ∇ v x‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_comm (∇ v x) (∇ φ x)] at hsq
    have hvx : 0 < v x := hv_pos x
    have hvn : v x ≠ 0 := hvx.ne'
    have hηeq : η x = (φ x) ^ 2 / v x := rfl
    have hmul_sq : 0 ≤ v x * (‖∇ φ x‖ ^ 2 - inner ℝ (∇ v x) (∇ η x)) := by
      have hid : v x * (‖∇ φ x‖ ^ 2 - inner ℝ (∇ v x) (∇ η x)) =
          v x * (‖∇ φ x‖ ^ 2 - 2 * (φ x / v x * inner ℝ (∇ v x) (∇ φ x)) +
            (φ x / v x) ^ 2 * ‖∇ v x‖ ^ 2) := by
        rw [hηeq] at hinner
        field_simp [hvn] at hinner ⊢
        linarith
      rw [hid]
      exact mul_nonneg hvx.le hsq
    have hsub : 0 ≤ ‖∇ φ x‖ ^ 2 - inner ℝ (∇ v x) (∇ η x) :=
      nonneg_of_mul_nonneg_right hmul_sq hvx
    linarith
  have hpt_react (x : Space) : η x * ((3 * (u x) ^ 2 - 1) * v x) =
      (3 * (u x) ^ 2 - 1) * (φ x) ^ 2 := by
    dsimp [η]
    field_simp [(hv_pos x).ne']
  have hint1 : Integrable (fun x => inner ℝ (∇ v x) (∇ η x)) :=
    inner_gradient_integrable hv hη hηc
  have hint2 : Integrable (fun x => η x * ((3 * (u x) ^ 2 - 1) * v x)) :=
    integrate_compact_mul hη.continuous
      (((continuous_const.mul (hu.regular.continuous.pow 2)).sub continuous_const).mul hv.continuous)
      hηc
  have hint3 : Integrable (fun x => ‖∇ φ x‖ ^ 2) := by
    have h := inner_gradient_integrable hφ hφ hφc
    exact h.congr (ae_of_all _ fun x => real_inner_self_eq_norm_sq _)
  have hint4 : Integrable (fun x => (3 * (u x) ^ 2 - 1) * (φ x) ^ 2) :=
    hint2.congr (ae_of_all _ hpt_react)
  have hle : (∫ x, (inner ℝ (∇ v x) (∇ η x) + η x * ((3 * (u x) ^ 2 - 1) * v x))) ≤
      ∫ x, (‖∇ φ x‖ ^ 2 + (3 * (u x) ^ 2 - 1) * (φ x) ^ 2) := by
    apply integral_mono (hint1.add hint2) (hint3.add hint4)
    intro x
    change inner ℝ (∇ v x) (∇ η x) + η x * ((3 * (u x) ^ 2 - 1) * v x) ≤
      ‖∇ φ x‖ ^ 2 + (3 * (u x) ^ 2 - 1) * (φ x) ^ 2
    rw [hpt_react x]
    linarith [hpt_grad x]
  rw [integral_add hint1 hint2, hweak] at hle
  exact hle

/- ### Section 6: Constant derivative quotients imply hyperplane level sets in R^5 -/

theorem hyperplanes_of_constant_quotient (u : Space → ℝ)
    (hu : Differentiable ℝ u)
    (hv : ∀ x, 0 < fderiv ℝ u x e0)
    (c : Fin 5 → ℝ)
    (hw : ∀ i x, fderiv ℝ u x (EuclideanSpace.single i 1) = c i * fderiv ℝ u x e0) :
    DeGiorgi.HasHyperplaneLevelSets u := by
  have hc0 : c 0 = 1 := by
    have h := hw 0 0
    change fderiv ℝ u 0 e0 = c 0 * fderiv ℝ u 0 e0 at h
    nlinarith [hv 0]
  let b := (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis
  let L : Space →ₗ[ℝ] ℝ := ∑ i : Fin 5, c i • b.coord i
  have hL (d : Space) : L d = ∑ i : Fin 5, c i * d i := by
    simp [L, b, LinearMap.sum_apply, Module.Basis.coord_apply, EuclideanSpace.basisFun_repr]
  have hL0 : L e0 = 1 := by
    rw [hL, Finset.sum_eq_single (0 : Fin 5)]
    · simp [e0, hc0]
    · intro i _ hi
      simp [e0, hi]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hbasis (d : Space) : d = ∑ i : Fin 5, d i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hgradient (x d : Space) : fderiv ℝ u x d = fderiv ℝ u x e0 * L d := by
    conv_lhs => rw [hbasis d]
    rw [map_sum, hL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hw i x]
    ring
  have hline (x d : Space) (t : ℝ) :
      HasDerivAt (fun s : ℝ => u (x + s • d)) (fderiv ℝ u (x + t • d) d) t :=
    (hu _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (((hasDerivAt_id t).smul_const d).const_add x))
  have hsame (x z : Space) (h : L x = L z) : u x = u z := by
    have hd : L (z - x) = 0 := by rw [map_sub, h, sub_self]
    have hconst (t : ℝ) : deriv (fun s : ℝ => u (x + s • (z - x))) t = 0 := by
      rw [(hline x (z - x) t).deriv, hgradient, hd, mul_zero]
    have h01 := is_const_of_deriv_eq_zero
      (fun t => (hline x (z - x) t).differentiableAt) hconst 0 1
    simpa [add_comm] using h01
  have hdifferent (x z : Space) (h : u x = u z) : L x = L z := by
    let t := L x - L z
    have hLz : L (z + t • e0) = L x := by
      rw [map_add, map_smul, hL0]
      simp [t]
    have hu0 : u (z + t • e0) = u z := (hsame _ _ hLz).trans h
    have hinj : Function.Injective (fun s : ℝ => u (z + s • e0)) := by
      apply StrictMono.injective
      apply strictMono_of_deriv_pos
      intro s
      rw [(hline z e0 s).deriv]
      exact hv _
    have ht : t = 0 := hinj (by simpa using hu0)
    exact sub_eq_zero.mp ht
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  refine ⟨AffineSubspace.mk' x L.ker, ?_, ?_⟩
  · ext z
    change u z = u x ↔ z ∈ AffineSubspace.mk' x L.ker
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact ⟨hdifferent z x, hsame z x⟩
  · have hsurj : Function.Surjective L := fun r => ⟨r • e0, by simp [hL0]⟩
    have hdim := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hdim
    have hdim5 : Module.finrank ℝ Space = 5 := by
      simp [Space]
    rw [hdim5, Module.finrank_self, ← AffineSubspace.direction_mk' x L.ker] at hdim
    exact Nat.eq_sub_of_add_eq' hdim

/- ### Section 6b: Limit profile uPlus: Lipschitz regularity, weak PDE, stability, and constancy => 1 -/

noncomputable def uPlus (u : Space → ℝ) (x : Space) : ℝ :=
  ⨆ t : ℝ, u (x + t • e0)

noncomputable def uMinus (u : Space → ℝ) (x : Space) : ℝ :=
  ⨅ t : ℝ, u (x + t • e0)

theorem global_lipschitz {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u) (x y : Space) :
    |u x - u y| ≤ 12 * ‖x - y‖ := by
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hu.regular.differentiable (by norm_num) z)
    (fun z _ => global_fderiv_bound hu z)
    (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

theorem uPlus_lipschitz {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (x y : Space) :
    |uPlus u x - uPlus u y| ≤ 12 * ‖x - y‖ := by
  have ht : Tendsto (fun t : ℝ => |u (x + t • e0) - u (y + t • e0)|) atTop
      (𝓝 |uPlus u x - uPlus u y|) :=
    ((tendsto_line_atTop hu hpos x).sub (tendsto_line_atTop hu hpos y)).abs
  refine le_of_tendsto ht (Eventually.of_forall fun t => ?_)
  have h := global_lipschitz hu (x + t • e0) (y + t • e0)
  simpa [add_sub_add_right_eq_sub] using h

theorem uPlus_continuous {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) : Continuous (uPlus u) := by
  have hlip : LipschitzWith 12 (uPlus u) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa [Real.dist_eq, dist_eq_norm] using uPlus_lipschitz hu hpos x y
  exact hlip.continuous

theorem laplacian_comp_add {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (s x : Space) :
    (Δ (fun y => f (y + s))) x = (Δ f) (x + s) := by
  have hfs : ContDiff ℝ 2 (fun y : Space => f (y + s)) :=
    hf.comp (contDiff_id.add contDiff_const)
  rw [trace_lines hfs, trace_lines hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : (fun t : ℝ => f (x + t • EuclideanSpace.basisFun (Fin 5) ℝ i + s)) =
      (fun t : ℝ => f (x + s + t • EuclideanSpace.basisFun (Fin 5) ℝ i)) := by
    funext t
    rw [add_right_comm]
  rw [heq]

theorem shift_solution {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u) (s : Space) :
    DeGiorgi.IsBoundedSolution (fun x => u (x + s)) := by
  refine ⟨hu.regular.comp (contDiff_id.add contDiff_const), ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hu.bounded
    exact ⟨C, fun x => hC (x + s)⟩
  · intro x
    rw [laplacian_comp_add hu.regular s x]
    exact hu.solution (x + s)

theorem shift_pos {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (s : Space) :
    DeGiorgi.HasPositiveDeriv (fun x => u (x + s)) := by
  intro x
  have hU : ContDiff ℝ 1 u := hu.regular.of_le (by norm_num)
  have hUs : ContDiff ℝ 1 (fun y => u (y + s)) := hU.comp (contDiff_id.add contDiff_const)
  rw [(hUs.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
  change 0 < partialDerivative (fun y => u (y + s)) e0 x
  rw [shifted_partial hU s e0 x]
  change 0 < fderiv ℝ u (x + s) e0
  rw [← (hu.regular.differentiable (by norm_num) (x + s)).lineDeriv_eq_fderiv]
  exact hpos (x + s)

private theorem laplacian_continuous {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (Δ φ) := by
  let b := EuclideanSpace.basisFun (Fin 5) ℝ
  have h : (Δ φ) = fun x => ∑ i : Fin 5, partialDerivative (partialDerivative φ (b i)) (b i) x :=
    funext (laplacian_as_partials hφ b)
  rw [h]
  exact continuous_finsetSum _ fun i _ => partial_continuous (partial_contDiff hφ (b i)) (b i)

private theorem laplacian_compact {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) : HasCompactSupport (Δ φ) := by
  let b := EuclideanSpace.basisFun (Fin 5) ℝ
  have h : (Δ φ) = ∑ i : Fin 5, partialDerivative (partialDerivative φ (b i)) (b i) := by
    funext x
    rw [laplacian_as_partials hφ b x, Finset.sum_apply]
  rw [h]
  exact HasCompactSupport.finset_sum fun i _ => partial_compact (partial_compact hφc (b i)) (b i)

theorem uPlus_weak_solution {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, ((Δ φ) x * uPlus u x + φ x * (uPlus u x - (uPlus u x) ^ 3)) = 0 := by
  let b := EuclideanSpace.basisFun (Fin 5) ℝ
  have hstep (t : ℝ) :
      ∫ x, ((Δ φ) x * u (x + t • e0) + φ x * (u (x + t • e0) - u (x + t • e0) ^ 3)) = 0 := by
    have hU1 : ContDiff ℝ 1 u := hu.regular.of_le (by norm_num)
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    have hIbP (i : Fin 5) :
        (∫ x, partialDerivative (partialDerivative φ (b i)) (b i) x * u (x + t • e0)) =
          ∫ x, φ x * partialDerivative (partialDerivative u (b i)) (b i) (x + t • e0) := by
      have h1 := integrate_shifted_by_parts hU1 (partial_contDiff hφ (b i))
        (partial_compact hφc (b i)) (t • e0) (b i)
      have h2 := integrate_shifted_by_parts (partial_contDiff hu.regular (b i)) hφ1 hφc
        (t • e0) (b i)
      rw [h1, h2, neg_neg]
    have hintL (i : Fin 5) : Integrable
        (fun x => partialDerivative (partialDerivative φ (b i)) (b i) x * u (x + t • e0)) :=
      integrate_compact_mul
        (partial_continuous (partial_contDiff hφ (b i)) (b i))
        (hu.regular.continuous.comp (continuous_id.add continuous_const))
        (partial_compact (partial_compact hφc (b i)) (b i))
    have hintR (i : Fin 5) : Integrable
        (fun x => φ x * partialDerivative (partialDerivative u (b i)) (b i) (x + t • e0)) :=
      integrate_compact_mul hφ.continuous
        ((partial_continuous (partial_contDiff hu.regular (b i)) (b i)).comp
          (continuous_id.add continuous_const)) hφc
    have hΔeq : (∫ x, (Δ φ) x * u (x + t • e0)) = ∫ x, φ x * (Δ u) (x + t • e0) := by
      calc
        (∫ x, (Δ φ) x * u (x + t • e0))
            = ∫ x, ∑ i : Fin 5,
                partialDerivative (partialDerivative φ (b i)) (b i) x * u (x + t • e0) := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only
          rw [laplacian_as_partials hφ b x, Finset.sum_mul]
        _ = ∑ i : Fin 5,
              ∫ x, partialDerivative (partialDerivative φ (b i)) (b i) x * u (x + t • e0) :=
          integral_finsetSum _ fun i _ => hintL i
        _ = ∑ i : Fin 5,
              ∫ x, φ x * partialDerivative (partialDerivative u (b i)) (b i) (x + t • e0) :=
          Finset.sum_congr rfl fun i _ => hIbP i
        _ = ∫ x, ∑ i : Fin 5,
              φ x * partialDerivative (partialDerivative u (b i)) (b i) (x + t • e0) :=
          (integral_finsetSum _ fun i _ => hintR i).symm
        _ = ∫ x, φ x * (Δ u) (x + t • e0) := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only
          rw [laplacian_as_partials hu.regular b (x + t • e0), Finset.mul_sum]
    have hA : Integrable (fun x => (Δ φ) x * u (x + t • e0)) :=
      integrate_compact_mul (laplacian_continuous hφ)
        (hu.regular.continuous.comp (continuous_id.add continuous_const))
        (laplacian_compact hφ hφc)
    have hB : Integrable (fun x => φ x * (u (x + t • e0) - u (x + t • e0) ^ 3)) :=
      integrate_compact_mul hφ.continuous
        ((hu.regular.continuous.comp (continuous_id.add continuous_const)).sub
          ((hu.regular.continuous.comp (continuous_id.add continuous_const)).pow 3)) hφc
    rw [integral_add hA hB, hΔeq]
    have hC : Integrable (fun x => φ x * (Δ u) (x + t • e0)) :=
      integrate_compact_mul hφ.continuous
        ((laplacian_continuous hu.regular).comp (continuous_id.add continuous_const)) hφc
    rw [← integral_add hC hB]
    have hzero : (fun x => φ x * (Δ u) (x + t • e0) +
        φ x * (u (x + t • e0) - u (x + t • e0) ^ 3)) = fun _ => 0 := by
      funext x
      have hsol := hu.solution (x + t • e0)
      calc
        φ x * (Δ u) (x + t • e0) + φ x * (u (x + t • e0) - u (x + t • e0) ^ 3)
            = φ x * ((Δ u) (x + t • e0) + u (x + t • e0) - u (x + t • e0) ^ 3) := by ring
        _ = 0 := by rw [hsol, mul_zero]
    rw [hzero, integral_zero]
  let F : ℕ → Space → ℝ := fun n x =>
    (Δ φ) x * u (x + (n : ℝ) • e0) + φ x * (u (x + (n : ℝ) • e0) - u (x + (n : ℝ) • e0) ^ 3)
  let G : Space → ℝ := fun x => (Δ φ) x * uPlus u x + φ x * (uPlus u x - (uPlus u x) ^ 3)
  let bound : Space → ℝ := fun x => |(Δ φ) x| + 2 * |φ x|
  have hFmeas (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    have hcont : Continuous (F n) :=
      ((laplacian_continuous hφ).mul
        (hu.regular.continuous.comp (continuous_id.add continuous_const))).add
        (hφ.continuous.mul
          ((hu.regular.continuous.comp (continuous_id.add continuous_const)).sub
            ((hu.regular.continuous.comp (continuous_id.add continuous_const)).pow 3)))
    exact hcont.aestronglyMeasurable
  have hbound : Integrable bound volume := by
    have h1 : Integrable (fun x => |(Δ φ) x|) volume :=
      (laplacian_continuous hφ).abs.integrable_of_hasCompactSupport
        ((laplacian_compact hφ hφc).comp_left abs_zero)
    have h2 : Integrable (fun x => 2 * |φ x|) volume :=
      (continuous_const.mul hφ.continuous.abs).integrable_of_hasCompactSupport
        ((hφc.comp_left abs_zero).mul_left)
    exact h1.add h2
  have hdom (n : ℕ) : ∀ᵐ x ∂volume, ‖F n x‖ ≤ bound x := by
    refine ae_of_all _ fun x => ?_
    have hux := abs_le_one_of_isBoundedSolution hu (x + (n : ℝ) • e0)
    have h1 : |u (x + (n : ℝ) • e0) - u (x + (n : ℝ) • e0) ^ 3| ≤ 2 := by
      have h3 : |u (x + (n : ℝ) • e0) ^ 3| ≤ 1 := by
        rw [abs_pow]
        calc |u (x + (n : ℝ) • e0)| ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hux 3
          _ = 1 := one_pow 3
      calc |u (x + (n : ℝ) • e0) - u (x + (n : ℝ) • e0) ^ 3|
          ≤ |u (x + (n : ℝ) • e0)| + |u (x + (n : ℝ) • e0) ^ 3| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hux h3
        _ = 2 := by norm_num
    rw [Real.norm_eq_abs]
    calc |F n x|
        ≤ |(Δ φ) x * u (x + (n : ℝ) • e0)| +
            |φ x * (u (x + (n : ℝ) • e0) - u (x + (n : ℝ) • e0) ^ 3)| := abs_add_le _ _
      _ = |(Δ φ) x| * |u (x + (n : ℝ) • e0)| +
            |φ x| * |u (x + (n : ℝ) • e0) - u (x + (n : ℝ) • e0) ^ 3| := by rw [abs_mul, abs_mul]
      _ ≤ |(Δ φ) x| * 1 + |φ x| * 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hux (abs_nonneg _))
            (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
      _ = bound x := by dsimp [bound]; ring
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n : ℕ => F n x) atTop (𝓝 (G x)) := by
    refine ae_of_all _ fun x => ?_
    have hux : Tendsto (fun n : ℕ => u (x + (n : ℝ) • e0)) atTop (𝓝 (uPlus u x)) :=
      (tendsto_line_atTop hu hpos x).comp tendsto_natCast_atTop_atTop
    exact (tendsto_const_nhds.mul hux).add (tendsto_const_nhds.mul (hux.sub (hux.pow 3)))
  have hT := tendsto_integral_of_dominated_convergence bound hFmeas hbound hdom hlim
  have h0 : Tendsto (fun n : ℕ => ∫ x, F n x) atTop (𝓝 0) := by
    have heq : (fun n : ℕ => ∫ x, F n x) = fun _ => 0 := funext fun n => hstep (n : ℝ)
    rw [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hT h0

theorem uPlus_stability {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    0 ≤ ∫ x, (‖∇ φ x‖ ^ 2 + (3 * (uPlus u x) ^ 2 - 1) * (φ x) ^ 2) := by
  let F : ℕ → Space → ℝ := fun n x =>
    ‖∇ φ x‖ ^ 2 + (3 * (u (x + (n : ℝ) • e0)) ^ 2 - 1) * (φ x) ^ 2
  let G : Space → ℝ := fun x => ‖∇ φ x‖ ^ 2 + (3 * (uPlus u x) ^ 2 - 1) * (φ x) ^ 2
  let bound : Space → ℝ := fun x => ‖∇ φ x‖ ^ 2 + 2 * (φ x) ^ 2
  have hstep (n : ℕ) : 0 ≤ ∫ x, F n x :=
    stability_ineq (shift_solution hu ((n : ℝ) • e0)) (shift_pos hu hpos ((n : ℝ) • e0)) hφ hφc
  have hFmeas (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    have hcont : Continuous (F n) :=
      ((gradient_continuous hφ).norm.pow 2).add
        (((continuous_const.mul
          ((hu.regular.continuous.comp (continuous_id.add continuous_const)).pow 2)).sub
          continuous_const).mul (hφ.continuous.pow 2))
    exact hcont.aestronglyMeasurable
  have hbound : Integrable bound volume := by
    have h1 : Integrable (fun x => ‖∇ φ x‖ ^ 2) volume :=
      (inner_gradient_integrable hφ hφ hφc).congr (ae_of_all _ fun x => real_inner_self_eq_norm_sq _)
    have hφsqc : HasCompactSupport (fun x => (φ x) ^ 2) :=
      HasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) hφc (by norm_num)
    have h2 : Integrable (fun x => 2 * (φ x) ^ 2) volume :=
      (continuous_const.mul (hφ.continuous.pow 2)).integrable_of_hasCompactSupport hφsqc.mul_left
    exact h1.add h2
  have hdom (n : ℕ) : ∀ᵐ x ∂volume, ‖F n x‖ ≤ bound x := by
    refine ae_of_all _ fun x => ?_
    have hux := abs_le.mp (abs_le_one_of_isBoundedSolution hu (x + (n : ℝ) • e0))
    have hsq : u (x + (n : ℝ) • e0) ^ 2 ≤ 1 := by nlinarith [hux.1, hux.2]
    have h3 : |3 * u (x + (n : ℝ) • e0) ^ 2 - 1| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u (x + (n : ℝ) • e0))]
    rw [Real.norm_eq_abs]
    calc |F n x|
        ≤ |‖∇ φ x‖ ^ 2| + |(3 * u (x + (n : ℝ) • e0) ^ 2 - 1) * (φ x) ^ 2| := abs_add_le _ _
      _ = ‖∇ φ x‖ ^ 2 + |3 * u (x + (n : ℝ) • e0) ^ 2 - 1| * (φ x) ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg ‖∇ φ x‖), abs_mul, abs_of_nonneg (sq_nonneg (φ x))]
      _ ≤ ‖∇ φ x‖ ^ 2 + 2 * (φ x) ^ 2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right h3 (sq_nonneg (φ x)))
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n : ℕ => F n x) atTop (𝓝 (G x)) := by
    refine ae_of_all _ fun x => ?_
    have hux : Tendsto (fun n : ℕ => u (x + (n : ℝ) • e0)) atTop (𝓝 (uPlus u x)) :=
      (tendsto_line_atTop hu hpos x).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.add (((tendsto_const_nhds.mul (hux.pow 2)).sub tendsto_const_nhds).mul
      tendsto_const_nhds)
  have hT := tendsto_integral_of_dominated_convergence bound hFmeas hbound hdom hlim
  exact ge_of_tendsto hT (Eventually.of_forall hstep)

theorem integral_partial_eq_zero {g : Space → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (e : Space) :
    ∫ x, partialDerivative g e x = 0 := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Space) |>.mp hgc.isBounded
  let R' : ℝ := max R 0 + 1
  have hR'pos : 0 < R' := by dsimp [R']; linarith [le_max_right R 0]
  let χ : ContDiffBump (0 : Space) := ⟨R', R' + 1, hR'pos, by linarith⟩
  have hχ1 : ContDiff ℝ 1 (χ : Space → ℝ) := χ.contDiff
  have hIbP := integrate_shifted_by_parts hg hχ1 χ.hasCompactSupport 0 e
  have hlhs : (fun x => partialDerivative χ e x * g (x + 0)) = fun _ => 0 := by
    funext x
    simp only [add_zero]
    by_cases hx : x ∈ tsupport g
    · have hball : x ∈ Metric.ball (0 : Space) R' := by
        have hmem := hR hx
        rw [Metric.mem_closedBall] at hmem
        rw [Metric.mem_ball]
        dsimp [R']
        linarith [le_max_left R 0]
      have hev : (χ : Space → ℝ) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hball] with y hy
        exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      have hfd : fderiv ℝ (χ : Space → ℝ) x = 0 := by
        rw [hev.fderiv_eq, fderiv_const_apply]
      simp [partialDerivative, hfd]
    · have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hgx]
  have hrhs : (fun x => χ x * partialDerivative g e (x + 0)) = fun x => partialDerivative g e x := by
    funext x
    simp only [add_zero]
    by_cases hx : x ∈ tsupport g
    · have hcb : x ∈ Metric.closedBall (0 : Space) R' := by
        have hmem := hR hx
        rw [Metric.mem_closedBall] at hmem ⊢
        dsimp [R']
        linarith [le_max_left R 0]
      rw [χ.one_of_mem_closedBall hcb, one_mul]
    · have hev : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfd : fderiv ℝ g x = 0 := by
        rw [hev.fderiv_eq, fderiv_const_apply]
      simp [partialDerivative, hfd]
  rw [hlhs, hrhs, integral_zero] at hIbP
  linarith

theorem integral_laplacian_eq_zero {φ : Space → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) : ∫ x, (Δ φ) x = 0 := by
  let b := EuclideanSpace.basisFun (Fin 5) ℝ
  have hint (i : Fin 5) : Integrable (partialDerivative (partialDerivative φ (b i)) (b i)) volume :=
    (partial_continuous (partial_contDiff hφ (b i)) (b i)).integrable_of_hasCompactSupport
      (partial_compact (partial_compact hφc (b i)) (b i))
  have hfun : (Δ φ) = fun x => ∑ i : Fin 5, partialDerivative (partialDerivative φ (b i)) (b i) x :=
    funext (laplacian_as_partials hφ b)
  rw [hfun, integral_finsetSum _ fun i _ => hint i]
  calc
    ∑ i : Fin 5, ∫ x, partialDerivative (partialDerivative φ (b i)) (b i) x
        = ∑ _i : Fin 5, (0 : ℝ) :=
      Finset.sum_congr rfl fun i _ =>
        integral_partial_eq_zero (partial_contDiff hφ (b i)) (partial_compact hφc (b i)) (b i)
    _ = 0 := Finset.sum_const_zero

theorem sup_value_of_uPlus_const {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hconst : ∃ c : ℝ, ∀ x : Space, uPlus u x = c) :
    ∀ x : Space, uPlus u x = 1 := by
  obtain ⟨c, hc⟩ := hconst
  let B : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩
  have hB2 : ContDiff ℝ 2 (B : Space → ℝ) := B.contDiff
  have hB1 : ContDiff ℝ 1 (B : Space → ℝ) := B.contDiff
  have hBc : HasCompactSupport (B : Space → ℝ) := B.hasCompactSupport
  have hB0 : B 0 = 1 := B.one_of_mem_closedBall (by simp [B])
  have hBint : Integrable (B : Space → ℝ) volume :=
    B.continuous.integrable_of_hasCompactSupport hBc
  have hBpos : 0 < ∫ x, B x :=
    integral_pos_of_integrable_nonneg_nonzero (x := (0 : Space)) B.continuous hBint
      (fun _ => B.nonneg) (by simp [hB0])
  have hBsqc : HasCompactSupport (fun x => (B x) ^ 2) :=
    HasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) hBc (by norm_num)
  have hBsq_int : Integrable (fun x => (B x) ^ 2) volume :=
    (B.continuous.pow 2).integrable_of_hasCompactSupport hBsqc
  have hBsq_pos : 0 < ∫ x, (B x) ^ 2 :=
    integral_pos_of_integrable_nonneg_nonzero (x := (0 : Space)) (B.continuous.pow 2) hBsq_int
      (fun _ => sq_nonneg _) (by simp [hB0])
  have hweak := uPlus_weak_solution hu hpos hB2 hBc
  have hweak_c : (∫ x, (Δ (B : Space → ℝ)) x * c) + (∫ x, B x * (c - c ^ 3)) = 0 := by
    have h1 : Integrable (fun x => (Δ (B : Space → ℝ)) x * c) volume :=
      ((laplacian_continuous hB2).mul continuous_const).integrable_of_hasCompactSupport
        ((laplacian_compact hB2 hBc).mul_right)
    have h2 : Integrable (fun x => B x * (c - c ^ 3)) volume :=
      (B.continuous.mul continuous_const).integrable_of_hasCompactSupport (hBc.mul_right)
    rw [← integral_add h1 h2]
    exact (integral_congr_ae (ae_of_all _ fun x => by rw [hc x])).symm.trans hweak
  rw [integral_mul_const, integral_laplacian_eq_zero hB2 hBc, zero_mul, zero_add,
    integral_mul_const] at hweak_c
  have hc_cubic : c - c ^ 3 = 0 := by
    rcases mul_eq_zero.mp hweak_c with h | h
    · exact absurd h hBpos.ne'
    · exact h
  have hc_gt : -1 < c := by
    have h1 := (abs_lt.mp (abs_lt_one_of_posDeriv hu hpos 0)).1
    have h2 := (sup_bounds hu hpos 0).1
    have h3 : uPlus u 0 = c := hc 0
    dsimp [uPlus] at h3
    linarith
  have hc_ne_zero : c ≠ 0 := by
    intro hc0
    let Igrad : ℝ := ∫ y : Space, ‖∇ (B : Space → ℝ) y‖ ^ 2
    let IL2 : ℝ := ∫ y : Space, (B y) ^ 2
    have hIgrad_nn : 0 ≤ Igrad := integral_nonneg fun y => sq_nonneg _
    let r : ℝ := Igrad / IL2 + 1
    have hr_gt1 : 1 ≤ r := by dsimp [r]; linarith [div_nonneg hIgrad_nn hBsq_pos.le]
    have hr_pos : 0 < r := by linarith
    let ψ : Space → ℝ := fun x => B (r⁻¹ • x)
    have hψ : ContDiff ℝ 1 ψ := hB1.comp (contDiff_id.const_smul r⁻¹)
    have hψc : HasCompactSupport ψ :=
      hBc.comp_homeomorph (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr_pos.ne'))
    have hstab := uPlus_stability hu hpos hψ hψc
    have hgrad_ψ (x : Space) : ‖∇ ψ x‖ ^ 2 = (r⁻¹) ^ 2 * ‖∇ (B : Space → ℝ) (r⁻¹ • x)‖ ^ 2 := by
      have hf : fderiv ℝ ψ x = r⁻¹ • fderiv ℝ (B : Space → ℝ) (r⁻¹ • x) := by
        have hcomp := (hB1.differentiable one_ne_zero (r⁻¹ • x)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).const_smul r⁻¹)
        have hf' := hcomp.fderiv
        ext v
        change fderiv ℝ ((B : Space → ℝ) ∘ HSMul.hSMul r⁻¹) x v =
          (r⁻¹ • fderiv ℝ (B : Space → ℝ) (r⁻¹ • x)) v
        rw [hf']
        simp
      have hgv : ∇ ψ x = r⁻¹ • ∇ (B : Space → ℝ) (r⁻¹ • x) := by
        simp [gradient, hf]
      rw [hgv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hdim5 : Module.finrank ℝ Space = 5 := by simp [Space]
    have hcov1 : (∫ x : Space, ‖∇ (B : Space → ℝ) (r⁻¹ • x)‖ ^ 2) = r ^ 5 * Igrad := by
      rw [Measure.integral_comp_smul volume (fun y : Space => ‖∇ (B : Space → ℝ) y‖ ^ 2) r⁻¹]
      simp [hdim5, abs_of_pos hr_pos, smul_eq_mul, Igrad]
    have hcov2 : (∫ x : Space, (B (r⁻¹ • x)) ^ 2) = r ^ 5 * IL2 := by
      rw [Measure.integral_comp_smul volume (fun y : Space => (B y) ^ 2) r⁻¹]
      simp [hdim5, abs_of_pos hr_pos, smul_eq_mul, IL2]
    have hstab' : 0 ≤ (r⁻¹) ^ 2 * (r ^ 5 * Igrad) - r ^ 5 * IL2 := by
      have h1 : Integrable (fun x => ‖∇ ψ x‖ ^ 2) volume :=
        (inner_gradient_integrable hψ hψ hψc).congr (ae_of_all _ fun x => real_inner_self_eq_norm_sq _)
      have h2 : Integrable (fun x => (3 * (uPlus u x) ^ 2 - 1) * (ψ x) ^ 2) volume := by
        have heq : (fun x => (3 * (uPlus u x) ^ 2 - 1) * (ψ x) ^ 2) = fun x => -(ψ x) ^ 2 := by
          funext x; rw [hc x, hc0]; ring
        rw [heq]
        have hψsqc : HasCompactSupport (fun x => (ψ x) ^ 2) :=
          HasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) hψc (by norm_num)
        exact ((hψ.continuous.pow 2).neg).integrable_of_hasCompactSupport hψsqc.neg
      rw [integral_add h1 h2] at hstab
      have hi1 : (∫ x : Space, ‖∇ ψ x‖ ^ 2) = (r⁻¹) ^ 2 * (r ^ 5 * Igrad) := by
        calc
          (∫ x : Space, ‖∇ ψ x‖ ^ 2)
              = ∫ x : Space, (r⁻¹) ^ 2 * ‖∇ (B : Space → ℝ) (r⁻¹ • x)‖ ^ 2 :=
            integral_congr_ae (ae_of_all _ hgrad_ψ)
          _ = (r⁻¹) ^ 2 * ∫ x : Space, ‖∇ (B : Space → ℝ) (r⁻¹ • x)‖ ^ 2 :=
            integral_const_mul _ _
          _ = (r⁻¹) ^ 2 * (r ^ 5 * Igrad) := by rw [hcov1]
      have hi2 : (∫ x : Space, (3 * (uPlus u x) ^ 2 - 1) * (ψ x) ^ 2) = -(r ^ 5 * IL2) := by
        have heq : (fun x => (3 * (uPlus u x) ^ 2 - 1) * (ψ x) ^ 2) = fun x => -(B (r⁻¹ • x)) ^ 2 := by
          funext x; rw [hc x, hc0]; dsimp [ψ]; ring
        rw [heq, integral_neg, hcov2]
      linarith
    have hsimp : (r⁻¹) ^ 2 * (r ^ 5 * Igrad) - r ^ 5 * IL2 = r ^ 3 * (Igrad - r ^ 2 * IL2) := by
      field_simp [hr_pos.ne']
    rw [hsimp] at hstab'
    have hdiff : 0 ≤ Igrad - r ^ 2 * IL2 := nonneg_of_mul_nonneg_right hstab' (pow_pos hr_pos 3)
    have hr_sq : r ≤ r ^ 2 := by nlinarith
    have hcontra : Igrad < r ^ 2 * IL2 := by
      have h1 : Igrad < r * IL2 := by
        dsimp [r]
        rw [add_mul, div_mul_cancel₀ _ hBsq_pos.ne', one_mul]
        linarith
      nlinarith [hBsq_pos]
    linarith
  have hc_eq_one : c = 1 := by
    have hfac : c * (c - 1) * (c + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with h0 | h1'
      · exact absurd h0 hc_ne_zero
      · linarith
    · linarith
  intro x
  rw [hc x, hc_eq_one]

/- ### Section 6c: Alberti-Ambrosio-Cabre (2001) exact calibration, minimality, and energy growth -/

noncomputable def energyDensity (f : Space → ℝ) (x : Space) : ℝ :=
  (1 / 2 : ℝ) * ‖∇ f x‖ ^ 2 + (1 / 4 : ℝ) * (1 - (f x) ^ 2) ^ 2

private theorem norm_gradient_sq_as_partials (f : Space → ℝ)
    (b : OrthonormalBasis (Fin 5) ℝ Space) (x : Space) :
    ‖∇ f x‖ ^ 2 = ∑ i : Fin 5, (partialDerivative f (b i) x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_gradient_as_partials f f b x]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem energyDensity_line_deriv {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (x : Space) (c : ℝ) (s : ℝ) :
    let b := EuclideanSpace.basisFun (Fin 5) ℝ
    let y := x + (s * c) • e0
    HasDerivAt (fun r : ℝ => energyDensity u (x + (r * c) • e0))
      (c * (∑ i : Fin 5, partialDerivative (fun z => partialDerivative u e0 z *
        partialDerivative u (b i) z) (b i) y)) s := by
  intro b y
  have hU1 : ContDiff ℝ 1 u := hu.regular.of_le (by norm_num)
  let v := partialDerivative u e0
  let g (i : Fin 5) := partialDerivative u (b i)
  have hv : ContDiff ℝ 1 v := partial_contDiff hu.regular e0
  have hg (i : Fin 5) : ContDiff ℝ 1 (g i) := partial_contDiff hu.regular (b i)
  have hpath : HasDerivAt (fun r : ℝ => x + (r * c) • e0) (c • e0) s := by
    have h1 : HasDerivAt (fun r : ℝ => r * c) c s := by simpa using (hasDerivAt_id s).mul_const c
    simpa using (h1.smul_const e0).const_add x
  have hgi_deriv (i : Fin 5) :
      HasDerivAt (fun r : ℝ => (g i (x + (r * c) • e0)) ^ 2)
        (2 * g i y * (c * partialDerivative (g i) e0 y)) s := by
    have h1 : HasDerivAt (fun r : ℝ => g i (x + (r * c) • e0))
        (c * partialDerivative (g i) e0 y) s := by
      have hcomp := ((hg i).differentiable one_ne_zero y).hasFDerivAt.comp_hasDerivAt s hpath
      exact hcomp.congr_deriv (by simp [partialDerivative, map_smul, smul_eq_mul])
    exact (h1.pow 2).congr_deriv (by ring)
  have hu_deriv : HasDerivAt (fun r : ℝ => u (x + (r * c) • e0)) (c * v y) s := by
    have hcomp := (hU1.differentiable one_ne_zero y).hasFDerivAt.comp_hasDerivAt s hpath
    exact hcomp.congr_deriv (by simp [v, partialDerivative, map_smul, smul_eq_mul])
  have hpot_deriv : HasDerivAt (fun r : ℝ => (1 / 4 : ℝ) * (1 - (u (x + (r * c) • e0)) ^ 2) ^ 2)
      (c * (v y * (u y ^ 3 - u y))) s := by
    have h1 : HasDerivAt (fun r : ℝ => 1 - (u (x + (r * c) • e0)) ^ 2)
        (-(2 * u y * (c * v y))) s := by
      exact ((hu_deriv.pow 2).const_sub 1).congr_deriv (by ring)
    have h2 := (h1.pow 2).const_mul (1 / 4 : ℝ)
    refine h2.congr_deriv ?_
    ring
  have hsum_deriv : HasDerivAt (fun r : ℝ => (1 / 2 : ℝ) * ∑ i : Fin 5, (g i (x + (r * c) • e0)) ^ 2)
      (c * ∑ i : Fin 5, g i y * partialDerivative (g i) e0 y) s := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 5))) fun i _ => hgi_deriv i
    have hmul := hsum.const_mul (1 / 2 : ℝ)
    refine hmul.congr_deriv ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have htot := hsum_deriv.add hpot_deriv
  have hfun : (fun r : ℝ => energyDensity u (x + (r * c) • e0)) =
      fun r : ℝ => (1 / 2 : ℝ) * ∑ i : Fin 5, (g i (x + (r * c) • e0)) ^ 2 +
        (1 / 4 : ℝ) * (1 - (u (x + (r * c) • e0)) ^ 2) ^ 2 := by
    funext r
    simp only [energyDensity, norm_gradient_sq_as_partials u b, g]
  rw [hfun]
  refine htot.congr_deriv ?_
  have hdiv_i (i : Fin 5) :
      partialDerivative (fun z => v z * g i z) (b i) y =
        g i y * partialDerivative (g i) e0 y + v y * partialDerivative (g i) (b i) y := by
    have hf := (hv.differentiable one_ne_zero y).hasFDerivAt.mul
      ((hg i).differentiable one_ne_zero y).hasFDerivAt
    have he := congrArg (fun L : Space →L[ℝ] ℝ => L (b i)) hf.fderiv
    change partialDerivative (fun z => v z * g i z) (b i) y =
      v y * partialDerivative (g i) (b i) y + g i y * partialDerivative v (b i) y at he
    rw [he]
    have hsym : partialDerivative v (b i) y = partialDerivative (g i) e0 y :=
      partial_comm hu.regular y e0 (b i)
    rw [hsym]
    ring
  have hsum_div : (∑ i : Fin 5, partialDerivative (fun z => v z * g i z) (b i) y) =
      (∑ i : Fin 5, g i y * partialDerivative (g i) e0 y) + v y * (u y ^ 3 - u y) := by
    simp_rw [hdiv_i]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlap : (∑ i : Fin 5, partialDerivative (g i) (b i) y) = (Δ u) y :=
      (laplacian_as_partials hu.regular b y).symm
    have hsol := hu.solution y
    rw [hlap]
    have hlap_eq : (Δ u) y = u y ^ 3 - u y := by linarith
    rw [hlap_eq]
  rw [show (∑ i : Fin 5, partialDerivative (fun z => partialDerivative u e0 z *
      partialDerivative u (b i) z) (b i) y) =
      (∑ i : Fin 5, g i y * partialDerivative (g i) e0 y) + v y * (u y ^ 3 - u y) from hsum_div]
  ring

private theorem calibration_field_contDiff_and_partial {H : Space → ℝ} (hH : ContDiff ℝ 1 H)
    {τ : Space → ℝ} (hτ : ContDiff ℝ 1 τ) (d : Space) :
    let A : Space → ℝ := fun x => ∫ s in (0 : ℝ)..1, τ x * H (x + (s * τ x) • e0)
    ContDiff ℝ 1 A ∧
    ∀ x : Space, partialDerivative A d x =
      H (x + τ x • e0) * partialDerivative τ d x +
        ∫ s in (0 : ℝ)..1, τ x * partialDerivative H d (x + (s * τ x) • e0) := by
  intro A
  let Φ (x : Space) (s : ℝ) : Space := x + (s * τ x) • e0
  let F (x : Space) (s : ℝ) : ℝ := τ x * H (Φ x s)
  let F' (x : Space) (s : ℝ) : Space →L[ℝ] ℝ :=
    τ x • ((fderiv ℝ H (Φ x s)).comp
      (ContinuousLinearMap.id ℝ Space + (s • fderiv ℝ τ x).smulRight e0)) +
    H (Φ x s) • fderiv ℝ τ x
  have hΦ_cont : Continuous (fun p : Space × ℝ => Φ p.1 p.2) := by
    dsimp only [Φ]
    fun_prop
  have hF_cont : Continuous (fun p : Space × ℝ => F p.1 p.2) := by
    dsimp only [F]
    exact (hτ.continuous.comp continuous_fst).mul (hH.continuous.comp hΦ_cont)
  have hF'_cont : Continuous (fun p : Space × ℝ => F' p.1 p.2) := by
    dsimp only [F']
    have h1 : Continuous (fun p : Space × ℝ => fderiv ℝ H (Φ p.1 p.2)) :=
      (hH.continuous_fderiv one_ne_zero).comp hΦ_cont
    have h2 : Continuous (fun p : Space × ℝ => fderiv ℝ τ p.1) :=
      (hτ.continuous_fderiv one_ne_zero).comp continuous_fst
    have h3 : Continuous (fun p : Space × ℝ =>
        ContinuousLinearMap.id ℝ Space + (p.2 • fderiv ℝ τ p.1).smulRight e0) := by
      refine continuous_const.add ?_
      exact ((ContinuousLinearMap.smulRightL ℝ Space Space).flip e0).continuous.comp
        (continuous_snd.smul h2)
    have h4 : Continuous (fun p : Space × ℝ =>
        (fderiv ℝ H (Φ p.1 p.2)).comp
          (ContinuousLinearMap.id ℝ Space + (p.2 • fderiv ℝ τ p.1).smulRight e0)) :=
      (ContinuousLinearMap.compL ℝ Space Space ℝ).continuous₂.comp₂ h1 h3
    exact ((hτ.continuous.comp continuous_fst).smul h4).add ((hH.continuous.comp hΦ_cont).smul h2)
  have hF_deriv (x : Space) (s : ℝ) : HasFDerivAt (fun z => F z s) (F' x s) x := by
    have hτd := (hτ.differentiable one_ne_zero x).hasFDerivAt
    have hΦd : HasFDerivAt (fun z => Φ z s)
        (ContinuousLinearMap.id ℝ Space + (s • fderiv ℝ τ x).smulRight e0) x := by
      have hsm : HasFDerivAt (fun z => (s * τ z) • e0) ((s • fderiv ℝ τ x).smulRight e0) x := by
        have h1 : HasFDerivAt (fun z => s * τ z) (s • fderiv ℝ τ x) x := hτd.const_mul s
        simpa using h1.smul_const e0
      exact (hasFDerivAt_id x).add hsm
    have hHd : HasFDerivAt (fun z => H (Φ z s))
        ((fderiv ℝ H (Φ x s)).comp
          (ContinuousLinearMap.id ℝ Space + (s • fderiv ℝ τ x).smulRight e0)) x :=
      (hH.differentiable one_ne_zero (Φ x s)).hasFDerivAt.comp x hΦd
    exact hτd.mul hHd
  have hA_deriv (x₀ : Space) : HasFDerivAt A (∫ s in (0 : ℝ)..1, F' x₀ s) x₀ := by
    let Bball : Set Space := Metric.closedBall x₀ 1
    have hB_nhds : Bball ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds x₀ (by norm_num)
    have hK : IsCompact (Bball ×ˢ Set.Icc (0 : ℝ) 1) :=
      (isCompact_closedBall x₀ 1).prod isCompact_Icc
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'_cont.continuousOn
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := fun _ => M) hB_nhds ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun x =>
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact (hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
    · exact (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · refine ae_of_all _ fun s hs x hx => ?_
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
        exact ⟨hs.1.le, hs.2⟩
      exact hM (x, s) ⟨hx, hs'⟩
    · exact ae_of_all _ fun s _ x _ => hF_deriv x s
  have hA_contDiff : ContDiff ℝ 1 A := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hA_deriv x).differentiableAt, ?_⟩
    have hfeq : fderiv ℝ A = fun x => ∫ s in (0 : ℝ)..1, F' x s :=
      funext fun x => (hA_deriv x).fderiv
    rw [hfeq]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF'_cont 0 1
  refine ⟨hA_contDiff, fun x => ?_⟩
  have hfd : fderiv ℝ A x = ∫ s in (0 : ℝ)..1, F' x s := (hA_deriv x).fderiv
  have hintF' : IntervalIntegrable (F' x) volume 0 1 :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have happly : partialDerivative A d x = ∫ s in (0 : ℝ)..1, F' x s d := by
    unfold partialDerivative
    rw [hfd]
    let ev : (Space →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ d
    exact (ev.intervalIntegral_comp_comm hintF').symm
  rw [happly]
  have hsplit (s : ℝ) : F' x s d =
      (H (Φ x s) + s * τ x * partialDerivative H e0 (Φ x s)) * partialDerivative τ d x +
        τ x * partialDerivative H d (Φ x s) := by
    dsimp only [F', partialDerivative]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, map_add, map_smul]
    ring
  simp_rw [hsplit]
  have hInt1 : IntervalIntegrable
      (fun s : ℝ => (H (Φ x s) + s * τ x * partialDerivative H e0 (Φ x s)) * partialDerivative τ d x)
      volume 0 1 := by
    have hc : Continuous (fun s : ℝ =>
        (H (Φ x s) + s * τ x * partialDerivative H e0 (Φ x s)) * partialDerivative τ d x) := by
      have hΦs : Continuous (fun s : ℝ => Φ x s) := hΦ_cont.comp (continuous_const.prodMk continuous_id)
      exact ((hH.continuous.comp hΦs).add
        ((continuous_id.mul continuous_const).mul ((partial_continuous hH e0).comp hΦs))).mul
        continuous_const
    exact hc.intervalIntegrable 0 1
  have hInt2 : IntervalIntegrable (fun s : ℝ => τ x * partialDerivative H d (Φ x s)) volume 0 1 := by
    have hc : Continuous (fun s : ℝ => τ x * partialDerivative H d (Φ x s)) :=
      continuous_const.mul ((partial_continuous hH d).comp
        (hΦ_cont.comp (continuous_const.prodMk continuous_id)))
    exact hc.intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hInt1 hInt2, intervalIntegral.integral_mul_const]
  congr 1
  have hftc : (∫ s in (0 : ℝ)..1, (H (Φ x s) + s * τ x * partialDerivative H e0 (Φ x s))) =
      H (x + τ x • e0) := by
    have hderiv (s : ℝ) : HasDerivAt (fun r : ℝ => r * H (Φ x r))
        (H (Φ x s) + s * τ x * partialDerivative H e0 (Φ x s)) s := by
      have hpath : HasDerivAt (fun r : ℝ => Φ x r) (τ x • e0) s := by
        have h1 : HasDerivAt (fun r : ℝ => r * τ x) (τ x) s := by
          simpa using (hasDerivAt_id s).mul_const (τ x)
        simpa [Φ] using (h1.smul_const e0).const_add x
      have hHcomp : HasDerivAt (fun r : ℝ => H (Φ x r)) (τ x * partialDerivative H e0 (Φ x s)) s := by
        have h := (hH.differentiable one_ne_zero (Φ x s)).hasFDerivAt.comp_hasDerivAt s hpath
        exact h.congr_deriv (by simp [partialDerivative, map_smul, smul_eq_mul])
      have hm := (hasDerivAt_id s).mul hHcomp
      exact hm.congr_deriv (by simp only [id_eq]; ring)
    have hInt0 : IntervalIntegrable
        (fun s : ℝ => H (Φ x s) + s * τ x * partialDerivative H e0 (Φ x s)) volume 0 1 := by
      have hΦs : Continuous (fun s : ℝ => Φ x s) := hΦ_cont.comp (continuous_const.prodMk continuous_id)
      exact ((hH.continuous.comp hΦs).add
        ((continuous_id.mul continuous_const).mul ((partial_continuous hH e0).comp hΦs))).intervalIntegrable 0 1
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) hInt0
    simpa [Φ] using hres
  rw [hftc]

theorem calibration_energy_identity {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    {τ : Space → ℝ} (hτ : ContDiff ℝ 1 τ) (hτc : HasCompactSupport τ) :
    let w : Space → ℝ := fun x => u (x + τ x • e0)
    (∫ x, (energyDensity w x - energyDensity u x)) =
      (1 / 2 : ℝ) * ∫ x, (partialDerivative u e0 (x + τ x • e0)) ^ 2 * ‖∇ τ x‖ ^ 2 := by
  intro w
  let b := EuclideanSpace.basisFun (Fin 5) ℝ
  let v := partialDerivative u e0
  let g (i : Fin 5) := partialDerivative u (b i)
  let H (i : Fin 5) (y : Space) := v y * g i y
  let A (i : Fin 5) (x : Space) := ∫ s in (0 : ℝ)..1, τ x * H i (x + (s * τ x) • e0)
  have hU1 : ContDiff ℝ 1 u := hu.regular.of_le (by norm_num)
  have hv : ContDiff ℝ 1 v := partial_contDiff hu.regular e0
  have hg (i : Fin 5) : ContDiff ℝ 1 (g i) := partial_contDiff hu.regular (b i)
  have hH (i : Fin 5) : ContDiff ℝ 1 (H i) := hv.mul (hg i)
  have hA (i : Fin 5) := calibration_field_contDiff_and_partial (hH i) hτ (b i)
  have hAc (i : Fin 5) : HasCompactSupport (A i) := by
    refine hτc.mono' fun x hx => ?_
    apply subset_tsupport τ
    change τ x ≠ 0
    intro h0
    apply hx
    simp [A, h0]
  have hA_int0 (i : Fin 5) : ∫ x, partialDerivative (A i) (b i) x = 0 :=
    integral_partial_eq_zero (hA i).1 (hAc i) (b i)
  have hw_grad (x : Space) :
      ∇ w x = ∇ u (x + τ x • e0) + v (x + τ x • e0) • ∇ τ x := by
    have hφ : HasFDerivAt (fun z : Space => z + τ z • e0)
        (ContinuousLinearMap.id ℝ Space + (fderiv ℝ τ x).smulRight e0) x :=
      (hasFDerivAt_id x).add ((hτ.differentiable one_ne_zero x).hasFDerivAt.smul_const e0)
    have hw_fd : fderiv ℝ w x =
        fderiv ℝ u (x + τ x • e0) + v (x + τ x • e0) • fderiv ℝ τ x := by
      have hcomp := (hU1.differentiable one_ne_zero (x + τ x • e0)).hasFDerivAt.comp x hφ
      ext d
      change fderiv ℝ (u ∘ fun z : Space => z + τ z • e0) x d = _
      rw [hcomp.fderiv]
      simp [v, partialDerivative, mul_comm]
    simp [gradient, hw_fd]
  have hpt (x : Space) :
      energyDensity w x - energyDensity u x =
        (∑ i : Fin 5, partialDerivative (A i) (b i) x) +
          (1 / 2 : ℝ) * ((v (x + τ x • e0)) ^ 2 * ‖∇ τ x‖ ^ 2) := by
    let y1 := x + τ x • e0
    have hdiv_sum : (∑ i : Fin 5, partialDerivative (A i) (b i) x) =
        v y1 * inner ℝ (∇ u y1) (∇ τ x) + (energyDensity u y1 - energyDensity u x) := by
      rw [show (∑ i : Fin 5, partialDerivative (A i) (b i) x) =
          ∑ i : Fin 5, (H i (x + τ x • e0) * partialDerivative τ (b i) x +
            ∫ s in (0 : ℝ)..1, τ x * partialDerivative (H i) (b i) (x + (s * τ x) • e0)) from
          Finset.sum_congr rfl fun i _ => (hA i).2 x]
      rw [Finset.sum_add_distrib]
      congr 1
      · have hinner : inner ℝ (∇ u y1) (∇ τ x) =
            ∑ i : Fin 5, g i y1 * partialDerivative τ (b i) x := by
          rw [← b.sum_inner_mul_inner (∇ u y1) (∇ τ x)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← real_inner_comm (b i) (∇ τ x), gradient, InnerProductSpace.toDual_symm_apply,
            gradient, InnerProductSpace.toDual_symm_apply]
          rfl
        rw [hinner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [H, y1]
        ring
      · have hInt_i (i : Fin 5) : IntervalIntegrable
            (fun s : ℝ => τ x * partialDerivative (H i) (b i) (x + (s * τ x) • e0)) volume 0 1 := by
          have hc : Continuous (fun s : ℝ =>
              τ x * partialDerivative (H i) (b i) (x + (s * τ x) • e0)) :=
            continuous_const.mul ((partial_continuous (hH i) (b i)).comp
              (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)))
          exact hc.intervalIntegrable 0 1
        rw [← intervalIntegral.integral_finsetSum fun i _ => hInt_i i]
        have hpull : (fun s : ℝ => ∑ i : Fin 5,
            τ x * partialDerivative (H i) (b i) (x + (s * τ x) • e0)) =
            fun s : ℝ => τ x * ∑ i : Fin 5,
              partialDerivative (H i) (b i) (x + (s * τ x) • e0) := by
          funext s; rw [Finset.mul_sum]
        rw [hpull]
        have hIntSum : IntervalIntegrable
            (fun s : ℝ => τ x * ∑ i : Fin 5, partialDerivative (H i) (b i) (x + (s * τ x) • e0))
            volume 0 1 := by
          rw [← hpull]
          exact IntervalIntegrable.sum Finset.univ fun i _ => hInt_i i
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => energyDensity_line_deriv hu x (τ x) s) hIntSum
        simpa only [y1, one_mul, zero_mul, zero_smul, add_zero] using hftc
    have hnorm : ‖∇ w x‖ ^ 2 = ‖∇ u y1‖ ^ 2 + 2 * (v y1 * inner ℝ (∇ u y1) (∇ τ x)) +
        (v y1) ^ 2 * ‖∇ τ x‖ ^ 2 := by
      rw [hw_grad x, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
    have hw_val : w x = u y1 := rfl
    dsimp only [energyDensity] at hdiv_sum ⊢
    rw [hnorm, hw_val, hdiv_sum]
    ring
  have hIntA (i : Fin 5) : Integrable (fun x => partialDerivative (A i) (b i) x) volume :=
    (partial_continuous (hA i).1 (b i)).integrable_of_hasCompactSupport
      (partial_compact (hAc i) (b i))
  have hIntSumA : Integrable (fun x => ∑ i : Fin 5, partialDerivative (A i) (b i) x) volume :=
    integrable_finsetSum _ fun i _ => hIntA i
  have hIntGrad : Integrable (fun x => (v (x + τ x • e0)) ^ 2 * ‖∇ τ x‖ ^ 2) volume := by
    have hcont : Continuous (fun x => (v (x + τ x • e0)) ^ 2 * ‖∇ τ x‖ ^ 2) := by
      have h1 : Continuous (fun x => v (x + τ x • e0)) :=
        hv.continuous.comp (continuous_id.add (hτ.continuous.smul continuous_const))
      exact (h1.pow 2).mul ((gradient_continuous hτ).norm.pow 2)
    have hcs : HasCompactSupport (fun x => (v (x + τ x • e0)) ^ 2 * ‖∇ τ x‖ ^ 2) := by
      refine hτc.mono' fun x hx => ?_
      apply support_fderiv_subset ℝ
      change fderiv ℝ τ x ≠ 0
      intro h0
      apply hx
      simp [gradient, h0]
    exact hcont.integrable_of_hasCompactSupport hcs
  have hIntRHS : Integrable (fun x => (1 / 2 : ℝ) * ((v (x + τ x • e0)) ^ 2 * ‖∇ τ x‖ ^ 2)) volume :=
    hIntGrad.const_mul (1 / 2 : ℝ)
  calc
    (∫ x, (energyDensity w x - energyDensity u x))
        = ∫ x, ((∑ i : Fin 5, partialDerivative (A i) (b i) x) +
            (1 / 2 : ℝ) * ((v (x + τ x • e0)) ^ 2 * ‖∇ τ x‖ ^ 2)) :=
      integral_congr_ae (ae_of_all _ hpt)
    _ = (∫ x, ∑ i : Fin 5, partialDerivative (A i) (b i) x) +
          ∫ x, (1 / 2 : ℝ) * ((v (x + τ x • e0)) ^ 2 * ‖∇ τ x‖ ^ 2) :=
      integral_add hIntSumA hIntRHS
    _ = (∑ i : Fin 5, ∫ x, partialDerivative (A i) (b i) x) +
          (1 / 2 : ℝ) * ∫ x, ((v (x + τ x • e0)) ^ 2 * ‖∇ τ x‖ ^ 2) := by
      rw [integral_finsetSum _ fun i _ => hIntA i, integral_const_mul]
    _ = (1 / 2 : ℝ) * ∫ x, ((v (x + τ x • e0)) ^ 2 * ‖∇ τ x‖ ^ 2) := by
      simp_rw [hA_int0]
      simp

theorem calibration_minimizer_shift {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    {τ : Space → ℝ} (hτ : ContDiff ℝ 1 τ) (hτc : HasCompactSupport τ) :
    0 ≤ ∫ x, (energyDensity (fun y => u (y + τ y • e0)) x - energyDensity u x) := by
  rw [calibration_energy_identity hu hτ hτc]
  refine mul_nonneg (by norm_num) ?_
  exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem exists_shift_of_lt_one {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : Space,
      Tendsto (fun t : ℝ => u (x + t • e0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • e0)) atBot (𝓝 (-1)))
    {w : Space → ℝ} (hw : ContDiff ℝ 1 w) (hw_lt : ∀ x : Space, |w x| < 1)
    (hw_cs : HasCompactSupport (fun x => w x - u x)) :
    ∃ τ : Space → ℝ, ContDiff ℝ 1 τ ∧ HasCompactSupport τ ∧
      ∀ x : Space, w x = u (x + τ x • e0) := by
  have hU1 : ContDiff ℝ 1 u := hu.regular.of_le (by norm_num)
  have hv_pos (y : Space) : 0 < partialDerivative u e0 y := by
    have hud := hu.regular.differentiable (by norm_num) y
    simpa only [partialDerivative, hud.lineDeriv_eq_fderiv] using hpos y
  have hex (x : Space) (s : ℝ) (hs : |s| < 1) : ∃ t : ℝ, u (x + t • e0) = s := by
    have hs' := abs_lt.mp hs
    have htop := (hlim x).1.eventually (Ioi_mem_nhds hs'.2)
    have hbot := (hlim x).2.eventually (Iio_mem_nhds hs'.1)
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp htop
    obtain ⟨A, hA⟩ := Filter.eventually_atBot.mp hbot
    let a : ℝ := min A B
    let b : ℝ := max A B
    have hab : a ≤ b := le_trans (min_le_left _ _) (le_max_left _ _)
    have hua : u (x + a • e0) < s := hA a (min_le_left _ _)
    have hub : s < u (x + b • e0) := hB b (le_max_right _ _)
    have hcont : ContinuousOn (fun t : ℝ => u (x + t • e0)) (Set.Icc a b) :=
      (hu.regular.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    obtain ⟨t, _, ht⟩ := intermediate_value_Ioo hab hcont ⟨hua, hub⟩
    exact ⟨t, ht⟩
  let T : Space × ℝ → ℝ := fun p =>
    if h : |p.2| < 1 then Classical.choose (hex p.1 p.2 h) else 0
  have hT_eq (p : Space × ℝ) (hp : |p.2| < 1) : u (p.1 + T p • e0) = p.2 := by
    dsimp only [T]
    rw [dif_pos hp]
    exact Classical.choose_spec (hex p.1 p.2 hp)
  let G : Space × ℝ → Space × ℝ := fun p => (p.1, T p)
  let F : Space × ℝ → Space × ℝ := fun q => (q.1, u (q.1 + q.2 • e0))
  have hT_contAt (p₀ : Space × ℝ) (hp₀ : |p₀.2| < 1) : ContinuousAt T p₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let t₀ := T p₀
    have ht₀ : u (p₀.1 + t₀ • e0) = p₀.2 := hT_eq p₀ hp₀
    have hlt1 : u (p₀.1 + (t₀ - ε) • e0) < p₀.2 := by
      rw [← ht₀]; exact strictMono_line hu hpos p₀.1 (by linarith)
    have hlt2 : p₀.2 < u (p₀.1 + (t₀ + ε) • e0) := by
      rw [← ht₀]; exact strictMono_line hu hpos p₀.1 (by linarith)
    have hopen0 : {p : Space × ℝ | |p.2| < 1} ∈ 𝓝 p₀ :=
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds hp₀
    have hopen1 : {p : Space × ℝ | u (p.1 + (t₀ - ε) • e0) < p.2} ∈ 𝓝 p₀ := by
      have hc : Continuous (fun p : Space × ℝ => u (p.1 + (t₀ - ε) • e0)) :=
        hu.regular.continuous.comp (continuous_fst.add continuous_const)
      exact (isOpen_lt hc continuous_snd).mem_nhds hlt1
    have hopen2 : {p : Space × ℝ | p.2 < u (p.1 + (t₀ + ε) • e0)} ∈ 𝓝 p₀ := by
      have hc : Continuous (fun p : Space × ℝ => u (p.1 + (t₀ + ε) • e0)) :=
        hu.regular.continuous.comp (continuous_fst.add continuous_const)
      exact (isOpen_lt continuous_snd hc).mem_nhds hlt2
    have hmem : ({p : Space × ℝ | |p.2| < 1} ∩
        {p : Space × ℝ | u (p.1 + (t₀ - ε) • e0) < p.2} ∩
        {p : Space × ℝ | p.2 < u (p.1 + (t₀ + ε) • e0)}) ∈ 𝓝 p₀ :=
      Filter.inter_mem (Filter.inter_mem hopen0 hopen1) hopen2
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
    refine ⟨δ, hδ, fun p hp => ?_⟩
    obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hball hp
    have hTp : u (p.1 + T p • e0) = p.2 := hT_eq p hp0
    have hsm := strictMono_line hu hpos p.1
    change u (p.1 + (t₀ - ε) • e0) < p.2 at hp1
    change p.2 < u (p.1 + (t₀ + ε) • e0) at hp2
    have h1 : t₀ - ε < T p := by
      by_contra! hle
      have := hsm.monotone hle
      linarith
    have h2 : T p < t₀ + ε := by
      by_contra! hle
      have := hsm.monotone hle
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hF_equiv (q : Space × ℝ) :
      let y := q.1 + q.2 • e0
      let v0 := partialDerivative u e0 y
      ∃ L : (Space × ℝ) ≃L[ℝ] (Space × ℝ),
        HasFDerivAt F (L : (Space × ℝ) →L[ℝ] (Space × ℝ)) q ∧
        ∀ p : Space × ℝ, (L.symm p).2 = v0⁻¹ * (p.2 - fderiv ℝ u y p.1) := by
    intro y v0
    have hv0_ne : v0 ≠ 0 := (hv_pos y).ne'
    let toLin : (Space × ℝ) →L[ℝ] (Space × ℝ) :=
      (ContinuousLinearMap.fst ℝ Space ℝ).prod
        ((fderiv ℝ u y).comp (ContinuousLinearMap.fst ℝ Space ℝ) +
          v0 • (ContinuousLinearMap.snd ℝ Space ℝ))
    let invLin : (Space × ℝ) →L[ℝ] (Space × ℝ) :=
      (ContinuousLinearMap.fst ℝ Space ℝ).prod
        (v0⁻¹ • ((ContinuousLinearMap.snd ℝ Space ℝ) -
          (fderiv ℝ u y).comp (ContinuousLinearMap.fst ℝ Space ℝ)))
    let L : (Space × ℝ) ≃L[ℝ] (Space × ℝ) :=
      ContinuousLinearEquiv.equivOfInverse toLin invLin
        (fun p => by
          apply Prod.ext
          · rfl
          · simp only [toLin, invLin, ContinuousLinearMap.prod_apply,
              ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
              ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply, smul_eq_mul]
            field_simp [hv0_ne]
            ring)
        (fun p => by
          apply Prod.ext
          · rfl
          · simp only [toLin, invLin, ContinuousLinearMap.prod_apply,
              ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
              ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply, smul_eq_mul]
            field_simp [hv0_ne]
            ring)
    refine ⟨L, ?_, fun p => by
      simp [L, invLin, smul_eq_mul]⟩
    have hsum : HasFDerivAt (fun r : Space × ℝ => r.1 + r.2 • e0)
        (ContinuousLinearMap.fst ℝ Space ℝ +
          (ContinuousLinearMap.snd ℝ Space ℝ).smulRight e0) q :=
      (hasFDerivAt_fst).add (hasFDerivAt_snd.smul_const e0)
    have hucomp := (hU1.differentiable one_ne_zero y).hasFDerivAt.comp q hsum
    have hucomp' : HasFDerivAt (fun r : Space × ℝ => u (r.1 + r.2 • e0))
        ((fderiv ℝ u y).comp (ContinuousLinearMap.fst ℝ Space ℝ) +
          v0 • (ContinuousLinearMap.snd ℝ Space ℝ)) q := by
      refine hucomp.congr_fderiv ?_
      exact ContinuousLinearMap.ext fun p => by simp [v0, partialDerivative, mul_comm]
    exact hasFDerivAt_fst.prodMk hucomp'
  let τ : Space → ℝ := fun x => T (x, w x)
  have hτ_eq (x : Space) : u (x + τ x • e0) = w x := hT_eq (x, w x) (hw_lt x)
  have hτ_deriv (x : Space) : HasFDerivAt τ
      ((partialDerivative u e0 (x + τ x • e0))⁻¹ •
        (fderiv ℝ w x - fderiv ℝ u (x + τ x • e0))) x := by
    let p₀ : Space × ℝ := (x, w x)
    obtain ⟨L, hLF, hLinv⟩ := hF_equiv (G p₀)
    have hGcont : ContinuousAt G p₀ :=
      continuousAt_fst.prodMk (hT_contAt p₀ (hw_lt x))
    have hFG : ∀ᶠ p in 𝓝 p₀, F (G p) = p := by
      have hopen : {p : Space × ℝ | |p.2| < 1} ∈ 𝓝 p₀ :=
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds (hw_lt x)
      filter_upwards [hopen] with p hp
      exact Prod.ext rfl (hT_eq p hp)
    have hGd : HasFDerivAt G (L.symm : (Space × ℝ) →L[ℝ] (Space × ℝ)) p₀ :=
      HasFDerivAt.of_local_left_inverse hGcont hLF hFG
    have hpair : HasFDerivAt (fun z : Space => (z, w z))
        ((ContinuousLinearMap.id ℝ Space).prod (fderiv ℝ w x)) x :=
      (hasFDerivAt_id x).prodMk (hw.differentiable one_ne_zero x).hasFDerivAt
    have hcomp := (hasFDerivAt_snd.comp p₀ hGd).comp x hpair
    refine hcomp.congr_fderiv ?_
    ext d
    change (L.symm (d, fderiv ℝ w x d)).2 = _
    rw [hLinv]
    simp [G, τ, p₀]
  have hτ_cont : Continuous τ :=
    continuous_iff_continuousAt.mpr fun x => (hτ_deriv x).continuousAt
  have hτ_contDiff : ContDiff ℝ 1 τ := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hτ_deriv x).differentiableAt, ?_⟩
    have hfeq : fderiv ℝ τ = fun x =>
        (partialDerivative u e0 (x + τ x • e0))⁻¹ •
          (fderiv ℝ w x - fderiv ℝ u (x + τ x • e0)) :=
      funext fun x => (hτ_deriv x).fderiv
    rw [hfeq]
    have hpath : Continuous (fun x : Space => x + τ x • e0) :=
      continuous_id.add (hτ_cont.smul continuous_const)
    have hinv : Continuous (fun x : Space => (partialDerivative u e0 (x + τ x • e0))⁻¹) :=
      ((partial_continuous hU1 e0).comp hpath).inv₀ fun x => (hv_pos _).ne'
    exact hinv.smul ((hw.continuous_fderiv one_ne_zero).sub
      ((hU1.continuous_fderiv one_ne_zero).comp hpath))
  have hτ_cs : HasCompactSupport τ := by
    refine hw_cs.mono' fun x hx => ?_
    apply subset_tsupport (fun z => w z - u z)
    change w x - u x ≠ 0
    intro h0
    apply hx
    have hwu : w x = u x := sub_eq_zero.mp h0
    have heq : u (x + τ x • e0) = u (x + (0 : ℝ) • e0) := by
      rw [hτ_eq x, hwu, zero_smul, add_zero]
    exact (strictMono_line hu hpos x).injective heq
  exact ⟨τ, hτ_contDiff, hτ_cs, fun x => (hτ_eq x).symm⟩

theorem global_minimizer {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : Space,
      Tendsto (fun t : ℝ => u (x + t • e0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • e0)) atBot (𝓝 (-1)))
    {w : Space → ℝ} (hw : ContDiff ℝ 1 w) (hw_lt : ∀ x : Space, |w x| < 1)
    (hw_cs : HasCompactSupport (fun x => w x - u x)) :
    0 ≤ ∫ x, (energyDensity w x - energyDensity u x) := by
  obtain ⟨τ, hτ, hτc, hweq⟩ := exists_shift_of_lt_one hu hpos hlim hw hw_lt hw_cs
  have hfun : w = fun y => u (y + τ y • e0) := funext hweq
  rw [hfun]
  exact calibration_minimizer_shift hu hτ hτc

private noncomputable def hermiteRamp (s : ℝ) : ℝ :=
  if s ≤ 0 then 1 else if s ≤ 1 then 1 - 3 * s ^ 2 + 2 * s ^ 3 else 0

private noncomputable def hermiteRampDeriv (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s ≤ 1 then -6 * s + 6 * s ^ 2 else 0

private theorem hermiteRamp_bounds (s : ℝ) :
    0 ≤ hermiteRamp s ∧ hermiteRamp s ≤ 1 ∧ |hermiteRampDeriv s| ≤ 3 / 2 := by
  unfold hermiteRamp hermiteRampDeriv
  split_ifs with h0 h1
  · norm_num
  · push Not at h0
    have hpoly : 1 - 3 * s ^ 2 + 2 * s ^ 3 = (1 - s) ^ 2 * (1 + 2 * s) := by ring
    have hpoly2 : 1 - (1 - 3 * s ^ 2 + 2 * s ^ 3) = s ^ 2 * (3 - 2 * s) := by ring
    refine ⟨by rw [hpoly]; nlinarith [sq_nonneg (1 - s)], by nlinarith [sq_nonneg s], ?_⟩
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (s - 1 / 2)]
  · norm_num

private theorem hermiteRamp_hasDerivAt (s : ℝ) :
    HasDerivAt hermiteRamp (hermiteRampDeriv s) s := by
  have hlt (t : ℝ) (ht : t < 0) : HasDerivAt hermiteRamp 0 t := by
    have hev : hermiteRamp =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with r hr
      have hr' : r ≤ 0 := (Set.mem_Iio.mp hr).le
      simp only [hermiteRamp, hr', ↓reduceIte]
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
  have hgt (t : ℝ) (ht : 1 < t) : HasDerivAt hermiteRamp 0 t := by
    have hev : hermiteRamp =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with r hr
      have hr' : 1 < r := Set.mem_Ioi.mp hr
      simp only [hermiteRamp, show ¬ r ≤ 0 by linarith, show ¬ r ≤ 1 by linarith, ↓reduceIte]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  have hmid (t : ℝ) : HasDerivAt (fun r : ℝ => 1 - 3 * r ^ 2 + 2 * r ^ 3) (-6 * t + 6 * t ^ 2) t := by
    have h1 := ((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).const_sub 1
    have h2 := (hasDerivAt_pow 3 t).const_mul (2 : ℝ)
    exact (h1.add h2).congr_deriv (by ring)
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · simp [hermiteRampDeriv, hs0.le]
    exact hlt s hs0
  · simp only [hermiteRampDeriv, le_refl, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    refine Filter.eventually_iff_exists_mem.mpr ⟨Metric.ball (0 : ℝ) (min 1 (ε / 5)) \ {0},
      sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 (lt_min one_pos (by linarith))) _, ?_⟩
    intro t ht
    have htn : t ≠ 0 := ht.2
    have htb : |t| < min 1 (ε / 5) := by simpa [Real.dist_eq] using ht.1
    have ht1 : |t| < 1 := lt_of_lt_of_le htb (min_le_left _ _)
    have htε : |t| < ε / 5 := lt_of_lt_of_le htb (min_le_right _ _)
    rw [Real.dist_eq, sub_zero, smul_eq_mul, zero_add]
    by_cases hts : t ≤ 0
    · simp [hermiteRamp, hts, hε]
    · push Not at hts
      have ht_le1 : t ≤ 1 := by linarith [(abs_lt.mp ht1).2]
      have heval : t⁻¹ * (hermiteRamp t - hermiteRamp 0) = -3 * t + 2 * t ^ 2 := by
        simp only [hermiteRamp, le_refl, ↓reduceIte, show ¬ t ≤ 0 by linarith, ht_le1]
        field_simp [htn]
        ring
      rw [heval]
      have htsq : t ^ 2 ≤ t := by nlinarith
      rw [abs_lt]
      constructor <;> linarith [sq_nonneg t, (abs_lt.mp htε).1, (abs_lt.mp htε).2]
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have hev : hermiteRamp =ᶠ[𝓝 s] fun r => 1 - 3 * r ^ 2 + 2 * r ^ 3 := by
        filter_upwards [Ioo_mem_nhds hs0 hs1] with r hr
        simp [hermiteRamp, show ¬ r ≤ 0 by linarith [hr.1], hr.2.le]
      simp only [hermiteRampDeriv, show ¬ s ≤ 0 by linarith, hs1.le, ↓reduceIte]
      exact (hmid s).congr_of_eventuallyEq hev
    · simp only [hermiteRampDeriv, show ¬ (1 : ℝ) ≤ 0 by norm_num, le_refl, ↓reduceIte]
      rw [show (-6 * (1 : ℝ) + 6 * 1 ^ 2) = 0 by norm_num]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      rw [Metric.tendsto_nhds]
      intro ε hε
      refine Filter.eventually_iff_exists_mem.mpr ⟨Metric.ball (0 : ℝ) (min 1 (ε / 5)) \ {0},
        sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 (lt_min one_pos (by linarith))) _, ?_⟩
      intro t ht
      have htn : t ≠ 0 := ht.2
      have htb : |t| < min 1 (ε / 5) := by simpa [Real.dist_eq] using ht.1
      have ht1 : |t| < 1 := lt_of_lt_of_le htb (min_le_left _ _)
      have htε : |t| < ε / 5 := lt_of_lt_of_le htb (min_le_right _ _)
      rw [Real.dist_eq, sub_zero, smul_eq_mul]
      by_cases hts : 0 ≤ t
      · have hgt1 : ¬ (1 + t ≤ 1) := by linarith [lt_of_le_of_ne hts htn.symm]
        have hgt0 : ¬ (1 + t ≤ 0) := by linarith
        simp only [hermiteRamp, show ¬ (1 : ℝ) ≤ 0 by norm_num, le_refl, ↓reduceIte, hgt0, hgt1]
        norm_num [hε]
      · push Not at hts
        have h1t_gt0 : ¬ (1 + t ≤ 0) := by linarith [(abs_lt.mp ht1).1]
        have h1t_le1 : 1 + t ≤ 1 := by linarith
        have heval : t⁻¹ * (hermiteRamp (1 + t) - hermiteRamp 1) = 3 * t + 2 * t ^ 2 := by
          simp only [hermiteRamp, show ¬ (1 : ℝ) ≤ 0 by norm_num, le_refl, ↓reduceIte,
            h1t_gt0, h1t_le1]
          field_simp [htn]
          ring
        rw [heval]
        have htsq : t ^ 2 ≤ -t := by nlinarith
        rw [abs_lt]
        constructor <;> linarith [sq_nonneg t, (abs_lt.mp htε).1, (abs_lt.mp htε).2]
    · simp only [hermiteRampDeriv, show ¬ s ≤ 0 by linarith, show ¬ s ≤ 1 by linarith, ↓reduceIte]
      exact hgt s hs1

private theorem hermiteRamp_contDiff : ContDiff ℝ 1 hermiteRamp := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hermiteRamp_hasDerivAt s).differentiableAt, ?_⟩
  have hdeq : deriv hermiteRamp = hermiteRampDeriv := funext fun s => (hermiteRamp_hasDerivAt s).deriv
  rw [hdeq]
  have h1 : Continuous (fun s : ℝ => if s ≤ 1 then -6 * s + 6 * s ^ 2 else 0) := by
    refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
    intro s hs; rw [hs]; norm_num
  refine Continuous.if_le continuous_const h1 continuous_id continuous_const ?_
  intro s hs; rw [hs]; norm_num

theorem energy_growth_bound {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : Space,
      Tendsto (fun t : ℝ => u (x + t • e0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • e0)) atBot (𝓝 (-1))) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      ∫ x in Metric.ball (0 : Space) R, energyDensity u x ≤ C * R ^ 4 := by
  let ω5 : ℝ := (√Real.pi ^ 5 / Real.Gamma ((5 : ℝ) / 2 + 1))
  have hω5_pos : 0 < ω5 := by
    dsimp only [ω5]
    exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) 5)
      (Real.Gamma_pos_of_pos (by norm_num))
  refine ⟨113 * 31 * ω5, by positivity, fun R hR => ?_⟩
  have hR_pos : 0 < R := by linarith
  let χ : Space → ℝ := fun x => hermiteRamp (‖x‖ - R)
  have hχ_deriv (x : Space) : HasFDerivAt χ
      (if x = 0 then 0 else
        (hermiteRampDeriv (‖x‖ - R) * ‖x‖⁻¹) • (InnerProductSpace.toDual ℝ Space x)) x := by
    by_cases hx : x = 0
    · subst hx
      simp only [↓reduceIte]
      have hev : χ =ᶠ[𝓝 (0 : Space)] fun _ => (1 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : Space) hR_pos] with y hy
        have hle : ‖y‖ - R ≤ 0 := by
          rw [Metric.mem_ball, dist_zero_right] at hy; linarith
        simp only [χ, hermiteRamp, hle, ↓reduceIte]
      exact (hasFDerivAt_const (1 : ℝ) (0 : Space)).congr_of_eventuallyEq hev
    · simp only [hx, ↓reduceIte]
      have hnorm : HasFDerivAt (fun y : Space => ‖y‖ - R)
          (‖x‖⁻¹ • (InnerProductSpace.toDual ℝ Space x)) x := by
        have h1 : HasFDerivAt (fun y : Space => ‖y‖)
            (‖x‖⁻¹ • (InnerProductSpace.toDual ℝ Space x)) x := by
          have hsq : HasFDerivAt (fun y : Space => ‖y‖ ^ 2)
              ((2 : ℝ) • (InnerProductSpace.toDual ℝ Space x)) x := by
            have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
            have hfun : (fun y : Space => ‖y‖ ^ 2) = fun y => ⟪y, y⟫_ℝ :=
              funext fun y => (real_inner_self_eq_norm_sq y).symm
            rw [hfun]
            refine h.congr_fderiv ?_
            ext v
            simp [InnerProductSpace.toDual_apply_apply, real_inner_comm, two_mul]
          have hrt := (Real.hasDerivAt_sqrt (pow_pos (norm_pos_iff.mpr hx) 2).ne').comp_hasFDerivAt x hsq
          have hfun : (fun y : Space => √(‖y‖ ^ 2)) = fun y => ‖y‖ :=
            funext fun y => Real.sqrt_sq (norm_nonneg y)
          change HasFDerivAt (fun y : Space => √(‖y‖ ^ 2)) _ x at hrt
          rw [hfun] at hrt
          refine hrt.congr_fderiv ?_
          ext v
          rw [Real.sqrt_sq (norm_nonneg x)]
          simp [InnerProductSpace.toDual_apply_apply]
          ring
        exact h1.sub_const R
      have hcomp := (hermiteRamp_hasDerivAt (‖x‖ - R)).comp_hasFDerivAt x hnorm
      refine hcomp.congr_fderiv ?_
      ext v
      simp [mul_assoc]
  have hχ_contDiff : ContDiff ℝ 1 χ := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hχ_deriv x).differentiableAt, ?_⟩
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      have hev : fderiv ℝ χ =ᶠ[𝓝 (0 : Space)] fun _ => (0 : Space →L[ℝ] ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : Space) hR_pos] with y hy
        rw [(hχ_deriv y).fderiv]
        by_cases hy0 : y = 0
        · simp [hy0]
        · have hle : ‖y‖ - R ≤ 0 := by
            rw [Metric.mem_ball, dist_zero_right] at hy; linarith
          simp only [hy0, ↓reduceIte, hermiteRampDeriv, hle, zero_mul, zero_smul]
      exact continuousAt_const.congr hev.symm
    · have hne : {y : Space | y ≠ 0} ∈ 𝓝 x := isOpen_ne.mem_nhds hx
      have hev : fderiv ℝ χ =ᶠ[𝓝 x] fun y =>
          (hermiteRampDeriv (‖y‖ - R) * ‖y‖⁻¹) • (InnerProductSpace.toDual ℝ Space y) := by
        filter_upwards [hne] with y hy
        rw [(hχ_deriv y).fderiv]
        simp [hy]
      have hd_cont : Continuous hermiteRampDeriv := by
        have hdeq : deriv hermiteRamp = hermiteRampDeriv :=
          funext fun s => (hermiteRamp_hasDerivAt s).deriv
        rw [← hdeq]
        exact hermiteRamp_contDiff.continuous_deriv (le_refl 1)
      have hc : ContinuousAt (fun y : Space =>
          (hermiteRampDeriv (‖y‖ - R) * ‖y‖⁻¹) • (InnerProductSpace.toDual ℝ Space y)) x := by
        have h1 : ContinuousAt (fun y : Space => hermiteRampDeriv (‖y‖ - R)) x :=
          (hd_cont.comp (continuous_norm.sub continuous_const)).continuousAt
        have h2 : ContinuousAt (fun y : Space => ‖y‖⁻¹) x :=
          (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx))
        have h3 : ContinuousAt (fun y : Space => InnerProductSpace.toDual ℝ Space y) x :=
          (InnerProductSpace.toDual ℝ Space).continuous.continuousAt
        exact (h1.mul h2).smul h3
      exact hc.congr hev.symm
  have hχ_grad_le (x : Space) : ‖∇ χ x‖ ≤ 3 / 2 := by
    rw [gradient, LinearIsometryEquiv.norm_map, (hχ_deriv x).fderiv]
    split_ifs with hx
    · norm_num
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (norm_nonneg x),
        LinearIsometryEquiv.norm_map]
      have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      rw [mul_assoc, inv_mul_cancel₀ hnx, mul_one]
      exact (hermiteRamp_bounds (‖x‖ - R)).2.2
  have hU1 : ContDiff ℝ 1 u := hu.regular.of_le (by norm_num)
  have hvol_ball (r : ℝ) (hr : 0 ≤ r) :
      volume.real (Metric.ball (0 : Space) r) = r ^ 5 * ω5 := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
      ENNReal.toReal_ofReal hω5_pos.le]
  have hvol_R1 : volume (Metric.ball (0 : Space) (R + 1)) ≠ ⊤ :=
    (measure_ball_lt_top).ne
  have hbound_eps (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
      ∫ x in Metric.ball (0 : Space) R, energyDensity u x ≤
        ε ^ 2 * (R ^ 5 * ω5) + 113 * (((R + 1) ^ 5 - R ^ 5) * ω5) := by
    let w : Space → ℝ := fun x => (1 - χ x) * u x + χ x * (1 - ε)
    have hw_c1 : ContDiff ℝ 1 w :=
      ((contDiff_const.sub hχ_contDiff).mul hU1).add (hχ_contDiff.mul contDiff_const)
    have hw_lt (x : Space) : |w x| < 1 := by
      have hux := abs_lt.mp (abs_lt_one_of_posDeriv hu hpos x)
      have hχb := hermiteRamp_bounds (‖x‖ - R)
      dsimp only [w, χ]
      rw [abs_lt]
      constructor
      · have heq : (1 - hermiteRamp (‖x‖ - R)) * u x + hermiteRamp (‖x‖ - R) * (1 - ε) + 1 =
            (1 - hermiteRamp (‖x‖ - R)) * (u x + 1) + hermiteRamp (‖x‖ - R) * (2 - ε) := by ring
        by_cases h0 : hermiteRamp (‖x‖ - R) = 0
        · rw [h0]; linarith
        · have hpos_r : 0 < hermiteRamp (‖x‖ - R) := lt_of_le_of_ne hχb.1 (Ne.symm h0)
          nlinarith only [heq, hux.1, hχb.2.1, hpos_r, hε1]
      · have heq : 1 - ((1 - hermiteRamp (‖x‖ - R)) * u x + hermiteRamp (‖x‖ - R) * (1 - ε)) =
            (1 - hermiteRamp (‖x‖ - R)) * (1 - u x) + hermiteRamp (‖x‖ - R) * ε := by ring
        by_cases h0 : hermiteRamp (‖x‖ - R) = 0
        · rw [h0]; linarith
        · have hpos_r : 0 < hermiteRamp (‖x‖ - R) := lt_of_le_of_ne hχb.1 (Ne.symm h0)
          nlinarith only [heq, hux.2, hχb.2.1, hpos_r, hε0]
    have hw_zero_out (x : Space) (hx : R + 1 ≤ ‖x‖) : χ x = 0 := by
      unfold χ hermiteRamp
      split_ifs with h0 h1
      · linarith
      · have heq : ‖x‖ - R = 1 := by linarith
        rw [heq]; norm_num
      · rfl
    have hw_cs : HasCompactSupport (fun x => w x - u x) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) (R + 1)) ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra! hgt
      apply hx
      have h0 := hw_zero_out x hgt.le
      simp [w, h0]
    have hmin := global_minimizer hu hpos hlim hw_c1 hw_lt hw_cs
    have hw_grad_eq (x : Space) :
        ∇ w x = (1 - χ x) • ∇ u x + (1 - ε - u x) • ∇ χ x := by
      have hfd : fderiv ℝ w x = (1 - χ x) • fderiv ℝ u x + (1 - ε - u x) • fderiv ℝ χ x := by
        have h1 := ((hasFDerivAt_const (1 : ℝ) x).sub (hχ_contDiff.differentiable one_ne_zero x).hasFDerivAt).mul
          (hU1.differentiable one_ne_zero x).hasFDerivAt
        have h2 := (hχ_contDiff.differentiable one_ne_zero x).hasFDerivAt.mul_const (1 - ε)
        have hsum := h1.add h2
        ext d
        change fderiv ℝ (((fun _ => (1 : ℝ)) - χ) * u + fun y => χ y * (1 - ε)) x d = _
        rw [hsum.fderiv]
        simp only [add_apply, smul_apply, zero_sub, neg_apply, smul_eq_mul, Pi.sub_apply]
        ring
      simp [gradient, hfd]
    have hdiff_zero_out (x : Space) (hx : x ∉ Metric.ball (0 : Space) (R + 1)) :
        energyDensity w x - energyDensity u x = 0 := by
      have hle : R + 1 ≤ ‖x‖ := by
        rw [Metric.mem_ball, dist_zero_right] at hx; linarith
      have hχ0 : χ x = 0 := hw_zero_out x hle
      have hχd0 : hermiteRampDeriv (‖x‖ - R) = 0 := by
        unfold hermiteRampDeriv
        split_ifs with h0 h1
        · rfl
        · have heq : ‖x‖ - R = 1 := by linarith
          rw [heq]; norm_num
        · rfl
      have hgrad_χ0 : ∇ χ x = 0 := by
        rw [gradient, (hχ_deriv x).fderiv]
        split_ifs with hx0
        · simp
        · simp [hχd0]
      have hwx : w x = u x := by simp [w, hχ0]
      have hgrad_w : ∇ w x = ∇ u x := by rw [hw_grad_eq x, hχ0, hgrad_χ0]; simp
      simp [energyDensity, hwx, hgrad_w]
    have hed_cont (f : Space → ℝ) (hf : ContDiff ℝ 1 f) : Continuous (energyDensity f) := by
      unfold energyDensity
      exact (continuous_const.mul ((gradient_continuous hf).norm.pow 2)).add
        (continuous_const.mul ((continuous_const.sub (hf.continuous.pow 2)).pow 2))
    have hdiff_eq_ball : (∫ x, (energyDensity w x - energyDensity u x)) =
        ∫ x in Metric.ball (0 : Space) (R + 1), (energyDensity w x - energyDensity u x) := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ Metric.ball (0 : Space) (R + 1)
      · simp [hx]
      · simp [hx, hdiff_zero_out x hx]
    rw [hdiff_eq_ball] at hmin
    have hint_on (f : Space → ℝ) (hf : ContDiff ℝ 1 f) (r : ℝ) :
        IntegrableOn (energyDensity f) (Metric.ball (0 : Space) r) volume :=
      (hed_cont f hf).continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) r) |>.mono_set
        Metric.ball_subset_closedBall
    rw [integral_sub (hint_on w hw_c1 (R + 1)) (hint_on u hU1 (R + 1))] at hmin
    have hu_le_w : ∫ x in Metric.ball (0 : Space) (R + 1), energyDensity u x ≤
        ∫ x in Metric.ball (0 : Space) (R + 1), energyDensity w x := by linarith
    have hu_nonneg (x : Space) : 0 ≤ energyDensity u x := by
      unfold energyDensity; positivity
    have hball_sub : Metric.ball (0 : Space) R ⊆ Metric.ball (0 : Space) (R + 1) :=
      Metric.ball_subset_ball (by linarith)
    have hmono : ∫ x in Metric.ball (0 : Space) R, energyDensity u x ≤
        ∫ x in Metric.ball (0 : Space) (R + 1), energyDensity u x :=
      setIntegral_mono_set (hint_on u hU1 (R + 1)) (ae_of_all _ hu_nonneg)
        (Eventually.of_forall hball_sub)
    let shell : Set Space := Metric.ball (0 : Space) (R + 1) \ Metric.ball (0 : Space) R
    have hsplit : ∫ x in Metric.ball (0 : Space) (R + 1), energyDensity w x =
        (∫ x in Metric.ball (0 : Space) R, energyDensity w x) +
        (∫ x in shell, energyDensity w x) := by
      have hunion : Metric.ball (0 : Space) (R + 1) = Metric.ball (0 : Space) R ∪ shell := by
        ext x; simp only [Set.mem_union, Set.mem_sdiff, shell]
        constructor
        · intro hx; by_cases h : x ∈ Metric.ball (0 : Space) R <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩]
        · rintro (h | ⟨h, _⟩); exact hball_sub h; exact h
      have hdisj : Disjoint (Metric.ball (0 : Space) R) shell := disjoint_sdiff_self_right
      have hmeas_shell : MeasurableSet shell := measurableSet_ball.diff measurableSet_ball
      have hIw_ball : IntegrableOn (energyDensity w) (Metric.ball (0 : Space) R) volume :=
        hint_on w hw_c1 R
      have hIw_shell : IntegrableOn (energyDensity w) shell volume :=
        (hint_on w hw_c1 (R + 1)).mono_set Set.sdiff_subset
      rw [hunion, setIntegral_union hdisj hmeas_shell hIw_ball hIw_shell]
    have hball_est : ∫ x in Metric.ball (0 : Space) R, energyDensity w x ≤
        ε ^ 2 * (R ^ 5 * ω5) := by
      have hpt (x : Space) (hx : x ∈ Metric.ball (0 : Space) R) : energyDensity w x ≤ ε ^ 2 := by
        have hlt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
        have hχ1 : χ x = 1 := by simp only [χ, hermiteRamp, show ‖x‖ - R ≤ 0 by linarith, ↓reduceIte]
        have hχd0 : hermiteRampDeriv (‖x‖ - R) = 0 := by
          simp only [hermiteRampDeriv, show ‖x‖ - R ≤ 0 by linarith, ↓reduceIte]
        have hgrad_χ0 : ∇ χ x = 0 := by
          rw [gradient, (hχ_deriv x).fderiv]
          split_ifs with hx0
          · simp
          · simp [hχd0]
        have hwx : w x = 1 - ε := by simp [w, hχ1]
        have hgrad_w : ∇ w x = 0 := by rw [hw_grad_eq x, hχ1, hgrad_χ0]; simp
        simp only [energyDensity, hwx, hgrad_w, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, zero_add]
        have h1 : (1 / 4 : ℝ) * (1 - (1 - ε) ^ 2) ^ 2 = (1 / 4 : ℝ) * ε ^ 2 * (2 - ε) ^ 2 := by ring
        have h2 : (2 - ε) ^ 2 ≤ 4 := by nlinarith only [hε0, hε1]
        rw [h1]
        nlinarith only [h2, sq_nonneg ε]
      have hconst_int : IntegrableOn (fun _ : Space => ε ^ 2) (Metric.ball (0 : Space) R) volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      calc
        (∫ x in Metric.ball (0 : Space) R, energyDensity w x)
            ≤ ∫ _x in Metric.ball (0 : Space) R, ε ^ 2 :=
          setIntegral_mono_on (hint_on w hw_c1 R) hconst_int measurableSet_ball hpt
        _ = volume.real (Metric.ball (0 : Space) R) * ε ^ 2 := by
          rw [setIntegral_const, smul_eq_mul]
        _ = ε ^ 2 * (R ^ 5 * ω5) := by rw [hvol_ball R hR_pos.le]; ring
    have hshell_est : ∫ x in shell, energyDensity w x ≤ 113 * (((R + 1) ^ 5 - R ^ 5) * ω5) := by
      have hpt (x : Space) : energyDensity w x ≤ 113 := by
        have hχb := hermiteRamp_bounds (‖x‖ - R)
        have hux := abs_le.mp (abs_le_one_of_isBoundedSolution hu x)
        have hgrad_u : ‖∇ u x‖ ≤ 12 := by
          rw [gradient, LinearIsometryEquiv.norm_map]
          exact global_fderiv_bound hu x
        have hgrad_w : ‖∇ w x‖ ≤ 15 := by
          rw [hw_grad_eq x]
          have htri := norm_add_le ((1 - χ x) • ∇ u x) ((1 - ε - u x) • ∇ χ x)
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at htri
          have h1 : |1 - χ x| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith only [hχb.1, hχb.2.1]
          have h2 : |1 - ε - u x| ≤ 2 := by
            rw [abs_le]; constructor <;> linarith only [hux.1, hux.2, hε0, hε1]
          have h3 := hχ_grad_le x
          nlinarith only [h1, h2, h3, hgrad_u, htri, norm_nonneg (∇ u x), norm_nonneg (∇ χ x)]
        have hwx := abs_le.mp (hw_lt x).le
        have hpot : (1 - (w x) ^ 2) ^ 2 ≤ 1 := by
          have hsq : 0 ≤ (w x) ^ 2 := sq_nonneg _
          have hsq1 : (w x) ^ 2 ≤ 1 := by nlinarith only [hwx.1, hwx.2]
          nlinarith only [hsq, hsq1]
        unfold energyDensity
        nlinarith only [hgrad_w, hpot, norm_nonneg (∇ w x)]
      have hvol_shell_fin : volume shell ≠ ⊤ :=
        ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
      have hconst_int : IntegrableOn (fun _ : Space => (113 : ℝ)) shell volume :=
        integrableOn_const (hs := hvol_shell_fin)
      have hmeas_shell : MeasurableSet shell := measurableSet_ball.diff measurableSet_ball
      have hvol_shell : volume.real shell = ((R + 1) ^ 5 - R ^ 5) * ω5 := by
        have hdiff : volume.real shell =
            volume.real (Metric.ball (0 : Space) (R + 1)) - volume.real (Metric.ball (0 : Space) R) :=
          measureReal_sdiff hball_sub measurableSet_ball hvol_R1
        rw [hdiff, hvol_ball (R + 1) (by linarith), hvol_ball R hR_pos.le]
        ring
      calc
        (∫ x in shell, energyDensity w x)
            ≤ ∫ _x in shell, (113 : ℝ) :=
          setIntegral_mono_on ((hint_on w hw_c1 (R + 1)).mono_set Set.sdiff_subset) hconst_int
            hmeas_shell fun x _ => hpt x
        _ = volume.real shell * 113 := by rw [setIntegral_const, smul_eq_mul]
        _ = 113 * (((R + 1) ^ 5 - R ^ 5) * ω5) := by rw [hvol_shell]; ring
    linarith only [hmono, hu_le_w, hsplit, hball_est, hshell_est]
  have hlim_eps : ∫ x in Metric.ball (0 : Space) R, energyDensity u x ≤
      113 * (((R + 1) ^ 5 - R ^ 5) * ω5) := by
    by_contra! hgt
    set δ := (∫ x in Metric.ball (0 : Space) R, energyDensity u x) -
      113 * (((R + 1) ^ 5 - R ^ 5) * ω5)
    have hδ : 0 < δ := by linarith
    let M : ℝ := R ^ 5 * ω5 + 1
    have hM : 0 < M := by positivity
    let ε : ℝ := min (1 / 2) (δ / (2 * M))
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ (by linarith))
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hε_le : ε ≤ δ / (2 * M) := min_le_right _ _
    have hε_sq : ε ^ 2 ≤ ε := by nlinarith
    have hb := hbound_eps ε hε0 hε1
    have hsmall : ε ^ 2 * (R ^ 5 * ω5) < δ := by
      have h1 : ε * (R ^ 5 * ω5) < ε * M := mul_lt_mul_of_pos_left (by dsimp [M]; linarith) hε0
      have h2 : ε * M ≤ (δ / (2 * M)) * M := mul_le_mul_of_nonneg_right hε_le hM.le
      have h3 : (δ / (2 * M)) * M = δ / 2 := by field_simp [hM.ne']
      have h4 : ε ^ 2 * (R ^ 5 * ω5) ≤ ε * (R ^ 5 * ω5) :=
        mul_le_mul_of_nonneg_right hε_sq (by positivity)
      linarith
    linarith
  have hpoly : (R + 1) ^ 5 - R ^ 5 ≤ 31 * R ^ 4 := by
    have h1 : (R + 1) ^ 5 - R ^ 5 = 5 * R ^ 4 + 10 * R ^ 3 + 10 * R ^ 2 + 5 * R + 1 := by ring
    have hR2 : R ≤ R ^ 2 := by nlinarith
    have hR3 : R ^ 2 ≤ R ^ 3 := by nlinarith
    have hR4 : R ^ 3 ≤ R ^ 4 := by nlinarith
    have h1R4 : 1 ≤ R ^ 4 := by nlinarith
    linarith
  have hfinal : 113 * (((R + 1) ^ 5 - R ^ 5) * ω5) ≤ 113 * 31 * ω5 * R ^ 4 := by
    have := mul_le_mul_of_nonneg_right hpoly hω5_pos.le
    linarith
  exact hlim_eps.trans hfinal

/- ### Section 6d: Unconditional minimality between uMinus and uPlus, Caccioppoli-Liouville, and Pohozaev identity -/

theorem uMinus_lipschitz {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (x y : Space) :
    |uMinus u x - uMinus u y| ≤ 12 * ‖x - y‖ := by
  have ht : Tendsto (fun t : ℝ => |u (x + t • e0) - u (y + t • e0)|) atBot
      (𝓝 |uMinus u x - uMinus u y|) :=
    ((tendsto_line_atBot hu hpos x).sub (tendsto_line_atBot hu hpos y)).abs
  refine le_of_tendsto ht (Eventually.of_forall fun t => ?_)
  have h := global_lipschitz hu (x + t • e0) (y + t • e0)
  simpa [add_sub_add_right_eq_sub] using h

theorem uMinus_continuous {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) : Continuous (uMinus u) := by
  have hlip : LipschitzWith 12 (uMinus u) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa [Real.dist_eq, dist_eq_norm] using uMinus_lipschitz hu hpos x y
  exact hlip.continuous

theorem exists_shift_between_limits {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    {w : Space → ℝ} (hw : ContDiff ℝ 1 w)
    (hw_between : ∀ x : Space, uMinus u x < w x ∧ w x < uPlus u x)
    (hw_cs : HasCompactSupport (fun x => w x - u x)) :
    ∃ τ : Space → ℝ, ContDiff ℝ 1 τ ∧ HasCompactSupport τ ∧
      ∀ x : Space, w x = u (x + τ x • e0) := by
  have hU1 : ContDiff ℝ 1 u := hu.regular.of_le (by norm_num)
  have hv_pos (y : Space) : 0 < partialDerivative u e0 y := by
    have hud := hu.regular.differentiable (by norm_num) y
    simpa only [partialDerivative, hud.lineDeriv_eq_fderiv] using hpos y
  have hband_open : IsOpen {p : Space × ℝ | uMinus u p.1 < p.2 ∧ p.2 < uPlus u p.1} :=
    (isOpen_lt ((uMinus_continuous hu hpos).comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd ((uPlus_continuous hu hpos).comp continuous_fst))
  have hex (x : Space) (s : ℝ) (hs : uMinus u x < s ∧ s < uPlus u x) :
      ∃ t : ℝ, u (x + t • e0) = s := by
    have htop := (tendsto_line_atTop hu hpos x).eventually (Ioi_mem_nhds hs.2)
    have hbot := (tendsto_line_atBot hu hpos x).eventually (Iio_mem_nhds hs.1)
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp htop
    obtain ⟨A, hA⟩ := Filter.eventually_atBot.mp hbot
    let a : ℝ := min A B
    let b : ℝ := max A B
    have hab : a ≤ b := le_trans (min_le_left _ _) (le_max_left _ _)
    have hua : u (x + a • e0) < s := hA a (min_le_left _ _)
    have hub : s < u (x + b • e0) := hB b (le_max_right _ _)
    have hcont : ContinuousOn (fun t : ℝ => u (x + t • e0)) (Set.Icc a b) :=
      (hu.regular.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    obtain ⟨t, _, ht⟩ := intermediate_value_Ioo hab hcont ⟨hua, hub⟩
    exact ⟨t, ht⟩
  let T : Space × ℝ → ℝ := fun p =>
    if h : uMinus u p.1 < p.2 ∧ p.2 < uPlus u p.1 then Classical.choose (hex p.1 p.2 h) else 0
  have hT_eq (p : Space × ℝ) (hp : uMinus u p.1 < p.2 ∧ p.2 < uPlus u p.1) :
      u (p.1 + T p • e0) = p.2 := by
    dsimp only [T]
    rw [dif_pos hp]
    exact Classical.choose_spec (hex p.1 p.2 hp)
  let G : Space × ℝ → Space × ℝ := fun p => (p.1, T p)
  let F : Space × ℝ → Space × ℝ := fun q => (q.1, u (q.1 + q.2 • e0))
  have hT_contAt (p₀ : Space × ℝ) (hp₀ : uMinus u p₀.1 < p₀.2 ∧ p₀.2 < uPlus u p₀.1) :
      ContinuousAt T p₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let t₀ := T p₀
    have ht₀ : u (p₀.1 + t₀ • e0) = p₀.2 := hT_eq p₀ hp₀
    have hlt1 : u (p₀.1 + (t₀ - ε) • e0) < p₀.2 := by
      rw [← ht₀]; exact strictMono_line hu hpos p₀.1 (by linarith)
    have hlt2 : p₀.2 < u (p₀.1 + (t₀ + ε) • e0) := by
      rw [← ht₀]; exact strictMono_line hu hpos p₀.1 (by linarith)
    have hopen0 : {p : Space × ℝ | uMinus u p.1 < p.2 ∧ p.2 < uPlus u p.1} ∈ 𝓝 p₀ :=
      hband_open.mem_nhds hp₀
    have hopen1 : {p : Space × ℝ | u (p.1 + (t₀ - ε) • e0) < p.2} ∈ 𝓝 p₀ := by
      have hc : Continuous (fun p : Space × ℝ => u (p.1 + (t₀ - ε) • e0)) :=
        hu.regular.continuous.comp (continuous_fst.add continuous_const)
      exact (isOpen_lt hc continuous_snd).mem_nhds hlt1
    have hopen2 : {p : Space × ℝ | p.2 < u (p.1 + (t₀ + ε) • e0)} ∈ 𝓝 p₀ := by
      have hc : Continuous (fun p : Space × ℝ => u (p.1 + (t₀ + ε) • e0)) :=
        hu.regular.continuous.comp (continuous_fst.add continuous_const)
      exact (isOpen_lt continuous_snd hc).mem_nhds hlt2
    have hmem : ({p : Space × ℝ | uMinus u p.1 < p.2 ∧ p.2 < uPlus u p.1} ∩
        {p : Space × ℝ | u (p.1 + (t₀ - ε) • e0) < p.2} ∩
        {p : Space × ℝ | p.2 < u (p.1 + (t₀ + ε) • e0)}) ∈ 𝓝 p₀ :=
      Filter.inter_mem (Filter.inter_mem hopen0 hopen1) hopen2
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
    refine ⟨δ, hδ, fun p hp => ?_⟩
    obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hball hp
    have hTp : u (p.1 + T p • e0) = p.2 := hT_eq p hp0
    have hsm := strictMono_line hu hpos p.1
    change u (p.1 + (t₀ - ε) • e0) < p.2 at hp1
    change p.2 < u (p.1 + (t₀ + ε) • e0) at hp2
    have h1 : t₀ - ε < T p := by
      by_contra! hle
      have := hsm.monotone hle
      linarith
    have h2 : T p < t₀ + ε := by
      by_contra! hle
      have := hsm.monotone hle
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hF_equiv (q : Space × ℝ) :
      let y := q.1 + q.2 • e0
      let v0 := partialDerivative u e0 y
      ∃ L : (Space × ℝ) ≃L[ℝ] (Space × ℝ),
        HasFDerivAt F (L : (Space × ℝ) →L[ℝ] (Space × ℝ)) q ∧
        ∀ p : Space × ℝ, (L.symm p).2 = v0⁻¹ * (p.2 - fderiv ℝ u y p.1) := by
    intro y v0
    have hv0_ne : v0 ≠ 0 := (hv_pos y).ne'
    let toLin : (Space × ℝ) →L[ℝ] (Space × ℝ) :=
      (ContinuousLinearMap.fst ℝ Space ℝ).prod
        ((fderiv ℝ u y).comp (ContinuousLinearMap.fst ℝ Space ℝ) +
          v0 • (ContinuousLinearMap.snd ℝ Space ℝ))
    let invLin : (Space × ℝ) →L[ℝ] (Space × ℝ) :=
      (ContinuousLinearMap.fst ℝ Space ℝ).prod
        (v0⁻¹ • ((ContinuousLinearMap.snd ℝ Space ℝ) -
          (fderiv ℝ u y).comp (ContinuousLinearMap.fst ℝ Space ℝ)))
    let L : (Space × ℝ) ≃L[ℝ] (Space × ℝ) :=
      ContinuousLinearEquiv.equivOfInverse toLin invLin
        (fun p => by
          apply Prod.ext
          · rfl
          · simp only [toLin, invLin, ContinuousLinearMap.prod_apply,
              ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
              ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply, smul_eq_mul]
            field_simp [hv0_ne]
            ring)
        (fun p => by
          apply Prod.ext
          · rfl
          · simp only [toLin, invLin, ContinuousLinearMap.prod_apply,
              ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
              ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply, smul_eq_mul]
            field_simp [hv0_ne]
            ring)
    refine ⟨L, ?_, fun p => by simp [L, invLin, smul_eq_mul]⟩
    have hsum : HasFDerivAt (fun r : Space × ℝ => r.1 + r.2 • e0)
        (ContinuousLinearMap.fst ℝ Space ℝ +
          (ContinuousLinearMap.snd ℝ Space ℝ).smulRight e0) q :=
      (hasFDerivAt_fst).add (hasFDerivAt_snd.smul_const e0)
    have hucomp := (hU1.differentiable one_ne_zero y).hasFDerivAt.comp q hsum
    have hucomp' : HasFDerivAt (fun r : Space × ℝ => u (r.1 + r.2 • e0))
        ((fderiv ℝ u y).comp (ContinuousLinearMap.fst ℝ Space ℝ) +
          v0 • (ContinuousLinearMap.snd ℝ Space ℝ)) q := by
      refine hucomp.congr_fderiv ?_
      exact ContinuousLinearMap.ext fun p => by simp [v0, partialDerivative, mul_comm]
    exact hasFDerivAt_fst.prodMk hucomp'
  let τ : Space → ℝ := fun x => T (x, w x)
  have hτ_eq (x : Space) : u (x + τ x • e0) = w x := hT_eq (x, w x) (hw_between x)
  have hτ_deriv (x : Space) : HasFDerivAt τ
      ((partialDerivative u e0 (x + τ x • e0))⁻¹ •
        (fderiv ℝ w x - fderiv ℝ u (x + τ x • e0))) x := by
    let p₀ : Space × ℝ := (x, w x)
    obtain ⟨L, hLF, hLinv⟩ := hF_equiv (G p₀)
    have hGcont : ContinuousAt G p₀ :=
      continuousAt_fst.prodMk (hT_contAt p₀ (hw_between x))
    have hFG : ∀ᶠ p in 𝓝 p₀, F (G p) = p := by
      filter_upwards [hband_open.mem_nhds (hw_between x)] with p hp
      exact Prod.ext rfl (hT_eq p hp)
    have hGd : HasFDerivAt G (L.symm : (Space × ℝ) →L[ℝ] (Space × ℝ)) p₀ :=
      HasFDerivAt.of_local_left_inverse hGcont hLF hFG
    have hpair : HasFDerivAt (fun z : Space => (z, w z))
        ((ContinuousLinearMap.id ℝ Space).prod (fderiv ℝ w x)) x :=
      (hasFDerivAt_id x).prodMk (hw.differentiable one_ne_zero x).hasFDerivAt
    have hcomp := (hasFDerivAt_snd.comp p₀ hGd).comp x hpair
    refine hcomp.congr_fderiv ?_
    ext d
    change (L.symm (d, fderiv ℝ w x d)).2 = _
    rw [hLinv]
    simp [G, τ, p₀]
  have hτ_cont : Continuous τ :=
    continuous_iff_continuousAt.mpr fun x => (hτ_deriv x).continuousAt
  have hτ_contDiff : ContDiff ℝ 1 τ := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hτ_deriv x).differentiableAt, ?_⟩
    have hfeq : fderiv ℝ τ = fun x =>
        (partialDerivative u e0 (x + τ x • e0))⁻¹ •
          (fderiv ℝ w x - fderiv ℝ u (x + τ x • e0)) :=
      funext fun x => (hτ_deriv x).fderiv
    rw [hfeq]
    have hpath : Continuous (fun x : Space => x + τ x • e0) :=
      continuous_id.add (hτ_cont.smul continuous_const)
    have hinv : Continuous (fun x : Space => (partialDerivative u e0 (x + τ x • e0))⁻¹) :=
      ((partial_continuous hU1 e0).comp hpath).inv₀ fun x => (hv_pos _).ne'
    exact hinv.smul ((hw.continuous_fderiv one_ne_zero).sub
      ((hU1.continuous_fderiv one_ne_zero).comp hpath))
  have hτ_cs : HasCompactSupport τ := by
    refine hw_cs.mono' fun x hx => ?_
    apply subset_tsupport (fun z => w z - u z)
    change w x - u x ≠ 0
    intro h0
    apply hx
    have hwu : w x = u x := sub_eq_zero.mp h0
    have heq : u (x + τ x • e0) = u (x + (0 : ℝ) • e0) := by
      rw [hτ_eq x, hwu, zero_smul, add_zero]
    exact (strictMono_line hu hpos x).injective heq
  exact ⟨τ, hτ_contDiff, hτ_cs, fun x => (hτ_eq x).symm⟩

theorem minimizer_between_limits {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    {w : Space → ℝ} (hw : ContDiff ℝ 1 w)
    (hw_between : ∀ x : Space, uMinus u x < w x ∧ w x < uPlus u x)
    (hw_cs : HasCompactSupport (fun x => w x - u x)) :
    0 ≤ ∫ x, (energyDensity w x - energyDensity u x) := by
  obtain ⟨τ, hτ, hτc, hweq⟩ := exists_shift_between_limits hu hpos hw hw_between hw_cs
  have hfun : w = fun y => u (y + τ y • e0) := funext hweq
  rw [hfun]
  exact calibration_minimizer_shift hu hτ hτc

theorem quotient_caccioppoli {u : Space → ℝ} (i : Fin 5) (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    let v := partialDerivative u e0
    let w := partialDerivative u (EuclideanSpace.single i 1)
    let q := fun y => w y / v y
    (∫ x, (v x) ^ 2 * (φ x) ^ 2 * ‖∇ q x‖ ^ 2) ≤ 4 * ∫ x, (w x) ^ 2 * ‖∇ φ x‖ ^ 2 := by
  intro v w q
  have hv : ContDiff ℝ 1 v := partial_contDiff hu.regular _
  have hw : ContDiff ℝ 1 w := partial_contDiff hu.regular _
  have hv0 (x : Space) : v x ≠ 0 := by
    have h := hpos x
    rw [(hu.regular.differentiable (by norm_num) x).lineDeriv_eq_fderiv] at h
    exact h.ne'
  have hq : ContDiff ℝ 1 q := hw.div hv hv0
  let η : Space → ℝ := fun x => q x * (φ x) ^ 2
  have hη : ContDiff ℝ 1 η := hq.mul (hφ.pow 2)
  have hηc : HasCompactSupport η := by
    have heq : η = fun x => φ x * (q x * φ x) := by funext x; dsimp [η]; ring
    rw [heq]
    exact hφc.mul_right (f' := fun x => q x * φ x)
  have hweak := quotient_weak_eq i hu hpos η hη hηc
  change (∫ x, (v x) ^ 2 * inner ℝ (∇ q x) (∇ η x)) = 0 at hweak
  have hgrad_η (x : Space) : ∇ η x = (φ x) ^ 2 • ∇ q x + (2 * q x * φ x) • ∇ φ x := by
    have hφ2 : ∇ (fun y => (φ y) ^ 2) x = (2 * φ x) • ∇ φ x := by
      have heq : (fun y => (φ y) ^ 2) = fun y => φ y * φ y := by funext y; ring
      rw [heq, gradient_product hφ hφ x, ← add_smul]
      congr 1; ring
    have hg := gradient_product hq (hφ.pow 2) x
    change ∇ η x = q x • ∇ (fun y => (φ y) ^ 2) x + (φ x) ^ 2 • ∇ q x at hg
    rw [hg, hφ2, smul_smul, add_comm]
    congr 2; ring
  have hpt (x : Space) :
      (v x) ^ 2 * (φ x) ^ 2 * ‖∇ q x‖ ^ 2 - 4 * ((w x) ^ 2 * ‖∇ φ x‖ ^ 2) ≤
        2 * ((v x) ^ 2 * inner ℝ (∇ q x) (∇ η x)) := by
    have hsq : 0 ≤ ‖(v x * φ x) • ∇ q x + (2 * w x) • ∇ φ x‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right] at hsq
    have hinner : inner ℝ (∇ q x) (∇ η x) =
        (φ x) ^ 2 * ‖∇ q x‖ ^ 2 + (2 * q x * φ x) * inner ℝ (∇ q x) (∇ φ x) := by
      rw [hgrad_η x, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    have hvq : v x * q x = w x := by dsimp [q]; field_simp [hv0 x]
    have hdiff_eq :
        2 * (v x ^ 2 * (φ x ^ 2 * ‖∇ q x‖ ^ 2 + 2 * q x * φ x * ⟪∇ q x, ∇ φ x⟫_ℝ)) -
          (v x ^ 2 * φ x ^ 2 * ‖∇ q x‖ ^ 2 - 4 * (w x ^ 2 * ‖∇ φ x‖ ^ 2)) =
        (v x * φ x) ^ 2 * ‖∇ q x‖ ^ 2 + 2 * (v x * φ x * (2 * w x * ⟪∇ q x, ∇ φ x⟫_ℝ)) +
          (2 * w x) ^ 2 * ‖∇ φ x‖ ^ 2 := by
      rw [← hvq]; ring
    rw [hinner]
    linarith
  have hint_lhs : Integrable (fun x => (v x) ^ 2 * (φ x) ^ 2 * ‖∇ q x‖ ^ 2) volume := by
    have hcont : Continuous (fun x => (v x) ^ 2 * (φ x) ^ 2 * ‖∇ q x‖ ^ 2) :=
      ((hv.continuous.pow 2).mul (hφ.continuous.pow 2)).mul ((gradient_continuous hq).norm.pow 2)
    have hcs : HasCompactSupport (fun x => (v x) ^ 2 * (φ x) ^ 2 * ‖∇ q x‖ ^ 2) := by
      refine hφc.mono' fun x hx => ?_
      apply subset_tsupport φ
      change φ x ≠ 0
      intro h0; apply hx; simp [h0]
    exact hcont.integrable_of_hasCompactSupport hcs
  have hint_rhs : Integrable (fun x => (w x) ^ 2 * ‖∇ φ x‖ ^ 2) volume := by
    have hcont : Continuous (fun x => (w x) ^ 2 * ‖∇ φ x‖ ^ 2) :=
      (hw.continuous.pow 2).mul ((gradient_continuous hφ).norm.pow 2)
    have hcs : HasCompactSupport (fun x => (w x) ^ 2 * ‖∇ φ x‖ ^ 2) := by
      refine hφc.mono' fun x hx => ?_
      apply support_fderiv_subset ℝ
      change fderiv ℝ φ x ≠ 0
      intro h0; apply hx; simp [gradient, h0]
    exact hcont.integrable_of_hasCompactSupport hcs
  have hint_weak : Integrable (fun x => (v x) ^ 2 * inner ℝ (∇ q x) (∇ η x)) volume := by
    have hcont : Continuous (fun x => (v x) ^ 2 * inner ℝ (∇ q x) (∇ η x)) :=
      (hv.continuous.pow 2).mul ((gradient_continuous hq).inner (gradient_continuous hη))
    have hcs : HasCompactSupport (fun x => (v x) ^ 2 * inner ℝ (∇ q x) (∇ η x)) := by
      refine hηc.mono' fun x hx => ?_
      apply support_fderiv_subset ℝ
      change fderiv ℝ η x ≠ 0
      intro h0; apply hx; simp [gradient, h0]
    exact hcont.integrable_of_hasCompactSupport hcs
  have hle := integral_mono (hint_lhs.sub (hint_rhs.const_mul 4)) (hint_weak.const_mul 2) hpt
  simp only [Pi.sub_apply] at hle
  rw [integral_sub hint_lhs (hint_rhs.const_mul 4), integral_const_mul, integral_const_mul,
    hweak, mul_zero] at hle
  linarith

theorem quotient_caccioppoli_ball {u : Space → ℝ} (i : Fin 5) (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) {R : ℝ} (hR : 0 < R) :
    let v := partialDerivative u e0
    let w := partialDerivative u (EuclideanSpace.single i 1)
    let q := fun y => w y / v y
    (∫ x in Metric.ball (0 : Space) R, (v x) ^ 2 * ‖∇ q x‖ ^ 2) ≤
      9 * R⁻¹ ^ 2 * ∫ x in (Metric.ball (0 : Space) (2 * R) \ Metric.ball (0 : Space) R),
        ‖∇ u x‖ ^ 2 := by
  intro v w q
  have hv : ContDiff ℝ 1 v := partial_contDiff hu.regular _
  have hw : ContDiff ℝ 1 w := partial_contDiff hu.regular _
  have hU1 : ContDiff ℝ 1 u := hu.regular.of_le (by norm_num)
  have hv0 (x : Space) : v x ≠ 0 := by
    have h := hpos x
    rw [(hu.regular.differentiable (by norm_num) x).lineDeriv_eq_fderiv] at h
    exact h.ne'
  have hq : ContDiff ℝ 1 q := hw.div hv hv0
  let φ : Space → ℝ := fun x => hermiteRamp (R⁻¹ * ‖x‖ - 1)
  have hφ_deriv (x : Space) : HasFDerivAt φ
      (if x = 0 then 0 else
        (hermiteRampDeriv (R⁻¹ * ‖x‖ - 1) * R⁻¹ * ‖x‖⁻¹) • (InnerProductSpace.toDual ℝ Space x)) x := by
    by_cases hx : x = 0
    · subst hx
      simp only [↓reduceIte]
      have hev : φ =ᶠ[𝓝 (0 : Space)] fun _ => (1 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : Space) hR] with y hy
        have hlt : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
        have hle : R⁻¹ * ‖y‖ - 1 ≤ 0 := by
          have : R⁻¹ * ‖y‖ ≤ 1 := by
            rw [inv_mul_le_iff₀ hR]; linarith
          linarith
        simp only [φ, hermiteRamp, hle, ↓reduceIte]
      exact (hasFDerivAt_const (1 : ℝ) (0 : Space)).congr_of_eventuallyEq hev
    · simp only [hx, ↓reduceIte]
      have hnorm : HasFDerivAt (fun y : Space => R⁻¹ * ‖y‖ - 1)
          ((R⁻¹ * ‖x‖⁻¹) • (InnerProductSpace.toDual ℝ Space x)) x := by
        have h1 : HasFDerivAt (fun y : Space => ‖y‖)
            (‖x‖⁻¹ • (InnerProductSpace.toDual ℝ Space x)) x := by
          have hsq : HasFDerivAt (fun y : Space => ‖y‖ ^ 2)
              ((2 : ℝ) • (InnerProductSpace.toDual ℝ Space x)) x := by
            have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
            have hfun : (fun y : Space => ‖y‖ ^ 2) = fun y => ⟪y, y⟫_ℝ :=
              funext fun y => (real_inner_self_eq_norm_sq y).symm
            rw [hfun]
            refine h.congr_fderiv ?_
            ext d
            simp [InnerProductSpace.toDual_apply_apply, real_inner_comm, two_mul]
          have hrt := (Real.hasDerivAt_sqrt (pow_pos (norm_pos_iff.mpr hx) 2).ne').comp_hasFDerivAt x hsq
          have hfun : (fun y : Space => √(‖y‖ ^ 2)) = fun y => ‖y‖ :=
            funext fun y => Real.sqrt_sq (norm_nonneg y)
          change HasFDerivAt (fun y : Space => √(‖y‖ ^ 2)) _ x at hrt
          rw [hfun] at hrt
          refine hrt.congr_fderiv ?_
          ext d
          rw [Real.sqrt_sq (norm_nonneg x)]
          simp [InnerProductSpace.toDual_apply_apply]
          ring
        have h2 := (h1.const_mul R⁻¹).sub_const (1 : ℝ)
        refine h2.congr_fderiv ?_
        ext d; simp [mul_assoc]
      have hcomp := (hermiteRamp_hasDerivAt (R⁻¹ * ‖x‖ - 1)).comp_hasFDerivAt x hnorm
      refine hcomp.congr_fderiv ?_
      ext d; simp [mul_assoc]
  have hφ_contDiff : ContDiff ℝ 1 φ := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hφ_deriv x).differentiableAt, ?_⟩
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      have hev : fderiv ℝ φ =ᶠ[𝓝 (0 : Space)] fun _ => (0 : Space →L[ℝ] ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : Space) hR] with y hy
        rw [(hφ_deriv y).fderiv]
        by_cases hy0 : y = 0
        · simp [hy0]
        · have hlt : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
          have hle : R⁻¹ * ‖y‖ - 1 ≤ 0 := by
            have : R⁻¹ * ‖y‖ ≤ 1 := by rw [inv_mul_le_iff₀ hR]; linarith
            linarith
          simp only [hy0, ↓reduceIte, hermiteRampDeriv, hle, zero_mul, zero_smul]
      exact continuousAt_const.congr hev.symm
    · have hne : {y : Space | y ≠ 0} ∈ 𝓝 x := isOpen_ne.mem_nhds hx
      have hev : fderiv ℝ φ =ᶠ[𝓝 x] fun y =>
          (hermiteRampDeriv (R⁻¹ * ‖y‖ - 1) * R⁻¹ * ‖y‖⁻¹) • (InnerProductSpace.toDual ℝ Space y) := by
        filter_upwards [hne] with y hy
        rw [(hφ_deriv y).fderiv]
        simp [hy]
      have hd_cont : Continuous hermiteRampDeriv := by
        have hdeq : deriv hermiteRamp = hermiteRampDeriv :=
          funext fun s => (hermiteRamp_hasDerivAt s).deriv
        rw [← hdeq]
        exact hermiteRamp_contDiff.continuous_deriv (le_refl 1)
      have hc : ContinuousAt (fun y : Space =>
          (hermiteRampDeriv (R⁻¹ * ‖y‖ - 1) * R⁻¹ * ‖y‖⁻¹) • (InnerProductSpace.toDual ℝ Space y)) x := by
        have h1 : ContinuousAt (fun y : Space => hermiteRampDeriv (R⁻¹ * ‖y‖ - 1)) x :=
          (hd_cont.comp ((continuous_const.mul continuous_norm).sub continuous_const)).continuousAt
        have h2 : ContinuousAt (fun y : Space => ‖y‖⁻¹) x :=
          (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx))
        have h3 : ContinuousAt (fun y : Space => InnerProductSpace.toDual ℝ Space y) x :=
          (InnerProductSpace.toDual ℝ Space).continuous.continuousAt
        exact ((h1.mul continuousAt_const).mul h2).smul h3
      exact hc.congr hev.symm
  have hφ_cs : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) (2 * R)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hgt
    apply hx
    have hgt1 : 1 < R⁻¹ * ‖x‖ - 1 := by
      have : 2 < R⁻¹ * ‖x‖ := by rw [lt_inv_mul_iff₀ hR]; linarith
      linarith
    simp only [φ, hermiteRamp, show ¬ R⁻¹ * ‖x‖ - 1 ≤ 0 by linarith,
      show ¬ R⁻¹ * ‖x‖ - 1 ≤ 1 by linarith, ↓reduceIte]
  have hφ_grad_le (x : Space) : ‖∇ φ x‖ ≤ (3 / 2 : ℝ) * R⁻¹ := by
    rw [gradient, LinearIsometryEquiv.norm_map, (hφ_deriv x).fderiv]
    split_ifs with hx
    · simp; positivity
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_inv,
        abs_of_pos hR, abs_of_nonneg (norm_nonneg x), LinearIsometryEquiv.norm_map]
      have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      rw [mul_assoc, inv_mul_cancel₀ hnx, mul_one]
      exact mul_le_mul_of_nonneg_right (hermiteRamp_bounds (R⁻¹ * ‖x‖ - 1)).2.2 (inv_nonneg.mpr hR.le)
  have hφ_one (x : Space) (hx : x ∈ Metric.ball (0 : Space) R) : φ x = 1 := by
    have hlt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hle : R⁻¹ * ‖x‖ - 1 ≤ 0 := by
      have : R⁻¹ * ‖x‖ ≤ 1 := by rw [inv_mul_le_iff₀ hR]; linarith
      linarith
    simp only [φ, hermiteRamp, hle, ↓reduceIte]
  let ann : Set Space := Metric.ball (0 : Space) (2 * R) \ Metric.ball (0 : Space) R
  have hφ_grad_zero (x : Space) (hx : x ∉ ann) : ∇ φ x = 0 := by
    have hcase : ‖x‖ < R ∨ 2 * R ≤ ‖x‖ := by
      by_contra! h
      apply hx
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]; exact h.2
      · rw [Metric.mem_ball, dist_zero_right]; linarith [h.1]
    have hd0 : hermiteRampDeriv (R⁻¹ * ‖x‖ - 1) = 0 := by
      rcases hcase with hlt | hge
      · have hle : R⁻¹ * ‖x‖ - 1 ≤ 0 := by
          have : R⁻¹ * ‖x‖ ≤ 1 := by rw [inv_mul_le_iff₀ hR]; linarith
          linarith
        simp only [hermiteRampDeriv, hle, ↓reduceIte]
      · have hge1 : 1 ≤ R⁻¹ * ‖x‖ - 1 := by
          have : 2 ≤ R⁻¹ * ‖x‖ := by rw [le_inv_mul_iff₀ hR]; linarith
          linarith
        unfold hermiteRampDeriv
        split_ifs with h0 h1
        · rfl
        · have heq : R⁻¹ * ‖x‖ - 1 = 1 := le_antisymm h1 hge1
          rw [heq]; norm_num
        · rfl
    rw [gradient, (hφ_deriv x).fderiv]
    split_ifs with hx0
    · simp
    · simp [hd0]
  have hcacc := quotient_caccioppoli i hu hpos hφ_contDiff hφ_cs
  have hint_full : Integrable (fun x => (v x) ^ 2 * (φ x) ^ 2 * ‖∇ q x‖ ^ 2) volume := by
    have hcont : Continuous (fun x => (v x) ^ 2 * (φ x) ^ 2 * ‖∇ q x‖ ^ 2) :=
      ((hv.continuous.pow 2).mul (hφ_contDiff.continuous.pow 2)).mul
        ((gradient_continuous hq).norm.pow 2)
    have hcs : HasCompactSupport (fun x => (v x) ^ 2 * (φ x) ^ 2 * ‖∇ q x‖ ^ 2) := by
      refine hφ_cs.mono' fun x hx => ?_
      apply subset_tsupport φ
      change φ x ≠ 0
      intro h0; apply hx; simp [h0]
    exact hcont.integrable_of_hasCompactSupport hcs
  have hlhs_le : (∫ x in Metric.ball (0 : Space) R, (v x) ^ 2 * ‖∇ q x‖ ^ 2) ≤
      ∫ x, (v x) ^ 2 * (φ x) ^ 2 * ‖∇ q x‖ ^ 2 := by
    have heq : (∫ x in Metric.ball (0 : Space) R, (v x) ^ 2 * ‖∇ q x‖ ^ 2) =
        ∫ x in Metric.ball (0 : Space) R, (v x) ^ 2 * (φ x) ^ 2 * ‖∇ q x‖ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
      rw [hφ_one x hx]; ring
    rw [heq]
    exact setIntegral_le_integral hint_full (ae_of_all _ fun x => by positivity)
  have hmeas_ann : MeasurableSet ann := measurableSet_ball.diff measurableSet_ball
  have hrhs_eq : (∫ x, (w x) ^ 2 * ‖∇ φ x‖ ^ 2) =
      ∫ x in ann, (w x) ^ 2 * ‖∇ φ x‖ ^ 2 := by
    rw [← integral_indicator hmeas_ann]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ ann
    · simp [hx]
    · simp [hx, hφ_grad_zero x hx]
  have hint_rhs_ann : IntegrableOn (fun x => (w x) ^ 2 * ‖∇ φ x‖ ^ 2) ann volume :=
    ((hw.continuous.pow 2).mul ((gradient_continuous hφ_contDiff).norm.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Space) (2 * R)) |>.mono_set
      (Set.sdiff_subset.trans Metric.ball_subset_closedBall)
  have hint_grad_ann : IntegrableOn (fun x => ((9 / 4 : ℝ) * R⁻¹ ^ 2) * ‖∇ u x‖ ^ 2) ann volume :=
    (continuous_const.mul ((gradient_continuous hU1).norm.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Space) (2 * R)) |>.mono_set
      (Set.sdiff_subset.trans Metric.ball_subset_closedBall)
  have hw_le_grad (x : Space) : (w x) ^ 2 ≤ ‖∇ u x‖ ^ 2 := by
    have habs : |w x| ≤ ‖∇ u x‖ := by
      calc |w x| = ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ u x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := (fderiv ℝ u x).le_opNorm _
        _ = ‖∇ u x‖ := by simp [gradient]
    nlinarith [sq_abs (w x), abs_nonneg (w x), norm_nonneg (∇ u x)]
  have hrhs_le : (∫ x in ann, (w x) ^ 2 * ‖∇ φ x‖ ^ 2) ≤
      (9 / 4 : ℝ) * R⁻¹ ^ 2 * ∫ x in ann, ‖∇ u x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_rhs_ann hint_grad_ann hmeas_ann fun x _ => ?_
    have hg := hφ_grad_le x
    have hgsq : ‖∇ φ x‖ ^ 2 ≤ (9 / 4 : ℝ) * R⁻¹ ^ 2 := by
      have hnn : 0 ≤ (3 / 2 : ℝ) * R⁻¹ := by positivity
      nlinarith [norm_nonneg (∇ φ x)]
    have hwle := hw_le_grad x
    nlinarith [sq_nonneg (w x), sq_nonneg ‖∇ φ x‖]
  dsimp only at hcacc
  rw [hrhs_eq] at hcacc
  linarith

theorem hyperplanes_of_subquadratic_grad_energy {u : Space → ℝ}
    (hu : DeGiorgi.IsBoundedSolution u) (hpos : DeGiorgi.HasPositiveDeriv u)
    (hsub : ∀ (R₀ ε : ℝ), 0 < ε → ∃ R : ℝ, max R₀ 1 ≤ R ∧
      R⁻¹ ^ 2 * (∫ x in (Metric.ball (0 : Space) (2 * R) \ Metric.ball (0 : Space) R),
        ‖∇ u x‖ ^ 2) < ε) :
    DeGiorgi.HasHyperplaneLevelSets u := by
  let v := partialDerivative u e0
  have hv : ContDiff ℝ 1 v := partial_contDiff hu.regular e0
  have hv_pos (x : Space) : 0 < v x := by
    have hud := hu.regular.differentiable (by norm_num) x
    simpa only [v, partialDerivative, hud.lineDeriv_eq_fderiv] using hpos x
  have hconst_i (i : Fin 5) :
      ∃ c : ℝ, ∀ x : Space, fderiv ℝ u x (EuclideanSpace.single i 1) = c * fderiv ℝ u x e0 := by
    let w := partialDerivative u (EuclideanSpace.single i 1)
    let q := fun y => w y / v y
    have hw : ContDiff ℝ 1 w := partial_contDiff hu.regular _
    have hq : ContDiff ℝ 1 q := hw.div hv fun x => (hv_pos x).ne'
    have hcont_f : Continuous (fun x => (v x) ^ 2 * ‖∇ q x‖ ^ 2) :=
      (hv.continuous.pow 2).mul ((gradient_continuous hq).norm.pow 2)
    have hzero_int (R₀ : ℝ) (hR₀ : 0 < R₀) :
        ∫ x in Metric.ball (0 : Space) R₀, (v x) ^ 2 * ‖∇ q x‖ ^ 2 = 0 := by
      apply le_antisymm
      · by_contra! hpos_int
        obtain ⟨R, hRge, hRlt⟩ := hsub R₀ ((∫ x in Metric.ball (0 : Space) R₀, (v x) ^ 2 * ‖∇ q x‖ ^ 2) / 9)
          (div_pos hpos_int (by norm_num))
        have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_trans (le_max_right _ _) hRge)
        have hR₀R : R₀ ≤ R := le_trans (le_max_left _ _) hRge
        have hintR : IntegrableOn (fun x => (v x) ^ 2 * ‖∇ q x‖ ^ 2) (Metric.ball (0 : Space) R) volume :=
          hcont_f.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) R) |>.mono_set
            Metric.ball_subset_closedBall
        have hmono : (∫ x in Metric.ball (0 : Space) R₀, (v x) ^ 2 * ‖∇ q x‖ ^ 2) ≤
            ∫ x in Metric.ball (0 : Space) R, (v x) ^ 2 * ‖∇ q x‖ ^ 2 :=
          setIntegral_mono_set hintR (ae_of_all _ fun x => by positivity)
            (Eventually.of_forall (Metric.ball_subset_ball hR₀R))
        have hcacc := quotient_caccioppoli_ball i hu hpos hRpos
        linarith
      · exact setIntegral_nonneg measurableSet_ball fun x _ => by positivity
    have hgrad_zero (x : Space) : ∇ q x = 0 := by
      by_contra hne
      have hfx_pos : 0 < (v x) ^ 2 * ‖∇ q x‖ ^ 2 :=
        mul_pos (pow_pos (hv_pos x) 2) (pow_pos (norm_pos_iff.mpr hne) 2)
      let R₀ : ℝ := ‖x‖ + 1
      have hR₀ : 0 < R₀ := by dsimp [R₀]; linarith [norm_nonneg x]
      have hx_in : x ∈ Metric.ball (0 : Space) R₀ := by
        rw [Metric.mem_ball, dist_zero_right]; dsimp [R₀]; linarith
      have hopen : {y : Space | (v x) ^ 2 * ‖∇ q x‖ ^ 2 / 2 < (v y) ^ 2 * ‖∇ q y‖ ^ 2} ∈ 𝓝 x :=
        (isOpen_lt continuous_const hcont_f).mem_nhds (show (v x) ^ 2 * ‖∇ q x‖ ^ 2 / 2 < (v x) ^ 2 * ‖∇ q x‖ ^ 2 by linarith)
      have hmem : Metric.ball (0 : Space) R₀ ∩
          {y : Space | (v x) ^ 2 * ‖∇ q x‖ ^ 2 / 2 < (v y) ^ 2 * ‖∇ q y‖ ^ 2} ∈ 𝓝 x :=
        Filter.inter_mem (Metric.isOpen_ball.mem_nhds hx_in) hopen
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hmem
      have hsub_ball : Metric.ball x δ ⊆ Metric.ball (0 : Space) R₀ :=
        fun y hy => (hδ_sub hy).1
      have hintR₀ : IntegrableOn (fun y => (v y) ^ 2 * ‖∇ q y‖ ^ 2) (Metric.ball (0 : Space) R₀) volume :=
        hcont_f.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) R₀) |>.mono_set
          Metric.ball_subset_closedBall
      have hmono1 : (∫ y in Metric.ball x δ, (v y) ^ 2 * ‖∇ q y‖ ^ 2) ≤
          ∫ y in Metric.ball (0 : Space) R₀, (v y) ^ 2 * ‖∇ q y‖ ^ 2 :=
        setIntegral_mono_set hintR₀ (ae_of_all _ fun y => by positivity)
          (Eventually.of_forall hsub_ball)
      have hconst_int : IntegrableOn (fun _ : Space => (v x) ^ 2 * ‖∇ q x‖ ^ 2 / 2)
          (Metric.ball x δ) volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      have hmono2 : (∫ _y in Metric.ball x δ, (v x) ^ 2 * ‖∇ q x‖ ^ 2 / 2) ≤
          ∫ y in Metric.ball x δ, (v y) ^ 2 * ‖∇ q y‖ ^ 2 :=
        setIntegral_mono_on hconst_int (hintR₀.mono_set hsub_ball) measurableSet_ball fun y hy =>
          (hδ_sub hy).2.le
      have hvol_pos : 0 < volume.real (Metric.ball x δ) := by
        rw [Measure.real]
        exact ENNReal.toReal_pos (Metric.measure_ball_pos volume x hδ).ne' measure_ball_lt_top.ne
      rw [setIntegral_const, smul_eq_mul] at hmono2
      have hpos_lb : 0 < volume.real (Metric.ball x δ) * ((v x) ^ 2 * ‖∇ q x‖ ^ 2 / 2) :=
        mul_pos hvol_pos (by linarith)
      linarith [hzero_int R₀ hR₀]
    have hq_const (x : Space) : q x = q 0 := by
      have hline (t : ℝ) : HasDerivAt (fun s : ℝ => q (s • x)) (fderiv ℝ q (t • x) x) t := by
        have h1 : HasDerivAt (fun s : ℝ => s • x) x t := by
          simpa using (hasDerivAt_id t).smul_const x
        exact (hq.differentiable one_ne_zero (t • x)).hasFDerivAt.comp_hasDerivAt t h1
      have hderiv0 (t : ℝ) : deriv (fun s : ℝ => q (s • x)) t = 0 := by
        rw [(hline t).deriv]
        have hfd0 : fderiv ℝ q (t • x) = 0 := by
          have hg := hgrad_zero (t • x)
          unfold gradient at hg
          exact (InnerProductSpace.toDual ℝ Space).symm.map_eq_zero_iff.mp hg
        simp [hfd0]
      have h01 := is_const_of_deriv_eq_zero
        (fun t => (hline t).differentiableAt) hderiv0 1 0
      simpa using h01
    refine ⟨q 0, fun x => ?_⟩
    have hqx := hq_const x
    change w x / v x = q 0 at hqx
    have hvn : v x ≠ 0 := (hv_pos x).ne'
    change w x = q 0 * v x
    rw [← hqx]
    field_simp [hvn]
  choose c hc using hconst_i
  exact hyperplanes_of_constant_quotient u (hu.regular.differentiable (by norm_num)) hv_pos c hc

private theorem energyDensity_contDiff {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u) :
    ContDiff ℝ 1 (energyDensity u) := by
  let b := EuclideanSpace.basisFun (Fin 5) ℝ
  have hU1 : ContDiff ℝ 1 u := hu.regular.of_le (by norm_num)
  have hfun : energyDensity u = fun x =>
      (1 / 2 : ℝ) * (∑ k : Fin 5, (partialDerivative u (b k) x) ^ 2) +
        (1 / 4 : ℝ) * (1 - (u x) ^ 2) ^ 2 := by
    funext x
    simp only [energyDensity, norm_gradient_sq_as_partials u b]
  rw [hfun]
  have hsum : ContDiff ℝ 1 (fun x => ∑ k : Fin 5, (partialDerivative u (b k) x) ^ 2) :=
    ContDiff.sum fun k _ => (partial_contDiff hu.regular (b k)).pow 2
  exact (contDiff_const.mul hsum).add (contDiff_const.mul ((contDiff_const.sub (hU1.pow 2)).pow 2))

private theorem energyDensity_partial {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (d x : Space) :
    let b := EuclideanSpace.basisFun (Fin 5) ℝ
    partialDerivative (energyDensity u) d x =
      (∑ k : Fin 5, partialDerivative u (b k) x *
        partialDerivative (partialDerivative u (b k)) d x) +
      (u x ^ 3 - u x) * partialDerivative u d x := by
  intro b
  have hU1 : ContDiff ℝ 1 u := hu.regular.of_le (by norm_num)
  have hg (k : Fin 5) : ContDiff ℝ 1 (partialDerivative u (b k)) :=
    partial_contDiff hu.regular (b k)
  have hline : HasDerivAt (fun t : ℝ => energyDensity u (x + t • d))
      ((∑ k : Fin 5, partialDerivative u (b k) x *
        partialDerivative (partialDerivative u (b k)) d x) +
        (u x ^ 3 - u x) * partialDerivative u d x) 0 := by
    have hfun : (fun t : ℝ => energyDensity u (x + t • d)) =
        fun t => (1 / 2 : ℝ) * (∑ k : Fin 5, (partialDerivative u (b k) (x + t • d)) ^ 2) +
          (1 / 4 : ℝ) * (1 - (u (x + t • d)) ^ 2) ^ 2 := by
      funext t
      simp only [energyDensity, norm_gradient_sq_as_partials u b]
    rw [hfun]
    have hgi (k : Fin 5) : HasDerivAt (fun t : ℝ => (partialDerivative u (b k) (x + t • d)) ^ 2)
        (2 * partialDerivative u (b k) x * partialDerivative (partialDerivative u (b k)) d x) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => partialDerivative u (b k) (x + t • d))
          (partialDerivative (partialDerivative u (b k)) d x) 0 := by
        simpa using translated_deriv (hg k) x d 0
      exact (h1.pow 2).congr_deriv (by simp)
    have hsum := (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 5))) fun k _ => hgi k).const_mul (1 / 2 : ℝ)
    have hsum' : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ∑ k : Fin 5, (partialDerivative u (b k) (x + t • d)) ^ 2)
        (∑ k : Fin 5, partialDerivative u (b k) x * partialDerivative (partialDerivative u (b k)) d x) 0 := by
      refine hsum.congr_deriv ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hu0 : HasDerivAt (fun t : ℝ => u (x + t • d)) (partialDerivative u d x) 0 := by
      simpa using translated_deriv hU1 x d 0
    have hpot : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * (1 - (u (x + t • d)) ^ 2) ^ 2)
        ((u x ^ 3 - u x) * partialDerivative u d x) 0 := by
      have h1 := (hu0.pow 2).const_sub (1 : ℝ)
      have h2 := (h1.pow 2).const_mul (1 / 4 : ℝ)
      refine h2.congr_deriv ?_
      simp; ring
    exact hsum'.add hpot
  have hline2 : HasDerivAt (fun t : ℝ => energyDensity u (x + t • d))
      (partialDerivative (energyDensity u) d x) 0 := by
    simpa using translated_deriv (energyDensity_contDiff hu) x d 0
  exact hline2.unique hline

noncomputable def stressEnergy (u : Space → ℝ) (i j : Fin 5) (x : Space) : ℝ :=
  let b := EuclideanSpace.basisFun (Fin 5) ℝ
  (if i = j then energyDensity u x else 0) -
    partialDerivative u (b i) x * partialDerivative u (b j) x

theorem stress_energy_div_zero {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (i : Fin 5) (x : Space) :
    let b := EuclideanSpace.basisFun (Fin 5) ℝ
    ∑ j : Fin 5, partialDerivative (stressEnergy u i j) (b j) x = 0 := by
  intro b
  have hg (k : Fin 5) : ContDiff ℝ 1 (partialDerivative u (b k)) :=
    partial_contDiff hu.regular (b k)
  have hed : ContDiff ℝ 1 (energyDensity u) := energyDensity_contDiff hu
  have hterm (j : Fin 5) :
      partialDerivative (stressEnergy u i j) (b j) x =
        (if i = j then partialDerivative (energyDensity u) (b j) x else 0) -
        (partialDerivative u (b j) x * partialDerivative (partialDerivative u (b j)) (b i) x +
          partialDerivative u (b i) x * partialDerivative (partialDerivative u (b j)) (b j) x) := by
    have h1 : ContDiff ℝ 1 (fun y => if i = j then energyDensity u y else 0) := by
      by_cases hij : i = j
      · simpa [hij] using hed
      · simpa [hij] using contDiff_const
    have h2 : ContDiff ℝ 1 (fun y => partialDerivative u (b i) y * partialDerivative u (b j) y) :=
      (hg i).mul (hg j)
    have hfd := ((h1.differentiable one_ne_zero x).hasFDerivAt.sub
      (h2.differentiable one_ne_zero x).hasFDerivAt).fderiv
    have hmul := ((hg i).differentiable one_ne_zero x).hasFDerivAt.mul
      ((hg j).differentiable one_ne_zero x).hasFDerivAt
    have he1 : partialDerivative (stressEnergy u i j) (b j) x =
        partialDerivative (fun y => if i = j then energyDensity u y else 0) (b j) x -
        partialDerivative (fun y => partialDerivative u (b i) y * partialDerivative u (b j) y) (b j) x := by
      unfold partialDerivative stressEnergy
      exact congrArg (fun L : Space →L[ℝ] ℝ => L (b j)) hfd
    have he2 : partialDerivative (fun y => if i = j then energyDensity u y else 0) (b j) x =
        if i = j then partialDerivative (energyDensity u) (b j) x else 0 := by
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, partialDerivative]
    have he3 : partialDerivative (fun y => partialDerivative u (b i) y * partialDerivative u (b j) y) (b j) x =
        partialDerivative u (b i) x * partialDerivative (partialDerivative u (b j)) (b j) x +
        partialDerivative u (b j) x * partialDerivative (partialDerivative u (b i)) (b j) x := by
      have h0 := congrArg (fun L : Space →L[ℝ] ℝ => L (b j)) hmul.fderiv
      simpa [partialDerivative, Pi.mul_def] using h0
    rw [he1, he2, he3, partial_comm hu.regular x (b i) (b j)]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdiag : (∑ j : Fin 5, if i = j then partialDerivative (energyDensity u) (b j) x else 0) =
      partialDerivative (energyDensity u) (b i) x := by
    simp
  rw [hdiag, energyDensity_partial hu (b i) x, ← laplacian_as_partials hu.regular b x]
  have hsol := hu.solution x
  have hlap : (Δ u) x = u x ^ 3 - u x := by linarith
  rw [hlap]
  ring

theorem inner_variation_identity {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    {X : Fin 5 → Space → ℝ} (hX : ∀ i, ContDiff ℝ 1 (X i))
    (hXc : ∀ i, HasCompactSupport (X i)) :
    let b := EuclideanSpace.basisFun (Fin 5) ℝ
    ∫ x, (energyDensity u x * (∑ i : Fin 5, partialDerivative (X i) (b i) x) -
      ∑ i : Fin 5, ∑ j : Fin 5,
        partialDerivative u (b i) x * partialDerivative u (b j) x *
          partialDerivative (X i) (b j) x) = 0 := by
  intro b
  have hg (k : Fin 5) : ContDiff ℝ 1 (partialDerivative u (b k)) :=
    partial_contDiff hu.regular (b k)
  have hT (i j : Fin 5) : ContDiff ℝ 1 (stressEnergy u i j) := by
    unfold stressEnergy
    have h1 : ContDiff ℝ 1 (fun y => if i = j then energyDensity u y else 0) := by
      by_cases hij : i = j
      · simpa [hij] using energyDensity_contDiff hu
      · simpa [hij] using contDiff_const
    exact h1.sub ((hg i).mul (hg j))
  have hrew (x : Space) :
      energyDensity u x * (∑ i : Fin 5, partialDerivative (X i) (b i) x) -
        ∑ i : Fin 5, ∑ j : Fin 5,
          partialDerivative u (b i) x * partialDerivative u (b j) x *
            partialDerivative (X i) (b j) x =
      ∑ i : Fin 5, ∑ j : Fin 5, stressEnergy u i j x * partialDerivative (X i) (b j) x := by
    have hdiag (i : Fin 5) :
        (∑ j : Fin 5, (if i = j then energyDensity u x else 0) * partialDerivative (X i) (b j) x) =
          energyDensity u x * partialDerivative (X i) (b i) x := by
      simp
    simp_rw [stressEnergy, sub_mul, Finset.sum_sub_distrib, hdiag]
    rw [← Finset.mul_sum]
  have hint_ij (i j : Fin 5) :
      Integrable (fun x => stressEnergy u i j x * partialDerivative (X i) (b j) x) volume :=
    (integrate_compact_mul (partial_continuous (hX i) (b j)) (hT i j).continuous
      (partial_compact (hXc i) (b j))).congr (ae_of_all _ fun x => mul_comm _ _)
  have hint_i (i : Fin 5) :
      Integrable (fun x => ∑ j : Fin 5, stressEnergy u i j x * partialDerivative (X i) (b j) x) volume :=
    integrable_finsetSum _ fun j _ => hint_ij i j
  have hIbP (i j : Fin 5) :
      (∫ x, stressEnergy u i j x * partialDerivative (X i) (b j) x) =
        -∫ x, X i x * partialDerivative (stressEnergy u i j) (b j) x := by
    have h := integrate_shifted_by_parts (hT i j) (hX i) (hXc i) 0 (b j)
    simp only [add_zero] at h
    calc (∫ x, stressEnergy u i j x * partialDerivative (X i) (b j) x)
        = ∫ x, partialDerivative (X i) (b j) x * stressEnergy u i j x :=
          integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
      _ = -∫ x, X i x * partialDerivative (stressEnergy u i j) (b j) x := h
  have hint_rhs (i j : Fin 5) :
      Integrable (fun x => X i x * partialDerivative (stressEnergy u i j) (b j) x) volume :=
    integrate_compact_mul (hX i).continuous (partial_continuous (hT i j) (b j)) (hXc i)
  calc
    (∫ x, (energyDensity u x * (∑ i : Fin 5, partialDerivative (X i) (b i) x) -
        ∑ i : Fin 5, ∑ j : Fin 5,
          partialDerivative u (b i) x * partialDerivative u (b j) x *
            partialDerivative (X i) (b j) x))
        = ∫ x, ∑ i : Fin 5, ∑ j : Fin 5, stressEnergy u i j x * partialDerivative (X i) (b j) x :=
          integral_congr_ae (ae_of_all _ hrew)
    _ = ∑ i : Fin 5, ∫ x, ∑ j : Fin 5, stressEnergy u i j x * partialDerivative (X i) (b j) x :=
          integral_finsetSum _ fun i _ => hint_i i
    _ = ∑ i : Fin 5, ∑ j : Fin 5, ∫ x, stressEnergy u i j x * partialDerivative (X i) (b j) x :=
          Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hint_ij i j
    _ = ∑ i : Fin 5, ∑ j : Fin 5, -∫ x, X i x * partialDerivative (stressEnergy u i j) (b j) x :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hIbP i j
    _ = ∑ i : Fin 5, -(∫ x, ∑ j : Fin 5, X i x * partialDerivative (stressEnergy u i j) (b j) x) :=
          Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_neg_distrib, integral_finsetSum _ fun j _ => hint_rhs i j]
    _ = ∑ _i : Fin 5, (0 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hz : (fun x => ∑ j : Fin 5, X i x * partialDerivative (stressEnergy u i j) (b j) x) =
              fun _ => 0 := by
            funext x
            rw [← Finset.mul_sum, stress_energy_div_zero hu i x, mul_zero]
          rw [hz, integral_zero, neg_zero]
    _ = 0 := Finset.sum_const_zero

theorem pohozaev_radial_identity {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    {ρ : Space → ℝ} (hρ : ContDiff ℝ 1 ρ) (hρc : HasCompactSupport ρ) :
    ∫ x, (ρ x * (4 * energyDensity u x + ((1 / 4 : ℝ) * (1 - (u x) ^ 2) ^ 2 - (1 / 2 : ℝ) * ‖∇ u x‖ ^ 2)) +
      energyDensity u x * inner ℝ x (∇ ρ x) -
      inner ℝ x (∇ u x) * inner ℝ (∇ ρ x) (∇ u x)) = 0 := by
  let b := EuclideanSpace.basisFun (Fin 5) ℝ
  let X : Fin 5 → Space → ℝ := fun i x => ρ x * x i
  have hcoord (i : Fin 5) : ContDiff ℝ 1 (fun x : Space => x i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  have hX (i : Fin 5) : ContDiff ℝ 1 (X i) := hρ.mul (hcoord i)
  have hXc (i : Fin 5) : HasCompactSupport (X i) := hρc.mul_right (f' := fun x : Space => x i)
  have hX_partial (i j : Fin 5) (x : Space) :
      partialDerivative (X i) (b j) x =
        partialDerivative ρ (b j) x * x i + ρ x * (if i = j then 1 else 0) := by
    have h1 := (hρ.differentiable one_ne_zero x).hasFDerivAt.mul
      ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt (x := x))
    have he := congrArg (fun L : Space →L[ℝ] ℝ => L (b j)) h1.fderiv
    change partialDerivative (X i) (b j) x =
      ρ x * (b j i) + x i * partialDerivative ρ (b j) x at he
    have hbj : b j i = if i = j then 1 else 0 := by
      simp [b, EuclideanSpace.basisFun_apply]
    rw [he, hbj]
    ring
  have hinner_x (f : Space → ℝ) (x : Space) :
      inner ℝ x (∇ f x) = ∑ i : Fin 5, x i * partialDerivative f (b i) x := by
    rw [← b.sum_inner_mul_inner x (∇ f x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : inner ℝ x (b i) = x i := by
      rw [real_inner_comm]
      simpa [b] using EuclideanSpace.basisFun_inner (Fin 5) ℝ x i
    have h2 : inner ℝ (b i) (∇ f x) = partialDerivative f (b i) x := by
      rw [real_inner_comm, ← toDual_apply_apply, toDual_gradient]
      rfl
    rw [h1, h2]
  have hiv := inner_variation_identity hu hX hXc
  refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans hiv
  have hdiv : (∑ i : Fin 5, partialDerivative (X i) (b i) x) =
      inner ℝ x (∇ ρ x) + 5 * ρ x := by
    simp_rw [hX_partial]
    rw [Finset.sum_add_distrib, hinner_x ρ x]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    · simp [Finset.sum_const, nsmul_eq_mul]
  have hquad : (∑ i : Fin 5, ∑ j : Fin 5,
      partialDerivative u (b i) x * partialDerivative u (b j) x *
        partialDerivative (X i) (b j) x) =
      inner ℝ x (∇ u x) * inner ℝ (∇ ρ x) (∇ u x) + ρ x * ‖∇ u x‖ ^ 2 := by
    simp_rw [hX_partial]
    have hsplit (i : Fin 5) :
        (∑ j : Fin 5, partialDerivative u (b i) x * partialDerivative u (b j) x *
            (partialDerivative ρ (b j) x * x i + ρ x * if i = j then 1 else 0)) =
          (x i * partialDerivative u (b i) x) *
            (∑ j : Fin 5, partialDerivative ρ (b j) x * partialDerivative u (b j) x) +
          ρ x * (partialDerivative u (b i) x) ^ 2 := by
      have h1 : (fun j : Fin 5 => partialDerivative u (b i) x * partialDerivative u (b j) x *
          (partialDerivative ρ (b j) x * x i + ρ x * if i = j then 1 else 0)) =
          fun j => (x i * partialDerivative u (b i) x) *
            (partialDerivative ρ (b j) x * partialDerivative u (b j) x) +
            (if i = j then ρ x * (partialDerivative u (b i) x) ^ 2 else 0) := by
        funext j
        split_ifs with hij
        · subst hij; ring
        · ring
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← hinner_x u x, ← inner_gradient_as_partials ρ u b x,
      ← norm_gradient_sq_as_partials u b x]
  rw [hdiv, hquad]
  dsimp only [energyDensity]
  ring

theorem allen_cahn_monotonicity_of_modica {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hmod : ∀ x : Space, (1 / 2 : ℝ) * ‖∇ u x‖ ^ 2 ≤ (1 / 4 : ℝ) * (1 - (u x) ^ 2) ^ 2)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂) :
    R₁⁻¹ ^ 4 * (∫ x in Metric.ball (0 : Space) R₁, energyDensity u x) ≤
      R₂⁻¹ ^ 4 * (∫ x in Metric.ball (0 : Space) R₂, energyDensity u x) := by
  have hR₂ : 0 < R₂ := lt_of_lt_of_le hR₁ hR₁₂
  let ω5 : ℝ := (√Real.pi ^ 5 / Real.Gamma ((5 : ℝ) / 2 + 1))
  have hω5_pos : 0 < ω5 :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) 5) (Real.Gamma_pos_of_pos (by norm_num))
  have hvol_ball (r : ℝ) (hr : 0 ≤ r) :
      volume.real (Metric.ball (0 : Space) r) = r ^ 5 * ω5 := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
      ENNReal.toReal_ofReal hω5_pos.le]
  have hed_cont : Continuous (energyDensity u) := (energyDensity_contDiff hu).continuous
  have hed_nonneg (x : Space) : 0 ≤ energyDensity u x := by
    unfold energyDensity; positivity
  have hed_le (x : Space) : energyDensity u x ≤ 73 := by
    have hux := abs_le.mp (abs_le_one_of_isBoundedSolution hu x)
    have hgrad : ‖∇ u x‖ ≤ 12 := by
      rw [gradient, LinearIsometryEquiv.norm_map]
      exact global_fderiv_bound hu x
    have hpot : (1 - (u x) ^ 2) ^ 2 ≤ 1 := by
      have hsq : 0 ≤ (u x) ^ 2 := sq_nonneg _
      have hsq1 : (u x) ^ 2 ≤ 1 := by nlinarith only [hux.1, hux.2]
      nlinarith only [hsq, hsq1]
    unfold energyDensity
    nlinarith only [hgrad, hpot, norm_nonneg (∇ u x)]
  have hint_ball (r : ℝ) : IntegrableOn (energyDensity u) (Metric.ball (0 : Space) r) volume :=
    hed_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) r) |>.mono_set
      Metric.ball_subset_closedBall
  let C₀ : ℝ := (4 * R₁⁻¹ ^ 4 + (R₂ + 1) * (4 * (R₁ / 2)⁻¹ ^ 5)) * 73
  have hC₀_nonneg : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hstep (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < R₁ / 2) (hδ2 : δ < 1) :
      4 * (R₁⁻¹ ^ 4 * (∫ x in Metric.ball (0 : Space) R₁, energyDensity u x) -
           R₂⁻¹ ^ 4 * (∫ x in Metric.ball (0 : Space) R₂, energyDensity u x)) ≤
        C₀ * (((R₁ ^ 5 - (R₁ - δ) ^ 5) * ω5) + (((R₂ + δ) ^ 5 - R₂ ^ 5) * ω5)) := by
    classical
    let trap : ℝ → ℝ := fun s =>
      max 0 (min 1 (min ((s - (R₁ - δ)) / δ) (((R₂ + δ) - s) / δ)))
    have htrap_cont : Continuous trap := by
      dsimp only [trap]; fun_prop
    have htrap_nonneg (s : ℝ) : 0 ≤ trap s := le_max_left _ _
    have htrap_le_one (s : ℝ) : trap s ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    have htrap_zero_left (s : ℝ) (hs : s ≤ R₁ - δ) : trap s = 0 := by
      dsimp only [trap]
      have h1 : (s - (R₁ - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
      have h2 : min ((s - (R₁ - δ)) / δ) (((R₂ + δ) - s) / δ) ≤ 0 := le_trans (min_le_left _ _) h1
      have h3 : min 1 (min ((s - (R₁ - δ)) / δ) (((R₂ + δ) - s) / δ)) ≤ 0 :=
        le_trans (min_le_right _ _) h2
      exact max_eq_left h3
    have htrap_zero_right (s : ℝ) (hs : R₂ + δ ≤ s) : trap s = 0 := by
      dsimp only [trap]
      have h1 : ((R₂ + δ) - s) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
      have h2 : min ((s - (R₁ - δ)) / δ) (((R₂ + δ) - s) / δ) ≤ 0 := le_trans (min_le_right _ _) h1
      have h3 : min 1 (min ((s - (R₁ - δ)) / δ) (((R₂ + δ) - s) / δ)) ≤ 0 :=
        le_trans (min_le_right _ _) h2
      exact max_eq_left h3
    have htrap_one (s : ℝ) (hs1 : R₁ ≤ s) (hs2 : s ≤ R₂) : trap s = 1 := by
      dsimp only [trap]
      have h1 : 1 ≤ (s - (R₁ - δ)) / δ := by rw [one_le_div hδ0]; linarith
      have h2 : 1 ≤ ((R₂ + δ) - s) / δ := by rw [one_le_div hδ0]; linarith
      have h3 : 1 ≤ min ((s - (R₁ - δ)) / δ) (((R₂ + δ) - s) / δ) := le_min h1 h2
      rw [min_eq_left h3]
      norm_num
    let h : ℝ → ℝ := fun s => 4 * (max s (R₁ / 2))⁻¹ ^ 5 * trap s
    have hh_cont : Continuous h := by
      dsimp only [h]
      have hne : ∀ s : ℝ, max s (R₁ / 2) ≠ 0 := fun s =>
        (lt_of_lt_of_le (by linarith : (0 : ℝ) < R₁ / 2) (le_max_right s (R₁ / 2))).ne'
      exact (continuous_const.mul (((continuous_id.max continuous_const).inv₀ hne).pow 5)).mul htrap_cont
    have hh_nonneg (s : ℝ) : 0 ≤ h s := by
      dsimp only [h]
      have hpos_m : 0 < max s (R₁ / 2) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.mpr hpos_m.le) 5))
        (htrap_nonneg s)
    have hh_le (s : ℝ) : h s ≤ 4 * (R₁ / 2)⁻¹ ^ 5 := by
      dsimp only [h]
      have hge : R₁ / 2 ≤ max s (R₁ / 2) := le_max_right _ _
      have hinv : (max s (R₁ / 2))⁻¹ ≤ (R₁ / 2)⁻¹ :=
        inv_anti₀ (by linarith) hge
      have hpow : (max s (R₁ / 2))⁻¹ ^ 5 ≤ (R₁ / 2)⁻¹ ^ 5 :=
        pow_le_pow_left₀ (inv_nonneg.mpr (lt_of_lt_of_le (by linarith) hge).le) hinv 5
      have ht1 := htrap_le_one s
      have hnn : 0 ≤ 4 * (max s (R₁ / 2))⁻¹ ^ 5 := by
        have hpos_m : 0 < max s (R₁ / 2) := lt_of_lt_of_le (by linarith) hge
        positivity
      nlinarith
    have hh_zero_left (s : ℝ) (hs : s ≤ R₁ - δ) : h s = 0 := by
      simp [h, htrap_zero_left s hs]
    have hh_zero_right (s : ℝ) (hs : R₂ + δ ≤ s) : h s = 0 := by
      simp [h, htrap_zero_right s hs]
    have hh_mid (s : ℝ) (hs1 : R₁ ≤ s) (hs2 : s ≤ R₂) : h s = 4 * s⁻¹ ^ 5 := by
      dsimp only [h]
      rw [max_eq_left (by linarith), htrap_one s hs1 hs2, mul_one]
    let f : ℝ → ℝ := fun r => ∫ s in r..(R₂ + 1), h s
    have hf_deriv (r : ℝ) : HasDerivAt f (-h r) r := by
      have h1 : HasDerivAt (fun t : ℝ => ∫ s in (R₂ + 1)..t, h s) (h r) r :=
        intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable _ _)
          (hh_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hh_cont.continuousAt
      have hfun : f = fun t => -(∫ s in (R₂ + 1)..t, h s) := by
        funext t; dsimp [f]; rw [intervalIntegral.integral_symm]
      rw [hfun]
      exact h1.neg
    have hf_const_left (r : ℝ) (hr : r ≤ R₁ - δ) : f r = f (R₁ - δ) := by
      dsimp only [f]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hh_cont.intervalIntegrable r (R₁ - δ)) (hh_cont.intervalIntegrable (R₁ - δ) (R₂ + 1))]
      have hz : (∫ s in r..(R₁ - δ), h s) = 0 := by
        refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
        rw [Set.uIcc_of_le hr] at hs
        exact hh_zero_left s hs.2
      rw [hz, zero_add]
    have hf_zero_right (r : ℝ) (hr : R₂ + δ ≤ r) : f r = 0 := by
      dsimp only [f]
      refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
      have hge : R₂ + δ ≤ s := by
        rcases le_total r (R₂ + 1) with hle | hge'
        · rw [Set.uIcc_of_le hle] at hs; linarith [hs.1]
        · rw [Set.uIcc_of_ge hge'] at hs; linarith [hs.1]
      exact hh_zero_right s hge
    have hf_nonneg (r : ℝ) : 0 ≤ f r := by
      by_cases hr : r ≤ R₂ + 1
      · exact intervalIntegral.integral_nonneg hr fun s _ => hh_nonneg s
      · push Not at hr
        rw [hf_zero_right r (by linarith)]
    have hf_ge_mid (r : ℝ) (hr1 : R₁ ≤ r) (hr2 : r ≤ R₂) :
        r⁻¹ ^ 4 - R₂⁻¹ ^ 4 ≤ f r := by
      dsimp only [f]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hh_cont.intervalIntegrable r R₂) (hh_cont.intervalIntegrable R₂ (R₂ + 1))]
      have htail : 0 ≤ ∫ s in R₂..(R₂ + 1), h s :=
        intervalIntegral.integral_nonneg (by linarith) fun s _ => hh_nonneg s
      have hmid : (∫ s in r..R₂, h s) = r⁻¹ ^ 4 - R₂⁻¹ ^ 4 := by
        have hcongr : (∫ s in r..R₂, h s) = ∫ s in r..R₂, (4 * s⁻¹ ^ 5) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le hr2] at hs
          exact hh_mid s (le_trans hr1 hs.1) hs.2
        rw [hcongr]
        have hprim (s : ℝ) (hs : s ∈ Set.uIcc r R₂) :
            HasDerivAt (fun t : ℝ => -(t⁻¹ ^ 4)) (4 * s⁻¹ ^ 5) s := by
          rw [Set.uIcc_of_le hr2] at hs
          have hs_pos : 0 < s := lt_of_lt_of_le hR₁ (le_trans hr1 hs.1)
          have h1 := ((hasDerivAt_inv hs_pos.ne').pow 4).neg
          refine h1.congr_deriv ?_
          simp only [Nat.cast_ofNat, Nat.reduceSub, inv_pow]
          field_simp [hs_pos.ne']
        have hint4 : IntervalIntegrable (fun s : ℝ => 4 * s⁻¹ ^ 5) volume r R₂ := by
          have hc : ContinuousOn (fun s : ℝ => 4 * s⁻¹ ^ 5) (Set.uIcc r R₂) := by
            refine continuousOn_const.mul ((continuousOn_id.inv₀ fun s hs => ?_).pow 5)
            rw [Set.uIcc_of_le hr2] at hs
            exact (lt_of_lt_of_le hR₁ (le_trans hr1 hs.1)).ne'
          exact hc.intervalIntegrable
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint4
        linarith
      linarith
    have hf_ge_left (r : ℝ) (hr : r ≤ R₁ - δ) : R₁⁻¹ ^ 4 - R₂⁻¹ ^ 4 ≤ f r := by
      have h1 : f R₁ ≤ f (R₁ - δ) := by
        dsimp only [f]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hh_cont.intervalIntegrable (R₁ - δ) R₁) (hh_cont.intervalIntegrable R₁ (R₂ + 1))]
        have hnn : 0 ≤ ∫ s in (R₁ - δ)..R₁, h s :=
          intervalIntegral.integral_nonneg (by linarith) fun s _ => hh_nonneg s
        linarith
      rw [hf_const_left r hr]
      exact (hf_ge_mid R₁ le_rfl hR₁₂).trans h1
    let ρ : Space → ℝ := fun x => f ‖x‖
    have hρ_deriv (x : Space) : HasFDerivAt ρ
        (if x = 0 then 0 else
          (-h ‖x‖ * ‖x‖⁻¹) • (InnerProductSpace.toDual ℝ Space x)) x := by
      by_cases hx : x = 0
      · subst hx
        simp only [↓reduceIte]
        have hrad : 0 < R₁ - δ := by linarith
        have hev : ρ =ᶠ[𝓝 (0 : Space)] fun _ => f (R₁ - δ) := by
          filter_upwards [Metric.ball_mem_nhds (0 : Space) hrad] with y hy
          have hlt : ‖y‖ < R₁ - δ := by simpa [Metric.mem_ball, dist_zero_right] using hy
          exact hf_const_left ‖y‖ hlt.le
        exact (hasFDerivAt_const (f (R₁ - δ)) (0 : Space)).congr_of_eventuallyEq hev
      · simp only [hx, ↓reduceIte]
        have hnorm : HasFDerivAt (fun y : Space => ‖y‖)
            (‖x‖⁻¹ • (InnerProductSpace.toDual ℝ Space x)) x := by
          have hsq : HasFDerivAt (fun y : Space => ‖y‖ ^ 2)
              ((2 : ℝ) • (InnerProductSpace.toDual ℝ Space x)) x := by
            have h' := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
            have hfun : (fun y : Space => ‖y‖ ^ 2) = fun y => ⟪y, y⟫_ℝ :=
              funext fun y => (real_inner_self_eq_norm_sq y).symm
            rw [hfun]
            refine h'.congr_fderiv ?_
            ext d
            simp [InnerProductSpace.toDual_apply_apply, real_inner_comm, two_mul]
          have hrt := (Real.hasDerivAt_sqrt (pow_pos (norm_pos_iff.mpr hx) 2).ne').comp_hasFDerivAt x hsq
          have hfun : (fun y : Space => √(‖y‖ ^ 2)) = fun y => ‖y‖ :=
            funext fun y => Real.sqrt_sq (norm_nonneg y)
          change HasFDerivAt (fun y : Space => √(‖y‖ ^ 2)) _ x at hrt
          rw [hfun] at hrt
          refine hrt.congr_fderiv ?_
          ext d
          rw [Real.sqrt_sq (norm_nonneg x)]
          simp [InnerProductSpace.toDual_apply_apply]
          ring
        have hcomp := (hf_deriv ‖x‖).comp_hasFDerivAt x hnorm
        refine hcomp.congr_fderiv ?_
        ext d; simp [mul_assoc]
    have hρ_contDiff : ContDiff ℝ 1 ρ := by
      rw [contDiff_one_iff_fderiv]
      refine ⟨fun x => (hρ_deriv x).differentiableAt, ?_⟩
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x = 0
      · subst hx
        have hrad : 0 < R₁ - δ := by linarith
        have hev : fderiv ℝ ρ =ᶠ[𝓝 (0 : Space)] fun _ => (0 : Space →L[ℝ] ℝ) := by
          filter_upwards [Metric.ball_mem_nhds (0 : Space) hrad] with y hy
          rw [(hρ_deriv y).fderiv]
          by_cases hy0 : y = 0
          · simp [hy0]
          · have hlt : ‖y‖ < R₁ - δ := by simpa [Metric.mem_ball, dist_zero_right] using hy
            simp [hy0, hh_zero_left ‖y‖ hlt.le]
        exact continuousAt_const.congr hev.symm
      · have hne : {y : Space | y ≠ 0} ∈ 𝓝 x := isOpen_ne.mem_nhds hx
        have hev : fderiv ℝ ρ =ᶠ[𝓝 x] fun y =>
            (-h ‖y‖ * ‖y‖⁻¹) • (InnerProductSpace.toDual ℝ Space y) := by
          filter_upwards [hne] with y hy
          rw [(hρ_deriv y).fderiv]
          simp [hy]
        have hc : ContinuousAt (fun y : Space =>
            (-h ‖y‖ * ‖y‖⁻¹) • (InnerProductSpace.toDual ℝ Space y)) x := by
          have h1 : ContinuousAt (fun y : Space => -h ‖y‖) x :=
            (hh_cont.comp continuous_norm).neg.continuousAt
          have h2 : ContinuousAt (fun y : Space => ‖y‖⁻¹) x :=
            continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx)
          have h3 : ContinuousAt (fun y : Space => InnerProductSpace.toDual ℝ Space y) x :=
            (InnerProductSpace.toDual ℝ Space).continuous.continuousAt
          exact (h1.mul h2).smul h3
        exact hc.congr hev.symm
    have hρ_cs : HasCompactSupport ρ := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Space) (R₂ + δ)) ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra! hgt
      apply hx
      exact hf_zero_right ‖x‖ hgt.le
    have hgrad_ρ (x : Space) :
        ∇ ρ x = if x = 0 then 0 else (-h ‖x‖ * ‖x‖⁻¹) • x := by
      rw [gradient, (hρ_deriv x).fderiv]
      split_ifs with hx
      · simp
      · simp [map_smul]
    have hinner_x_ρ (x : Space) : inner ℝ x (∇ ρ x) = -‖x‖ * h ‖x‖ := by
      rw [hgrad_ρ x]
      split_ifs with hx
      · subst hx; simp
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        field_simp [hnx]
    have hquad_nonneg (x : Space) : 0 ≤ -(inner ℝ x (∇ u x) * inner ℝ (∇ ρ x) (∇ u x)) := by
      rw [hgrad_ρ x]
      split_ifs with hx
      · simp
      · rw [real_inner_smul_left]
        have hpos_c : 0 ≤ h ‖x‖ * ‖x‖⁻¹ :=
          mul_nonneg (hh_nonneg ‖x‖) (inv_nonneg.mpr (norm_nonneg x))
        have hsq : 0 ≤ (inner ℝ x (∇ u x)) ^ 2 := sq_nonneg _
        nlinarith
    have hpoh := pohozaev_radial_identity hu hρ_contDiff hρ_cs
    have hg_pt (x : Space) :
        (4 * ρ x - ‖x‖ * h ‖x‖) * energyDensity u x ≤
          ρ x * (4 * energyDensity u x + ((1 / 4 : ℝ) * (1 - (u x) ^ 2) ^ 2 - (1 / 2 : ℝ) * ‖∇ u x‖ ^ 2)) +
            energyDensity u x * inner ℝ x (∇ ρ x) -
            inner ℝ x (∇ u x) * inner ℝ (∇ ρ x) (∇ u x) := by
      rw [hinner_x_ρ x]
      have h1 : 0 ≤ ρ x * ((1 / 4 : ℝ) * (1 - (u x) ^ 2) ^ 2 - (1 / 2 : ℝ) * ‖∇ u x‖ ^ 2) :=
        mul_nonneg (hf_nonneg ‖x‖) (sub_nonneg.mpr (hmod x))
      have h2 := hquad_nonneg x
      linarith
    let G : Space → ℝ := fun x => (4 * ρ x - ‖x‖ * h ‖x‖) * energyDensity u x
    have hG_zero_out (x : Space) (hx : x ∉ Metric.ball (0 : Space) (R₂ + δ)) : G x = 0 := by
      have hge : R₂ + δ ≤ ‖x‖ := by
        rw [Metric.mem_ball, dist_zero_right] at hx; linarith
      dsimp only [G, ρ]
      rw [hf_zero_right ‖x‖ hge, hh_zero_right ‖x‖ hge]
      ring
    have hG_cont : Continuous G := by
      dsimp only [G, ρ]
      exact ((continuous_const.mul (hρ_contDiff.continuous)).sub
        (continuous_norm.mul (hh_cont.comp continuous_norm))).mul hed_cont
    have hG_int : Integrable G volume := by
      refine hG_cont.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Space) (R₂ + δ)) ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra! hgt
      apply hx
      exact hG_zero_out x (by rw [Metric.mem_ball, dist_zero_right]; linarith)
    have hpoh_int : Integrable (fun x =>
        ρ x * (4 * energyDensity u x + ((1 / 4 : ℝ) * (1 - (u x) ^ 2) ^ 2 - (1 / 2 : ℝ) * ‖∇ u x‖ ^ 2)) +
          energyDensity u x * inner ℝ x (∇ ρ x) -
          inner ℝ x (∇ u x) * inner ℝ (∇ ρ x) (∇ u x)) volume := by
      have hU1 : ContDiff ℝ 1 u := hu.regular.of_le (by norm_num)
      have hcont : Continuous (fun x =>
          ρ x * (4 * energyDensity u x + ((1 / 4 : ℝ) * (1 - (u x) ^ 2) ^ 2 - (1 / 2 : ℝ) * ‖∇ u x‖ ^ 2)) +
            energyDensity u x * inner ℝ x (∇ ρ x) -
            inner ℝ x (∇ u x) * inner ℝ (∇ ρ x) (∇ u x)) := by
        have h1 : Continuous (fun x => (1 / 4 : ℝ) * (1 - (u x) ^ 2) ^ 2 - (1 / 2 : ℝ) * ‖∇ u x‖ ^ 2) :=
          (continuous_const.mul ((continuous_const.sub (hU1.continuous.pow 2)).pow 2)).sub
            (continuous_const.mul ((gradient_continuous hU1).norm.pow 2))
        have h2 : Continuous (fun x => inner ℝ x (∇ ρ x)) :=
          continuous_id.inner (gradient_continuous hρ_contDiff)
        have h3 : Continuous (fun x => inner ℝ x (∇ u x) * inner ℝ (∇ ρ x) (∇ u x)) :=
          (continuous_id.inner (gradient_continuous hU1)).mul
            ((gradient_continuous hρ_contDiff).inner (gradient_continuous hU1))
        exact ((hρ_contDiff.continuous.mul ((continuous_const.mul hed_cont).add h1)).add
          (hed_cont.mul h2)).sub h3
      have hcs : HasCompactSupport (fun x =>
          ρ x * (4 * energyDensity u x + ((1 / 4 : ℝ) * (1 - (u x) ^ 2) ^ 2 - (1 / 2 : ℝ) * ‖∇ u x‖ ^ 2)) +
            energyDensity u x * inner ℝ x (∇ ρ x) -
            inner ℝ x (∇ u x) * inner ℝ (∇ ρ x) (∇ u x)) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : Space) (R₂ + δ)) ?_
        intro x hx
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra! hgt
        apply hx
        have hρ0 : ρ x = 0 := hf_zero_right ‖x‖ hgt.le
        have hg0 : ∇ ρ x = 0 := by
          rw [hgrad_ρ x]; split_ifs with hx0
          · rfl
          · simp [hh_zero_right ‖x‖ hgt.le]
        simp [hρ0, hg0]
      exact hcont.integrable_of_hasCompactSupport hcs
    have hG_le0 : ∫ x, G x ≤ 0 := by
      have := integral_mono hG_int hpoh_int hg_pt
      linarith
    let B₁ := Metric.ball (0 : Space) R₁
    let B₂ := Metric.ball (0 : Space) R₂
    let B₂d := Metric.ball (0 : Space) (R₂ + δ)
    let S₁ := Metric.ball (0 : Space) R₁ \ Metric.ball (0 : Space) (R₁ - δ)
    let S₂ := Metric.ball (0 : Space) (R₂ + δ) \ Metric.ball (0 : Space) R₂
    have hG_eq_B₂d : ∫ x, G x = ∫ x in B₂d, G x := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ B₂d
      · exact (Set.indicator_of_mem hx G).symm
      · rw [Set.indicator_of_notMem hx, hG_zero_out x hx]
    rw [hG_eq_B₂d] at hG_le0
    let target : Space → ℝ := fun x =>
      (if x ∈ B₁ then 4 * (R₁⁻¹ ^ 4 - R₂⁻¹ ^ 4) * energyDensity u x
       else if x ∈ B₂ then -4 * R₂⁻¹ ^ 4 * energyDensity u x
       else 0) -
      (if x ∈ S₁ then C₀ else 0) -
      (if x ∈ S₂ then C₀ else 0)
    have htarget_le_G (x : Space) (hx : x ∈ B₂d) : target x ≤ G x := by
      have hnx : ‖x‖ < R₂ + δ := by simpa [B₂d, Metric.mem_ball, dist_zero_right] using hx
      have hG_lb : -((R₂ + 1) * (4 * (R₁ / 2)⁻¹ ^ 5) * 73) ≤ G x := by
        dsimp only [G]
        have h1 : 0 ≤ 4 * ρ x := mul_nonneg (by norm_num) (hf_nonneg ‖x‖)
        have h2 : ‖x‖ * h ‖x‖ ≤ (R₂ + 1) * (4 * (R₁ / 2)⁻¹ ^ 5) :=
          mul_le_mul (by linarith) (hh_le ‖x‖) (hh_nonneg ‖x‖) (by linarith)
        have h3 : (-(R₂ + 1) * (4 * (R₁ / 2)⁻¹ ^ 5)) * energyDensity u x ≤
            (4 * ρ x - ‖x‖ * h ‖x‖) * energyDensity u x :=
          mul_le_mul_of_nonneg_right (by linarith) (hed_nonneg x)
        have h4 : -((R₂ + 1) * (4 * (R₁ / 2)⁻¹ ^ 5) * 73) ≤
            (-(R₂ + 1) * (4 * (R₁ / 2)⁻¹ ^ 5)) * energyDensity u x := by
          have hnn : 0 ≤ (R₂ + 1) * (4 * (R₁ / 2)⁻¹ ^ 5) := by positivity
          nlinarith [hed_le x]
        linarith
      by_cases hx1 : x ∈ B₁
      · have hnotS2 : x ∉ S₂ := fun h => h.2 (Metric.ball_subset_ball hR₁₂ hx1)
        by_cases hxS1 : x ∈ S₁
        · dsimp only [target]
          simp only [hx1, ↓reduceIte, hxS1, hnotS2, sub_zero]
          have hle1 : 4 * (R₁⁻¹ ^ 4 - R₂⁻¹ ^ 4) * energyDensity u x ≤ 4 * R₁⁻¹ ^ 4 * 73 := by
            have h1 : R₁⁻¹ ^ 4 - R₂⁻¹ ^ 4 ≤ R₁⁻¹ ^ 4 := by
              have : 0 ≤ R₂⁻¹ ^ 4 := by positivity
              linarith
            have h2 : 4 * (R₁⁻¹ ^ 4 - R₂⁻¹ ^ 4) * energyDensity u x ≤ 4 * R₁⁻¹ ^ 4 * energyDensity u x :=
              mul_le_mul_of_nonneg_right (by linarith) (hed_nonneg x)
            have h3 : 4 * R₁⁻¹ ^ 4 * energyDensity u x ≤ 4 * R₁⁻¹ ^ 4 * 73 :=
              mul_le_mul_of_nonneg_left (hed_le x) (by positivity)
            linarith
          dsimp only [C₀]
          linarith
        · have hle_r : ‖x‖ ≤ R₁ - δ := by
            by_contra! hgt
            apply hxS1
            refine ⟨hx1, ?_⟩
            rw [Metric.mem_ball, dist_zero_right]; linarith
          dsimp only [target, G, ρ]
          simp only [hx1, ↓reduceIte, hxS1, hnotS2, sub_zero]
          rw [hh_zero_left ‖x‖ hle_r, mul_zero, sub_zero]
          exact mul_le_mul_of_nonneg_right (by linarith [hf_ge_left ‖x‖ hle_r]) (hed_nonneg x)
      · have hnotS1 : x ∉ S₁ := fun h => hx1 h.1
        by_cases hx2 : x ∈ B₂
        · have hnotS2 : x ∉ S₂ := fun h => h.2 hx2
          have hr1 : R₁ ≤ ‖x‖ := by
            rw [Metric.mem_ball, dist_zero_right] at hx1; linarith
          have hr2 : ‖x‖ ≤ R₂ := by
            rw [Metric.mem_ball, dist_zero_right] at hx2; linarith
          dsimp only [target, G, ρ]
          simp only [hx1, hx2, ↓reduceIte, hnotS1, hnotS2, sub_zero]
          rw [hh_mid ‖x‖ hr1 hr2]
          have h4f : 4 * (‖x‖⁻¹ ^ 4 - R₂⁻¹ ^ 4) ≤ 4 * f ‖x‖ := by
            linarith [hf_ge_mid ‖x‖ hr1 hr2]
          have hnx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR₁ hr1
          have hsimp : ‖x‖ * (4 * ‖x‖⁻¹ ^ 5) = 4 * ‖x‖⁻¹ ^ 4 := by
            field_simp [hnx_pos.ne']
          rw [hsimp]
          exact mul_le_mul_of_nonneg_right (by linarith) (hed_nonneg x)
        · have hxS2 : x ∈ S₂ := ⟨hx, hx2⟩
          dsimp only [target]
          simp only [hx1, hx2, ↓reduceIte, hnotS1, hxS2, sub_zero, zero_sub]
          have hC₀_ge : (R₂ + 1) * (4 * (R₁ / 2)⁻¹ ^ 5) * 73 ≤ C₀ := by
            dsimp only [C₀]
            have : 0 ≤ 4 * R₁⁻¹ ^ 4 * 73 := by positivity
            linarith
          linarith
    have hmeas_S₁ : MeasurableSet S₁ := measurableSet_ball.diff measurableSet_ball
    have hmeas_S₂ : MeasurableSet S₂ := measurableSet_ball.diff measurableSet_ball
    have hB₁_sub : B₁ ⊆ B₂d := Metric.ball_subset_ball (by linarith)
    have hB₂_sub : B₂ ⊆ B₂d := Metric.ball_subset_ball (by linarith)
    have hS₁_sub : S₁ ⊆ B₂d := Set.sdiff_subset.trans hB₁_sub
    have hS₂_sub : S₂ ⊆ B₂d := Set.sdiff_subset
    have hB₂_split : B₂ \ B₁ ⊆ B₂d := Set.sdiff_subset.trans hB₂_sub
    have hint_t1 : IntegrableOn (fun x => if x ∈ B₁ then 4 * (R₁⁻¹ ^ 4 - R₂⁻¹ ^ 4) * energyDensity u x
        else if x ∈ B₂ then -4 * R₂⁻¹ ^ 4 * energyDensity u x else 0) B₂d volume := by
      have h1 : IntegrableOn (fun x => (4 * (R₁⁻¹ ^ 4 - R₂⁻¹ ^ 4)) * energyDensity u x) B₂d volume :=
        (hint_ball (R₂ + δ)).const_mul _
      have h2 : IntegrableOn (fun x => (-4 * R₂⁻¹ ^ 4) * energyDensity u x) B₂d volume :=
        (hint_ball (R₂ + δ)).const_mul _
      have hfun : (fun x => if x ∈ B₁ then 4 * (R₁⁻¹ ^ 4 - R₂⁻¹ ^ 4) * energyDensity u x
          else if x ∈ B₂ then -4 * R₂⁻¹ ^ 4 * energyDensity u x else 0) =
          fun x => (B₁.indicator (fun y => 4 * (R₁⁻¹ ^ 4 - R₂⁻¹ ^ 4) * energyDensity u y) x) +
            ((B₂ \ B₁).indicator (fun y => -4 * R₂⁻¹ ^ 4 * energyDensity u y) x) := by
        funext x
        by_cases hx1 : x ∈ B₁
        · have hx2 : x ∉ B₂ \ B₁ := fun h => h.2 hx1
          simp [hx1, hx2]
        · by_cases hx2 : x ∈ B₂
          · have hx2' : x ∈ B₂ \ B₁ := ⟨hx2, hx1⟩
            simp [hx1, hx2, hx2']
          · have hx2' : x ∉ B₂ \ B₁ := fun h => hx2 h.1
            simp [hx1, hx2, hx2']
      rw [hfun]
      exact (h1.indicator measurableSet_ball).add (h2.indicator (measurableSet_ball.diff measurableSet_ball))
    have hint_c : IntegrableOn (fun _ : Space => C₀) B₂d volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have hint_s1 : IntegrableOn (fun x => if x ∈ S₁ then C₀ else 0) B₂d volume := by
      have heq : (fun x => if x ∈ S₁ then C₀ else 0) = S₁.indicator (fun _ => C₀) :=
        funext fun x => (Set.indicator_apply S₁ (fun _ => C₀) x).symm
      rw [heq]
      exact hint_c.indicator hmeas_S₁
    have hint_s2 : IntegrableOn (fun x => if x ∈ S₂ then C₀ else 0) B₂d volume := by
      have heq : (fun x => if x ∈ S₂ then C₀ else 0) = S₂.indicator (fun _ => C₀) :=
        funext fun x => (Set.indicator_apply S₂ (fun _ => C₀) x).symm
      rw [heq]
      exact hint_c.indicator hmeas_S₂
    have hint_t1s1 : IntegrableOn (fun x =>
        (if x ∈ B₁ then 4 * (R₁⁻¹ ^ 4 - R₂⁻¹ ^ 4) * energyDensity u x
         else if x ∈ B₂ then -4 * R₂⁻¹ ^ 4 * energyDensity u x else 0) -
        (if x ∈ S₁ then C₀ else 0)) B₂d volume := hint_t1.sub hint_s1
    have hint_target : IntegrableOn target B₂d volume := hint_t1s1.sub hint_s2
    have hmono := setIntegral_mono_on hint_target hG_int.integrableOn measurableSet_ball htarget_le_G
    have htarget_eval : ∫ x in B₂d, target x =
        4 * (R₁⁻¹ ^ 4 * (∫ x in B₁, energyDensity u x) -
             R₂⁻¹ ^ 4 * (∫ x in B₂, energyDensity u x)) -
        C₀ * volume.real S₁ - C₀ * volume.real S₂ := by
      dsimp only [target]
      rw [integral_sub hint_t1s1 hint_s2, integral_sub hint_t1 hint_s1]
      have hI1 : (∫ x in B₂d, (if x ∈ B₁ then 4 * (R₁⁻¹ ^ 4 - R₂⁻¹ ^ 4) * energyDensity u x
          else if x ∈ B₂ then -4 * R₂⁻¹ ^ 4 * energyDensity u x else 0)) =
          4 * (R₁⁻¹ ^ 4 * (∫ x in B₁, energyDensity u x) -
               R₂⁻¹ ^ 4 * (∫ x in B₂, energyDensity u x)) := by
        have hfun : (fun x => if x ∈ B₁ then 4 * (R₁⁻¹ ^ 4 - R₂⁻¹ ^ 4) * energyDensity u x
            else if x ∈ B₂ then -4 * R₂⁻¹ ^ 4 * energyDensity u x else 0) =
            fun x => (B₁.indicator (fun y => 4 * (R₁⁻¹ ^ 4 - R₂⁻¹ ^ 4) * energyDensity u y) x) +
              ((B₂ \ B₁).indicator (fun y => -4 * R₂⁻¹ ^ 4 * energyDensity u y) x) := by
          funext x
          by_cases hx1 : x ∈ B₁
          · have hx2 : x ∉ B₂ \ B₁ := fun h => h.2 hx1
            simp [hx1, hx2]
          · by_cases hx2 : x ∈ B₂
            · have hx2' : x ∈ B₂ \ B₁ := ⟨hx2, hx1⟩
              simp [hx1, hx2, hx2']
            · have hx2' : x ∉ B₂ \ B₁ := fun h => hx2 h.1
              simp [hx1, hx2, hx2']
        rw [hfun, integral_add (((hint_ball (R₂ + δ)).const_mul _).indicator measurableSet_ball)
          (((hint_ball (R₂ + δ)).const_mul _).indicator (measurableSet_ball.diff measurableSet_ball))]
        rw [setIntegral_indicator measurableSet_ball, setIntegral_indicator (measurableSet_ball.diff measurableSet_ball)]
        rw [Set.inter_eq_right.mpr hB₁_sub, Set.inter_eq_right.mpr hB₂_split]
        rw [integral_const_mul, integral_const_mul]
        have hB₂_union : B₂ = B₁ ∪ (B₂ \ B₁) := (Set.union_sdiff_cancel (Metric.ball_subset_ball hR₁₂)).symm
        have hB₂_int : (∫ x in B₂, energyDensity u x) =
            (∫ x in B₁, energyDensity u x) + (∫ x in (B₂ \ B₁), energyDensity u x) := by
          conv_lhs => rw [hB₂_union]
          exact setIntegral_union disjoint_sdiff_self_right
            (measurableSet_ball.diff measurableSet_ball) (hint_ball R₁)
            ((hint_ball R₂).mono_set Set.sdiff_subset)
        rw [hB₂_int]
        ring
      have hIS1 : (∫ x in B₂d, (if x ∈ S₁ then C₀ else 0)) = C₀ * volume.real S₁ := by
        have heq : (fun x => if x ∈ S₁ then C₀ else 0) = S₁.indicator (fun _ => C₀) :=
          funext fun x => (Set.indicator_apply S₁ (fun _ => C₀) x).symm
        rw [heq, setIntegral_indicator hmeas_S₁, Set.inter_eq_right.mpr hS₁_sub,
          setIntegral_const, smul_eq_mul, mul_comm]
      have hIS2 : (∫ x in B₂d, (if x ∈ S₂ then C₀ else 0)) = C₀ * volume.real S₂ := by
        have heq : (fun x => if x ∈ S₂ then C₀ else 0) = S₂.indicator (fun _ => C₀) :=
          funext fun x => (Set.indicator_apply S₂ (fun _ => C₀) x).symm
        rw [heq, setIntegral_indicator hmeas_S₂, Set.inter_eq_right.mpr hS₂_sub,
          setIntegral_const, smul_eq_mul, mul_comm]
      rw [hI1, hIS1, hIS2]
    have hvol_S1 : volume.real S₁ = (R₁ ^ 5 - (R₁ - δ) ^ 5) * ω5 := by
      have hsub : Metric.ball (0 : Space) (R₁ - δ) ⊆ Metric.ball (0 : Space) R₁ :=
        Metric.ball_subset_ball (by linarith)
      rw [measureReal_sdiff hsub measurableSet_ball measure_ball_lt_top.ne,
        hvol_ball R₁ hR₁.le, hvol_ball (R₁ - δ) (by linarith)]
      ring
    have hvol_S2 : volume.real S₂ = ((R₂ + δ) ^ 5 - R₂ ^ 5) * ω5 := by
      have hsub : Metric.ball (0 : Space) R₂ ⊆ Metric.ball (0 : Space) (R₂ + δ) :=
        Metric.ball_subset_ball (by linarith)
      rw [measureReal_sdiff hsub measurableSet_ball measure_ball_lt_top.ne,
        hvol_ball (R₂ + δ) (by linarith), hvol_ball R₂ hR₂.le]
      ring
    rw [htarget_eval, hvol_S1, hvol_S2] at hmono
    linarith
  have hdiff_le0 : 4 * (R₁⁻¹ ^ 4 * (∫ x in Metric.ball (0 : Space) R₁, energyDensity u x) -
      R₂⁻¹ ^ 4 * (∫ x in Metric.ball (0 : Space) R₂, energyDensity u x)) ≤ 0 := by
    have htend : Tendsto (fun δ : ℝ =>
        C₀ * (((R₁ ^ 5 - (R₁ - δ) ^ 5) * ω5) + (((R₂ + δ) ^ 5 - R₂ ^ 5) * ω5)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun δ : ℝ =>
          C₀ * (((R₁ ^ 5 - (R₁ - δ) ^ 5) * ω5) + (((R₂ + δ) ^ 5 - R₂ ^ 5) * ω5))) := by fun_prop
      have ht : Tendsto (fun δ : ℝ =>
          C₀ * (((R₁ ^ 5 - (R₁ - δ) ^ 5) * ω5) + (((R₂ + δ) ^ 5 - R₂ ^ 5) * ω5)))
          (𝓝[>] (0 : ℝ)) (𝓝 (C₀ * (((R₁ ^ 5 - (R₁ - 0) ^ 5) * ω5) + (((R₂ + 0) ^ 5 - R₂ ^ 5) * ω5)))) :=
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using ht
    refine ge_of_tendsto htend ?_
    have hmem : Set.Ioo (0 : ℝ) (min (R₁ / 2) 1) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (lt_min (by linarith) one_pos)
    filter_upwards [hmem] with δ hδ
    exact hstep δ hδ.1 (lt_of_lt_of_le hδ.2 (min_le_left _ _)) (lt_of_lt_of_le hδ.2 (min_le_right _ _))
  linarith

/- ### Section 7: Isolated remaining gaps and assembly -/

/-- Remaining gap 1 (open mathematical core in dimension 5):
For every bounded classical solution of Delta u + u - u^3 = 0 on R^5 with partial_0 u > 0,
the limit profile uPlus u (already proved above to be 12-Lipschitz, e0-invariant, bounded in (-1, 1],
a weak solution of Allen-Cahn, and stable on R^5) is constant. -/
theorem uPlus_const {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) :
    ∃ c : ℝ, ∀ x : Space, uPlus u x = c := by
  sorry

theorem sup_value {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (x : Space) :
    (⨆ t : ℝ, u (x + t • e0)) = 1 :=
  sup_value_of_uPlus_const hu hpos (uPlus_const hu hpos) x

theorem limit_atTop {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (x : Space) :
    Tendsto (fun t : ℝ => u (x + t • e0)) atTop (𝓝 1) := by
  rw [← sup_value hu hpos x]
  exact tendsto_line_atTop hu hpos x

theorem limit_atBot {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (x : Space) :
    Tendsto (fun t : ℝ => u (x + t • e0)) atBot (𝓝 (-1)) := by
  have htop := limit_atTop (reflect_solution hu) (reflect_pos hu hpos) (-x)
  have hcomp := htop.neg.comp tendsto_neg_atBot_atTop
  refine hcomp.congr fun s => ?_
  simp only [Function.comp_def, neg_neg]
  congr 1
  rw [neg_add, neg_neg, neg_smul, neg_neg]

/-- Remaining gap 2 (Savin 2009, Annals of Mathematics 169, in dimension 5):
If a bounded monotone solution of Delta u + u - u^3 = 0 on R^5 tends to +-1 as x_0 -> +-infty,
then all partial derivative quotients partial_i u / partial_0 u are constant. -/
theorem savin_five_quotients {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : Space,
      Tendsto (fun t : ℝ => u (x + t • e0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • e0)) atBot (𝓝 (-1))) :
    ∃ c : Fin 5 → ℝ, ∀ i x, fderiv ℝ u x (EuclideanSpace.single i 1) = c i * fderiv ℝ u x e0 := by
  sorry

theorem savin_five {u : Space → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : Space,
      Tendsto (fun t : ℝ => u (x + t • e0)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • e0)) atBot (𝓝 (-1))) :
    DeGiorgi.HasHyperplaneLevelSets u := by
  obtain ⟨c, hc⟩ := savin_five_quotients hu hpos hlim
  have hud : Differentiable ℝ u := hu.regular.differentiable (by norm_num)
  have hv : ∀ x, 0 < fderiv ℝ u x e0 := fun x => by
    simpa only [(hud x).lineDeriv_eq_fderiv] using hpos x
  exact hyperplanes_of_constant_quotient u hud hv c hc

end DG5Aux

theorem OMA.solution : type_of% @DeGiorgi.DeGiorgi_five := by
  intro u ⟨hu, hpos⟩
  exact DG5Aux.savin_five hu hpos fun x =>
    ⟨DG5Aux.limit_atTop hu hpos x, DG5Aux.limit_atBot hu hpos x⟩
