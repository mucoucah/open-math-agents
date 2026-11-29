import FormalConjectures.Paper.DeGiorgi

/-!
CREDIT:
Adapted with credit from upstream and own work in open-math-agents:
- Cylindrical dimension descent (projCLM, embCLM, laplacian_comp_proj, deGiorgi_of_succ) and the
  reflection Laplacian technique (laplacian_comp_neg) are adapted from Lettucrisp,
  proofs/DeGiorgi.DeGiorgi_ge_nine.R1.H2.lean
  (https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/DeGiorgi.DeGiorgi_ge_nine.R1.H2.lean).
- The split into Savin's theorem and the asymptotic limit follows ZenimXD,
  reductions/DeGiorgi.DeGiorgi_eight.R1.lean (PR #1464,
  https://github.com/lefttosolve2/open-math-agents/pull/1464).
- Strict monotonicity along the first coordinate (strictMono_line) is adapted from Robert Beathard,
  reductions/DeGiorgi.DeGiorgi_ge_nine.R1.H1.R1.lean
  (https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/DeGiorgi.DeGiorgi_ge_nine.R1.H1.R1.lean).
- Constant derivative quotients imply hyperplane level sets (hyperplanes_of_constant_quotient) is
  adapted to arbitrary dimension from Elnasri, reductions/DeGiorgi.DeGiorgi_three.R1.lean (PR #5218,
  https://github.com/lefttosolve2/open-math-agents/pull/5218) and dk8827,
  reductions/DeGiorgi.DeGiorgi_two.R1.lean (PR #1171,
  https://github.com/lefttosolve2/open-math-agents/pull/1171).
- Second directional derivatives and the n-dimensional uniform gradient bound
  (gradient_bound_of_isBoundedSolution) are generalized from dimension 2 in dk8827,
  proofs/DeGiorgi.DeGiorgi_two.R1.H1.lean (PR #1423,
  https://github.com/lefttosolve2/open-math-agents/pull/1423).
- Weak linearized equation (weak_partial) and Ghoussoub-Gui quotient equation (weak_quotient)
  are generalized to arbitrary dimension from dk8827, proofs/DeGiorgi.DeGiorgi_two.R1.H2.lean
  (PR #1380) and ivillar, proofs/DeGiorgi.DeGiorgi_three.R1.H2.lean (PR #5926,
  https://github.com/lefttosolve2/open-math-agents/pull/5926).
- Smooth radial cutoff bounds (cutoff_smooth, cutoff_gradient_norm) are generalized to arbitrary
  dimension from dk8827, proofs/DeGiorgi.DeGiorgi_two.R1.H3.lean (PR #1322) and ivillar,
  proofs/DeGiorgi.DeGiorgi_three.R1.H3.lean (PR #5963,
  https://github.com/lefttosolve2/open-math-agents/pull/5963).
- The positive ground-state stability identity (stability_identity_of_pos_deriv,
  stable_of_pos_deriv) is adapted from OpenAI, openai/math commit 3344da5
  (https://github.com/openai/math, lean/OAI/Analysis/AllenCahn/GroundState.lean, Apache-2.0),
  here proved directly for C^2 solutions via weak_partial without requiring C^infty regularity.
-/

-- Problem: De Giorgi's conjecture — DeGiorgi le eight
-- Upstream: formal-conjectures FormalConjectures/Paper/DeGiorgi.lean:94 (declaration DeGiorgi.DeGiorgi_le_eight)
-- PARTIAL PROOF. Remaining sorries (2):
--   1. DGLe8Aux.sup_ge_one: the open mathematical core in dimension 8 (one-sided lower bound
--      1 <= iSup_t u (x + t * e0); the upper bound <= 1 is proved by the global maximum principle
--      and the -1 limit at -infinity follows by reflection).
--   2. DGLe8Aux.savin_eight_quotients: Savin's theorem (Annals of Math. 169, 2009) in dimension 8
--      in the classical one-dimensional symmetry form.
-- Everything else is proved without sorry:
--   * Omori-Yau maximum principle and global bounds |u| <= 1, -1 < u < 1 in arbitrary dimension n
--   * Sign-crossing bounds (u cannot be uniformly below any negative constant or above any positive constant)
--   * Uniform n-dimensional gradient bound ||fderiv u x|| <= 2 * (n + 3)
--   * Monotonicity along e0, existence of +/-infinity limits, reflection symmetry
--   * Weak linearized equation, Ghoussoub-Gui quotient equation, and ground-state stability identity in R^n
--   * Weak Allen-Cahn PDE and linear stability of upperLimit u and lowerLimit u via dominated convergence
--   * Instability of small values: for every c < 1/3, exists x with c < (upperLimit u x)^2 (and lowerLimit u)
--   * Constant derivative quotients imply hyperplane level sets in arbitrary dimension n
--   * Cylindrical dimension descent reducing DeGiorgi_le_eight to DeGiorgi_conclusion 8.

namespace DGLe8Aux

open ContDiff Set InnerProductSpace EuclideanGeometry Metric Filter Topology
open scoped Laplacian

/- ### Section 1: Second directional derivatives and Omori-Yau maximum principle -/

section MaxPrinciple

variable {n : ℕ}

private noncomputable def second (u : ℝ^n → ℝ) (x d : ℝ^n) : ℝ :=
  (fderiv ℝ (fderiv ℝ u) x d) d

private lemma line_deriv {u : ℝ^n → ℝ} (hu : ContDiff ℝ 2 u) (x d : ℝ^n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u (x + s • d)) (fderiv ℝ u (x + t • d) d) t :=
  (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
    (by simpa using (((hasDerivAt_id t).smul_const d).const_add x))

private lemma line_second {u : ℝ^n → ℝ} (hu : ContDiff ℝ 2 u) (x d : ℝ^n) :
    HasDerivAt (fun t : ℝ => fderiv ℝ u (x + t • d) d) (second u x d) 0 := by
  have hF : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hl : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x)
  have h := (hF.differentiable one_ne_zero (x + (0 : ℝ) • d)).hasFDerivAt.comp_hasDerivAt 0 hl
  have he := h.clm_apply (hasDerivAt_const (0 : ℝ) d)
  simpa [second] using he

private lemma second_neg_dir (u : ℝ^n → ℝ) (x d : ℝ^n) :
    second u x (-d) = second u x d := by
  simp [second]

private lemma sum_second {u : ℝ^n → ℝ} (b : OrthonormalBasis (Fin n) ℝ (ℝ^n)) (x : ℝ^n) :
    (Δ u) x = ∑ i : Fin n, second u x (b i) := by
  simp [laplacian_eq_iteratedFDeriv_orthonormalBasis u b, iteratedFDeriv_two_apply, second]

private lemma quadratic_deriv (a b c t : ℝ) :
    HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) (b + 2 * c * t) t := by
  have h := (((hasDerivAt_id t).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 t).const_mul c)
  change HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) _ t at h
  simpa [mul_comm c, mul_assoc, mul_left_comm] using h

private lemma affine_deriv (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => a + b * s) b t := by
  simpa using (((hasDerivAt_id t).const_mul b).const_add a)

private lemma local_max_second_nonpos {f g : ℝ → ℝ} {s : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g s 0)
    (hm : IsLocalMax f 0) : s ≤ 0 := by
  by_contra! hs
  have hg0 : g 0 = 0 := (hf 0).deriv.symm.trans hm.deriv_eq_zero
  have hslope : Tendsto (fun t : ℝ => (t - 0)⁻¹ • (g t - g 0)) (𝓝[≠] (0 : ℝ)) (𝓝 s) :=
    hasDerivAt_iff_tendsto_slope.mp hg
  have hpos_ev : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), 0 < (t - 0)⁻¹ • (g t - g 0) :=
    hslope.eventually (lt_mem_nhds hs)
  have hcomb : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), 0 < (t - 0)⁻¹ • (g t - g 0) ∧ f t ≤ f 0 :=
    hpos_ev.and (hm.filter_mono nhdsWithin_le_nhds)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
  obtain ⟨δ, hδpos, hδ⟩ := hcomb
  have hhalf_pos : 0 < δ / 2 := half_pos hδpos
  have hcont : ContinuousOn f (Icc 0 (δ / 2)) :=
    fun t _ => (hf t).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Ioo 0 (δ / 2)) :=
    fun t _ => (hf t).differentiableAt.differentiableWithinAt
  obtain ⟨c, ⟨hc0, hc1⟩, hcmvt⟩ := exists_deriv_eq_slope f hhalf_pos hcont hdiff
  have hc_dist : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc0]
    linarith
  have hc_ne : c ≠ 0 := hc0.ne'
  have hgc_slope : 0 < (c - 0)⁻¹ • (g c - g 0) := (hδ hc_dist hc_ne).1
  rw [sub_zero, hg0, sub_zero, smul_eq_mul] at hgc_slope
  have hgc_pos : 0 < g c := by
    have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc0
    nlinarith
  have hhalf_dist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hhalf_pos]
    linarith
  have hle : f (δ / 2) ≤ f 0 := (hδ hhalf_dist hhalf_pos.ne').2
  have hslope_nonpos : (f (δ / 2) - f 0) / (δ / 2 - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith)
  rw [(hf c).deriv] at hcmvt
  linarith

/-- Omori-Yau style maximum principle on `ℝ^n`: for any `C^2` function bounded above,
any basepoint `x₀`, and any `ε > 0`, there is a point `x` where `u x` is almost as large as
`u x₀` and `Δ u x ≤ 2 n ε`. -/
lemma exists_near_max_laplacian_le {u : ℝ^n → ℝ} (hu : ContDiff ℝ 2 u)
    {C : ℝ} (hC : ∀ x, u x ≤ C) (x₀ : ℝ^n) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ^n, u x₀ - ε * ‖x₀‖ ^ 2 ≤ u x ∧ (Δ u) x ≤ 2 * (n : ℝ) * ε := by
  let v : ℝ^n → ℝ := fun x => u x - ε * ‖x‖ ^ 2
  have hv_cont : Continuous v := by
    dsimp [v]
    exact hu.continuous.sub (continuous_const.mul (continuous_norm.pow 2))
  let R : ℝ := max ‖x₀‖ (Real.sqrt (max 0 ((C - v x₀) / ε))) + 1
  have hR_ge_x₀ : ‖x₀‖ ≤ R := by
    dsimp [R]
    linarith [le_max_left ‖x₀‖ (Real.sqrt (max 0 ((C - v x₀) / ε)))]
  have hR_ge_sqrt : Real.sqrt (max 0 ((C - v x₀) / ε)) ≤ R := by
    dsimp [R]
    linarith [le_max_right ‖x₀‖ (Real.sqrt (max 0 ((C - v x₀) / ε)))]
  have hx₀_mem : x₀ ∈ closedBall (0 : ℝ^n) R := by
    rw [mem_closedBall, dist_zero_right]
    exact hR_ge_x₀
  obtain ⟨x, hx_mem, hx_max⟩ := (isCompact_closedBall (0 : ℝ^n) R).exists_isMaxOn
    ⟨x₀, hx₀_mem⟩ hv_cont.continuousOn
  have hglobal : ∀ y : ℝ^n, v y ≤ v x := by
    intro y
    by_cases hy : y ∈ closedBall (0 : ℝ^n) R
    · exact isMaxOn_iff.mp hx_max y hy
    · have hnorm_gt : R < ‖y‖ := by
        rw [mem_closedBall, dist_zero_right, not_le] at hy
        exact hy
      have hsqrt_le_y : Real.sqrt (max 0 ((C - v x₀) / ε)) ≤ ‖y‖ :=
        hR_ge_sqrt.trans hnorm_gt.le
      have hsq : max 0 ((C - v x₀) / ε) ≤ ‖y‖ ^ 2 := by
        have hnn : 0 ≤ Real.sqrt (max 0 ((C - v x₀) / ε)) := Real.sqrt_nonneg _
        have h1 : (Real.sqrt (max 0 ((C - v x₀) / ε))) ^ 2 ≤ ‖y‖ ^ 2 :=
          sq_le_sq' (by linarith) hsqrt_le_y
        rwa [Real.sq_sqrt (le_max_left _ _)] at h1
      have hdiv : (C - v x₀) / ε ≤ ‖y‖ ^ 2 := (le_max_right _ _).trans hsq
      have hmul : C - v x₀ ≤ ε * ‖y‖ ^ 2 := by
        have h1 := (div_le_iff₀ hε).mp hdiv
        linarith
      have hvy : v y ≤ v x₀ := by
        dsimp [v]
        linarith [hC y]
      exact hvy.trans (isMaxOn_iff.mp hx_max x₀ hx₀_mem)
  refine ⟨x, ?_, ?_⟩
  · have hvx₀ : v x₀ ≤ v x := hglobal x₀
    dsimp [v] at hvx₀
    have hnn : 0 ≤ ε * ‖x‖ ^ 2 := by positivity
    linarith
  · let b := EuclideanSpace.basisFun (Fin n) ℝ
    rw [sum_second b x]
    have hterm : ∀ i : Fin n, second u x (b i) ≤ 2 * ε := by
      intro i
      let e := b i
      have he : ‖e‖ = 1 := b.orthonormal.norm_eq_one i
      let a := ε * ‖x‖ ^ 2
      let b1 := 2 * ε * inner ℝ x e
      let F (t : ℝ) := u (x + t • e) - (a + b1 * t + ε * t ^ 2)
      let D (t : ℝ) := fderiv ℝ u (x + t • e) e - (b1 + 2 * ε * t)
      have hF_eq : ∀ t : ℝ, F t = v (x + t • e) := by
        intro t
        dsimp [F, v, a, b1]
        rw [norm_add_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
          real_inner_smul_right]
        ring
      have hmF : IsLocalMax F 0 := by
        refine Filter.Eventually.of_forall fun t => ?_
        rw [hF_eq t, hF_eq 0, zero_smul, add_zero]
        exact hglobal (x + t • e)
      have hF : ∀ t, HasDerivAt F (D t) t := fun t =>
        (line_deriv hu x e t).sub (quadratic_deriv a b1 ε t)
      have hD : HasDerivAt D (second u x e - 2 * ε) 0 :=
        (line_second hu x e).sub (affine_deriv b1 (2 * ε) 0)
      have hle := local_max_second_nonpos hF hD hmF
      linarith
    calc
      ∑ i : Fin n, second u x (b i) ≤ ∑ _i : Fin n, (2 * ε) :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = 2 * (n : ℝ) * ε := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Upper bound `u x ≤ 1` for every bounded classical solution of `Δ u + u - u^3 = 0`. -/
lemma le_one_of_isBoundedSolution [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (x₀ : ℝ^n) : u x₀ ≤ 1 := by
  by_contra! hgt
  obtain ⟨C, hC⟩ := hu.bounded
  let δ := u x₀ - 1
  have hδ : 0 < δ := sub_pos.mpr hgt
  let s := 1 + δ / 2
  have hs1 : 1 < s := by dsimp [s]; linarith
  have hs_gap : 0 < s ^ 3 - s := by
    have hfac : s ^ 3 - s = s * (s - 1) * (s + 1) := by ring
    rw [hfac]
    have h1 : 0 < s := by linarith
    have h2 : 0 < s - 1 := by linarith
    have h3 : 0 < s + 1 := by linarith
    positivity
  let E := ‖x₀‖ ^ 2 + 1
  have hE : 0 < E := by dsimp [E]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let ε := min (δ / (2 * E)) ((s ^ 3 - s) / (4 * (n : ℝ)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨x, hx_val, hx_lap⟩ := exists_near_max_laplacian_le hu.regular
    (fun y => (le_abs_self (u y)).trans (hC y)) x₀ hε
  have hε_x₀ : ε * ‖x₀‖ ^ 2 ≤ δ / 2 := by
    calc
      ε * ‖x₀‖ ^ 2 ≤ ε * E := by
        apply mul_le_mul_of_nonneg_left _ hε.le
        dsimp [E]; linarith
      _ ≤ (δ / (2 * E)) * E := mul_le_mul_of_nonneg_right (min_le_left _ _) hE.le
      _ = δ / 2 := by field_simp
  have hux_ge : s ≤ u x := by
    dsimp [s, δ] at *
    linarith
  have hcub_mono : s ^ 3 - s ≤ (u x) ^ 3 - u x := by
    have hfac : (u x) ^ 3 - u x - (s ^ 3 - s) = (u x - s) * ((u x) ^ 2 + u x * s + s ^ 2 - 1) := by
      ring
    have h1 : 0 ≤ u x - s := sub_nonneg.mpr hux_ge
    have h2 : 0 ≤ (u x) ^ 2 + u x * s + s ^ 2 - 1 := by nlinarith
    linarith [mul_nonneg h1 h2]
  have hlap_lt : 2 * (n : ℝ) * ε < s ^ 3 - s := by
    have h1 : ε ≤ (s ^ 3 - s) / (4 * (n : ℝ)) := min_le_right _ _
    have h2 : 2 * (n : ℝ) * ε ≤ (s ^ 3 - s) / 2 := by
      calc
        2 * (n : ℝ) * ε ≤ 2 * (n : ℝ) * ((s ^ 3 - s) / (4 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (s ^ 3 - s) / 2 := by field_simp; ring
    linarith
  have hpde : (u x) ^ 3 - u x = (Δ u) x := by linarith [hu.solution x]
  linarith

/-- Negating a bounded solution yields another bounded solution. -/
lemma neg_isBoundedSolution [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u) :
    DeGiorgi.IsBoundedSolution (-u) := by
  refine ⟨hu.regular.neg, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hu.bounded
    exact ⟨C, fun x => by simpa using hC x⟩
  · intro x
    rw [laplacian_neg]
    simp only [Pi.neg_apply]
    linear_combination (-1 : ℝ) * hu.solution x

/-- Global maximum principle: every bounded classical solution of `Δ u + u - u^3 = 0` on `ℝ^n`
satisfies `|u x| ≤ 1` everywhere. -/
lemma abs_le_one_of_isBoundedSolution [NeZero n] {u : ℝ^n → ℝ}
    (hu : DeGiorgi.IsBoundedSolution u) (x : ℝ^n) : |u x| ≤ 1 := by
  rw [abs_le]
  refine ⟨?_, le_one_of_isBoundedSolution hu x⟩
  have h := le_one_of_isBoundedSolution (neg_isBoundedSolution hu) x
  simp only [Pi.neg_apply] at h
  linarith

/-- Strict monotonicity of `u` along every line in the first coordinate direction. -/
lemma strictMono_line [NeZero n]
    {u : ℝ^n → ℝ} (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : ℝ^n) :
    StrictMono (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ))) := by
  let e₀ : ℝ^n := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  refine strictMono_of_deriv_pos fun t => ?_
  have hpos : 0 < lineDeriv ℝ u (x + t • e₀) e₀ := hu_pos (x + t • e₀)
  have hshift :
      deriv (fun s : ℝ => u (x + s • e₀)) (t + 0) =
      deriv (fun s : ℝ => u (x + (t + s) • e₀)) 0 :=
    (deriv_comp_const_add (f := fun s : ℝ => u (x + s • e₀)) t 0).symm
  rw [add_zero] at hshift
  have hfun :
      (fun s : ℝ => u (x + (t + s) • e₀)) =
      (fun s : ℝ => u ((x + t • e₀) + s • e₀)) := by
    funext s
    rw [add_smul, add_assoc]
  rw [hshift, hfun]
  exact hpos

/-- Strict bounds `-1 < u x < 1` for every bounded solution with positive first derivative. -/
lemma abs_lt_one_of_pos_deriv [NeZero n] {u : ℝ^n → ℝ}
    (hu : DeGiorgi.IsBoundedSolution u) (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : ℝ^n) :
    -1 < u x ∧ u x < 1 := by
  have hmono := strictMono_line hu_pos x
  have hlt1 : u (x + (0 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) <
      u (x + (1 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) := hmono (by norm_num)
  have hlt2 : u (x + (-1 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) <
      u (x + (0 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) := hmono (by norm_num)
  simp only [zero_smul, add_zero] at hlt1 hlt2
  have hb1 := (abs_le.mp (abs_le_one_of_isBoundedSolution hu
    (x + (1 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)))).2
  have hb2 := (abs_le.mp (abs_le_one_of_isBoundedSolution hu
    (x + (-1 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)))).1
  exact ⟨by linarith, by linarith⟩

/-- A bounded monotone solution cannot stay uniformly below any strictly negative threshold. -/
lemma exists_gt_of_neg_threshold [NeZero n] {u : ℝ^n → ℝ}
    (hu : DeGiorgi.IsBoundedSolution u) (hu_pos : DeGiorgi.HasPositiveDeriv u)
    {M : ℝ} (hM : M < 0) : ∃ x : ℝ^n, M < u x := by
  by_contra! hle
  have h0 : -1 < u 0 := (abs_lt_one_of_pos_deriv hu hu_pos 0).1
  let a := (u 0 - 1) / 2
  have ha_gt : -1 < a := by dsimp [a]; linarith
  have ha_lt : a < u 0 := by dsimp [a]; linarith
  have ha_neg : a < 0 := lt_of_lt_of_le ha_lt ((hle 0).trans hM.le)
  have h1a : 0 < 1 - a ^ 2 := by nlinarith
  have hgap : 0 < (-M) * (1 - a ^ 2) := mul_pos (by linarith) h1a
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let ε := ((-M) * (1 - a ^ 2)) / (4 * (n : ℝ))
  have hε : 0 < ε := by positivity
  obtain ⟨x, hx_val, hx_lap⟩ := exists_near_max_laplacian_le hu.regular hle 0 hε
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero] at hx_val
  have hux_ge : a < u x := ha_lt.trans_le hx_val
  have hux_le : u x ≤ M := hle x
  have hux_sq : (u x) ^ 2 ≤ a ^ 2 := by nlinarith
  have hcub_ge : (-M) * (1 - a ^ 2) ≤ (u x) ^ 3 - u x := by
    have h1 : 1 - a ^ 2 ≤ 1 - (u x) ^ 2 := by linarith
    have h2 : -M ≤ -(u x) := by linarith
    have h3 : 0 ≤ 1 - a ^ 2 := by nlinarith
    have h4 : (-M) * (1 - a ^ 2) ≤ (-(u x)) * (1 - (u x) ^ 2) :=
      mul_le_mul h2 h1 h3 (by linarith)
    linarith
  have hlap_lt : 2 * (n : ℝ) * ε < (-M) * (1 - a ^ 2) := by
    have h1 : 2 * (n : ℝ) * ε = ((-M) * (1 - a ^ 2)) / 2 := by
      dsimp [ε]; field_simp; ring
    linarith
  have hpde : (u x) ^ 3 - u x = (Δ u) x := by linarith [hu.solution x]
  linarith

/-- The values of a bounded solution along a line are bounded above. -/
lemma bddAbove_line [NeZero n]
    {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u) (x : ℝ^n) :
    BddAbove (Set.range (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ)))) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact le_one_of_isBoundedSolution hu _

/-- The values of a bounded solution along a line are bounded below. -/
lemma bddBelow_line [NeZero n]
    {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u) (x : ℝ^n) :
    BddBelow (Set.range (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ)))) := by
  refine ⟨-1, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (abs_le.mp (abs_le_one_of_isBoundedSolution hu _)).1

/-- The supremum along every first-coordinate line is at most `1`. -/
lemma ciSup_line_le_one [NeZero n]
    {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u) (x : ℝ^n) :
    (⨆ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ))) ≤ 1 :=
  ciSup_le fun _ => le_one_of_isBoundedSolution hu _

/-- The infimum along every first-coordinate line is at least `-1`. -/
lemma neg_one_le_ciInf_line [NeZero n]
    {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u) (x : ℝ^n) :
    -1 ≤ (⨅ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ))) :=
  le_ciInf fun _ => (abs_le.mp (abs_le_one_of_isBoundedSolution hu _)).1

/-- The limit at plus infinity along the first coordinate exists and is the supremum over the line. -/
lemma tendsto_line_atTop [NeZero n]
    {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : ℝ^n) :
    Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ))) atTop
      (𝓝 (⨆ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ)))) :=
  tendsto_atTop_ciSup (strictMono_line hu_pos x).monotone (bddAbove_line hu x)

/-- The limit at minus infinity along the first coordinate exists and is the infimum over the line. -/
lemma tendsto_line_atBot [NeZero n]
    {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : ℝ^n) :
    Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ))) atBot
      (𝓝 (⨅ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ)))) :=
  tendsto_atBot_ciInf (strictMono_line hu_pos x).monotone (bddBelow_line hu x)

end MaxPrinciple

/- ### Section 2: Uniform gradient bound in arbitrary dimension (generalized from dk8827) -/

section GradientBound

variable {n : ℕ}

private lemma basis_with_first [NeZero n] (d : ℝ^n) (hd : ‖d‖ = 1) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (ℝ^n), b 0 = d := by
  let v : Fin n → ℝ^n := fun _ => d
  let s : Set (Fin n) := {0}
  have hs : Orthonormal ℝ (s.domRestrict v) := by
    let : Subsingleton s := ⟨fun i j => Subtype.ext
      (Set.subsingleton_singleton (a := (0 : Fin n)) i.property j.property)⟩
    rw [orthonormal_subsingleton_iff]
    exact fun _ => hd
  obtain ⟨b, hb⟩ := hs.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 (by simp [s])⟩

private noncomputable def modulus (L r : ℝ) : ℝ := L * (2 * r - r ^ 2)

private noncomputable def gap (u : ℝ^n → ℝ) (L ε : ℝ) (p : ℝ^n × ℝ^n) : ℝ :=
  u p.2 - u p.1 - modulus L ‖p.2 - p.1‖ - ε * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)

private lemma gap_continuous {u : ℝ^n → ℝ} (hu : Continuous u) (L ε : ℝ) :
    Continuous (gap u L ε) := by
  unfold gap modulus
  fun_prop

private lemma line_inequality {u : ℝ^n → ℝ} (hu : ContDiff ℝ 2 u)
    (L ε : ℝ) (x y d e : ℝ^n) (hd : ‖d‖ = 1) (he : ‖e‖ = 1) (k : ℝ)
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
    ((line_second hu y e).sub (line_second hu x d)).sub (affine_deriv b (2 * c) 0)
  have hn := local_max_second_nonpos hF hD hmF
  dsimp [c] at hn
  linarith

private lemma gap_nonpos [NeZero n] {u : ℝ^n → ℝ} (hu : ContDiff ℝ 2 u)
    (hBound : ∀ x, |u x| ≤ 1) (hLap : ∀ x, |(Δ u) x| ≤ 2)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (p : ℝ^n × ℝ^n) (hp : ‖p.2 - p.1‖ ≤ 1) :
    gap u ((n : ℝ) + 3) ε p ≤ 0 := by
  let L : ℝ := (n : ℝ) + 3
  have hL : 0 < L := by dsimp [L]; positivity
  by_contra! hpos
  let S : Set (ℝ^n × ℝ^n) := {q | ‖q.2 - q.1‖ ≤ 1 ∧ 0 ≤ gap u L ε q}
  have hmem : p ∈ S := ⟨hp, hpos.le⟩
  have hdiff (x y : ℝ^n) : u y - u x ≤ 2 := by
    linarith [(abs_le.mp (hBound x)).1, (abs_le.mp (hBound y)).2]
  have hSclosed : IsClosed S :=
    (isClosed_le (continuous_snd.sub continuous_fst).norm continuous_const).inter
      (isClosed_le continuous_const (gap_continuous hu.continuous L ε))
  let R := Real.sqrt (2 / ε)
  have hS : IsCompact S := by
    have hballs : IsCompact (closedBall (0 : ℝ^n) R ×ˢ closedBall (0 : ℝ^n) R) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    apply hballs.of_isClosed_subset hSclosed
    intro q hq
    rcases hq with ⟨hqd, hqg⟩
    have hr : 0 ≤ ‖q.2 - q.1‖ := norm_nonneg _
    have hmod : 0 ≤ modulus L ‖q.2 - q.1‖ :=
      mul_nonneg hL.le (by nlinarith)
    have hsum : ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ 2 / ε := by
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
    have hL2 : 2 ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [hdiff x y]
  have hlocal (d e : ℝ^n) :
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
  let v : ℝ^n := r⁻¹ • (y - x)
  have hnv : ‖v‖ = 1 := by
    rw [show v = r⁻¹ • (y - x) by rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr0)]
    exact inv_mul_cancel₀ hr0.ne'
  have hvec : y - x = r • v := by
    simp [v, smul_smul, mul_inv_cancel₀ hr0.ne']
  obtain ⟨b, hb⟩ := basis_with_first v hnv
  have hrad : ∀ᶠ t : ℝ in 𝓝 0, ‖(y + t • v) - (x + t • (-v))‖ = r + 2 * t := by
    have hC : ContinuousAt (fun t : ℝ => r + 2 * t) 0 := by fun_prop
    have hpos0 : 0 < r + 2 * (0 : ℝ) := by simpa using hr0
    filter_upwards [hC (lt_mem_nhds hpos0)] with t ht
    have he : (y + t • v) - (x + t • (-v)) = (y - x) + (2 * t) • v := by module
    rw [he, hvec, ← add_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hnv, mul_one]
  have hL0 := line_inequality hu L ε x y (-v) v (by simpa using hnv) hnv 2 hrad (hlocal (-v) v)
  rw [second_neg_dir, ← hb] at hL0
  have hLi : ∀ i : Fin n, i ≠ 0 → second u y (b i) - second u x (b i) ≤ 4 * ε := by
    intro i _
    have hni : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
    have hpar : ∀ᶠ t : ℝ in 𝓝 0, ‖(y + t • b i) - (x + t • b i)‖ = ‖y - x‖ + 0 * t :=
      Eventually.of_forall fun t => by simp [add_sub_add_right_eq_sub]
    have h := line_inequality hu L ε x y (b i) (b i) hni hni 0 hpar (hlocal (b i) (b i))
    linarith
  have htrace : (Δ u) y - (Δ u) x = ∑ i : Fin n, (second u y (b i) - second u x (b i)) := by
    rw [sum_second b y, sum_second b x, Finset.sum_sub_distrib]
  have hsum_le : (Δ u) y - (Δ u) x ≤ 4 * (n : ℝ) * ε - 8 * L := by
    rw [htrace, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
    have herase : ∑ i ∈ Finset.univ.erase (0 : Fin n),
        (second u y (b i) - second u x (b i)) ≤
        ∑ _i ∈ Finset.univ.erase (0 : Fin n), (4 * ε) :=
      Finset.sum_le_sum fun i hi => hLi i (Finset.ne_of_mem_erase hi)
    have hcard : ((Finset.univ.erase (0 : Fin n)).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n)), Finset.card_univ, Fintype.card_fin]
      have hn1 : 1 ≤ n := NeZero.one_le
      rw [Nat.cast_sub hn1, Nat.cast_one]
    have herase_val : ∑ _i ∈ Finset.univ.erase (0 : Fin n), (4 * ε) = ((n : ℝ) - 1) * (4 * ε) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    linarith
  have htraceLower : -4 ≤ (Δ u) y - (Δ u) x := by
    linarith [(abs_le.mp (hLap y)).1, (abs_le.mp (hLap x)).2]
  have h4n : 4 * (n : ℝ) * ε ≤ 4 * (n : ℝ) := by
    have hn_nn : (0 : ℝ) ≤ 4 * (n : ℝ) := by positivity
    nlinarith
  dsimp [L] at hsum_le
  linarith

/-- Uniform gradient bound: every bounded classical solution of `Δ u + u - u^3 = 0` on `ℝ^n`
satisfies `‖fderiv ℝ u x‖ ≤ 2 * (n + 3)`. -/
lemma gradient_bound_of_isBoundedSolution [NeZero n] {u : ℝ^n → ℝ}
    (hu : DeGiorgi.IsBoundedSolution u) (x : ℝ^n) :
    ‖fderiv ℝ u x‖ ≤ 2 * ((n : ℝ) + 3) := by
  have hBound : ∀ y, |u y| ≤ 1 := abs_le_one_of_isBoundedSolution hu
  have hLap : ∀ y, |(Δ u) y| ≤ 2 := by
    intro y
    have hPDE : (Δ u) y = (u y) ^ 3 - u y := by linarith [hu.solution y]
    rw [hPDE]
    calc
      |(u y) ^ 3 - u y| ≤ |(u y) ^ 3| + |u y| := abs_sub _ _
      _ ≤ 1 ^ 3 + 1 := by
        rw [abs_pow]
        exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) (hBound y) 3) (hBound y)
      _ = 2 := by norm_num
  let L : ℝ := (n : ℝ) + 3
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hmod : ∀ a b : ℝ^n, ‖b - a‖ ≤ 1 → u b - u a ≤ 2 * L * ‖b - a‖ := by
    intro a b hab
    suffices h : u b - u a ≤ modulus L ‖b - a‖ by
      have hs : 0 ≤ L * ‖b - a‖ ^ 2 := by positivity
      unfold modulus at h
      linarith
    by_contra! hh
    let δ := u b - u a - modulus L ‖b - a‖
    let E := ‖a‖ ^ 2 + ‖b‖ ^ 2
    have hδ : 0 < δ := sub_pos.mpr hh
    have hE : 0 ≤ E := by dsimp [E]; positivity
    let ε := min 1 (δ / (E + 1) / 2)
    have hε : 0 < ε := lt_min (by norm_num) (by positivity)
    have hεE : ε * E ≤ δ / 2 := by
      calc
        ε * E ≤ ε * (E + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
        _ ≤ (δ / (E + 1) / 2) * (E + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = δ / 2 := by field_simp
    have h := gap_nonpos hu.regular hBound hLap hε (min_le_left _ _) (a, b) hab
    change δ - ε * E ≤ 0 at h
    linarith
  have hD : 0 ≤ 2 * L := by positivity
  apply norm_fderiv_le_of_lip' ℝ hD
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with y hy
  have hyx : ‖y - x‖ ≤ 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact hy.le
  have hxy : ‖x - y‖ ≤ 1 := by rwa [norm_sub_rev]
  have hp := hmod x y hyx
  have hn := hmod y x hxy
  rw [norm_sub_rev x y] at hn
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, hp⟩

/-- Every bounded classical solution of `Δ u + u - u^3 = 0` on `ℝ^n` is globally Lipschitz
with constant `2 * (n + 3)`. -/
lemma abs_sub_le_of_isBoundedSolution [NeZero n] {u : ℝ^n → ℝ}
    (hu : DeGiorgi.IsBoundedSolution u) (x y : ℝ^n) :
    |u y - u x| ≤ 2 * ((n : ℝ) + 3) * ‖y - x‖ := by
  let f : ℝ → ℝ := fun t => u (x + t • (y - x))
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (fderiv ℝ u (x + t • (y - x)) (y - x)) t :=
    fun t => line_deriv hu.regular x (y - x) t
  have hcont : ContinuousOn f (Icc 0 1) :=
    fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Ioo 0 1) :=
    fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
  obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f (by norm_num : (0 : ℝ) < 1) hcont hdiff
  have hf1 : f 1 = u y := by simp [f]
  have hf0 : f 0 = u x := by simp [f]
  rw [(hf_deriv c).deriv, hf1, hf0, sub_zero, div_one] at hc
  calc
    |u y - u x| = ‖fderiv ℝ u (x + c • (y - x)) (y - x)‖ := by rw [← hc, Real.norm_eq_abs]
    _ ≤ ‖fderiv ℝ u (x + c • (y - x))‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 2 * ((n : ℝ) + 3) * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right (gradient_bound_of_isBoundedSolution hu _) (norm_nonneg _)

/-- Asymptotic limit `u⁺(x) = lim_{t → +∞} u(x + t e₀)` along the first coordinate. -/
noncomputable def upperLimit [NeZero n] (u : ℝ^n → ℝ) (x : ℝ^n) : ℝ :=
  ⨆ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ))

/-- Asymptotic limit `u⁻(x) = lim_{t → -∞} u(x + t e₀)` along the first coordinate. -/
noncomputable def lowerLimit [NeZero n] (u : ℝ^n → ℝ) (x : ℝ^n) : ℝ :=
  ⨅ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin n) (1 : ℝ))

/-- `upperLimit u` is invariant under translation along the first coordinate. -/
lemma upperLimit_add_smul [NeZero n] (u : ℝ^n → ℝ) (x : ℝ^n) (s : ℝ) :
    upperLimit u (x + s • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) = upperLimit u x := by
  unfold upperLimit
  have hfun : (fun t : ℝ => u (x + s • EuclideanSpace.single (0 : Fin n) (1 : ℝ) +
      t • EuclideanSpace.single (0 : Fin n) (1 : ℝ))) =
      (fun t : ℝ => u (x + (s + t) • EuclideanSpace.single (0 : Fin n) (1 : ℝ))) := by
    funext t
    rw [add_smul, add_assoc]
  rw [hfun]
  exact Equiv.iSup_comp
    (g := fun r : ℝ => u (x + r • EuclideanSpace.single (0 : Fin n) (1 : ℝ))) (Equiv.addLeft s)

/-- `lowerLimit u` is invariant under translation along the first coordinate. -/
lemma lowerLimit_add_smul [NeZero n] (u : ℝ^n → ℝ) (x : ℝ^n) (s : ℝ) :
    lowerLimit u (x + s • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) = lowerLimit u x := by
  unfold lowerLimit
  have hfun : (fun t : ℝ => u (x + s • EuclideanSpace.single (0 : Fin n) (1 : ℝ) +
      t • EuclideanSpace.single (0 : Fin n) (1 : ℝ))) =
      (fun t : ℝ => u (x + (s + t) • EuclideanSpace.single (0 : Fin n) (1 : ℝ))) := by
    funext t
    rw [add_smul, add_assoc]
  rw [hfun]
  exact Equiv.iInf_comp
    (g := fun r : ℝ => u (x + r • EuclideanSpace.single (0 : Fin n) (1 : ℝ))) (Equiv.addLeft s)

/-- Strict inequality `u x < upperLimit u x` for a bounded monotone solution. -/
lemma lt_upperLimit [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : ℝ^n) : u x < upperLimit u x := by
  have hlt : u (x + (0 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) <
      u (x + (1 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) :=
    strictMono_line hu_pos x (by norm_num)
  simp only [zero_smul, add_zero] at hlt
  exact lt_of_lt_of_le hlt (le_ciSup (bddAbove_line hu x) 1)

/-- Strict inequality `lowerLimit u x < u x` for a bounded monotone solution. -/
lemma lowerLimit_lt [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : ℝ^n) : lowerLimit u x < u x := by
  have hlt : u (x + (-1 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) <
      u (x + (0 : ℝ) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) :=
    strictMono_line hu_pos x (by norm_num)
  simp only [zero_smul, add_zero] at hlt
  exact lt_of_le_of_lt (ciInf_le (bddBelow_line hu x) (-1)) hlt

/-- The upper limit function `u⁺` is globally Lipschitz with constant `2 * (n + 3)`. -/
lemma upperLimit_abs_sub_le [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) (x y : ℝ^n) :
    |upperLimit u y - upperLimit u x| ≤ 2 * ((n : ℝ) + 3) * ‖y - x‖ := by
  let e₀ : ℝ^n := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  have hlim : Tendsto (fun t : ℝ => |u (y + t • e₀) - u (x + t • e₀)|) atTop
      (𝓝 |upperLimit u y - upperLimit u x|) :=
    ((tendsto_line_atTop hu hu_pos y).sub (tendsto_line_atTop hu hu_pos x)).abs
  refine le_of_tendsto hlim (Eventually.of_forall fun t => ?_)
  have hsub : (y + t • e₀) - (x + t • e₀) = y - x := by abel
  simpa only [hsub] using abs_sub_le_of_isBoundedSolution hu (x + t • e₀) (y + t • e₀)

/-- The lower limit function `u⁻` is globally Lipschitz with constant `2 * (n + 3)`. -/
lemma lowerLimit_abs_sub_le [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) (x y : ℝ^n) :
    |lowerLimit u y - lowerLimit u x| ≤ 2 * ((n : ℝ) + 3) * ‖y - x‖ := by
  let e₀ : ℝ^n := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  have hlim : Tendsto (fun t : ℝ => |u (y + t • e₀) - u (x + t • e₀)|) atBot
      (𝓝 |lowerLimit u y - lowerLimit u x|) :=
    ((tendsto_line_atBot hu hu_pos y).sub (tendsto_line_atBot hu hu_pos x)).abs
  refine le_of_tendsto hlim (Eventually.of_forall fun t => ?_)
  have hsub : (y + t • e₀) - (x + t • e₀) = y - x := by abel
  simpa only [hsub] using abs_sub_le_of_isBoundedSolution hu (x + t • e₀) (y + t • e₀)

end GradientBound

/- ### Section 3: Point reflection and hyperplane level sets from constant quotients -/

section SymmetryAndHyperplanes

variable {n : ℕ}

/-- Point reflection `y ↦ -y` as a continuous linear map on `ℝ^n`. -/
noncomputable def negCLM (n : ℕ) : ℝ^n →L[ℝ] ℝ^n :=
  -ContinuousLinearMap.id ℝ (ℝ^n)

lemma negCLM_apply (y : ℝ^n) : negCLM n y = -y := by
  simp [negCLM]

/-- The Laplacian commutes with the point reflection `y ↦ -y`. -/
lemma laplacian_comp_neg {u : ℝ^n → ℝ} (hu : ContDiff ℝ 2 u) (x : ℝ^n) :
    (Δ (u ∘ negCLM n) x) = Δ u (-x) := by
  have hL1 := laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ negCLM n)
    (EuclideanSpace.basisFun (Fin n) ℝ)
  have hL2 := laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin n) ℝ)
  rw [congrFun hL1 x, congrFun hL2 (-x)]
  have hcomp : ∀ w : Fin 2 → ℝ^n,
      iteratedFDeriv ℝ 2 (u ∘ negCLM n) x w =
        iteratedFDeriv ℝ 2 u (negCLM n x) (negCLM n ∘ w) := by
    intro w
    have h := (negCLM n).iteratedFDeriv_comp_right (i := 2) hu x (by norm_num)
    simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_def] using
      congrFun (congrArg DFunLike.coe h) w
  simp_rw [hcomp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : (negCLM n ∘ ![EuclideanSpace.basisFun (Fin n) ℝ i,
        EuclideanSpace.basisFun (Fin n) ℝ i]) =
      fun k => (-1 : ℝ) • (![EuclideanSpace.basisFun (Fin n) ℝ i,
        EuclideanSpace.basisFun (Fin n) ℝ i] : Fin 2 → ℝ^n) k := by
    funext k
    simp [negCLM_apply]
  rw [negCLM_apply, hw]
  have h3 := (iteratedFDeriv ℝ 2 u (-x)).map_smul_univ (fun _ : Fin 2 => (-1 : ℝ))
    ![EuclideanSpace.basisFun (Fin n) ℝ i, EuclideanSpace.basisFun (Fin n) ℝ i]
  simp only [Fin.prod_univ_two, mul_neg, mul_one, neg_neg, one_smul] at h3
  exact h3

/-- The reflected function `y ↦ -u (-y)` is again a bounded solution. -/
lemma reflect_solution [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u) :
    DeGiorgi.IsBoundedSolution (-(u ∘ negCLM n)) := by
  have hreg : ContDiff ℝ 2 (u ∘ negCLM n) := hu.regular.comp (negCLM n).contDiff
  refine ⟨hreg.neg, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hu.bounded
    refine ⟨C, fun y => ?_⟩
    have h := hC (-y)
    simpa [negCLM_apply] using h
  · intro y
    have h1 : (Δ (u ∘ negCLM n) y) = Δ u (-y) := laplacian_comp_neg hu.regular y
    have h2 := hu.solution (-y)
    rw [laplacian_neg]
    simp only [Pi.neg_apply, Function.comp_apply, h1, negCLM_apply]
    linear_combination (-1 : ℝ) * h2

/-- The reflected function `y ↦ -u (-y)` again has positive first partial derivative. -/
lemma reflect_pos [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hp : DeGiorgi.HasPositiveDeriv u) : DeGiorgi.HasPositiveDeriv (-(u ∘ negCLM n)) := by
  intro x
  have hud : DifferentiableAt ℝ u (negCLM n x) :=
    (hu.regular.differentiable (by norm_num)) (negCLM n x)
  have h1 : HasFDerivAt (u ∘ negCLM n) ((fderiv ℝ u (negCLM n x)).comp (negCLM n)) x :=
    HasFDerivAt.comp x hud.hasFDerivAt (negCLM n).hasFDerivAt
  have h2 : HasFDerivAt (-(u ∘ negCLM n)) (-((fderiv ℝ u (negCLM n x)).comp (negCLM n))) x := h1.neg
  rw [h2.differentiableAt.lineDeriv_eq_fderiv, h2.fderiv]
  have h3 := hp (negCLM n x)
  rw [hud.lineDeriv_eq_fderiv] at h3
  simpa [negCLM_apply] using h3

/-- A bounded monotone solution cannot stay uniformly above any strictly positive threshold
(dual to `exists_gt_of_neg_threshold` via reflection). -/
lemma exists_lt_of_pos_threshold [NeZero n] {u : ℝ^n → ℝ}
    (hu : DeGiorgi.IsBoundedSolution u) (hu_pos : DeGiorgi.HasPositiveDeriv u)
    {M : ℝ} (hM : 0 < M) : ∃ x : ℝ^n, u x < M := by
  obtain ⟨y, hy⟩ := exists_gt_of_neg_threshold (reflect_solution hu) (reflect_pos hu hu_pos)
    (M := -M) (by linarith)
  refine ⟨-y, ?_⟩
  simp only [Pi.neg_apply, Function.comp_apply, negCLM_apply] at hy
  linarith

/-- One-dimensional symmetry implies hyperplane level sets in arbitrary dimension `n ≥ 1`. -/
lemma hyperplanes_of_constant_quotient [NeZero n] (u : ℝ^n → ℝ)
    (hu : Differentiable ℝ u)
    (hv : ∀ x, 0 < fderiv ℝ u x (EuclideanSpace.single (0 : Fin n) (1 : ℝ)))
    (c : Fin n → ℝ)
    (hw : ∀ x (i : Fin n), fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)) =
      c i * fderiv ℝ u x (EuclideanSpace.single (0 : Fin n) (1 : ℝ))) :
    DeGiorgi.HasHyperplaneLevelSets u := by
  let e0 : ℝ^n := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  let L : ℝ^n →ₗ[ℝ] ℝ :=
    { toFun := fun d => ∑ i, c i * d i
      map_add' := by
        intro a b
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        simp [Finset.mul_sum, mul_left_comm] }
  have hL (d : ℝ^n) : L d = ∑ i, c i * d i := rfl
  have hc0 : c 0 = 1 := by
    have h := hw 0 0
    have hpos := hv 0
    have h2 : (c 0 - 1) * fderiv ℝ u 0 (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) = 0 := by
      linear_combination (-1 : ℝ) * h
    rcases mul_eq_zero.mp h2 with h1 | h1
    · linarith
    · exact absurd h1 hpos.ne'
  have hLsingle (i : Fin n) : L (EuclideanSpace.single i (1 : ℝ)) = c i := by
    rw [hL]
    simp
  have hL0 : L e0 = 1 := by
    change L (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) = 1
    rw [hLsingle, hc0]
  have hgradient (x d : ℝ^n) : fderiv ℝ u x d = fderiv ℝ u x e0 * L d := by
    have hlin : (fderiv ℝ u x : ℝ^n →ₗ[ℝ] ℝ) = (fderiv ℝ u x e0) • L := by
      apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
      intro i
      simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
        ContinuousLinearMap.coe_coe, LinearMap.smul_apply, smul_eq_mul]
      rw [hLsingle, hw x i]
      ring
    have h := congrArg (fun f : ℝ^n →ₗ[ℝ] ℝ => f d) hlin
    simpa using h
  have hline (x d : ℝ^n) (t : ℝ) :
      HasDerivAt (fun s : ℝ => u (x + s • d)) (fderiv ℝ u (x + t • d) d) t :=
    (hu _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (((hasDerivAt_id t).smul_const d).const_add x))
  have hsame (x z : ℝ^n) (h : L x = L z) : u x = u z := by
    have hd : L (z - x) = 0 := by rw [map_sub, h, sub_self]
    have hconst (t : ℝ) : deriv (fun s : ℝ => u (x + s • (z - x))) t = 0 := by
      rw [(hline x (z - x) t).deriv, hgradient, hd, mul_zero]
    have h01 := is_const_of_deriv_eq_zero
      (fun t => (hline x (z - x) t).differentiableAt) hconst 0 1
    simpa [add_comm] using h01
  have hdifferent (x z : ℝ^n) (h : u x = u z) : L x = L z := by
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
  refine ⟨AffineSubspace.mk' x (LinearMap.ker L), ?_, ?_⟩
  · ext z
    change u z = u x ↔ z ∈ AffineSubspace.mk' x (LinearMap.ker L)
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact ⟨hdifferent z x, hsame z x⟩
  · have hsurj : Function.Surjective L := fun r => ⟨r • e0, by simp [hL0]⟩
    have hdim := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace_fin] at hdim
    simp only [Module.finrank_self] at hdim
    rw [AffineSubspace.direction_mk']
    omega

end SymmetryAndHyperplanes

/- ### Section 4: Cylindrical dimension descent (adapted from Lettucrisp) -/

section DimensionDescent

private noncomputable def projCLM (m : ℕ) : ℝ^(m + 1) →L[ℝ] ℝ^m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin m => x i.castSucc)
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl }

private noncomputable def embCLM (m : ℕ) : ℝ^m →L[ℝ] ℝ^(m + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 (Fin.snoc (fun i : Fin m => y i) (0 : ℝ))
      map_add' := fun _ _ => by
        ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc]
      map_smul' := fun _ _ => by
        ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [Fin.snoc_last]
        · simp [Fin.snoc_castSucc] }

private lemma proj_emb (m : ℕ) (y : ℝ^m) : projCLM m (embCLM m y) = y := by
  ext i
  simp [projCLM, embCLM, Fin.snoc_castSucc]

private lemma proj_single_castSucc (m : ℕ) (i : Fin m) :
    projCLM m (EuclideanSpace.single i.castSucc (1 : ℝ)) = EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp only [projCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.single_apply]
  by_cases h : j = i
  · subst h; simp
  · have h' : j.castSucc ≠ i.castSucc := fun hc => h (Fin.castSucc_injective m hc)
    simp [h, h']

private lemma proj_single_last (m : ℕ) :
    projCLM m (EuclideanSpace.single (Fin.last m) (1 : ℝ)) = 0 := by
  ext j
  simp only [projCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.zero_apply, PiLp.single_apply]
  have h : j.castSucc ≠ Fin.last m := Fin.castSucc_ne_last j
  simp [h]

private lemma proj_single_zero (m : ℕ) [NeZero m] :
    projCLM m (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin m) (1 : ℝ) := by
  have h0 : (0 : Fin (m + 1)) = (0 : Fin m).castSucc := by
    ext
    simp
  rw [h0]
  exact proj_single_castSucc m 0

private lemma laplacian_comp_proj {m : ℕ} {u : ℝ^m → ℝ} (hu : ContDiff ℝ 2 u) (x : ℝ^(m + 1)) :
    (Δ (u ∘ projCLM m) x) = Δ u (projCLM m x) := by
  have hL1 := laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ projCLM m)
    (EuclideanSpace.basisFun (Fin (m + 1)) ℝ)
  have hL2 := laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin m) ℝ)
  rw [congrFun hL1 x, congrFun hL2 (projCLM m x)]
  have hcomp : ∀ w : Fin 2 → ℝ^(m + 1),
      iteratedFDeriv ℝ 2 (u ∘ projCLM m) x w =
        iteratedFDeriv ℝ 2 u (projCLM m x) (projCLM m ∘ w) := by
    intro w
    have h := (projCLM m).iteratedFDeriv_comp_right (i := 2) hu x (by norm_num)
    simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_def] using
      congrFun (congrArg DFunLike.coe h) w
  simp_rw [hcomp]
  rw [Fin.sum_univ_castSucc]
  have hlast : iteratedFDeriv ℝ 2 u (projCLM m x)
      (projCLM m ∘ ![EuclideanSpace.basisFun (Fin (m + 1)) ℝ (Fin.last m),
        EuclideanSpace.basisFun (Fin (m + 1)) ℝ (Fin.last m)]) = 0 := by
    refine ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2) ?_
    simp [EuclideanSpace.basisFun_apply, proj_single_last]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ext k
  fin_cases k <;> simp [EuclideanSpace.basisFun_apply, proj_single_castSucc]

/-- Cylindrical dimension descent by one: `DeGiorgi_conclusion (m + 1)` implies
`DeGiorgi_conclusion m` for every `m ≥ 1`. -/
lemma deGiorgi_of_succ {m : ℕ} [NeZero m] (hsucc : DeGiorgi.DeGiorgi_conclusion (m + 1)) :
    DeGiorgi.DeGiorgi_conclusion m := by
  intro u ⟨hu_sol, hu_pos⟩
  let π := projCLM m
  let ι := embCLM m
  let v : ℝ^(m + 1) → ℝ := u ∘ π
  have hv_sol : DeGiorgi.IsBoundedSolution v := by
    refine ⟨hu_sol.regular.comp π.contDiff, ?_, ?_⟩
    · obtain ⟨C, hC⟩ := hu_sol.bounded
      exact ⟨C, fun x => hC (π x)⟩
    · intro x
      dsimp only [v]
      rw [laplacian_comp_proj hu_sol.regular x]
      exact hu_sol.solution (π x)
  have hv_pos : DeGiorgi.HasPositiveDeriv v := by
    intro x
    have hud : DifferentiableAt ℝ u (π x) :=
      (hu_sol.regular.differentiable (by norm_num)) (π x)
    have hvd : DifferentiableAt ℝ v x := hud.comp x π.differentiableAt
    rw [hvd.lineDeriv_eq_fderiv]
    have hfd : fderiv ℝ v x = (fderiv ℝ u (π x)).comp π := by
      have := HasFDerivAt.comp x hud.hasFDerivAt π.hasFDerivAt
      exact this.fderiv
    rw [hfd, ContinuousLinearMap.comp_apply, proj_single_zero m,
      ← hud.lineDeriv_eq_fderiv]
    exact hu_pos (π x)
  have hv_hyp : DeGiorgi.HasHyperplaneLevelSets v := hsucc v ⟨hv_sol, hv_pos⟩
  intro y hy
  obtain ⟨x₀, rfl⟩ := Set.mem_range.mp hy
  have hy_v : u x₀ ∈ Set.range v := ⟨ι x₀, by simp [v, π, ι, proj_emb]⟩
  obtain ⟨S, hS_eq, hS_dim⟩ := hv_hyp (u x₀) hy_v
  let T : AffineSubspace ℝ (ℝ^m) := S.comap ι.toLinearMap.toAffineMap
  have hT_mem : ∀ z : ℝ^m, z ∈ T ↔ ι z ∈ S := fun _ => Iff.rfl
  have hT_set : u ⁻¹' {u x₀} = (T : Set (ℝ^m)) := by
    ext z
    change u z = u x₀ ↔ z ∈ T
    rw [hT_mem]
    change u z = u x₀ ↔ ι z ∈ (S : Set (ℝ^(m + 1)))
    rw [← hS_eq]
    simp [v, π, ι, proj_emb]
  refine ⟨T, hT_set, ?_⟩
  have hx₀T : x₀ ∈ T := by
    change x₀ ∈ (T : Set (ℝ^m))
    rw [← hT_set]
    rfl
  have hx₀S : ι x₀ ∈ S := (hT_mem x₀).mp hx₀T
  have hT_dir : T.direction = S.direction.comap ι.toLinearMap := by
    ext w
    rw [Submodule.mem_comap, ← AffineSubspace.vadd_mem_iff_mem_direction w hx₀T,
      ← AffineSubspace.vadd_mem_iff_mem_direction (ι.toLinearMap w) hx₀S, hT_mem]
    simp [vadd_eq_add, map_add]
  have hι_inj : Function.Injective ι.toLinearMap := by
    intro a b h
    have := congrArg π h
    simpa [π, ι, proj_emb] using this
  let elast : ℝ^(m + 1) := EuclideanSpace.single (Fin.last m) (1 : ℝ)
  have hx₀_shift : elast +ᵥ ι x₀ ∈ S := by
    change elast +ᵥ ι x₀ ∈ (S : Set (ℝ^(m + 1)))
    rw [← hS_eq]
    simp [v, π, ι, elast, vadd_eq_add, map_add, proj_single_last, proj_emb]
  have helast_S : elast ∈ S.direction := by
    have := AffineSubspace.vsub_mem_direction hx₀_shift hx₀S
    simpa [vadd_vsub] using this
  have helast_not_range : elast ∉ LinearMap.range ι.toLinearMap := by
    rintro ⟨a, ha⟩
    have hcoord := congrArg (fun z : ℝ^(m + 1) => z (Fin.last m)) ha
    simp [ι, embCLM, elast, Fin.snoc_last] at hcoord
  have hrange_dim : Module.finrank ℝ ↥(LinearMap.range ι.toLinearMap) = m := by
    rw [LinearMap.finrank_range_of_inj hι_inj, finrank_euclideanSpace_fin]
  have hlt : LinearMap.range ι.toLinearMap < S.direction ⊔ LinearMap.range ι.toLinearMap := by
    refine lt_of_le_of_ne le_sup_right ?_
    intro heq
    have : elast ∈ LinearMap.range ι.toLinearMap := by
      rw [heq]; exact Submodule.mem_sup_left helast_S
    exact helast_not_range this
  have hsup_gt : m < Module.finrank ℝ ↥(S.direction ⊔ LinearMap.range ι.toLinearMap) := by
    have h := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  have hsup_le : Module.finrank ℝ ↥(S.direction ⊔ LinearMap.range ι.toLinearMap) ≤ m + 1 := by
    have := Submodule.finrank_le (S.direction ⊔ LinearMap.range ι.toLinearMap)
    rwa [finrank_euclideanSpace_fin] at this
  have hsup_eq : Module.finrank ℝ ↥(S.direction ⊔ LinearMap.range ι.toLinearMap) = m + 1 := by omega
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S.direction (LinearMap.range ι.toLinearMap)
  have hinf_dim : Module.finrank ℝ ↥(S.direction ⊓ LinearMap.range ι.toLinearMap) = m - 1 := by
    simp only [Nat.add_sub_cancel] at hS_dim
    omega
  have hemb_proj_of_range : ∀ z ∈ LinearMap.range ι.toLinearMap, ι (π z) = z := by
    rintro z ⟨a, rfl⟩
    change ι (π (ι a)) = ι a
    rw [proj_emb]
  let e : ↥(S.direction.comap ι.toLinearMap) ≃ₗ[ℝ]
      ↥(S.direction ⊓ LinearMap.range ι.toLinearMap) :=
    { toFun := fun w => ⟨ι w.1, w.2, w.1, rfl⟩
      invFun := fun z => ⟨π z.1, by
        show ι (π z.1) ∈ S.direction
        rw [hemb_proj_of_range z.1 z.2.2]
        exact z.2.1⟩
      map_add' := fun _ _ => by ext; simp [map_add]
      map_smul' := fun _ _ => by ext; simp [map_smul]
      left_inv := fun w => Subtype.ext (proj_emb m w.1)
      right_inv := fun z => by
        apply Subtype.ext
        exact hemb_proj_of_range z.1 z.2.2 }
  have hcomap_dim : Module.finrank ℝ ↥(S.direction.comap ι.toLinearMap) =
      Module.finrank ℝ ↥(S.direction ⊓ LinearMap.range ι.toLinearMap) :=
    e.finrank_eq
  rw [hT_dir, hcomap_dim, hinf_dim]

/-- Cylindrical dimension descent by `k` steps. -/
lemma deGiorgi_add {m : ℕ} [NeZero m] (k : ℕ) :
    ∀ [NeZero (m + k)], DeGiorgi.DeGiorgi_conclusion (m + k) → DeGiorgi.DeGiorgi_conclusion m := by
  induction k with
  | zero =>
    intro _ hn
    simpa using hn
  | succ k ih =>
    intro _ hn
    have : NeZero (m + k) := ⟨Nat.ne_of_gt (Nat.add_pos_left (NeZero.pos m) k)⟩
    exact ih (deGiorgi_of_succ (by simpa [Nat.add_assoc] using hn))

/-- Cylindrical dimension descent for arbitrary `1 ≤ m ≤ n`. -/
lemma deGiorgi_of_le {m n : ℕ} [NeZero m] [NeZero n] (h : m ≤ n)
    (hn : DeGiorgi.DeGiorgi_conclusion n) : DeGiorgi.DeGiorgi_conclusion m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact deGiorgi_add k hn

end DimensionDescent

/- ### Section 5: Weak equations, linear stability, and asymptotic limit PDE in `ℝ^n` -/

section WeakAndStability

open MeasureTheory Finset
open scoped Gradient

variable {n : ℕ}

private noncomputable def partialDerivative (u : ℝ^n → ℝ) (e : ℝ^n) (x : ℝ^n) : ℝ :=
  fderiv ℝ u x e

private lemma partial_continuous {u : ℝ^n → ℝ} (h : ContDiff ℝ 1 u) (e : ℝ^n) :
    Continuous (partialDerivative u e) :=
  (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma partial_contDiff {u : ℝ^n → ℝ} (h : ContDiff ℝ 2 u) (e : ℝ^n) :
    ContDiff ℝ 1 (partialDerivative u e) :=
  (h.fderiv_right (by norm_num)).clm_apply contDiff_const

private lemma partial_compact {u : ℝ^n → ℝ} (h : HasCompactSupport u) (e : ℝ^n) :
    HasCompactSupport (partialDerivative u e) :=
  h.fderiv_apply ℝ e

private lemma integrate_compact_mul {a b : ℝ^n → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hs : HasCompactSupport a) :
    Integrable (fun x => a x * b x) :=
  (ha.mul hb).integrable_of_hasCompactSupport (hs.mul_right (f' := b))

private lemma translated_deriv {f : ℝ^n → ℝ} (hf : ContDiff ℝ 1 f)
    (x e : ℝ^n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • e)) (partialDerivative f e (x + t • e)) t :=
  (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
    (by simpa using (((hasDerivAt_id t).smul_const e).const_add x))

private lemma shifted_integral_deriv {a f : ℝ^n → ℝ}
    (ha : Continuous a) (hc : HasCompactSupport a) (hf : ContDiff ℝ 1 f) (e : ℝ^n) :
    HasDerivAt (fun t : ℝ => ∫ x, a x * f (x + t • e))
      (∫ x, a x * partialDerivative f e x) 0 := by
  let F := fun (t : ℝ) (x : ℝ^n) => a x * f (x + t • e)
  let D := fun (t : ℝ) (x : ℝ^n) => a x * partialDerivative f e (x + t • e)
  let S := tsupport a
  let T : Set ℝ := Set.Icc (-1) 1
  have hT : T ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hS : MeasurableSet S := (isClosed_tsupport a).measurableSet
  have hjoint : Continuous (fun p : ℝ × ℝ^n => D p.1 p.2) :=
    (ha.comp continuous_snd).mul
      ((partial_continuous hf e).comp (continuous_snd.add (continuous_fst.smul continuous_const)))
  have hTC : IsCompact T := isCompact_Icc
  obtain ⟨M, hM⟩ := (hTC.prod hc).exists_bound_of_continuousOn hjoint.continuousOn
  let bound := S.indicator fun _ => M
  have hBound : Integrable bound :=
    (integrableOn_const (μ := volume) (C := M)
      (hs := hc.measure_lt_top.ne)).integrable_indicator hS
  have hDom : ∀ᵐ x : ℝ^n ∂volume, ∀ t ∈ T, ‖D t x‖ ≤ bound x := by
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
  have hd (x : ℝ^n) (t : ℝ) : HasDerivAt (F · x) (D t x) t :=
    (translated_deriv hf x e t).const_mul _
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hT
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) hFint
    (hD 0).aestronglyMeasurable hDom hBound
    (ae_of_all _ fun x t _ => hd x t)).2
  simpa only [F, D, zero_smul, add_zero] using h

private lemma derivative_of_partial {u : ℝ^n → ℝ} (hu : ContDiff ℝ 2 u)
    (e d x : ℝ^n) :
    partialDerivative (partialDerivative u e) d x =
      (fderiv ℝ (fderiv ℝ u) x d) e := by
  have hF : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  unfold partialDerivative
  rw [fderiv_clm_apply (hF.differentiable one_ne_zero x) (differentiableAt_const e)]
  simp

private lemma partial_comm {u : ℝ^n → ℝ} (hu : ContDiff ℝ 2 u)
    (x e d : ℝ^n) :
    partialDerivative (partialDerivative u e) d x =
      partialDerivative (partialDerivative u d) e x := by
  rw [derivative_of_partial hu, derivative_of_partial hu]
  exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)) d e

private lemma laplacian_as_partials {u : ℝ^n → ℝ} (hu : ContDiff ℝ 2 u)
    (b : OrthonormalBasis (Fin n) ℝ (ℝ^n)) (x : ℝ^n) :
    (Δ u) x = ∑ i, partialDerivative (partialDerivative u (b i)) (b i) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  exact sum_congr rfl fun i _ => by
    rw [iteratedFDeriv_two_apply, derivative_of_partial hu]
    simp

private lemma inner_gradient_as_partials (u v : ℝ^n → ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (ℝ^n)) (x : ℝ^n) :
    inner ℝ (∇ u x) (∇ v x) =
      ∑ i, partialDerivative u (b i) x * partialDerivative v (b i) x := by
  rw [← b.sum_inner_mul_inner]
  apply sum_congr rfl
  intro i _
  have h (f : ℝ^n → ℝ) : inner ℝ (∇ f x) (b i) = partialDerivative f (b i) x := by
    rw [← toDual_apply_apply, toDual_gradient]
    rfl
  rw [h u, real_inner_comm (∇ v x) (b i), h v]

private lemma shifted_partial {g : ℝ^n → ℝ} (hg : ContDiff ℝ 1 g)
    (s d x : ℝ^n) :
    partialDerivative (fun y => g (y + s)) d x = partialDerivative g d (x + s) := by
  have hh := ((hg.differentiable one_ne_zero (x + s)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const s)).fderiv
  change fderiv ℝ (fun y : ℝ^n => g (y + s)) x =
    (fderiv ℝ g (x + s)).comp (ContinuousLinearMap.id ℝ (ℝ^n)) at hh
  rw [ContinuousLinearMap.comp_id] at hh
  exact congrArg (fun L : ℝ^n →L[ℝ] ℝ => L d) hh

private lemma integrate_shifted_by_parts {g η : ℝ^n → ℝ} (hg : ContDiff ℝ 1 g)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (s e : ℝ^n) :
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

private lemma reaction_derivative {u : ℝ^n → ℝ} (hu : ContDiff ℝ 2 u)
    (e x : ℝ^n) :
    partialDerivative (fun y => u y ^ 3 - u y) e x =
      (3 * (u x) ^ 2 - 1) * partialDerivative u e x := by
  have h := (hu.differentiable (by norm_num) x).hasFDerivAt
  have he := congrArg (fun L : ℝ^n →L[ℝ] ℝ => L e) ((h.pow 3).sub h).fderiv
  unfold partialDerivative
  simp only [sub_apply, smul_apply, smul_eq_mul] at he
  change (fderiv ℝ (fun y => u y ^ 3 - u y) x) e =
    3 • u x ^ (3 - 1) * (fderiv ℝ u x) e - (fderiv ℝ u x) e at he
  rw [he]
  norm_num
  ring

/-- Weak linearized Allen-Cahn equation for directional derivatives of any `C^2` bounded solution
in arbitrary dimension `n ≥ 1`. -/
lemma weak_partial [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (e : ℝ^n) {η : ℝ^n → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    (∫ x, inner ℝ (∇ (partialDerivative u e) x) (∇ η x)) +
      (∫ x, η x * ((3 * (u x) ^ 2 - 1) * partialDerivative u e x)) = 0 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let g (i : Fin n) := partialDerivative u (b i)
  let a (i : Fin n) := partialDerivative η (b i)
  let F (x : ℝ^n) := u x ^ 3 - u x
  let W (t : ℝ) := (∑ i, ∫ x, a i x * g i (x + t • e)) + ∫ x, η x * F (x + t • e)
  have hg (i : Fin n) : ContDiff ℝ 1 (g i) := partial_contDiff hu.regular (b i)
  have ha (i : Fin n) : Continuous (a i) := partial_continuous hη (b i)
  have hac (i : Fin n) : HasCompactSupport (a i) := partial_compact hηc (b i)
  have hU : ContDiff ℝ 1 u := hu.regular.of_le (by norm_num)
  have hF : ContDiff ℝ 1 F := (hU.pow 3).sub hU
  have hW : W = fun _ => 0 := by
    funext t
    have hLi (i : Fin n) : Integrable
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
  have hsumdiff := HasDerivAt.fun_sum (u := (univ : Finset (Fin n)))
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
  · have hIi (i : Fin n) : Integrable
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

private lemma gradient_continuous {u : ℝ^n → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (∇ u) :=
  (InnerProductSpace.toDual ℝ (ℝ^n)).symm.continuous.comp (hu.continuous_fderiv one_ne_zero)

private lemma gradient_compact {u : ℝ^n → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (∇ u) := by
  apply hu.mono'
  intro x hx
  apply support_fderiv_subset ℝ
  change fderiv ℝ u x ≠ 0
  intro he
  exact hx (by simp [gradient, he])

private lemma gradient_product {f g : ℝ^n → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (x : ℝ^n) :
    ∇ (fun y => f y * g y) x = f x • ∇ g x + g x • ∇ f x := by
  unfold gradient
  rw [fderiv_fun_mul (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
  simp only [map_add, map_smul]

private lemma inner_gradient_integrable {f g : ℝ^n → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    Integrable (fun x => inner ℝ (∇ f x) (∇ g x)) :=
  ((gradient_continuous hf).inner (gradient_continuous hg)).integrable_of_hasCompactSupport
    ((gradient_compact hgc).mono' fun x hx => by
      apply subset_closure
      change ∇ g x ≠ 0
      intro he
      exact hx (by simp [he]))

private lemma quotient_flux {v w η : ℝ^n → ℝ} (hv : ContDiff ℝ 1 v)
    (hw : ContDiff ℝ 1 w) (hη : ContDiff ℝ 1 η) (hne : ∀ x, v x ≠ 0) (x : ℝ^n) :
    (v x) ^ 2 * inner ℝ (∇ (fun y => w y / v y) x) (∇ η x) =
      inner ℝ (∇ w x) (∇ (fun y => v y * η y) x) -
      inner ℝ (∇ v x) (∇ (fun y => w y * η y) x) := by
  let q := fun y => w y / v y
  have hq : ContDiff ℝ 1 q := hw.div hv hne
  have hqv (y : ℝ^n) : v y * q y = w y := by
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

/-- Ghoussoub-Gui weak divergence equation for the derivative quotients `∂_i u / ∂_0 u`
in arbitrary dimension `n ≥ 1`. -/
lemma weak_quotient [NeZero n] {u : ℝ^n → ℝ} (i : Fin n)
    (hu : DeGiorgi.IsBoundedSolution u) (hpos : DeGiorgi.HasPositiveDeriv u) :
    let v := partialDerivative u (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
    let w := partialDerivative u (EuclideanSpace.single i (1 : ℝ))
    ∀ η : ℝ^n → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      (∫ x, (v x) ^ 2 * inner ℝ (∇ (fun y => w y / v y) x) (∇ η x)) = 0 := by
  intro v w η hη hηc
  have hv : ContDiff ℝ 1 v := partial_contDiff hu.regular _
  have hw : ContDiff ℝ 1 w := partial_contDiff hu.regular _
  have hv0 (x : ℝ^n) : v x ≠ 0 := by
    have h := hpos x
    rw [(hu.regular.differentiable (by norm_num) x).lineDeriv_eq_fderiv] at h
    exact h.ne'
  have hvη : ContDiff ℝ 1 (fun x => v x * η x) := hv.mul hη
  have hwη : ContDiff ℝ 1 (fun x => w x * η x) := hw.mul hη
  have hvηc : HasCompactSupport (fun x => v x * η x) := hηc.mul_left (f := v)
  have hwηc : HasCompactSupport (fun x => w x * η x) := hηc.mul_left (f := w)
  have hweakW := weak_partial hu (EuclideanSpace.single i (1 : ℝ)) hvη hvηc
  have hweakV := weak_partial hu (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) hwη hwηc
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

/-- Exact positive ground-state stability identity for every `C^2` bounded monotone solution
in arbitrary dimension `n ≥ 1`. -/
lemma stability_identity_of_pos_deriv [NeZero n] {u : ℝ^n → ℝ}
    (hu : DeGiorgi.IsBoundedSolution u) (hpos : DeGiorgi.HasPositiveDeriv u)
    {φ : ℝ^n → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    let v := partialDerivative u (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
    (∫ x, (‖∇ φ x‖ ^ 2 + (3 * (u x) ^ 2 - 1) * (φ x) ^ 2)) =
      ∫ x, (v x) ^ 2 * ‖∇ (fun y => φ y / v y) x‖ ^ 2 := by
  intro v
  have hv : ContDiff ℝ 1 v := partial_contDiff hu.regular _
  have hv0 (x : ℝ^n) : v x ≠ 0 := by
    have h := hpos x
    rw [(hu.regular.differentiable (by norm_num) x).lineDeriv_eq_fderiv] at h
    exact h.ne'
  let q : ℝ^n → ℝ := fun y => φ y / v y
  have hq : ContDiff ℝ 1 q := hφ.div hv hv0
  let η : ℝ^n → ℝ := fun y => φ y * q y
  have hη : ContDiff ℝ 1 η := hφ.mul hq
  have hηc : HasCompactSupport η := hφc.mul_right (f' := q)
  have hweak := weak_partial hu (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) hη hηc
  change (∫ x, inner ℝ (∇ v x) (∇ η x)) +
    (∫ x, η x * ((3 * (u x) ^ 2 - 1) * v x)) = 0 at hweak
  have hreact : (∫ x, η x * ((3 * (u x) ^ 2 - 1) * v x)) =
      ∫ x, (3 * (u x) ^ 2 - 1) * (φ x) ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [η, q]
    field_simp [hv0 x]
  rw [hreact] at hweak
  have hpt (x : ℝ^n) :
      ‖∇ φ x‖ ^ 2 - inner ℝ (∇ v x) (∇ η x) = (v x) ^ 2 * ‖∇ q x‖ ^ 2 := by
    have hφq : (fun y => v y * q y) = φ := funext fun y => by
      dsimp only [q]; field_simp [hv0 y]
    have hgφ : ∇ φ x = v x • ∇ q x + q x • ∇ v x := by
      have h := gradient_product hv hq x
      rwa [hφq] at h
    have hgη : ∇ η x = φ x • ∇ q x + q x • ∇ φ x := gradient_product hφ hq x
    have hφeq : φ x = v x * q x := by dsimp only [q]; field_simp [hv0 x]
    rw [hgη, hgφ, hφeq]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [inner_add_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, mul_pow, sq_abs]
    rw [real_inner_comm (∇ q x) (∇ v x)]
    ring
  have hI_grad : Integrable (fun x => ‖∇ φ x‖ ^ 2) :=
    ((gradient_continuous hφ).norm.pow 2).integrable_of_hasCompactSupport
      ((gradient_compact hφc).mono' fun x hx => by
        apply subset_closure
        change ∇ φ x ≠ 0
        intro he
        exact hx (by simp [he]))
  have hI_pot : Integrable (fun x => (3 * (u x) ^ 2 - 1) * (φ x) ^ 2) :=
    (((continuous_const.mul (hu.regular.continuous.pow 2)).sub continuous_const).mul
      (hφ.continuous.pow 2)).integrable_of_hasCompactSupport
        ((hφc.mul_right (f' := φ)).mono' fun x hx => by
          apply subset_closure
          change φ x * φ x ≠ 0
          intro he
          have : φ x ^ 2 = 0 := by simpa [pow_two] using he
          exact hx (by simp [this]))
  have hI_inn : Integrable (fun x => inner ℝ (∇ v x) (∇ η x)) :=
    inner_gradient_integrable hv hη hηc
  calc
    (∫ x, (‖∇ φ x‖ ^ 2 + (3 * (u x) ^ 2 - 1) * (φ x) ^ 2))
        = (∫ x, ‖∇ φ x‖ ^ 2) + (∫ x, (3 * (u x) ^ 2 - 1) * (φ x) ^ 2) :=
      integral_add hI_grad hI_pot
    _ = (∫ x, ‖∇ φ x‖ ^ 2) - (∫ x, inner ℝ (∇ v x) (∇ η x)) := by linarith
    _ = ∫ x, (‖∇ φ x‖ ^ 2 - inner ℝ (∇ v x) (∇ η x)) := (integral_sub hI_grad hI_inn).symm
    _ = ∫ x, (v x) ^ 2 * ‖∇ q x‖ ^ 2 := integral_congr_ae (ae_of_all _ hpt)

/-- Linear stability of every bounded monotone solution of Allen-Cahn on `ℝ^n`. -/
lemma stable_of_pos_deriv [NeZero n] {u : ℝ^n → ℝ}
    (hu : DeGiorgi.IsBoundedSolution u) (hpos : DeGiorgi.HasPositiveDeriv u)
    {φ : ℝ^n → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    0 ≤ ∫ x, (‖∇ φ x‖ ^ 2 + (3 * (u x) ^ 2 - 1) * (φ x) ^ 2) := by
  rw [stability_identity_of_pos_deriv hu hpos hφ hφc]
  exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Translation of a bounded solution is again a bounded solution. -/
lemma translate_solution [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u) (a : ℝ^n) :
    DeGiorgi.IsBoundedSolution (fun x => u (x + a)) := by
  have hreg : ContDiff ℝ 2 (fun x : ℝ^n => u (x + a)) :=
    hu.regular.comp (contDiff_id.add contDiff_const)
  refine ⟨hreg, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hu.bounded
    exact ⟨C, fun x => hC (x + a)⟩
  · intro x
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have hlap : (Δ (fun y : ℝ^n => u (y + a))) x = (Δ u) (x + a) := by
      rw [laplacian_as_partials hreg b x, laplacian_as_partials hu.regular b (x + a)]
      refine sum_congr rfl fun i _ => ?_
      have h1 : partialDerivative (fun y : ℝ^n => u (y + a)) (b i) =
          fun y => partialDerivative u (b i) (y + a) :=
        funext fun y => shifted_partial (hu.regular.of_le (by norm_num)) a (b i) y
      rw [h1]
      exact shifted_partial (partial_contDiff hu.regular (b i)) a (b i) x
    rw [hlap]
    exact hu.solution (x + a)

/-- Translation preserves strict monotonicity along the first coordinate. -/
lemma translate_pos [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (a : ℝ^n) :
    DeGiorgi.HasPositiveDeriv (fun x => u (x + a)) := by
  intro x
  have hreg : ContDiff ℝ 1 (fun y : ℝ^n => u (y + a)) :=
    (hu.regular.of_le (by norm_num)).comp (contDiff_id.add contDiff_const)
  rw [(hreg.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
  change 0 < partialDerivative (fun y : ℝ^n => u (y + a))
    (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) x
  rw [shifted_partial (hu.regular.of_le (by norm_num)) a]
  have h := hpos (x + a)
  rwa [(hu.regular.differentiable (by norm_num) (x + a)).lineDeriv_eq_fderiv] at h

/-- Green's second identity for a `C^2` function and a compactly supported `C^2` test function. -/
lemma green_second_identity {u φ : ℝ^n → ℝ} (hu : ContDiff ℝ 2 u)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    (∫ x, φ x * (Δ u) x) = ∫ x, u x * (Δ φ) x := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hIu (i : Fin n) : Integrable
      (fun x => φ x * partialDerivative (partialDerivative u (b i)) (b i) x) :=
    integrate_compact_mul hφ.continuous
      (partial_continuous (partial_contDiff hu (b i)) (b i)) hφc
  have hIφ (i : Fin n) : Integrable
      (fun x => u x * partialDerivative (partialDerivative φ (b i)) (b i) x) := by
    have h := integrate_compact_mul
      (partial_continuous (partial_contDiff hφ (b i)) (b i)) hu.continuous
      (partial_compact (partial_compact hφc (b i)) (b i))
    exact h.congr (ae_of_all _ fun x => mul_comm _ _)
  have hstep (i : Fin n) :
      (∫ x, φ x * partialDerivative (partialDerivative u (b i)) (b i) x) =
      ∫ x, u x * partialDerivative (partialDerivative φ (b i)) (b i) x := by
    have h1 := integrate_shifted_by_parts (partial_contDiff hu (b i)) hφ1 hφc 0 (b i)
    have h2 := integrate_shifted_by_parts hu1 (partial_contDiff hφ (b i))
      (partial_compact hφc (b i)) 0 (b i)
    simp only [add_zero] at h1 h2
    have hcomm : (∫ x, partialDerivative (partialDerivative φ (b i)) (b i) x * u x) =
        ∫ x, u x * partialDerivative (partialDerivative φ (b i)) (b i) x :=
      integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    have hcomm2 : (∫ x, partialDerivative φ (b i) x * partialDerivative u (b i) x) =
        -∫ x, partialDerivative (partialDerivative φ (b i)) (b i) x * u x := by
      have h2' : (∫ x, partialDerivative (partialDerivative φ (b i)) (b i) x * u x) =
          -∫ x, partialDerivative φ (b i) x * partialDerivative u (b i) x := h2
      linarith
    linarith
  calc
    (∫ x, φ x * (Δ u) x)
        = ∫ x, ∑ i, φ x * partialDerivative (partialDerivative u (b i)) (b i) x := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [laplacian_as_partials hu b x, mul_sum]
    _ = ∑ i, ∫ x, φ x * partialDerivative (partialDerivative u (b i)) (b i) x :=
      integral_finsetSum _ fun i _ => hIu i
    _ = ∑ i, ∫ x, u x * partialDerivative (partialDerivative φ (b i)) (b i) x :=
      sum_congr rfl fun i _ => hstep i
    _ = ∫ x, ∑ i, u x * partialDerivative (partialDerivative φ (b i)) (b i) x :=
      (integral_finsetSum _ fun i _ => hIφ i).symm
    _ = ∫ x, u x * (Δ φ) x := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [laplacian_as_partials hφ b x, mul_sum]

/-- Continuity of the asymptotic upper limit `u⁺`. -/
lemma upperLimit_continuous [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) : Continuous (upperLimit u) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  let L : ℝ := 2 * ((n : ℝ) + 3)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨ε / L, div_pos hε hL, fun y hy => ?_⟩
  rw [Real.dist_eq]
  have h1 := upperLimit_abs_sub_le hu hu_pos x y
  rw [dist_eq_norm] at hy
  calc
    |upperLimit u y - upperLimit u x| ≤ L * ‖y - x‖ := h1
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hy hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-- Continuity of the asymptotic lower limit `u⁻`. -/
lemma lowerLimit_continuous [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) : Continuous (lowerLimit u) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  let L : ℝ := 2 * ((n : ℝ) + 3)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨ε / L, div_pos hε hL, fun y hy => ?_⟩
  rw [Real.dist_eq]
  have h1 := lowerLimit_abs_sub_le hu hu_pos x y
  rw [dist_eq_norm] at hy
  calc
    |lowerLimit u y - lowerLimit u x| ≤ L * ‖y - x‖ := h1
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hy hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

private lemma laplacian_continuous_of_C2 {φ : ℝ^n → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (Δ φ) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hEq : Δ φ = fun x => ∑ i, partialDerivative (partialDerivative φ (b i)) (b i) x :=
    funext fun x => laplacian_as_partials hφ b x
  rw [hEq]
  exact continuous_finsetSum _ fun i _ =>
    partial_continuous (partial_contDiff hφ (b i)) (b i)

private lemma laplacian_hasCompactSupport {φ : ℝ^n → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) : HasCompactSupport (Δ φ) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hEq : Δ φ = fun x => ∑ i, partialDerivative (partialDerivative φ (b i)) (b i) x :=
    funext fun x => laplacian_as_partials hφ b x
  rw [hEq]
  have hsum : ∀ s : Finset (Fin n),
      HasCompactSupport (fun x => ∑ i ∈ s, partialDerivative (partialDerivative φ (b i)) (b i) x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact HasCompactSupport.zero
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (partial_compact (partial_compact hφc (b a)) (b a)).add ih
  exact hsum Finset.univ

/-- The asymptotic upper limit `u⁺` is a weak (distributional) solution of `Δ w + w - w^3 = 0`
on `ℝ^n`. -/
lemma upperLimit_weak_solution [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) {φ : ℝ^n → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    (∫ x, (upperLimit u x * (Δ φ) x + (upperLimit u x - (upperLimit u x) ^ 3) * φ x)) = 0 := by
  let e₀ : ℝ^n := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  let F : ℕ → ℝ^n → ℝ := fun k x =>
    u (x + (k : ℝ) • e₀) * (Δ φ) x +
      (u (x + (k : ℝ) • e₀) - (u (x + (k : ℝ) • e₀)) ^ 3) * φ x
  let G : ℝ^n → ℝ := fun x =>
    upperLimit u x * (Δ φ) x + (upperLimit u x - (upperLimit u x) ^ 3) * φ x
  have hΔφ_cont : Continuous (Δ φ) := laplacian_continuous_of_C2 hφ
  have hΔφ_supp : HasCompactSupport (Δ φ) := laplacian_hasCompactSupport hφ hφc
  let bound : ℝ^n → ℝ := fun x => |(Δ φ) x| + 2 * |φ x|
  have hBound : Integrable bound :=
    (hΔφ_cont.abs.integrable_of_hasCompactSupport hΔφ_supp.abs).add
      ((continuous_const.mul hφ.continuous.abs).integrable_of_hasCompactSupport
        (hφc.abs.mul_left))
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) volume := by
    have huc : Continuous (fun x : ℝ^n => u (x + (k : ℝ) • e₀)) :=
      hu.regular.continuous.comp (continuous_id.add continuous_const)
    exact ((huc.mul hΔφ_cont).add ((huc.sub (huc.pow 3)).mul hφ.continuous)).aestronglyMeasurable
  have hDom (k : ℕ) : ∀ᵐ x : ℝ^n ∂volume, ‖F k x‖ ≤ bound x := by
    refine ae_of_all _ fun x => ?_
    have hub : |u (x + (k : ℝ) • e₀)| ≤ 1 := abs_le_one_of_isBoundedSolution hu _
    have hcub : |u (x + (k : ℝ) • e₀) - (u (x + (k : ℝ) • e₀)) ^ 3| ≤ 2 := by
      calc
        |u (x + (k : ℝ) • e₀) - (u (x + (k : ℝ) • e₀)) ^ 3|
            ≤ |u (x + (k : ℝ) • e₀)| + |(u (x + (k : ℝ) • e₀)) ^ 3| := abs_sub _ _
        _ ≤ 1 + 1 ^ 3 := by
          rw [abs_pow]
          exact add_le_add hub (pow_le_pow_left₀ (abs_nonneg _) hub 3)
        _ = 2 := by norm_num
    rw [Real.norm_eq_abs]
    dsimp only [F, bound]
    calc
      |u (x + (k : ℝ) • e₀) * (Δ φ) x +
          (u (x + (k : ℝ) • e₀) - u (x + (k : ℝ) • e₀) ^ 3) * φ x|
          ≤ |u (x + (k : ℝ) • e₀) * (Δ φ) x| +
            |(u (x + (k : ℝ) • e₀) - u (x + (k : ℝ) • e₀) ^ 3) * φ x| := abs_add_le _ _
      _ = |u (x + (k : ℝ) • e₀)| * |(Δ φ) x| +
          |u (x + (k : ℝ) • e₀) - u (x + (k : ℝ) • e₀) ^ 3| * |φ x| := by
        rw [abs_mul, abs_mul]
      _ ≤ 1 * |(Δ φ) x| + 2 * |φ x| :=
        add_le_add (mul_le_mul_of_nonneg_right hub (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hcub (abs_nonneg _))
      _ = |(Δ φ) x| + 2 * |φ x| := by ring
  have hlim : ∀ᵐ x : ℝ^n ∂volume, Tendsto (fun k : ℕ => F k x) atTop (𝓝 (G x)) := by
    refine ae_of_all _ fun x => ?_
    have hux : Tendsto (fun k : ℕ => u (x + (k : ℝ) • e₀)) atTop (𝓝 (upperLimit u x)) :=
      (tendsto_line_atTop hu hu_pos x).comp tendsto_natCast_atTop_atTop
    exact (hux.mul tendsto_const_nhds).add ((hux.sub (hux.pow 3)).mul tendsto_const_nhds)
  have htend := tendsto_integral_of_dominated_convergence bound hF_meas hBound hDom hlim
  have hzero (k : ℕ) : (∫ x, F k x) = 0 := by
    let uk : ℝ^n → ℝ := fun x => u (x + (k : ℝ) • e₀)
    have huk : DeGiorgi.IsBoundedSolution uk := translate_solution hu ((k : ℝ) • e₀)
    have hgreen := green_second_identity huk.regular hφ hφc
    have hI1 : Integrable (fun x => uk x * (Δ φ) x) :=
      (integrate_compact_mul hΔφ_cont huk.regular.continuous hΔφ_supp).congr
        (ae_of_all _ fun x => mul_comm _ _)
    have hI2 : Integrable (fun x => (uk x - (uk x) ^ 3) * φ x) :=
      (integrate_compact_mul hφ.continuous
        (huk.regular.continuous.sub (huk.regular.continuous.pow 3)) hφc).congr
        (ae_of_all _ fun x => mul_comm _ _)
    have hI3 : Integrable (fun x => φ x * (Δ uk) x) := by
      have hΔuk_cont : Continuous (Δ uk) := by
        have hEq : Δ uk = fun x => (uk x) ^ 3 - uk x :=
          funext fun x => by linarith [huk.solution x]
        rw [hEq]
        exact (huk.regular.continuous.pow 3).sub huk.regular.continuous
      exact integrate_compact_mul hφ.continuous hΔuk_cont hφc
    calc
      (∫ x, F k x)
          = (∫ x, uk x * (Δ φ) x) + (∫ x, (uk x - (uk x) ^ 3) * φ x) := integral_add hI1 hI2
      _ = (∫ x, φ x * (Δ uk) x) + (∫ x, (uk x - (uk x) ^ 3) * φ x) := by rw [hgreen]
      _ = ∫ x, (φ x * (Δ uk) x + (uk x - (uk x) ^ 3) * φ x) := (integral_add hI3 hI2).symm
      _ = ∫ x, (0 : ℝ) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        linear_combination φ x * huk.solution x
      _ = 0 := integral_zero _ _
  simp_rw [hzero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- The asymptotic lower limit `u⁻` is a weak (distributional) solution of `Δ w + w - w^3 = 0`
on `ℝ^n`. -/
lemma lowerLimit_weak_solution [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) {φ : ℝ^n → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    (∫ x, (lowerLimit u x * (Δ φ) x + (lowerLimit u x - (lowerLimit u x) ^ 3) * φ x)) = 0 := by
  let e₀ : ℝ^n := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  let F : ℕ → ℝ^n → ℝ := fun k x =>
    u (x + (-(k : ℝ)) • e₀) * (Δ φ) x +
      (u (x + (-(k : ℝ)) • e₀) - (u (x + (-(k : ℝ)) • e₀)) ^ 3) * φ x
  let G : ℝ^n → ℝ := fun x =>
    lowerLimit u x * (Δ φ) x + (lowerLimit u x - (lowerLimit u x) ^ 3) * φ x
  have hΔφ_cont : Continuous (Δ φ) := laplacian_continuous_of_C2 hφ
  have hΔφ_supp : HasCompactSupport (Δ φ) := laplacian_hasCompactSupport hφ hφc
  let bound : ℝ^n → ℝ := fun x => |(Δ φ) x| + 2 * |φ x|
  have hBound : Integrable bound :=
    (hΔφ_cont.abs.integrable_of_hasCompactSupport hΔφ_supp.abs).add
      ((continuous_const.mul hφ.continuous.abs).integrable_of_hasCompactSupport
        (hφc.abs.mul_left))
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) volume := by
    have huc : Continuous (fun x : ℝ^n => u (x + (-(k : ℝ)) • e₀)) :=
      hu.regular.continuous.comp (continuous_id.add continuous_const)
    exact ((huc.mul hΔφ_cont).add ((huc.sub (huc.pow 3)).mul hφ.continuous)).aestronglyMeasurable
  have hDom (k : ℕ) : ∀ᵐ x : ℝ^n ∂volume, ‖F k x‖ ≤ bound x := by
    refine ae_of_all _ fun x => ?_
    have hub : |u (x + (-(k : ℝ)) • e₀)| ≤ 1 := abs_le_one_of_isBoundedSolution hu _
    have hcub : |u (x + (-(k : ℝ)) • e₀) - (u (x + (-(k : ℝ)) • e₀)) ^ 3| ≤ 2 := by
      calc
        |u (x + (-(k : ℝ)) • e₀) - (u (x + (-(k : ℝ)) • e₀)) ^ 3|
            ≤ |u (x + (-(k : ℝ)) • e₀)| + |(u (x + (-(k : ℝ)) • e₀)) ^ 3| := abs_sub _ _
        _ ≤ 1 + 1 ^ 3 := by
          rw [abs_pow]
          exact add_le_add hub (pow_le_pow_left₀ (abs_nonneg _) hub 3)
        _ = 2 := by norm_num
    rw [Real.norm_eq_abs]
    dsimp only [F, bound]
    calc
      |u (x + (-(k : ℝ)) • e₀) * (Δ φ) x +
          (u (x + (-(k : ℝ)) • e₀) - u (x + (-(k : ℝ)) • e₀) ^ 3) * φ x|
          ≤ |u (x + (-(k : ℝ)) • e₀) * (Δ φ) x| +
            |(u (x + (-(k : ℝ)) • e₀) - u (x + (-(k : ℝ)) • e₀) ^ 3) * φ x| := abs_add_le _ _
      _ = |u (x + (-(k : ℝ)) • e₀)| * |(Δ φ) x| +
          |u (x + (-(k : ℝ)) • e₀) - u (x + (-(k : ℝ)) • e₀) ^ 3| * |φ x| := by
        rw [abs_mul, abs_mul]
      _ ≤ 1 * |(Δ φ) x| + 2 * |φ x| :=
        add_le_add (mul_le_mul_of_nonneg_right hub (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hcub (abs_nonneg _))
      _ = |(Δ φ) x| + 2 * |φ x| := by ring
  have hlim : ∀ᵐ x : ℝ^n ∂volume, Tendsto (fun k : ℕ => F k x) atTop (𝓝 (G x)) := by
    refine ae_of_all _ fun x => ?_
    have hneg : Tendsto (fun k : ℕ => -(k : ℝ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    have hux : Tendsto (fun k : ℕ => u (x + (-(k : ℝ)) • e₀)) atTop (𝓝 (lowerLimit u x)) :=
      (tendsto_line_atBot hu hu_pos x).comp hneg
    exact (hux.mul tendsto_const_nhds).add ((hux.sub (hux.pow 3)).mul tendsto_const_nhds)
  have htend := tendsto_integral_of_dominated_convergence bound hF_meas hBound hDom hlim
  have hzero (k : ℕ) : (∫ x, F k x) = 0 := by
    let uk : ℝ^n → ℝ := fun x => u (x + (-(k : ℝ)) • e₀)
    have huk : DeGiorgi.IsBoundedSolution uk := translate_solution hu ((-(k : ℝ)) • e₀)
    have hgreen := green_second_identity huk.regular hφ hφc
    have hI1 : Integrable (fun x => uk x * (Δ φ) x) :=
      (integrate_compact_mul hΔφ_cont huk.regular.continuous hΔφ_supp).congr
        (ae_of_all _ fun x => mul_comm _ _)
    have hI2 : Integrable (fun x => (uk x - (uk x) ^ 3) * φ x) :=
      (integrate_compact_mul hφ.continuous
        (huk.regular.continuous.sub (huk.regular.continuous.pow 3)) hφc).congr
        (ae_of_all _ fun x => mul_comm _ _)
    have hI3 : Integrable (fun x => φ x * (Δ uk) x) := by
      have hΔuk_cont : Continuous (Δ uk) := by
        have hEq : Δ uk = fun x => (uk x) ^ 3 - uk x :=
          funext fun x => by linarith [huk.solution x]
        rw [hEq]
        exact (huk.regular.continuous.pow 3).sub huk.regular.continuous
      exact integrate_compact_mul hφ.continuous hΔuk_cont hφc
    calc
      (∫ x, F k x)
          = (∫ x, uk x * (Δ φ) x) + (∫ x, (uk x - (uk x) ^ 3) * φ x) := integral_add hI1 hI2
      _ = (∫ x, φ x * (Δ uk) x) + (∫ x, (uk x - (uk x) ^ 3) * φ x) := by rw [hgreen]
      _ = ∫ x, (φ x * (Δ uk) x + (uk x - (uk x) ^ 3) * φ x) := (integral_add hI3 hI2).symm
      _ = ∫ x, (0 : ℝ) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        linear_combination φ x * huk.solution x
      _ = 0 := integral_zero _ _
  simp_rw [hzero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- The asymptotic upper limit `u⁺` satisfies the linear stability inequality on `ℝ^n`. -/
lemma upperLimit_stable [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) {φ : ℝ^n → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    0 ≤ ∫ x, (‖∇ φ x‖ ^ 2 + (3 * (upperLimit u x) ^ 2 - 1) * (φ x) ^ 2) := by
  let e₀ : ℝ^n := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  let F : ℕ → ℝ^n → ℝ := fun k x =>
    ‖∇ φ x‖ ^ 2 + (3 * (u (x + (k : ℝ) • e₀)) ^ 2 - 1) * (φ x) ^ 2
  let G : ℝ^n → ℝ := fun x =>
    ‖∇ φ x‖ ^ 2 + (3 * (upperLimit u x) ^ 2 - 1) * (φ x) ^ 2
  let bound : ℝ^n → ℝ := fun x => ‖∇ φ x‖ ^ 2 + 4 * (φ x) ^ 2
  have hI_grad : Integrable (fun x => ‖∇ φ x‖ ^ 2) :=
    ((gradient_continuous hφ).norm.pow 2).integrable_of_hasCompactSupport
      ((gradient_compact hφc).mono' fun x hx => by
        apply subset_closure
        change ∇ φ x ≠ 0
        intro he
        exact hx (by simp [he]))
  have hI_φ2 : Integrable (fun x => 4 * (φ x) ^ 2) :=
    (continuous_const.mul (hφ.continuous.pow 2)).integrable_of_hasCompactSupport
      ((hφc.mul_right (f' := φ)).mono' fun x hx => by
        apply subset_closure
        change φ x * φ x ≠ 0
        intro he
        have : φ x ^ 2 = 0 := by simpa [pow_two] using he
        exact hx (by simp [this]))
  have hBound : Integrable bound := hI_grad.add hI_φ2
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) volume := by
    have huc : Continuous (fun x : ℝ^n => u (x + (k : ℝ) • e₀)) :=
      hu.regular.continuous.comp (continuous_id.add continuous_const)
    exact (((gradient_continuous hφ).norm.pow 2).add
      (((continuous_const.mul (huc.pow 2)).sub continuous_const).mul
        (hφ.continuous.pow 2))).aestronglyMeasurable
  have hDom (k : ℕ) : ∀ᵐ x : ℝ^n ∂volume, ‖F k x‖ ≤ bound x := by
    refine ae_of_all _ fun x => ?_
    have hub : |u (x + (k : ℝ) • e₀)| ≤ 1 := abs_le_one_of_isBoundedSolution hu _
    have hsq : (u (x + (k : ℝ) • e₀)) ^ 2 ≤ 1 := by
      have h1 : |u (x + (k : ℝ) • e₀)| ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hub 2
      simpa [sq_abs] using h1
    have hcoef : |3 * (u (x + (k : ℝ) • e₀)) ^ 2 - 1| ≤ 4 := by
      rw [abs_le]
      constructor <;> linarith [sq_nonneg (u (x + (k : ℝ) • e₀))]
    rw [Real.norm_eq_abs]
    dsimp only [F, bound]
    calc
      |‖∇ φ x‖ ^ 2 + (3 * (u (x + (k : ℝ) • e₀)) ^ 2 - 1) * (φ x) ^ 2|
          ≤ |‖∇ φ x‖ ^ 2| + |(3 * (u (x + (k : ℝ) • e₀)) ^ 2 - 1) * (φ x) ^ 2| := abs_add_le _ _
      _ = ‖∇ φ x‖ ^ 2 + |3 * (u (x + (k : ℝ) • e₀)) ^ 2 - 1| * (φ x) ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg ‖∇ φ x‖), abs_mul, abs_of_nonneg (sq_nonneg (φ x))]
      _ ≤ ‖∇ φ x‖ ^ 2 + 4 * (φ x) ^ 2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
  have hlim : ∀ᵐ x : ℝ^n ∂volume, Tendsto (fun k : ℕ => F k x) atTop (𝓝 (G x)) := by
    refine ae_of_all _ fun x => ?_
    have hux : Tendsto (fun k : ℕ => u (x + (k : ℝ) • e₀)) atTop (𝓝 (upperLimit u x)) :=
      (tendsto_line_atTop hu hu_pos x).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.add
      (((tendsto_const_nhds.mul (hux.pow 2)).sub tendsto_const_nhds).mul tendsto_const_nhds)
  have htend := tendsto_integral_of_dominated_convergence bound hF_meas hBound hDom hlim
  exact ge_of_tendsto htend (Eventually.of_forall fun k =>
    stable_of_pos_deriv (translate_solution hu ((k : ℝ) • e₀))
      (translate_pos hu hu_pos ((k : ℝ) • e₀)) hφ hφc)

/-- The asymptotic lower limit `u⁻` satisfies the linear stability inequality on `ℝ^n`. -/
lemma lowerLimit_stable [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) {φ : ℝ^n → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    0 ≤ ∫ x, (‖∇ φ x‖ ^ 2 + (3 * (lowerLimit u x) ^ 2 - 1) * (φ x) ^ 2) := by
  let e₀ : ℝ^n := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  let F : ℕ → ℝ^n → ℝ := fun k x =>
    ‖∇ φ x‖ ^ 2 + (3 * (u (x + (-(k : ℝ)) • e₀)) ^ 2 - 1) * (φ x) ^ 2
  let G : ℝ^n → ℝ := fun x =>
    ‖∇ φ x‖ ^ 2 + (3 * (lowerLimit u x) ^ 2 - 1) * (φ x) ^ 2
  let bound : ℝ^n → ℝ := fun x => ‖∇ φ x‖ ^ 2 + 4 * (φ x) ^ 2
  have hI_grad : Integrable (fun x => ‖∇ φ x‖ ^ 2) :=
    ((gradient_continuous hφ).norm.pow 2).integrable_of_hasCompactSupport
      ((gradient_compact hφc).mono' fun x hx => by
        apply subset_closure
        change ∇ φ x ≠ 0
        intro he
        exact hx (by simp [he]))
  have hI_φ2 : Integrable (fun x => 4 * (φ x) ^ 2) :=
    (continuous_const.mul (hφ.continuous.pow 2)).integrable_of_hasCompactSupport
      ((hφc.mul_right (f' := φ)).mono' fun x hx => by
        apply subset_closure
        change φ x * φ x ≠ 0
        intro he
        have : φ x ^ 2 = 0 := by simpa [pow_two] using he
        exact hx (by simp [this]))
  have hBound : Integrable bound := hI_grad.add hI_φ2
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) volume := by
    have huc : Continuous (fun x : ℝ^n => u (x + (-(k : ℝ)) • e₀)) :=
      hu.regular.continuous.comp (continuous_id.add continuous_const)
    exact (((gradient_continuous hφ).norm.pow 2).add
      (((continuous_const.mul (huc.pow 2)).sub continuous_const).mul
        (hφ.continuous.pow 2))).aestronglyMeasurable
  have hDom (k : ℕ) : ∀ᵐ x : ℝ^n ∂volume, ‖F k x‖ ≤ bound x := by
    refine ae_of_all _ fun x => ?_
    have hub : |u (x + (-(k : ℝ)) • e₀)| ≤ 1 := abs_le_one_of_isBoundedSolution hu _
    have hsq : (u (x + (-(k : ℝ)) • e₀)) ^ 2 ≤ 1 := by
      have h1 : |u (x + (-(k : ℝ)) • e₀)| ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hub 2
      simpa [sq_abs] using h1
    have hcoef : |3 * (u (x + (-(k : ℝ)) • e₀)) ^ 2 - 1| ≤ 4 := by
      rw [abs_le]
      constructor <;> linarith [sq_nonneg (u (x + (-(k : ℝ)) • e₀))]
    rw [Real.norm_eq_abs]
    dsimp only [F, bound]
    calc
      |‖∇ φ x‖ ^ 2 + (3 * (u (x + (-(k : ℝ)) • e₀)) ^ 2 - 1) * (φ x) ^ 2|
          ≤ |‖∇ φ x‖ ^ 2| + |(3 * (u (x + (-(k : ℝ)) • e₀)) ^ 2 - 1) * (φ x) ^ 2| := abs_add_le _ _
      _ = ‖∇ φ x‖ ^ 2 + |3 * (u (x + (-(k : ℝ)) • e₀)) ^ 2 - 1| * (φ x) ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg ‖∇ φ x‖), abs_mul, abs_of_nonneg (sq_nonneg (φ x))]
      _ ≤ ‖∇ φ x‖ ^ 2 + 4 * (φ x) ^ 2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
  have hlim : ∀ᵐ x : ℝ^n ∂volume, Tendsto (fun k : ℕ => F k x) atTop (𝓝 (G x)) := by
    refine ae_of_all _ fun x => ?_
    have hneg : Tendsto (fun k : ℕ => -(k : ℝ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    have hux : Tendsto (fun k : ℕ => u (x + (-(k : ℝ)) • e₀)) atTop (𝓝 (lowerLimit u x)) :=
      (tendsto_line_atBot hu hu_pos x).comp hneg
    exact tendsto_const_nhds.add
      (((tendsto_const_nhds.mul (hux.pow 2)).sub tendsto_const_nhds).mul tendsto_const_nhds)
  have htend := tendsto_integral_of_dominated_convergence bound hF_meas hBound hDom hlim
  exact ge_of_tendsto htend (Eventually.of_forall fun k =>
    stable_of_pos_deriv (translate_solution hu ((-(k : ℝ)) • e₀))
      (translate_pos hu hu_pos ((-(k : ℝ)) • e₀)) hφ hφc)

private noncomputable def baseBump (n : ℕ) : ContDiffBump (0 : ℝ^n) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def cutoff (n : ℕ) (r : ℝ) (x : ℝ^n) : ℝ :=
  baseBump n (r⁻¹ • x)

private lemma cutoff_smooth (n : ℕ) (r : ℝ) : ContDiff ℝ 1 (cutoff n r) :=
  (baseBump n).contDiff.comp (contDiff_id.const_smul _)

private lemma cutoff_compact {r : ℝ} (hr : 0 < r) : HasCompactSupport (cutoff n r) :=
  (baseBump n).hasCompactSupport.comp_smul (inv_ne_zero hr.ne')

private lemma cutoff_bounds (r : ℝ) (x : ℝ^n) : 0 ≤ cutoff n r x ∧ cutoff n r x ≤ 1 :=
  ⟨(baseBump n).nonneg, (baseBump n).le_one⟩

private lemma cutoff_one {r : ℝ} (hr : 0 < r) {x : ℝ^n}
    (hx : x ∈ closedBall (0 : ℝ^n) r) : cutoff n r x = 1 := by
  apply (baseBump n).one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
    inv_mul_eq_div, div_le_iff₀ hr, show (baseBump n).rIn = 1 from rfl, one_mul]
  exact mem_closedBall_zero_iff.mp hx

private lemma cutoff_zero {r : ℝ} (hr : 0 < r) {x : ℝ^n}
    (hx : x ∉ closedBall (0 : ℝ^n) (2 * r)) : cutoff n r x = 0 := by
  apply (baseBump n).zero_of_le_dist
  change 2 ≤ dist (r⁻¹ • x) 0
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
    inv_mul_eq_div, le_div_iff₀ hr]
  exact le_of_lt (lt_of_not_ge (fun he => hx (mem_closedBall_zero_iff.mpr he)))

private lemma gradient_zero_of_cutoff_zero {r : ℝ} {x : ℝ^n} (h : cutoff n r x = 0) :
    ∇ (cutoff n r) x = 0 := by
  have hmin : IsLocalMin (cutoff n r) x :=
    Eventually.of_forall fun y => by rw [h]; exact (cutoff_bounds r y).1
  simp [gradient, hmin.fderiv_eq_zero]

private lemma norm_gradient (f : ℝ^n → ℝ) (x : ℝ^n) : ‖∇ f x‖ = ‖fderiv ℝ f x‖ :=
  (InnerProductSpace.toDual ℝ (ℝ^n)).symm.norm_map _

private lemma cutoff_fderiv (r : ℝ) (x : ℝ^n) :
    fderiv ℝ (cutoff n r) x =
      (fderiv ℝ (fun y : ℝ^n => baseBump n y) (r⁻¹ • x)).comp
        (r⁻¹ • ContinuousLinearMap.id ℝ (ℝ^n)) := by
  let L : ℝ^n →L[ℝ] ℝ^n := r⁻¹ • ContinuousLinearMap.id ℝ (ℝ^n)
  have hdiff : Differentiable ℝ (fun y : ℝ^n => baseBump n y) :=
    ((baseBump n).contDiff (n := 1)).differentiable (by norm_num)
  exact ((hdiff (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv

private lemma cutoff_gradient_norm {r : ℝ} (hr : 0 < r) (M : ℝ)
    (hM : ∀ x : ℝ^n, ‖fderiv ℝ (fun y : ℝ^n => baseBump n y) x‖ ≤ M)
    (x : ℝ^n) : ‖∇ (cutoff n r) x‖ ≤ M / r := by
  rw [norm_gradient, cutoff_fderiv]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, div_eq_mul_inv]
  have hid : ‖ContinuousLinearMap.id ℝ (ℝ^n)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h1 : r⁻¹ * ‖ContinuousLinearMap.id ℝ (ℝ^n)‖ ≤ r⁻¹ := by
    simpa using mul_le_mul_of_nonneg_left hid (inv_nonneg.mpr hr.le)
  exact mul_le_mul (hM (r⁻¹ • x)) h1 (by positivity) ((norm_nonneg _).trans (hM 0))

/-- Instability of small values: any continuous function satisfying the Allen-Cahn stability
inequality on `ℝ^n` must exceed `√(1/3)` in supremum norm (`∀ c < 1/3, ∃ x, c < (v x)^2`). -/
lemma exists_sq_gt_of_stable {v : ℝ^n → ℝ} (hv_cont : Continuous v)
    (hv_stab : ∀ φ : ℝ^n → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      0 ≤ ∫ x, (‖∇ φ x‖ ^ 2 + (3 * (v x) ^ 2 - 1) * (φ x) ^ 2))
    {c : ℝ} (hc : c < 1 / 3) : ∃ x : ℝ^n, c < (v x) ^ 2 := by
  by_contra! hle
  let δ : ℝ := 1 - 3 * c
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨M, hM⟩ := ((baseBump n).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (((baseBump n).contDiff (n := 1)).continuous_fderiv one_ne_zero)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hvol1_pos : 0 < volume.real (ball (0 : ℝ^n) 1) := by
    have hlt : volume (ball (0 : ℝ^n) 1) < ⊤ :=
      (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top
    have hpos : 0 < volume (ball (0 : ℝ^n) 1) :=
      Metric.measure_ball_pos volume (0 : ℝ^n) (by norm_num)
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  let r : ℝ := Real.sqrt (M ^ 2 * (2 : ℝ) ^ n / δ + 1)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = M ^ 2 * (2 : ℝ) ^ n / δ + 1 := Real.sq_sqrt (by positivity)
  let φ : ℝ^n → ℝ := cutoff n r
  have hφ : ContDiff ℝ 1 φ := cutoff_smooth n r
  have hφc : HasCompactSupport φ := cutoff_compact hr_pos
  have hstab := hv_stab φ hφ hφc
  have hI_grad : Integrable (fun x => ‖∇ φ x‖ ^ 2) :=
    ((gradient_continuous hφ).norm.pow 2).integrable_of_hasCompactSupport
      ((gradient_compact hφc).mono' fun x hx => by
        apply subset_closure
        change ∇ φ x ≠ 0
        intro he
        exact hx (by simp [he]))
  have hI_φ2 : Integrable (fun x => (φ x) ^ 2) :=
    (hφ.continuous.pow 2).integrable_of_hasCompactSupport
      ((hφc.mul_right (f' := φ)).mono' fun x hx => by
        apply subset_closure
        change φ x * φ x ≠ 0
        intro he
        have : φ x ^ 2 = 0 := by simpa [pow_two] using he
        exact hx (by simp [this]))
  have hI_pot : Integrable (fun x => (3 * (v x) ^ 2 - 1) * (φ x) ^ 2) :=
    (((continuous_const.mul (hv_cont.pow 2)).sub continuous_const).mul
      (hφ.continuous.pow 2)).integrable_of_hasCompactSupport
        ((hφc.mul_right (f' := φ)).mono' fun x hx => by
          apply subset_closure
          change φ x * φ x ≠ 0
          intro he
          have : φ x ^ 2 = 0 := by simpa [pow_two] using he
          exact hx (by simp [this]))
  have hpot_le : (∫ x, (3 * (v x) ^ 2 - 1) * (φ x) ^ 2) ≤ -δ * ∫ x, (φ x) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono hI_pot (hI_φ2.const_mul (-δ)) fun x => ?_
    have hcoef : 3 * (v x) ^ 2 - 1 ≤ -δ := by dsimp [δ]; linarith [hle x]
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have hvol_scale (s : ℝ) (hs : 0 ≤ s) :
      volume.real (closedBall (0 : ℝ^n) s) = s ^ n * volume.real (ball (0 : ℝ^n) 1) := by
    have h := Measure.addHaar_closedBall volume (0 : ℝ^n) hs
    rw [finrank_euclideanSpace_fin] at h
    unfold Measure.real
    rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hs n)]
  have hmass_ge : r ^ n * volume.real (ball (0 : ℝ^n) 1) ≤ ∫ x, (φ x) ^ 2 := by
    have h1 : (∫ x in closedBall (0 : ℝ^n) r, (φ x) ^ 2) ≤ ∫ x, (φ x) ^ 2 :=
      setIntegral_le_integral hI_φ2 (ae_of_all _ fun x => sq_nonneg _)
    have h2 : (∫ x in closedBall (0 : ℝ^n) r, (φ x) ^ 2) =
        volume.real (closedBall (0 : ℝ^n) r) := by
      have hcongr : (∫ x in closedBall (0 : ℝ^n) r, (φ x) ^ 2) =
          ∫ _ in closedBall (0 : ℝ^n) r, (1 : ℝ) :=
        setIntegral_congr_fun measurableSet_closedBall fun x hx => by
          dsimp only [φ]
          rw [cutoff_one hr_pos hx, one_pow]
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_one]
    rw [h2, hvol_scale r hr_pos.le] at h1
    exact h1
  have hgrad_le : (∫ x, ‖∇ φ x‖ ^ 2) ≤
      (M / r) ^ 2 * ((2 * r) ^ n * volume.real (ball (0 : ℝ^n) 1)) := by
    have hsupp : (∫ x, ‖∇ φ x‖ ^ 2) =
        ∫ x in closedBall (0 : ℝ^n) (2 * r), ‖∇ φ x‖ ^ 2 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      have hz := gradient_zero_of_cutoff_zero (cutoff_zero hr_pos hx)
      simp [φ, hz]
    rw [hsupp, ← hvol_scale (2 * r) (by positivity)]
    have hle_set : (∫ x in closedBall (0 : ℝ^n) (2 * r), ‖∇ φ x‖ ^ 2) ≤
        ∫ _ in closedBall (0 : ℝ^n) (2 * r), (M / r) ^ 2 := by
      refine setIntegral_mono_on hI_grad.integrableOn
        (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
        measurableSet_closedBall fun x _ => ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (cutoff_gradient_norm hr_pos M hM x) 2
    rw [setIntegral_const, smul_eq_mul] at hle_set
    rwa [mul_comm (volume.real _)] at hle_set
  have hcomb : (∫ x, (‖∇ φ x‖ ^ 2 + (3 * (v x) ^ 2 - 1) * (φ x) ^ 2)) ≤
      ((M / r) ^ 2 * (2 : ℝ) ^ n - δ) * (r ^ n * volume.real (ball (0 : ℝ^n) 1)) := by
    rw [integral_add hI_grad hI_pot]
    have hpow : (2 * r) ^ n = (2 : ℝ) ^ n * r ^ n := mul_pow 2 r n
    rw [hpow] at hgrad_le
    nlinarith [hgrad_le, hpot_le, hmass_ge]
  have hneg_coef : (M / r) ^ 2 * (2 : ℝ) ^ n - δ < 0 := by
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    have h1 : (M / r) ^ 2 * (2 : ℝ) ^ n = M ^ 2 * (2 : ℝ) ^ n / r ^ 2 := by ring
    rw [h1, sub_lt_zero, div_lt_iff₀ hr2_pos, hr_sq]
    have hmul : δ * (M ^ 2 * (2 : ℝ) ^ n / δ + 1) = M ^ 2 * (2 : ℝ) ^ n + δ := by
      field_simp [hδ.ne']
    linarith
  have hpos_vol : 0 < r ^ n * volume.real (ball (0 : ℝ^n) 1) :=
    mul_pos (pow_pos hr_pos n) hvol1_pos
  have hlt0 : ((M / r) ^ 2 * (2 : ℝ) ^ n - δ) *
      (r ^ n * volume.real (ball (0 : ℝ^n) 1)) < 0 :=
    mul_neg_of_neg_of_pos hneg_coef hpos_vol
  linarith

/-- The asymptotic upper limit `u⁺` cannot stay strictly below `√(1/3)` in absolute value
(in particular, `u⁺` is never identically `0`). -/
lemma exists_upperLimit_sq_gt [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) {c : ℝ} (hc : c < 1 / 3) :
    ∃ x : ℝ^n, c < (upperLimit u x) ^ 2 :=
  exists_sq_gt_of_stable (upperLimit_continuous hu hu_pos)
    (fun _ hφ hφc => upperLimit_stable hu hu_pos hφ hφc) hc

/-- The asymptotic lower limit `u⁻` cannot stay strictly below `√(1/3)` in absolute value
(in particular, `u⁻` is never identically `0`). -/
lemma exists_lowerLimit_sq_gt [NeZero n] {u : ℝ^n → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) {c : ℝ} (hc : c < 1 / 3) :
    ∃ x : ℝ^n, c < (lowerLimit u x) ^ 2 :=
  exists_sq_gt_of_stable (lowerLimit_continuous hu hu_pos)
    (fun _ hφ hφc => lowerLimit_stable hu hu_pos hφ hφc) hc

end WeakAndStability

/- ### Section 6: Dimension 8 reduction and remaining deep/open lemmas -/

section DimEight

/-- OPEN CORE (one-sided lower bound): in dimension 8, the supremum along every line in the first
coordinate direction of a bounded monotone solution is at least `1`. The matching upper bound `≤ 1`
is proved by `ciSup_line_le_one`, and the `-1` limit at `-∞` follows by point reflection. -/
lemma sup_ge_one
    {u : ℝ^8 → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : ℝ^8) :
    1 ≤ (⨆ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ))) := by
  sorry

/-- The supremum along every first-coordinate line is `1`. -/
lemma sup_eq_one
    {u : ℝ^8 → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : ℝ^8) :
    (⨆ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ))) = 1 :=
  le_antisymm (ciSup_line_le_one hu x) (sup_ge_one hu hu_pos x)

/-- The limit at plus infinity along the first coordinate is `1`. -/
lemma limit_atTop
    {u : ℝ^8 → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : ℝ^8) :
    Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ))) atTop (𝓝 1) := by
  have h := tendsto_line_atTop hu hu_pos x
  rwa [sup_eq_one hu hu_pos x] at h

/-- The limit at minus infinity along the first coordinate is `-1` by point reflection. -/
lemma limit_atBot
    {u : ℝ^8 → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : ℝ^8) :
    Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ))) atBot (𝓝 (-1)) := by
  have h := limit_atTop (reflect_solution hu) (reflect_pos hu hu_pos) (-x)
  have h2 := h.neg.comp tendsto_neg_atBot_atTop
  refine h2.congr fun t => ?_
  simp only [Function.comp_apply, Pi.neg_apply, negCLM_apply, neg_neg]
  congr 1
  module

/-- Savin's theorem in dimension 8 (Annals of Math. 169, 2009) in one-dimensional symmetry form:
a bounded monotone solution tending to `1` and `-1` as the first coordinate tends to `+∞` and `-∞`
has constant derivative quotients. Known, not yet formalized. -/
lemma savin_eight_quotients
    (u : ℝ^8 → ℝ) (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : ℝ^8,
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ))) atBot (𝓝 (-1))) :
    ∃ c : Fin 8 → ℝ, ∀ x (i : Fin 8), fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)) =
      c i * fderiv ℝ u x (EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) := by
  sorry

/-- Savin's theorem in dimension 8 in hyperplane level-set form. -/
lemma savin_eight
    (u : ℝ^8 → ℝ) (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : ℝ^8,
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 8) (1 : ℝ))) atBot (𝓝 (-1))) :
    DeGiorgi.HasHyperplaneLevelSets u := by
  obtain ⟨c, hc⟩ := savin_eight_quotients u hu hu_pos hlim
  have hud : Differentiable ℝ u := hu.regular.differentiable (by norm_num)
  have hv : ∀ x, 0 < fderiv ℝ u x (EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) := by
    intro x
    simpa only [(hud x).lineDeriv_eq_fderiv] using hu_pos x
  exact hyperplanes_of_constant_quotient u hud hv c hc

/-- Dimension 8 conclusion assembled from Savin's theorem and the one-sided limit lemma. -/
lemma deGiorgi_eight : DeGiorgi.DeGiorgi_conclusion 8 := by
  intro u ⟨hu_sol, hu_pos⟩
  exact savin_eight u hu_sol hu_pos
    (fun x => ⟨limit_atTop hu_sol hu_pos x, limit_atBot hu_sol hu_pos x⟩)

end DimEight

end DGLe8Aux

theorem OMA.solution : type_of% @DeGiorgi.DeGiorgi_le_eight := by
  intro n _ hn
  exact DGLe8Aux.deGiorgi_of_le hn DGLe8Aux.deGiorgi_eight
