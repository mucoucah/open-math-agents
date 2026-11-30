import OMAStatements.S_wp_regularity_of_solutions_of_euler_equations
-- Problem: Regularity of solutions of Euler equations
-- Upstream: formal-conjectures statements/wp-regularity-of-solutions-of-euler-equations.lean:0 (declaration OMA.S_wp_regularity_of_solutions_of_euler_equations.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- STATUS (partial, relay leg 2, 29 Nov 2026): the file compiles; the single open lemma is
-- OMA.EulerAux.euler_breakdown_core (finite time breakdown for smooth Schwartz data), which is
-- equivalent to the negation of the target. All other lemmas are proved: bridges to Mathlib
-- Schwartz maps and to the trace form of the divergence, symmetries of the solution class,
-- the pressure Poisson equation, local and relative energy balances, and energy conservation
-- up to the flux through cutoffs.

namespace OMA.EulerAux

open OMA.S_wp_regularity_of_solutions_of_euler_equations MeasureTheory
open scoped ContDiff

/-- Schwartz decay of the data gives finite kinetic energy. -/
lemma memLp_of_decay (u₀ : Vec → Vec) (h : InitialVelocityConditionDecay u₀) :
    MemLp (fun x => ‖u₀ x‖) 2 (volume : Measure Vec) := by
  obtain ⟨C, hC⟩ := h.decay 0 2
  have hcont : Continuous fun x => ‖u₀ x‖ := h.smooth.continuous.norm
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  have hint : Integrable (fun x : Vec => C ^ 2 * (1 + ‖x‖) ^ (-(4 : ℝ))) volume := by
    refine (integrable_one_add_norm ?_).const_mul _
    rw [finrank_euclideanSpace_fin]
    norm_num
  refine hint.mono' (hcont.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have h1 : (0 : ℝ) < 1 + ‖x‖ := by positivity
  have hb := hC x
  rw [norm_iteratedFDeriv_zero, Real.rpow_two] at hb
  have e2 : (1 + ‖x‖) ^ (-(4 : ℝ)) = ((1 + ‖x‖) ^ 4)⁻¹ := by
    rw [Real.rpow_neg h1.le]
    congr 1
    exact_mod_cast Real.rpow_natCast (1 + ‖x‖) 4
  rw [norm_pow, norm_norm, e2]
  calc ‖u₀ x‖ ^ 2 ≤ (C / (1 + ‖x‖) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = C ^ 2 * ((1 + ‖x‖) ^ 4)⁻¹ := by
        rw [div_pow, div_eq_mul_inv]
        congr 2
        ring

/-- Bridge to Mathlib Schwartz space: a Schwartz map with vanishing divergence is admissible
initial data for this statement. -/
lemma ivcd_of_schwartz (f : SchwartzMap Vec Vec) (hdiv : ∀ x : Vec, divergence (⇑f) x = 0) :
    InitialVelocityConditionDecay (⇑f) := by
  refine ⟨hdiv, f.smooth', fun m K => ?_⟩
  set k : ℕ := ⌈K⌉₊ with hk
  set C0 : ℝ := 2 ^ k * ((Finset.Iic (k, m)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f with hC0
  refine ⟨C0, fun x => ?_⟩
  have hb : (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ m (⇑f) x‖ ≤ C0 :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, m)) le_rfl le_rfl f x
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := by
    have := norm_nonneg x
    linarith
  have hpos : (0 : ℝ) < 1 + ‖x‖ := by positivity
  have hC0nn : 0 ≤ C0 := le_trans (by positivity) hb
  have hpk : (0 : ℝ) < (1 + ‖x‖) ^ k := by positivity
  have hle : (1 + ‖x‖) ^ K ≤ (1 + ‖x‖) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil K)
  calc ‖iteratedFDeriv ℝ m (⇑f) x‖ ≤ C0 / (1 + ‖x‖) ^ k := by
        rw [le_div_iff₀ hpk, mul_comm]
        exact hb
    _ ≤ C0 / (1 + ‖x‖) ^ K :=
        div_le_div_of_nonneg_left hC0nn (Real.rpow_pos_of_pos hpos K) hle

/-- Conversely, admissible initial data is (the underlying function of) a Schwartz map. -/
lemma schwartz_of_ivcd (u₀ : Vec → Vec) (h : InitialVelocityConditionDecay u₀) :
    ∃ f : SchwartzMap Vec Vec, ∀ x : Vec, f x = u₀ x := by
  refine ⟨⟨u₀, h.smooth, fun k n => ?_⟩, fun x => rfl⟩
  obtain ⟨C, hC⟩ := h.decay n (k : ℝ)
  refine ⟨C, fun x => ?_⟩
  have hpos : (0 : ℝ) < 1 + ‖x‖ := by positivity
  have hpk : (0 : ℝ) < (1 + ‖x‖) ^ k := by positivity
  have hb := hC x
  rw [Real.rpow_natCast, le_div_iff₀ hpk] at hb
  have hxk : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k :=
    pow_le_pow_left₀ (norm_nonneg x) (by linarith) k
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n u₀ x‖
      ≤ (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n u₀ x‖ :=
        mul_le_mul_of_nonneg_right hxk (norm_nonneg _)
    _ ≤ C := by rw [mul_comm]; exact hb

/-- Steady data: if the convective term of the data is minus a smooth gradient, then the
time independent field is a global smooth finite energy solution. This covers only a thin
class of data (for instance zero data); it is not the general theorem. -/
lemma steady_solution (u₀ : Vec → Vec) (h : InitialVelocityConditionDecay u₀)
    (q : Vec → ℝ) (hq : ContDiff ℝ ∞ q)
    (hst : ∀ x, fderiv ℝ u₀ x (u₀ x) = -gradient q x) :
    EulerGlobalSmoothSolution u₀ (fun x _ => u₀ x) (fun x _ => q x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t _
    have hd : derivWithin (fun _ : ℝ => u₀ x) (Set.Ici 0) t = 0 := by simp
    show derivWithin (fun _ : ℝ => u₀ x) (Set.Ici 0) t + fderiv ℝ u₀ x (u₀ x) = -gradient q x
    rw [hd, zero_add]
    exact hst x
  · intro x t _
    exact h.div_free x
  · intro x
    rfl
  · exact (h.smooth.comp contDiff_fst).contDiffOn
  · exact (hq.comp contDiff_fst).contDiffOn
  · intro t _
    exact memLp_of_decay u₀ h
  · exact ⟨(∫ x : Vec, ‖u₀ x‖ ^ 2) + 1, fun t _ => lt_add_one _⟩

/-- Time slices of a field that is smooth on the closed space time half space are smooth. -/
lemma slice_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Vec → ℝ → F)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Set.univ ×ˢ Set.Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (fun x => w x t) := by
  have h1 : ContDiff ℝ ∞ (fun x : Vec => (x, t)) := contDiff_id.prodMk contDiff_const
  have h2 := hw.comp (s := Set.univ) h1.contDiffOn (fun x _ => ⟨Set.mem_univ _, ht⟩)
  exact contDiffOn_univ.1 h2

/-- Bridge to the formal-conjectures convention (NavierStokes.divergence is the trace of the
derivative): for a differentiable field the diagonal sum used in this statement is that trace. -/
lemma divergence_eq_trace (v : Vec → Vec) (x : Vec) (hv : DifferentiableAt ℝ v x) :
    divergence v x = LinearMap.trace ℝ Vec (fderiv ℝ v x : Vec →ₗ[ℝ] Vec) := by
  have hcomp : ∀ i : Fin 3, fderiv ℝ (fun y => v y i) x
      = (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).comp (fderiv ℝ v x) := fun i =>
    ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).hasFDerivAt.comp x hv.hasFDerivAt).fderiv
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  unfold divergence
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, hcomp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- Admissible initial data, with the divergence written as a trace (formal-conjectures
convention). Lossless: an equivalence. -/
lemma ivcd_iff_trace_form (u₀ : Vec → Vec) :
    InitialVelocityConditionDecay u₀ ↔
      ((∀ x, LinearMap.trace ℝ Vec (fderiv ℝ u₀ x : Vec →ₗ[ℝ] Vec) = 0) ∧
      ContDiff ℝ ∞ u₀ ∧
      (∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x : Vec,
        ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖) ^ K)) := by
  constructor
  · intro h
    refine ⟨fun x => ?_, h.smooth, h.decay⟩
    rw [← divergence_eq_trace u₀ x ((h.smooth.differentiable (by simp)) x)]
    exact h.div_free x
  · rintro ⟨hdiv, hsm, hdec⟩
    refine ⟨fun x => ?_, hsm, hdec⟩
    rw [divergence_eq_trace u₀ x ((hsm.differentiable (by simp)) x)]
    exact hdiv x

/-- Global smooth finite energy solutions, with the divergence written as a trace
(formal-conjectures convention). Lossless: an equivalence. -/
lemma solution_iff_trace_form (u₀ : Vec → Vec) (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ) :
    EulerGlobalSmoothSolution u₀ v p ↔
      ((∀ x : Vec, ∀ t ≥ 0, derivWithin (v x ·) (Set.Ici 0) t
          + fderiv ℝ (v · t) x (v x t) = -gradient (p · t) x) ∧
        (∀ x : Vec, ∀ t ≥ 0,
          LinearMap.trace ℝ Vec (fderiv ℝ (v · t) x : Vec →ₗ[ℝ] Vec) = 0) ∧
        (∀ x : Vec, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (Function.uncurry v) (Set.univ ×ˢ Set.Ici 0) ∧
        ContDiffOn ℝ ∞ (Function.uncurry p) (Set.univ ×ˢ Set.Ici 0) ∧
        (∀ t ≥ 0, MemLp (fun x => ‖v x t‖) 2 (volume : Measure Vec)) ∧
        ∃ E : ℝ, ∀ t ≥ 0, (∫ x : Vec, ‖v x t‖ ^ 2) < E) := by
  constructor
  · intro h
    refine ⟨h.euler, fun x t ht => ?_, h.initial_condition, h.velocity_smooth,
      h.pressure_smooth, h.integrable, h.globally_bounded_energy⟩
    have hd : DifferentiableAt ℝ (fun y => v y t) x :=
      ((slice_contDiff v h.velocity_smooth t ht).differentiable (by simp)) x
    rw [← divergence_eq_trace (fun y => v y t) x hd]
    exact h.div_free x t ht
  · rintro ⟨he, hdiv, hic, hvs, hps, hint, hen⟩
    refine ⟨he, fun x t ht => ?_, hic, hvs, hps, hint, hen⟩
    have hd : DifferentiableAt ℝ (fun y => v y t) x :=
      ((slice_contDiff v hvs t ht).differentiable (by simp)) x
    rw [divergence_eq_trace (fun y => v y t) x hd]
    exact hdiv x t ht

/-- Divergence of a scalar multiple of a field differentiable at the point. -/
lemma divergence_const_smul (w : Vec → Vec) (c : ℝ) (x : Vec) (hw : DifferentiableAt ℝ w x) :
    divergence (fun y => c • w y) x = c * divergence w x := by
  unfold divergence
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : DifferentiableAt ℝ (fun y => w y i) x :=
    ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).differentiableAt).comp x hw
  have he : (fun y => (c • w y) i) = fun y => c * w y i := by
    funext y
    simp
  rw [he, fderiv_const_mul hi]
  simp

/-- Scalar multiples of admissible initial data are admissible. -/
lemma ivcd_smul (u₀ : Vec → Vec) (c : ℝ) (h : InitialVelocityConditionDecay u₀) :
    InitialVelocityConditionDecay (fun x => c • u₀ x) := by
  refine ⟨fun x => ?_, h.smooth.const_smul c, fun m K => ?_⟩
  · rw [divergence_const_smul u₀ c x ((h.smooth.differentiable (by simp)) x), h.div_free x,
      mul_zero]
  · obtain ⟨C, hC⟩ := h.decay m K
    refine ⟨|c| * C, fun x => ?_⟩
    rw [iteratedFDeriv_const_smul_apply' ((h.smooth.of_le (by exact_mod_cast le_top)).contDiffAt),
      norm_smul, Real.norm_eq_abs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)

/-- Amplitude scaling symmetry of the Euler system: if (v, p) is a global smooth finite energy
solution with data u₀, then for c > 0 the pair (c v(x, c t), c^2 p(x, c t)) is one with data c u₀. -/
lemma solution_scale (u₀ : Vec → Vec) (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (h : EulerGlobalSmoothSolution u₀ v p) :
    EulerGlobalSmoothSolution (fun x => c • u₀ x) (fun x t => c • v x (c * t))
      (fun x t => c ^ 2 * p x (c * t)) := by
  have hmap : ContDiff ℝ ∞ (fun q : Vec × ℝ => (q.1, c * q.2)) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hmaps : Set.MapsTo (fun q : Vec × ℝ => (q.1, c * q.2)) (Set.univ ×ˢ Set.Ici 0)
      (Set.univ ×ˢ Set.Ici 0) := fun q hq => ⟨Set.mem_univ _, mul_nonneg hc.le hq.2⟩
  refine ⟨fun x t ht => ?_, fun x t ht => ?_, fun x => ?_, ?_, ?_, fun t ht => ?_, ?_⟩
  · have hct : 0 ≤ c * t := mul_nonneg hc.le ht
    show derivWithin (fun s => c • v x (c * s)) (Set.Ici 0) t
      + fderiv ℝ (fun y => c • v y (c * t)) x (c • v x (c * t))
      = -gradient (fun y => c ^ 2 * p y (c * t)) x
    have hv1 : DifferentiableWithinAt ℝ (fun s => v x s) (Set.Ici 0) (c * t) := by
      have h2 := h.velocity_smooth.comp (s := Set.Ici 0)
        (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun s hs => ⟨Set.mem_univ _, hs⟩ : Set.MapsTo (fun s : ℝ => (x, s)) (Set.Ici 0)
          (Set.univ ×ˢ Set.Ici 0))
      exact h2.differentiableOn (by simp) (c * t) hct
    have hinner : HasDerivWithinAt (fun s : ℝ => c * s) c (Set.Ici 0) t := by
      simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt
    have hcomp := (hv1.hasDerivWithinAt.scomp t hinner
      (fun s hs => mul_nonneg hc.le hs)).const_smul c
    have hD : derivWithin (fun s => c • v x (c * s)) (Set.Ici 0) t
        = c • (c • derivWithin (fun s => v x s) (Set.Ici 0) (c * t)) :=
      hcomp.derivWithin (uniqueDiffOn_Ici 0 t ht)
    have hvd : DifferentiableAt ℝ (fun y => v y (c * t)) x :=
      ((slice_contDiff v h.velocity_smooth (c * t) hct).differentiable (by simp)) x
    have hpd : DifferentiableAt ℝ (fun y => p y (c * t)) x :=
      ((slice_contDiff p h.pressure_smooth (c * t) hct).differentiable (by simp)) x
    have hF : fderiv ℝ (fun y => c • v y (c * t)) x
        = c • fderiv ℝ (fun y => v y (c * t)) x := fderiv_fun_const_smul hvd c
    have hG : gradient (fun y => c ^ 2 * p y (c * t)) x
        = c ^ 2 • gradient (fun y => p y (c * t)) x := by
      unfold gradient
      rw [fderiv_const_mul hpd, map_smul]
    have he := h.euler x (c * t) hct
    rw [hD, hF, hG]
    rw [smul_apply, map_smul, smul_smul, smul_smul, ← smul_add, he,
      smul_neg, sq]
  · have hct : 0 ≤ c * t := mul_nonneg hc.le ht
    have hvd : DifferentiableAt ℝ (fun y => v y (c * t)) x :=
      ((slice_contDiff v h.velocity_smooth (c * t) hct).differentiable (by simp)) x
    show divergence (fun y => c • v y (c * t)) x = 0
    rw [divergence_const_smul _ c x hvd, h.div_free x (c * t) hct, mul_zero]
  · show c • v x (c * 0) = c • u₀ x
    rw [mul_zero, h.initial_condition]
  · exact (h.velocity_smooth.comp hmap.contDiffOn hmaps).const_smul c
  · exact contDiffOn_const.mul (h.pressure_smooth.comp hmap.contDiffOn hmaps)
  · have hct : 0 ≤ c * t := mul_nonneg hc.le ht
    have he : (fun x => ‖c • v x (c * t)‖) = fun x => |c| * ‖v x (c * t)‖ := by
      funext x
      rw [norm_smul, Real.norm_eq_abs]
    show MemLp (fun x => ‖c • v x (c * t)‖) 2 volume
    rw [he]
    exact (h.integrable (c * t) hct).const_mul |c|
  · obtain ⟨E, hE⟩ := h.globally_bounded_energy
    refine ⟨c ^ 2 * E, fun t ht => ?_⟩
    have hct : 0 ≤ c * t := mul_nonneg hc.le ht
    have he : (fun x => ‖c • v x (c * t)‖ ^ 2) = fun x => c ^ 2 * ‖v x (c * t)‖ ^ 2 := by
      funext x
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    show (∫ x : Vec, ‖c • v x (c * t)‖ ^ 2) < c ^ 2 * E
    rw [he, integral_const_mul]
    exact mul_lt_mul_of_pos_left (hE (c * t) hct) (by positivity)

/-- Data without a global smooth finite energy solution form a cone. -/
lemma blowup_data_cone (u₀ : Vec → Vec) (c : ℝ) (hc : 0 < c)
    (hno : ∀ (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ), ¬ EulerGlobalSmoothSolution u₀ v p) :
    ∀ (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ),
      ¬ EulerGlobalSmoothSolution (fun x => c • u₀ x) v p := by
  intro v p hvp
  have hs := solution_scale _ v p c⁻¹ (inv_pos.2 hc) hvp
  have he : (fun x => c⁻¹ • (fun x => c • u₀ x) x) = u₀ :=
    funext fun x => inv_smul_smul₀ hc.ne' _
  rw [he] at hs
  exact hno _ _ hs

/-- Semigroup property: restarting a global smooth finite energy solution at a time s ≥ 0 gives
a global smooth finite energy solution whose data is the time s slice. -/
lemma solution_time_shift (u₀ : Vec → Vec) (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ) (s : ℝ)
    (hs : 0 ≤ s) (h : EulerGlobalSmoothSolution u₀ v p) :
    EulerGlobalSmoothSolution (fun x => v x s) (fun x t => v x (t + s))
      (fun x t => p x (t + s)) := by
  have hmap : ContDiff ℝ ∞ (fun q : Vec × ℝ => (q.1, q.2 + s)) :=
    contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  have hmaps : Set.MapsTo (fun q : Vec × ℝ => (q.1, q.2 + s)) (Set.univ ×ˢ Set.Ici 0)
      (Set.univ ×ˢ Set.Ici 0) := fun q hq => ⟨Set.mem_univ _, add_nonneg hq.2 hs⟩
  refine ⟨fun x t ht => ?_, fun x t ht => ?_, fun x => ?_, ?_, ?_, fun t ht => ?_, ?_⟩
  · have hts : 0 ≤ t + s := add_nonneg ht hs
    show derivWithin (fun r => v x (r + s)) (Set.Ici 0) t
      + fderiv ℝ (fun y => v y (t + s)) x (v x (t + s))
      = -gradient (fun y => p y (t + s)) x
    have hv1 : DifferentiableWithinAt ℝ (fun r => v x r) (Set.Ici 0) (t + s) := by
      have h2 := h.velocity_smooth.comp (s := Set.Ici 0)
        (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun r hr => ⟨Set.mem_univ _, hr⟩ : Set.MapsTo (fun r : ℝ => (x, r)) (Set.Ici 0)
          (Set.univ ×ˢ Set.Ici 0))
      exact h2.differentiableOn (by simp) (t + s) hts
    have hinner : HasDerivWithinAt (fun r : ℝ => r + s) 1 (Set.Ici 0) t :=
      ((hasDerivAt_id t).add_const s).hasDerivWithinAt
    have hcomp := hv1.hasDerivWithinAt.scomp t hinner
      (fun r hr => add_nonneg (Set.mem_Ici.1 hr) hs)
    have hD : derivWithin (fun r => v x (r + s)) (Set.Ici 0) t
        = (1 : ℝ) • derivWithin (fun r => v x r) (Set.Ici 0) (t + s) :=
      hcomp.derivWithin (uniqueDiffOn_Ici 0 t ht)
    rw [hD, one_smul]
    exact h.euler x (t + s) hts
  · exact h.div_free x (t + s) (add_nonneg ht hs)
  · show v x (0 + s) = v x s
    rw [zero_add]
  · exact h.velocity_smooth.comp hmap.contDiffOn hmaps
  · exact h.pressure_smooth.comp hmap.contDiffOn hmaps
  · exact h.integrable (t + s) (add_nonneg ht hs)
  · obtain ⟨E, hE⟩ := h.globally_bounded_energy
    exact ⟨E, fun t ht => hE (t + s) (add_nonneg ht hs)⟩

/-- Space slices of a map that is differentiable within the closed half space. -/
lemma hasFDerivAt_space_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Vec × ℝ → E) (L : Vec × ℝ →L[ℝ] E) (x : Vec) (s : ℝ) (hs : 0 ≤ s)
    (hg : HasFDerivWithinAt g L (Set.univ ×ˢ Set.Ici 0) (x, s)) :
    HasFDerivAt (fun y => g (y, s)) (L.comp (ContinuousLinearMap.inl ℝ Vec ℝ)) x := by
  have h1 := hg.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s).hasFDerivWithinAt
    (s := Set.univ) (fun y _ => (⟨Set.mem_univ _, hs⟩ : (y, s) ∈ Set.univ ×ˢ Set.Ici (0 : ℝ)))
  exact hasFDerivWithinAt_univ.1 h1

/-- Time slices of a map that is differentiable within the closed half space. -/
lemma hasDerivWithinAt_time_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Vec × ℝ → E) (L : Vec × ℝ →L[ℝ] E) (y : Vec) (s : ℝ)
    (hg : HasFDerivWithinAt g L (Set.univ ×ˢ Set.Ici 0) (y, s)) :
    HasDerivWithinAt (fun r => g (y, r)) (L ((0 : Vec), (1 : ℝ))) (Set.Ici 0) s := by
  have hp : HasDerivWithinAt (fun r : ℝ => (y, r)) ((0 : Vec), (1 : ℝ)) (Set.Ici 0) s :=
    ((hasDerivAt_const s y).prodMk (hasDerivAt_id s)).hasDerivWithinAt
  exact hg.comp_hasDerivWithinAt s hp (fun r hr => ⟨Set.mem_univ _, hr⟩)

/-- For a field that is smooth on the closed space time half space, the one sided time
derivative commutes with spatial derivatives. -/
lemma fderiv_derivWithin_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : Vec → ℝ → F) (hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Set.univ ×ˢ Set.Ici 0))
    (x e : Vec) (t : ℝ) (ht : 0 ≤ t) :
    fderiv ℝ (fun y => derivWithin (fun s => w y s) (Set.Ici 0) t) x e
      = derivWithin (fun s => fderiv ℝ (fun y => w y s) x e) (Set.Ici 0) t := by
  set S : Set (Vec × ℝ) := Set.univ ×ˢ Set.Ici 0 with hSdef
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  set f := Function.uncurry w with hfdef
  set G := fderivWithin ℝ f S with hGdef
  have hfd : ∀ q ∈ S, HasFDerivWithinAt f (G q) S q := fun q hq =>
    ((hw.differentiableOn (by decide)) q hq).hasFDerivWithinAt
  have hGc : ContDiffOn ℝ 1 G S := hw.fderivWithin hS (by decide)
  have hxt : (x, t) ∈ S := ⟨Set.mem_univ _, ht⟩
  set H := fderivWithin ℝ G S (x, t) with hHdef
  have hGd : HasFDerivWithinAt G H S (x, t) :=
    ((hGc.differentiableOn (by simp)) (x, t) hxt).hasFDerivWithinAt
  -- left side
  have hL : (fun y => derivWithin (fun s => w y s) (Set.Ici 0) t)
      = fun y => G (y, t) ((0 : Vec), (1 : ℝ)) := by
    funext y
    exact (hasDerivWithinAt_time_slice f (G (y, t)) y t
      (hfd (y, t) ⟨Set.mem_univ _, ht⟩)).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hLd : HasFDerivAt (fun y => G (y, t) ((0 : Vec), (1 : ℝ)))
      ((ContinuousLinearMap.apply ℝ F ((0 : Vec), (1 : ℝ))).comp
        (H.comp (ContinuousLinearMap.inl ℝ Vec ℝ))) x :=
    (ContinuousLinearMap.apply ℝ F ((0 : Vec), (1 : ℝ))).hasFDerivAt.comp x
      (hasFDerivAt_space_slice G H x t ht hGd)
  -- right side
  have hR : Set.EqOn (fun s => fderiv ℝ (fun y => w y s) x e)
      (fun s => G (x, s) (e, (0 : ℝ))) (Set.Ici 0) := by
    intro s hs
    have := (hasFDerivAt_space_slice f (G (x, s)) x s hs
      (hfd (x, s) ⟨Set.mem_univ _, hs⟩)).fderiv
    show fderiv ℝ (fun y => f (y, s)) x e = G (x, s) (e, 0)
    rw [this]
    simp
  have hRd : HasDerivWithinAt (fun s => G (x, s) (e, (0 : ℝ)))
      ((ContinuousLinearMap.apply ℝ F (e, (0 : ℝ))) (H ((0 : Vec), (1 : ℝ)))) (Set.Ici 0) t :=
    (ContinuousLinearMap.apply ℝ F (e, (0 : ℝ))).hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_time_slice G H x t hGd)
  have hsym : IsSymmSndFDerivWithinAt ℝ f S (x, t) := by
    refine (hw (x, t) hxt).isSymmSndFDerivWithinAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) hS ?_ hxt
    rw [hSdef, interior_prod_eq, interior_univ, interior_Ici, closure_prod_eq, closure_univ,
      closure_Ioi]
    exact hxt
  rw [hL, hLd.fderiv, derivWithin_congr hR (hR (Set.mem_Ici.2 ht)),
    hRd.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.apply_apply]
  exact hsym (e, 0) (0, 1)

/-- The one sided time derivative of a smooth field, as a value of its derivative within the
closed half space. -/
lemma time_deriv_eq_fderivWithin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : Vec → ℝ → F) (hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Set.univ ×ˢ Set.Ici 0))
    (y : Vec) (t : ℝ) (ht : 0 ≤ t) :
    derivWithin (fun s => w y s) (Set.Ici 0) t
      = fderivWithin ℝ (Function.uncurry w) (Set.univ ×ˢ Set.Ici 0) (y, t)
          ((0 : Vec), (1 : ℝ)) :=
  (hasDerivWithinAt_time_slice (Function.uncurry w) _ y t
    (((hw.differentiableOn (by decide)) (y, t)
      ⟨Set.mem_univ _, ht⟩).hasFDerivWithinAt)).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- The one sided time derivative of a smooth field is spatially differentiable. -/
lemma differentiableAt_time_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : Vec → ℝ → F) (hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Set.univ ×ˢ Set.Ici 0))
    (x : Vec) (t : ℝ) (ht : 0 ≤ t) :
    DifferentiableAt ℝ (fun y => derivWithin (fun s => w y s) (Set.Ici 0) t) x := by
  set S : Set (Vec × ℝ) := Set.univ ×ˢ Set.Ici 0 with hSdef
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  set G := fderivWithin ℝ (Function.uncurry w) S with hGdef
  have hGc : ContDiffOn ℝ 1 G S := hw.fderivWithin hS (by decide)
  have hxt : (x, t) ∈ S := ⟨Set.mem_univ _, ht⟩
  have hGd : HasFDerivWithinAt G (fderivWithin ℝ G S (x, t)) S (x, t) :=
    ((hGc.differentiableOn (by simp)) (x, t) hxt).hasFDerivWithinAt
  have hL : (fun y => derivWithin (fun s => w y s) (Set.Ici 0) t)
      = fun y => G (y, t) ((0 : Vec), (1 : ℝ)) := by
    funext y
    exact time_deriv_eq_fderivWithin w hw y t ht
  rw [hL]
  exact ((ContinuousLinearMap.apply ℝ F ((0 : Vec), (1 : ℝ))).hasFDerivAt.comp x
    (hasFDerivAt_space_slice G _ x t ht hGd)).differentiableAt

/-- A spatial directional derivative of a smooth field is one sided differentiable in time. -/
lemma differentiableWithinAt_space_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : Vec → ℝ → F) (hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Set.univ ×ˢ Set.Ici 0))
    (x e : Vec) (t : ℝ) (ht : 0 ≤ t) :
    DifferentiableWithinAt ℝ (fun s => fderiv ℝ (fun y => w y s) x e) (Set.Ici 0) t := by
  set S : Set (Vec × ℝ) := Set.univ ×ˢ Set.Ici 0 with hSdef
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  set f := Function.uncurry w with hfdef
  set G := fderivWithin ℝ f S with hGdef
  have hfd : ∀ q ∈ S, HasFDerivWithinAt f (G q) S q := fun q hq =>
    ((hw.differentiableOn (by decide)) q hq).hasFDerivWithinAt
  have hGc : ContDiffOn ℝ 1 G S := hw.fderivWithin hS (by decide)
  have hxt : (x, t) ∈ S := ⟨Set.mem_univ _, ht⟩
  have hGd : HasFDerivWithinAt G (fderivWithin ℝ G S (x, t)) S (x, t) :=
    ((hGc.differentiableOn (by simp)) (x, t) hxt).hasFDerivWithinAt
  have hR : ∀ s ∈ Set.Ici (0 : ℝ),
      fderiv ℝ (fun y => w y s) x e = G (x, s) (e, (0 : ℝ)) := by
    intro s hs
    have := (hasFDerivAt_space_slice f (G (x, s)) x s hs
      (hfd (x, s) ⟨Set.mem_univ _, hs⟩)).fderiv
    show fderiv ℝ (fun y => f (y, s)) x e = G (x, s) (e, 0)
    rw [this]
    simp
  have hRd : DifferentiableWithinAt ℝ (fun s => G (x, s) (e, (0 : ℝ))) (Set.Ici 0) t :=
    ((ContinuousLinearMap.apply ℝ F (e, (0 : ℝ))).hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_time_slice G _ x t hGd)).differentiableWithinAt
  exact hRd.congr (fun s hs => hR s hs) (hR t (Set.mem_Ici.2 ht))

/-- The time derivative of the velocity of a solution is divergence free. -/
lemma divergence_time_deriv (u₀ : Vec → Vec) (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ)
    (h : EulerGlobalSmoothSolution u₀ v p) (x : Vec) (t : ℝ) (ht : 0 ≤ t) :
    divergence (fun y => derivWithin (fun s => v y s) (Set.Ici 0) t) x = 0 := by
  have hwi : ∀ i : Fin 3, ContDiffOn ℝ ∞ (Function.uncurry (fun y s => v y s i))
      (Set.univ ×ˢ Set.Ici 0) := fun i =>
    (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).contDiff.comp_contDiffOn h.velocity_smooth
  have hproj : ∀ (i : Fin 3) (y : Vec), (derivWithin (fun s => v y s) (Set.Ici 0) t) i
      = derivWithin (fun s => v y s i) (Set.Ici 0) t := by
    intro i y
    have hd : DifferentiableWithinAt ℝ (fun s => v y s) (Set.Ici 0) t :=
      (hasDerivWithinAt_time_slice (Function.uncurry v) _ y t
        (((h.velocity_smooth.differentiableOn (by decide)) (y, t)
          ⟨Set.mem_univ _, ht⟩).hasFDerivWithinAt)).differentiableWithinAt
    have := ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      hd.hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 t ht)
    exact this.symm
  unfold divergence
  have hsum : ∀ i : Fin 3,
      fderiv ℝ (fun y => (derivWithin (fun s => v y s) (Set.Ici 0) t) i) x
          (EuclideanSpace.single i 1)
        = derivWithin (fun s => fderiv ℝ (fun y => v y s i) x (EuclideanSpace.single i 1))
            (Set.Ici 0) t := by
    intro i
    rw [show (fun y => (derivWithin (fun s => v y s) (Set.Ici 0) t) i)
        = fun y => derivWithin (fun s => v y s i) (Set.Ici 0) t from funext (hproj i)]
    exact fderiv_derivWithin_comm (fun y s => v y s i) (hwi i) x _ t ht
  rw [Finset.sum_congr rfl (fun i _ => hsum i)]
  rw [← derivWithin_fun_sum (fun i _ =>
    differentiableWithinAt_space_deriv (fun y s => v y s i) (hwi i) x _ t ht)]
  have hz : Set.EqOn (fun s => ∑ i : Fin 3,
      fderiv ℝ (fun y => v y s i) x (EuclideanSpace.single i 1)) (fun _ => (0 : ℝ))
      (Set.Ici 0) := fun s hs => h.div_free x s hs
  rw [derivWithin_congr hz (hz (Set.mem_Ici.2 ht)), derivWithin_fun_const]
  rfl

/-- Divergence of a sum of fields differentiable at the point. -/
lemma divergence_add (w₁ w₂ : Vec → Vec) (x : Vec) (hw₁ : DifferentiableAt ℝ w₁ x)
    (hw₂ : DifferentiableAt ℝ w₂ x) :
    divergence (fun y => w₁ y + w₂ y) x = divergence w₁ x + divergence w₂ x := by
  unfold divergence
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : DifferentiableAt ℝ (fun y => w₁ y i) x :=
    ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).differentiableAt).comp x hw₁
  have h2 : DifferentiableAt ℝ (fun y => w₂ y i) x :=
    ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).differentiableAt).comp x hw₂
  have he : (fun y => (w₁ y + w₂ y) i) = fun y => w₁ y i + w₂ y i := by
    funext y
    simp
  rw [he, fderiv_fun_add h1 h2]
  simp

/-- Divergence of the negative of a field. -/
lemma divergence_neg (w : Vec → Vec) (x : Vec) :
    divergence (fun y => -w y) x = - divergence w x := by
  unfold divergence
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (fun y => (-w y) i) = fun y => -w y i := by
    funext y
    simp
  rw [he, fderiv_fun_neg]
  simp

/-- Pressure Poisson equation: the Laplacian of the pressure is minus the divergence of the
convective term. So the velocity determines the pressure up to a harmonic function. -/
lemma pressure_poisson (u₀ : Vec → Vec) (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ)
    (h : EulerGlobalSmoothSolution u₀ v p) (x : Vec) (t : ℝ) (ht : 0 ≤ t) :
    divergence (fun y => gradient (fun z => p z t) y) x
      = - divergence (fun y => fderiv ℝ (fun z => v z t) y (v y t)) x := by
  have hA : DifferentiableAt ℝ (fun y => derivWithin (fun s => v y s) (Set.Ici 0) t) x :=
    differentiableAt_time_deriv v h.velocity_smooth x t ht
  have hsl : ContDiff ℝ ∞ (fun z => v z t) := slice_contDiff v h.velocity_smooth t ht
  have hB : DifferentiableAt ℝ (fun y => fderiv ℝ (fun z => v z t) y (v y t)) x := by
    have h1 : ContDiff ℝ 1 (fun y => fderiv ℝ (fun z => v z t) y) :=
      hsl.fderiv_right (by decide)
    exact ((h1.differentiable (by simp)) x).clm_apply ((hsl.differentiable (by simp)) x)
  have hfun : (fun y => gradient (fun z => p z t) y)
      = fun y => -(derivWithin (fun s => v y s) (Set.Ici 0) t
          + fderiv ℝ (fun z => v z t) y (v y t)) := by
    funext y
    rw [h.euler y t ht, neg_neg]
  rw [hfun, divergence_neg, divergence_add _ _ x hA hB,
    divergence_time_deriv u₀ v p h x t ht, zero_add]

/-- Divergence of a scalar multiple of a vector field (product rule). -/
lemma divergence_smul_field (g : Vec → ℝ) (w : Vec → Vec) (x : Vec)
    (hg : DifferentiableAt ℝ g x) (hw : DifferentiableAt ℝ w x) :
    divergence (fun y => g y • w y) x = fderiv ℝ g x (w x) + g x * divergence w x := by
  unfold divergence
  have hsum : ∀ i : Fin 3, fderiv ℝ (fun y => (g y • w y) i) x (EuclideanSpace.single i 1)
      = w x i * fderiv ℝ g x (EuclideanSpace.single i 1)
        + g x * fderiv ℝ (fun y => w y i) x (EuclideanSpace.single i 1) := by
    intro i
    have hi : DifferentiableAt ℝ (fun y => w y i) x :=
      ((EuclideanSpace.proj i : Vec →L[ℝ] ℝ).differentiableAt).comp x hw
    have he : (fun y => (g y • w y) i) = fun y => g y * w y i := by
      funext y
      simp
    rw [he, fderiv_fun_mul hg hi]
    simp
    ring
  rw [Finset.sum_congr rfl (fun i _ => hsum i), Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  have hexp : w x = ∑ i : Fin 3, w x i • EuclideanSpace.single i (1 : ℝ) := by
    have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (w x)
    simpa using this.symm
  conv_rhs => rw [hexp]
  rw [map_sum]
  simp [map_smul]

/-- Pointwise local energy balance for a solution:
d/dt (|v|^2 / 2) + div ((|v|^2 / 2 + p) v) = 0. -/
lemma local_energy_balance (u₀ : Vec → Vec) (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ)
    (h : EulerGlobalSmoothSolution u₀ v p) (x : Vec) (t : ℝ) (ht : 0 ≤ t) :
    derivWithin (fun s => ‖v x s‖ ^ 2 / 2) (Set.Ici 0) t
      + divergence (fun y => (‖v y t‖ ^ 2 / 2 + p y t) • v y t) x = 0 := by
  have hv1 : DifferentiableWithinAt ℝ (fun s => v x s) (Set.Ici 0) t :=
    (hasDerivWithinAt_time_slice (Function.uncurry v) _ x t
        (((h.velocity_smooth.differentiableOn (by decide)) (x, t)
          ⟨Set.mem_univ _, ht⟩).hasFDerivWithinAt)).differentiableWithinAt
  have hT : derivWithin (fun s => ‖v x s‖ ^ 2 / 2) (Set.Ici 0) t
      = inner ℝ (v x t) (derivWithin (fun s => v x s) (Set.Ici 0) t) := by
    have h1 := (hv1.hasDerivWithinAt.norm_sq).div_const 2
    rw [h1.derivWithin (uniqueDiffOn_Ici 0 t ht)]
    ring
  have hsv : ContDiff ℝ ∞ (fun y => v y t) := slice_contDiff v h.velocity_smooth t ht
  have hsp : ContDiff ℝ ∞ (fun y => p y t) := slice_contDiff p h.pressure_smooth t ht
  have hvd : DifferentiableAt ℝ (fun y => v y t) x := (hsv.differentiable (by simp)) x
  have hpd : DifferentiableAt ℝ (fun y => p y t) x := (hsp.differentiable (by simp)) x
  have hn : HasFDerivAt (fun y => ‖v y t‖ ^ 2)
      (2 • (innerSL ℝ (v x t)).comp (fderiv ℝ (fun y => v y t) x)) x :=
    hvd.hasFDerivAt.norm_sq
  have hn2 : HasFDerivAt (fun y => ‖v y t‖ ^ 2 / 2)
      ((2 : ℝ)⁻¹ • 2 • (innerSL ℝ (v x t)).comp (fderiv ℝ (fun y => v y t) x)) x := by
    have := hn.mul_const (2 : ℝ)⁻¹
    simpa only [div_eq_mul_inv] using this
  have hg : HasFDerivAt (fun y => ‖v y t‖ ^ 2 / 2 + p y t)
      ((2 : ℝ)⁻¹ • 2 • (innerSL ℝ (v x t)).comp (fderiv ℝ (fun y => v y t) x)
        + fderiv ℝ (fun y => p y t) x) x := hn2.add hpd.hasFDerivAt
  have hgrad : fderiv ℝ (fun y => p y t) x (v x t)
      = inner ℝ (gradient (fun y => p y t) x) (v x t) := by
    unfold gradient
    rw [InnerProductSpace.toDual_symm_apply]
  have he := congrArg (fun z => inner ℝ (v x t) z) (h.euler x t ht)
  simp only [inner_add_right, inner_neg_right] at he
  rw [hT, divergence_smul_field _ _ x hg.differentiableAt hvd, hg.fderiv, h.div_free x t ht]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, hgrad, mul_zero, add_zero]
  rw [real_inner_comm (v x t) (gradient (fun y => p y t) x)]
  simp only [nsmul_eq_mul, smul_eq_mul] at *
  linarith

/-- The velocity determines the pressure up to a function of time. -/
lemma pressure_unique (u₀ : Vec → Vec) (v : Vec → ℝ → Vec) (p p' : Vec → ℝ → ℝ)
    (h : EulerGlobalSmoothSolution u₀ v p) (h' : EulerGlobalSmoothSolution u₀ v p')
    (x : Vec) (t : ℝ) (ht : 0 ≤ t) :
    p x t - p' x t = p 0 t - p' 0 t := by
  have hsp := slice_contDiff p h.pressure_smooth t ht
  have hsp' := slice_contDiff p' h'.pressure_smooth t ht
  have hd : Differentiable ℝ (fun y => p y t - p' y t) :=
    (hsp.sub hsp').differentiable (by simp)
  have hz : ∀ y, fderiv ℝ (fun y => p y t - p' y t) y = 0 := by
    intro y
    have e1 := h.euler y t ht
    have e2 := h'.euler y t ht
    have hgr : gradient (fun z => p z t) y = gradient (fun z => p' z t) y := by
      rw [← neg_inj, ← e1, ← e2]
    unfold gradient at hgr
    have hf := (InnerProductSpace.toDual ℝ Vec).symm.injective hgr
    rw [fderiv_fun_sub (hsp.differentiable (by simp) y) (hsp'.differentiable (by simp) y), hf,
      sub_self]
  exact is_const_of_fderiv_eq_zero hd hz x 0

/-- Adding a smooth function of time to the pressure gives another solution. -/
lemma solution_pressure_shift (u₀ : Vec → Vec) (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ)
    (c : ℝ → ℝ) (hc : ContDiffOn ℝ ∞ c (Set.Ici 0)) (h : EulerGlobalSmoothSolution u₀ v p) :
    EulerGlobalSmoothSolution u₀ v (fun x t => p x t + c t) := by
  refine ⟨fun x t ht => ?_, h.div_free, h.initial_condition, h.velocity_smooth, ?_,
    h.integrable, h.globally_bounded_energy⟩
  · have hg : gradient (fun y => p y t + c t) x = gradient (fun y => p y t) x := by
      unfold gradient
      rw [fderiv_add_const]
    show derivWithin (fun s => v x s) (Set.Ici 0) t + fderiv ℝ (fun y => v y t) x (v x t)
      = -gradient (fun y => p y t + c t) x
    rw [hg]
    exact h.euler x t ht
  · have hc2 : ContDiffOn ℝ ∞ (fun q : Vec × ℝ => c q.2) (Set.univ ×ˢ Set.Ici 0) :=
      hc.comp contDiff_snd.contDiffOn (fun q hq => hq.2)
    exact h.pressure_smooth.add hc2

/-- Integration by parts against a compactly supported cutoff:
the integral of χ div F equals minus the integral of F · grad χ. -/
lemma integral_mul_divergence (χ : Vec → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (F : Vec → Vec) (hF : ContDiff ℝ 1 F) :
    ∫ x : Vec, χ x * divergence F x = - ∫ x : Vec, fderiv ℝ χ x (F x) := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by exact_mod_cast le_top)
  have hχd : Differentiable ℝ χ := hχ1.differentiable (by simp)
  have hFi : ∀ i : Fin 3, ContDiff ℝ 1 (fun y => F y i) := fun i =>
    (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).contDiff.comp hF
  have hFid : ∀ i : Fin 3, Differentiable ℝ (fun y => F y i) := fun i =>
    (hFi i).differentiable (by simp)
  have hdχ : ∀ e : Vec, Continuous (fun x => fderiv ℝ χ x e) := fun e =>
    (hχ1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdF : ∀ (i : Fin 3) (e : Vec), Continuous (fun x => fderiv ℝ (fun y => F y i) x e) :=
    fun i e => ((hFi i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdχc : ∀ e : Vec, HasCompactSupport (fun x => fderiv ℝ χ x e) := fun e =>
    hχc.fderiv_apply (𝕜 := ℝ) e
  have hibp : ∀ i : Fin 3, ∫ x : Vec, χ x * fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1)
      = - ∫ x : Vec, fderiv ℝ χ x (EuclideanSpace.single i 1) * F x i := by
    intro i
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (fun x _ => hχd x) (fun x _ => hFid i x)
    · exact ((hdχ _).mul (hFi i).continuous).integrable_of_hasCompactSupport
        ((hdχc _).mul_right)
    · exact (hχ1.continuous.mul (hdF i _)).integrable_of_hasCompactSupport hχc.mul_right
    · exact (hχ1.continuous.mul (hFi i).continuous).integrable_of_hasCompactSupport
        hχc.mul_right
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin 3)), Integrable
      (fun x => χ x * fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1)) := by
    intro i _
    exact (hχ1.continuous.mul (hdF i _)).integrable_of_hasCompactSupport hχc.mul_right
  have hint2 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), Integrable
      (fun x => fderiv ℝ χ x (EuclideanSpace.single i 1) * F x i) := by
    intro i _
    exact ((hdχ _).mul (hFi i).continuous).integrable_of_hasCompactSupport
        ((hdχc _).mul_right)
  have h1 : (fun x => χ x * divergence F x)
      = fun x => ∑ i : Fin 3, χ x * fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1) := by
    funext x
    unfold divergence
    rw [Finset.mul_sum]
  have h2 : (fun x => fderiv ℝ χ x (F x))
      = fun x => ∑ i : Fin 3, fderiv ℝ χ x (EuclideanSpace.single i 1) * F x i := by
    funext x
    have hexp : F x = ∑ i : Fin 3, F x i • EuclideanSpace.single i (1 : ℝ) := by
      have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (F x)
      simpa using this.symm
    conv_lhs => rw [hexp]
    rw [map_sum]
    simp [map_smul, mul_comm]
  rw [h1, h2, integral_finsetSum _ hint, integral_finsetSum _ hint2, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hibp i

/-- Localized energy identity: for a compactly supported smooth cutoff χ and t > 0,
d/dt of the integral of χ |v|^2 / 2 equals the integral of (|v|^2 / 2 + p) (v · grad χ). -/
lemma localized_energy_identity (u₀ : Vec → Vec) (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ)
    (h : EulerGlobalSmoothSolution u₀ v p) (χ : Vec → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x : Vec, χ x * (‖v x s‖ ^ 2 / 2))
      (∫ x : Vec, (‖v x t‖ ^ 2 / 2 + p x t) * fderiv ℝ χ x (v x t)) t := by
  set S : Set (Vec × ℝ) := Set.univ ×ˢ Set.Ici 0 with hSdef
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  have hw := h.velocity_smooth
  set G := fderivWithin ℝ (Function.uncurry v) S with hGdef
  have hGc : ContinuousOn G S := hw.continuousOn_fderivWithin hS (by decide)
  have hvc : ContinuousOn (Function.uncurry v) S := hw.continuousOn
  have hχcont : Continuous χ := hχ.continuous
  set F' : ℝ → Vec → ℝ := fun s x =>
    χ x * inner ℝ (v x s) (derivWithin (fun s' => v x s') (Set.Ici 0) s) with hF'def
  set K : Vec × ℝ → ℝ := fun q =>
    χ q.1 * inner ℝ (v q.1 q.2) (G q ((0 : Vec), (1 : ℝ))) with hKdef
  have hKc : ContinuousOn K S := by
    refine (hχcont.comp continuous_fst).continuousOn.mul ?_
    exact hvc.inner (hGc.clm_apply continuousOn_const)
  have hC : IsCompact (tsupport χ ×ˢ Set.Icc (t / 2) (3 * t / 2)) :=
    hχc.isCompact.prod isCompact_Icc
  have hCS : tsupport χ ×ˢ Set.Icc (t / 2) (3 * t / 2) ⊆ S := by
    intro q hq
    exact ⟨Set.mem_univ _, le_trans (by linarith) hq.2.1⟩
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (hKc.mono hCS)
  have hball : ∀ s ∈ Metric.ball t (t / 2), t / 2 < s ∧ s < 3 * t / 2 := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    constructor <;> linarith
  have hFeq : ∀ s, 0 ≤ s → ∀ x, F' s x = K (x, s) := by
    intro s hs x
    simp only [hF'def, hKdef]
    rw [time_deriv_eq_fderivWithin v hw x s hs]
  have hderiv : ∀ x, ∀ s, 0 < s →
      HasDerivAt (fun s => χ x * (‖v x s‖ ^ 2 / 2)) (F' s x) s := by
    intro x s hs
    have hv1 : DifferentiableWithinAt ℝ (fun s => v x s) (Set.Ici 0) s :=
      (hasDerivWithinAt_time_slice (Function.uncurry v) _ x s
        (((hw.differentiableOn (by decide)) (x, s)
          ⟨Set.mem_univ _, hs.le⟩).hasFDerivWithinAt)).differentiableWithinAt
    have h2 := ((hv1.hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hs)).norm_sq.div_const 2).const_mul
      (χ x)
    refine h2.congr_deriv ?_
    simp only [hF'def]
    ring
  have hbase := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Vec))
    (F := fun s x => χ x * (‖v x s‖ ^ 2 / 2)) (x₀ := t) (F' := F')
    (bound := (tsupport χ).indicator (fun _ => M))
    (Metric.ball_mem_nhds t (half_pos ht)) ?_ ?_ ?_ ?_ ?_ ?_
  rotate_left
  · filter_upwards [lt_mem_nhds ht] with s hs
    exact (hχcont.mul (((slice_contDiff v hw s hs.le).continuous.norm.pow 2).div_const 2)).aestronglyMeasurable
  · exact (hχcont.mul (((slice_contDiff v hw t ht.le).continuous.norm.pow 2).div_const
      2)).integrable_of_hasCompactSupport hχc.mul_right
  · have hd : Continuous (fun x => derivWithin (fun s' => v x s') (Set.Ici 0) t) :=
      continuous_iff_continuousAt.2 fun x =>
        (differentiableAt_time_deriv v hw x t ht.le).continuousAt
    exact (hχcont.mul ((slice_contDiff v hw t ht.le).continuous.inner hd)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x s hs => ?_
    obtain ⟨h1, h2⟩ := hball s hs
    by_cases hx : x ∈ tsupport χ
    · rw [Set.indicator_of_mem hx, hFeq s (by linarith) x]
      exact hM (x, s) ⟨hx, h1.le, h2.le⟩
    · rw [Set.indicator_of_notMem hx]
      simp [hF'def, image_eq_zero_of_notMem_tsupport hx]
  · exact (continuousOn_const.integrableOn_compact hχc.isCompact).integrable_indicator
      (isClosed_tsupport χ).measurableSet
  · refine Filter.Eventually.of_forall fun x s hs => ?_
    exact hderiv x s (by linarith [(hball s hs).1])
  refine hbase.2.congr_deriv ?_
  -- identify the value
  have hsv : ContDiff ℝ ∞ (fun y => v y t) := slice_contDiff v hw t ht.le
  have hsp : ContDiff ℝ ∞ (fun y => p y t) := slice_contDiff p h.pressure_smooth t ht.le
  have hGF : ContDiff ℝ 1 (fun y => (‖v y t‖ ^ 2 / 2 + p y t) • v y t) :=
    ((((hsv.norm_sq ℝ).div_const 2).add hsp).smul hsv).of_le (by exact_mod_cast le_top)
  have hpt : ∀ x, F' t x
      = - (χ x * divergence (fun y => (‖v y t‖ ^ 2 / 2 + p y t) • v y t) x) := by
    intro x
    have hv1 : DifferentiableWithinAt ℝ (fun s => v x s) (Set.Ici 0) t :=
      (hasDerivWithinAt_time_slice (Function.uncurry v) _ x t
        (((hw.differentiableOn (by decide)) (x, t)
          ⟨Set.mem_univ _, ht.le⟩).hasFDerivWithinAt)).differentiableWithinAt
    have hT : derivWithin (fun s => ‖v x s‖ ^ 2 / 2) (Set.Ici 0) t
        = inner ℝ (v x t) (derivWithin (fun s => v x s) (Set.Ici 0) t) := by
      have h1 := (hv1.hasDerivWithinAt.norm_sq).div_const 2
      rw [h1.derivWithin (uniqueDiffOn_Ici 0 t ht.le)]
      ring
    have hb := local_energy_balance u₀ v p h x t ht.le
    simp only [hF'def]
    have hd : derivWithin (fun s => ‖v x s‖ ^ 2 / 2) (Set.Ici 0) t
        = - divergence (fun y => (‖v y t‖ ^ 2 / 2 + p y t) • v y t) x := by linarith
    rw [← hT, hd]
    ring
  rw [show F' t = fun x => - (χ x * divergence (fun y => (‖v y t‖ ^ 2 / 2 + p y t) • v y t) x)
    from funext hpt, integral_neg, integral_mul_divergence χ hχ hχc _ hGF, neg_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_smul, smul_eq_mul]

/-- The localized energy changes by at most (flux bound) times (elapsed time). -/
lemma localized_energy_change_le (u₀ : Vec → Vec) (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ)
    (h : EulerGlobalSmoothSolution u₀ v p) (χ : Vec → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (t : ℝ) (ht : 0 ≤ t) (M : ℝ)
    (hM : ∀ s : ℝ, 0 < s → s ≤ t →
      |∫ x : Vec, (‖v x s‖ ^ 2 / 2 + p x s) * fderiv ℝ χ x (v x s)| ≤ M) :
    |(∫ x : Vec, χ x * (‖v x t‖ ^ 2 / 2)) - ∫ x : Vec, χ x * (‖u₀ x‖ ^ 2 / 2)| ≤ M * t := by
  have hw := h.velocity_smooth
  have hχcont : Continuous χ := hχ.continuous
  set f : ℝ → ℝ := fun s => ∫ x : Vec, χ x * (‖v x s‖ ^ 2 / 2) with hfdef
  have hf0 : f 0 = ∫ x : Vec, χ x * (‖u₀ x‖ ^ 2 / 2) := by
    simp only [hfdef, h.initial_condition]
  show |f t - _| ≤ M * t
  rw [← hf0]
  rcases ht.eq_or_lt with h0 | htpos
  · subst h0
    simp
  set K : Vec × ℝ → ℝ := fun q => χ q.1 * (‖v q.1 q.2‖ ^ 2 / 2) with hKdef
  have hKc : ContinuousOn K (Set.univ ×ˢ Set.Ici 0) :=
    (hχcont.comp continuous_fst).continuousOn.mul ((hw.continuousOn.norm.pow 2).div_const 2)
  have hC : IsCompact (tsupport χ ×ˢ Set.Icc 0 t) := hχc.isCompact.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn
    (hKc.mono (fun q hq => ⟨Set.mem_univ _, hq.2.1⟩))
  have hcont : ContinuousOn f (Set.Icc 0 t) := by
    intro s hs
    refine MeasureTheory.continuousWithinAt_of_dominated
      (bound := (tsupport χ).indicator (fun _ => B)) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hχcont.mul (((slice_contDiff v hw r hr.1).continuous.norm.pow 2).div_const
        2)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr
      refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ tsupport χ
      · rw [Set.indicator_of_mem hx]
        exact hB (x, r) ⟨hx, hr⟩
      · rw [Set.indicator_of_notMem hx]
        simp [image_eq_zero_of_notMem_tsupport hx]
    · exact (continuousOn_const.integrableOn_compact hχc.isCompact).integrable_indicator
        (isClosed_tsupport χ).measurableSet
    · refine Filter.Eventually.of_forall fun x => ?_
      have hm : Set.MapsTo (fun r : ℝ => (x, r)) (Set.Icc 0 t) (Set.univ ×ˢ Set.Ici 0) :=
        fun r hr => ⟨Set.mem_univ _, hr.1⟩
      exact (hKc.comp (Continuous.continuousOn (by fun_prop)) hm) s hs
  have hderiv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt f
      (∫ x : Vec, (‖v x s‖ ^ 2 / 2 + p x s) * fderiv ℝ χ x (v x s)) s :=
    fun s hs => localized_energy_identity u₀ v p h χ hχ hχc s hs.1
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope f
    (fun s => ∫ x : Vec, (‖v x s‖ ^ 2 / 2 + p x s) * fderiv ℝ χ x (v x s)) htpos hcont hderiv
  have hdiff : f t - f 0
      = (∫ x : Vec, (‖v x c‖ ^ 2 / 2 + p x c) * fderiv ℝ χ x (v x c)) * t := by
    rw [hceq]
    field_simp
    ring
  rw [hdiff, abs_mul, abs_of_pos htpos]
  exact mul_le_mul_of_nonneg_right (hM c hc.1 hc.2.le) htpos.le

/-- Dominated convergence for an increasing family of cutoffs. -/
lemma tendsto_cutoff_integral (χ : ℕ → Vec → ℝ) (hχ : ∀ n, Continuous (χ n))
    (hχ01 : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1)
    (hχlim : ∀ x, Filter.Tendsto (fun n => χ n x) Filter.atTop (nhds 1))
    (g : Vec → ℝ) (hgc : Continuous g) (hgi : Integrable g) (hg0 : ∀ x, 0 ≤ g x) :
    Filter.Tendsto (fun n => ∫ x : Vec, χ n x * g x) Filter.atTop (nhds (∫ x : Vec, g x)) := by
  refine tendsto_integral_of_dominated_convergence g
    (fun n => ((hχ n).mul hgc).aestronglyMeasurable) hgi
    (fun n => Filter.Eventually.of_forall fun x => ?_) (Filter.Eventually.of_forall fun x => ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ01 n x).1, abs_of_nonneg (hg0 x)]
    exact mul_le_of_le_one_left (hg0 x) (hχ01 n x).2
  · simpa using (hχlim x).mul_const (g x)

/-- Energy conservation when the energy flux through a family of cutoffs tends to zero. -/
lemma energy_conserved_of_flux_vanishing (u₀ : Vec → Vec) (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ)
    (h : EulerGlobalSmoothSolution u₀ v p)
    (χ : ℕ → Vec → ℝ) (hχ : ∀ n, ContDiff ℝ ∞ (χ n)) (hχc : ∀ n, HasCompactSupport (χ n))
    (hχ01 : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1)
    (hχlim : ∀ x, Filter.Tendsto (fun n => χ n x) Filter.atTop (nhds 1))
    (t : ℝ) (ht : 0 ≤ t) (M : ℕ → ℝ) (hM0 : Filter.Tendsto M Filter.atTop (nhds 0))
    (hM : ∀ n : ℕ, ∀ s : ℝ, 0 < s → s ≤ t →
      |∫ x : Vec, (‖v x s‖ ^ 2 / 2 + p x s) * fderiv ℝ (χ n) x (v x s)| ≤ M n) :
    ∫ x : Vec, ‖v x t‖ ^ 2 = ∫ x : Vec, ‖u₀ x‖ ^ 2 := by
  have hw := h.velocity_smooth
  have hct : Continuous fun x => ‖v x t‖ := (slice_contDiff v hw t ht).continuous.norm
  have hc0 : Continuous fun x => ‖u₀ x‖ := by
    have := (slice_contDiff v hw 0 le_rfl).continuous.norm
    simpa [h.initial_condition] using this
  have hgi : Integrable (fun x => ‖v x t‖ ^ 2) :=
    (memLp_two_iff_integrable_sq hct.aestronglyMeasurable).1 (h.integrable t ht)
  have hg0i : Integrable (fun x => ‖u₀ x‖ ^ 2) := by
    have hm := h.integrable 0 le_rfl
    simp only [h.initial_condition] at hm
    exact (memLp_two_iff_integrable_sq hc0.aestronglyMeasurable).1 hm
  have hA := tendsto_cutoff_integral χ (fun n => (hχ n).continuous) hχ01 hχlim
    (fun x => ‖v x t‖ ^ 2 / 2) ((hct.pow 2).div_const 2) (hgi.div_const 2)
    (fun x => by positivity)
  have hB := tendsto_cutoff_integral χ (fun n => (hχ n).continuous) hχ01 hχlim
    (fun x => ‖u₀ x‖ ^ 2 / 2) ((hc0.pow 2).div_const 2) (hg0i.div_const 2)
    (fun x => by positivity)
  have hD := hA.sub hB
  have hZ : Filter.Tendsto (fun n => (∫ x : Vec, χ n x * (‖v x t‖ ^ 2 / 2))
      - ∫ x : Vec, χ n x * (‖u₀ x‖ ^ 2 / 2)) Filter.atTop (nhds 0) := by
    have hMt : Filter.Tendsto (fun n => M n * t) Filter.atTop (nhds 0) := by
      simpa using hM0.mul_const t
    refine squeeze_zero_norm (fun n => ?_) hMt
    rw [Real.norm_eq_abs]
    exact localized_energy_change_le u₀ v p h (χ n) (hχ n) (hχc n) t ht (M n) (hM n)
  have hE := tendsto_nhds_unique hD hZ
  rw [integral_div, integral_div] at hE
  linarith

/-- Energy is conserved up to time t when the velocity stays supported in a fixed ball
on the time interval from 0 to t. -/
lemma energy_conserved_of_support (u₀ : Vec → Vec) (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ)
    (h : EulerGlobalSmoothSolution u₀ v p) (t : ℝ) (ht : 0 ≤ t) (R : ℝ)
    (hsupp : ∀ s : ℝ, 0 ≤ s → s ≤ t → ∀ x : Vec, R < ‖x‖ → v x s = 0) :
    ∫ x : Vec, ‖v x t‖ ^ 2 = ∫ x : Vec, ‖u₀ x‖ ^ 2 := by
  set R' := max R 0 with hR'
  have hRR : R ≤ R' := le_max_left _ _
  have hR0 : 0 ≤ R' := le_max_right _ _
  let b : ContDiffBump (0 : Vec) := ⟨R' + 1, R' + 2, by linarith, by linarith⟩
  have hχ : ContDiff ℝ ∞ (fun x => b x) := b.contDiff
  have hχc : HasCompactSupport (fun x => b x) := b.hasCompactSupport
  have hflux : ∀ s : ℝ, 0 < s → s ≤ t → ∀ x : Vec,
      fderiv ℝ (fun x => b x) x (v x s) = 0 := by
    intro s hs hst x
    by_cases hx : ‖x‖ < R' + 1
    · have hmem : x ∈ Metric.ball (0 : Vec) b.rIn := by
        simpa [Metric.mem_ball, dist_zero_right] using hx
      have he := b.eventuallyEq_one_of_mem_ball hmem
      have : fderiv ℝ (fun x => b x) x = 0 := by
        have h2 : (fun x => b x) =ᶠ[nhds x] fun _ => (1 : ℝ) := he
        rw [h2.fderiv_eq]
        simp
      rw [this]
      rfl
    · have : v x s = 0 := hsupp s hs.le hst x (by linarith [not_lt.mp hx])
      rw [this, map_zero]
  have hM : ∀ s : ℝ, 0 < s → s ≤ t →
      |∫ x : Vec, (‖v x s‖ ^ 2 / 2 + p x s) * fderiv ℝ (fun x => b x) x (v x s)| ≤ 0 := by
    intro s hs hst
    have : (fun x : Vec => (‖v x s‖ ^ 2 / 2 + p x s) * fderiv ℝ (fun x => b x) x (v x s))
        = fun _ => 0 := funext fun x => by rw [hflux s hs hst x, mul_zero]
    rw [this]
    simp
  have hL := localized_energy_change_le u₀ v p h (fun x => b x) hχ hχc t ht 0 hM
  have hcut : ∀ (w : Vec → Vec), (∀ x : Vec, R < ‖x‖ → w x = 0) →
      (fun x : Vec => b x * (‖w x‖ ^ 2 / 2)) = fun x => ‖w x‖ ^ 2 / 2 := by
    intro w hw
    funext x
    by_cases hx : ‖x‖ ≤ R' + 1
    · have hmem : x ∈ Metric.closedBall (0 : Vec) b.rIn := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      rw [b.one_of_mem_closedBall hmem, one_mul]
    · rw [hw x (by linarith [not_le.mp hx])]
      simp
  have h1 := hcut (fun x => v x t) (hsupp t ht le_rfl)
  have h0 := hcut u₀ (fun x hx => by
    rw [← h.initial_condition x]; exact hsupp 0 le_rfl ht x hx)
  simp only [h1, h0, zero_mul] at hL
  have hE := abs_nonpos_iff.mp hL
  rw [integral_div, integral_div] at hE
  linarith

/-- Pointwise relative energy balance of two solutions (v, p) and (w, q), with z = v - w:
d/dt (|z|^2 / 2) + div ((|z|^2 / 2) v + (p - q) z) + z · ((z · grad) w) = 0.
This is the identity behind weak strong uniqueness. -/
lemma relative_energy_balance (u₀ w₀ : Vec → Vec) (v w : Vec → ℝ → Vec) (p q : Vec → ℝ → ℝ)
    (h : EulerGlobalSmoothSolution u₀ v p) (h' : EulerGlobalSmoothSolution w₀ w q)
    (x : Vec) (t : ℝ) (ht : 0 ≤ t) :
    derivWithin (fun s => ‖v x s - w x s‖ ^ 2 / 2) (Set.Ici 0) t
      + divergence (fun y => (‖v y t - w y t‖ ^ 2 / 2) • v y t
          + (p y t - q y t) • (v y t - w y t)) x
      + inner ℝ (v x t - w x t) (fderiv ℝ (fun y => w y t) x (v x t - w x t)) = 0 := by
  have hv1 : DifferentiableWithinAt ℝ (fun s => v x s) (Set.Ici 0) t :=
    (hasDerivWithinAt_time_slice (Function.uncurry v) _ x t
        (((h.velocity_smooth.differentiableOn (by decide)) (x, t)
          ⟨Set.mem_univ _, ht⟩).hasFDerivWithinAt)).differentiableWithinAt
  have hw1 : DifferentiableWithinAt ℝ (fun s => w x s) (Set.Ici 0) t :=
    (hasDerivWithinAt_time_slice (Function.uncurry w) _ x t
        (((h'.velocity_smooth.differentiableOn (by decide)) (x, t)
          ⟨Set.mem_univ _, ht⟩).hasFDerivWithinAt)).differentiableWithinAt
  have hT : derivWithin (fun s => ‖v x s - w x s‖ ^ 2 / 2) (Set.Ici 0) t
      = inner ℝ (v x t - w x t) (derivWithin (fun s => v x s) (Set.Ici 0) t
          - derivWithin (fun s => w x s) (Set.Ici 0) t) := by
    have h0 : HasDerivWithinAt (fun s => v x s - w x s) (derivWithin (fun s => v x s) (Set.Ici 0) t
        - derivWithin (fun s => w x s) (Set.Ici 0) t) (Set.Ici 0) t :=
      hv1.hasDerivWithinAt.sub hw1.hasDerivWithinAt
    have h1 := (h0.norm_sq).div_const 2
    rw [h1.derivWithin (uniqueDiffOn_Ici 0 t ht)]
    ring
  have hsv : ContDiff ℝ ∞ (fun y => v y t) := slice_contDiff v h.velocity_smooth t ht
  have hsw : ContDiff ℝ ∞ (fun y => w y t) := slice_contDiff w h'.velocity_smooth t ht
  have hsp : ContDiff ℝ ∞ (fun y => p y t) := slice_contDiff p h.pressure_smooth t ht
  have hsq : ContDiff ℝ ∞ (fun y => q y t) := slice_contDiff q h'.pressure_smooth t ht
  have hvd : DifferentiableAt ℝ (fun y => v y t) x := (hsv.differentiable (by simp)) x
  have hwd : DifferentiableAt ℝ (fun y => w y t) x := (hsw.differentiable (by simp)) x
  have hpd : DifferentiableAt ℝ (fun y => p y t) x := (hsp.differentiable (by simp)) x
  have hqd : DifferentiableAt ℝ (fun y => q y t) x := (hsq.differentiable (by simp)) x
  have hzd : DifferentiableAt ℝ (fun y => v y t - w y t) x := hvd.sub hwd
  have hn : HasFDerivAt (fun y => ‖v y t - w y t‖ ^ 2)
      (2 • (innerSL ℝ (v x t - w x t)).comp
        (fderiv ℝ (fun y => v y t) x - fderiv ℝ (fun y => w y t) x)) x :=
    (hvd.hasFDerivAt.sub hwd.hasFDerivAt).norm_sq
  have hn2 : HasFDerivAt (fun y => ‖v y t - w y t‖ ^ 2 / 2)
      ((2 : ℝ)⁻¹ • 2 • (innerSL ℝ (v x t - w x t)).comp
        (fderiv ℝ (fun y => v y t) x - fderiv ℝ (fun y => w y t) x)) x := by
    have := hn.mul_const (2 : ℝ)⁻¹
    simpa only [div_eq_mul_inv] using this
  have hpq : HasFDerivAt (fun y => p y t - q y t)
      (fderiv ℝ (fun y => p y t) x - fderiv ℝ (fun y => q y t) x) x :=
    hpd.hasFDerivAt.sub hqd.hasFDerivAt
  have hdivz : divergence (fun y => v y t - w y t) x = 0 := by
    have he : (fun y => v y t - w y t) = fun y => v y t + -(w y t) :=
      funext fun y => sub_eq_add_neg _ _
    have hwn : DifferentiableAt ℝ (fun y => -(w y t)) x := hwd.neg
    rw [he, divergence_add _ _ x hvd hwn, divergence_neg, h.div_free x t ht,
      h'.div_free x t ht]
    ring
  have hgp : fderiv ℝ (fun y => p y t) x (v x t - w x t)
      = inner ℝ (v x t - w x t) (gradient (fun y => p y t) x) := by
    unfold gradient
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hgq : fderiv ℝ (fun y => q y t) x (v x t - w x t)
      = inner ℝ (v x t - w x t) (gradient (fun y => q y t) x) := by
    unfold gradient
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have he := congrArg (fun z => inner ℝ (v x t - w x t) z) (h.euler x t ht)
  have he' := congrArg (fun z => inner ℝ (v x t - w x t) z) (h'.euler x t ht)
  simp only [inner_add_right, inner_neg_right] at he he'
  have hd1 : DifferentiableAt ℝ (fun y => (‖v y t - w y t‖ ^ 2 / 2) • v y t) x :=
    hn2.differentiableAt.smul hvd
  have hd2 : DifferentiableAt ℝ (fun y => (p y t - q y t) • (v y t - w y t)) x :=
    hpq.differentiableAt.smul hzd
  rw [hT, divergence_add _ _ x hd1 hd2,
    divergence_smul_field _ _ x hn2.differentiableAt hvd,
    divergence_smul_field _ _ x hpq.differentiableAt hzd, hn2.fderiv, hpq.fderiv,
    h.div_free x t ht, hdivz]
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, hgp, hgq, mul_zero, add_zero]
  simp only [map_sub, inner_sub_right, nsmul_eq_mul, smul_eq_mul] at *
  linarith

/-- Localized relative energy identity for two solutions (z = v - w, t > 0): the derivative of
the integral of χ |z|^2 / 2 is the flux of (|z|^2 / 2) v + (p - q) z through the cutoff minus the
integral of χ z · ((z · grad) w). -/
lemma localized_relative_energy_identity (u₀ w₀ : Vec → Vec) (v w : Vec → ℝ → Vec)
    (p q : Vec → ℝ → ℝ) (h : EulerGlobalSmoothSolution u₀ v p)
    (h' : EulerGlobalSmoothSolution w₀ w q) (χ : Vec → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x : Vec, χ x * (‖v x s - w x s‖ ^ 2 / 2))
      ((∫ x : Vec, fderiv ℝ χ x ((‖v x t - w x t‖ ^ 2 / 2) • v x t
          + (p x t - q x t) • (v x t - w x t)))
        - ∫ x : Vec, χ x * inner ℝ (v x t - w x t)
            (fderiv ℝ (fun y => w y t) x (v x t - w x t))) t := by
  obtain ⟨z, hz⟩ : ∃ z : Vec → ℝ → Vec, z = fun x s => v x s - w x s := ⟨_, rfl⟩
  have hzz : ∀ x s, v x s - w x s = z x s := fun x s => by rw [hz]
  have hrel : ∀ x, 0 ≤ t → derivWithin (fun s => ‖z x s‖ ^ 2 / 2) (Set.Ici 0) t
      + divergence (fun y => (‖z y t‖ ^ 2 / 2) • v y t + (p y t - q y t) • z y t) x
      + inner ℝ (z x t) (fderiv ℝ (fun y => w y t) x (z x t)) = 0 := by
    intro x hx
    have := relative_energy_balance u₀ w₀ v w p q h h' x t hx
    simpa only [hzz] using this
  simp only [hzz]
  set S : Set (Vec × ℝ) := Set.univ ×ˢ Set.Ici 0 with hSdef
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  have hw : ContDiffOn ℝ ∞ (Function.uncurry z) S := by
    have e : Function.uncurry z = Function.uncurry v - Function.uncurry w := by
      funext r; subst hz; rfl
    rw [e]
    exact h.velocity_smooth.sub h'.velocity_smooth
  set G := fderivWithin ℝ (Function.uncurry z) S with hGdef
  have hGc : ContinuousOn G S := hw.continuousOn_fderivWithin hS (by decide)
  have hvc : ContinuousOn (Function.uncurry z) S := hw.continuousOn
  have hχcont : Continuous χ := hχ.continuous
  set F' : ℝ → Vec → ℝ := fun s x =>
    χ x * inner ℝ (z x s) (derivWithin (fun s' => z x s') (Set.Ici 0) s) with hF'def
  set K : Vec × ℝ → ℝ := fun q =>
    χ q.1 * inner ℝ (z q.1 q.2) (G q ((0 : Vec), (1 : ℝ))) with hKdef
  have hKc : ContinuousOn K S := by
    refine (hχcont.comp continuous_fst).continuousOn.mul ?_
    exact hvc.inner (hGc.clm_apply continuousOn_const)
  have hC : IsCompact (tsupport χ ×ˢ Set.Icc (t / 2) (3 * t / 2)) :=
    hχc.isCompact.prod isCompact_Icc
  have hCS : tsupport χ ×ˢ Set.Icc (t / 2) (3 * t / 2) ⊆ S := by
    intro q hq
    exact ⟨Set.mem_univ _, le_trans (by linarith) hq.2.1⟩
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (hKc.mono hCS)
  have hball : ∀ s ∈ Metric.ball t (t / 2), t / 2 < s ∧ s < 3 * t / 2 := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    constructor <;> linarith
  have hFeq : ∀ s, 0 ≤ s → ∀ x, F' s x = K (x, s) := by
    intro s hs x
    simp only [hF'def, hKdef]
    rw [time_deriv_eq_fderivWithin z hw x s hs]
  have hderiv : ∀ x, ∀ s, 0 < s →
      HasDerivAt (fun s => χ x * (‖z x s‖ ^ 2 / 2)) (F' s x) s := by
    intro x s hs
    have hv1 : DifferentiableWithinAt ℝ (fun s => z x s) (Set.Ici 0) s :=
      (hasDerivWithinAt_time_slice (Function.uncurry z) _ x s
        (((hw.differentiableOn (by decide)) (x, s)
          ⟨Set.mem_univ _, hs.le⟩).hasFDerivWithinAt)).differentiableWithinAt
    have h2 := ((hv1.hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hs)).norm_sq.div_const 2).const_mul
      (χ x)
    refine h2.congr_deriv ?_
    simp only [hF'def]
    ring
  have hbase := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Vec))
    (F := fun s x => χ x * (‖z x s‖ ^ 2 / 2)) (x₀ := t) (F' := F')
    (bound := (tsupport χ).indicator (fun _ => M))
    (Metric.ball_mem_nhds t (half_pos ht)) ?_ ?_ ?_ ?_ ?_ ?_
  rotate_left
  · filter_upwards [lt_mem_nhds ht] with s hs
    exact (hχcont.mul (((slice_contDiff z hw s hs.le).continuous.norm.pow 2).div_const 2)).aestronglyMeasurable
  · exact (hχcont.mul (((slice_contDiff z hw t ht.le).continuous.norm.pow 2).div_const
      2)).integrable_of_hasCompactSupport hχc.mul_right
  · have hd : Continuous (fun x => derivWithin (fun s' => z x s') (Set.Ici 0) t) :=
      continuous_iff_continuousAt.2 fun x =>
        (differentiableAt_time_deriv z hw x t ht.le).continuousAt
    exact (hχcont.mul ((slice_contDiff z hw t ht.le).continuous.inner hd)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x s hs => ?_
    obtain ⟨h1, h2⟩ := hball s hs
    by_cases hx : x ∈ tsupport χ
    · rw [Set.indicator_of_mem hx, hFeq s (by linarith) x]
      exact hM (x, s) ⟨hx, h1.le, h2.le⟩
    · rw [Set.indicator_of_notMem hx]
      simp [hF'def, image_eq_zero_of_notMem_tsupport hx]
  · exact (continuousOn_const.integrableOn_compact hχc.isCompact).integrable_indicator
      (isClosed_tsupport χ).measurableSet
  · refine Filter.Eventually.of_forall fun x s hs => ?_
    exact hderiv x s (by linarith [(hball s hs).1])
  refine hbase.2.congr_deriv ?_
  have hsz : ContDiff ℝ ∞ (fun y => z y t) := slice_contDiff z hw t ht.le
  have hsv : ContDiff ℝ ∞ (fun y => v y t) := slice_contDiff v h.velocity_smooth t ht.le
  have hsw : ContDiff ℝ ∞ (fun y => w y t) := slice_contDiff w h'.velocity_smooth t ht.le
  have hsp : ContDiff ℝ ∞ (fun y => p y t) := slice_contDiff p h.pressure_smooth t ht.le
  have hsq : ContDiff ℝ ∞ (fun y => q y t) := slice_contDiff q h'.pressure_smooth t ht.le
  have hGF : ContDiff ℝ 1
      (fun y => (‖z y t‖ ^ 2 / 2) • v y t + (p y t - q y t) • z y t) :=
    ((((hsz.norm_sq ℝ).div_const 2).smul hsv).add ((hsp.sub hsq).smul hsz)).of_le
      (by exact_mod_cast le_top)
  have hcf : Continuous (fderiv ℝ (fun y => w y t)) := hsw.continuous_fderiv (by simp)
  have hbint : Integrable (fun x => χ x * inner ℝ (z x t)
      (fderiv ℝ (fun y => w y t) x (z x t))) :=
    (hχcont.mul (hsz.continuous.inner (hcf.clm_apply hsz.continuous))).integrable_of_hasCompactSupport
      hχc.mul_right
  have hpt : ∀ x, F' t x + χ x * inner ℝ (z x t) (fderiv ℝ (fun y => w y t) x (z x t))
      = - (χ x * divergence
          (fun y => (‖z y t‖ ^ 2 / 2) • v y t + (p y t - q y t) • z y t) x) := by
    intro x
    have hv1 : DifferentiableWithinAt ℝ (fun s => z x s) (Set.Ici 0) t :=
      (hasDerivWithinAt_time_slice (Function.uncurry z) _ x t
        (((hw.differentiableOn (by decide)) (x, t)
          ⟨Set.mem_univ _, ht.le⟩).hasFDerivWithinAt)).differentiableWithinAt
    have hT : derivWithin (fun s => ‖z x s‖ ^ 2 / 2) (Set.Ici 0) t
        = inner ℝ (z x t) (derivWithin (fun s => z x s) (Set.Ici 0) t) := by
      have h1 := (hv1.hasDerivWithinAt.norm_sq).div_const 2
      rw [h1.derivWithin (uniqueDiffOn_Ici 0 t ht.le)]
      ring
    have hb := hrel x ht.le
    simp only [hF'def]
    rw [← hT]
    linear_combination (χ x) * hb
  have hadd := integral_add hbase.1 hbint
  rw [show (fun x => F' t x + χ x * inner ℝ (z x t) (fderiv ℝ (fun y => w y t) x (z x t)))
    = fun x => - (χ x * divergence
          (fun y => (‖z y t‖ ^ 2 / 2) • v y t + (p y t - q y t) • z y t) x)
    from funext hpt, integral_neg, integral_mul_divergence χ hχ hχc _ hGF, neg_neg] at hadd
  linarith

/-- If at every point either the cutoff is locally flat or the two velocities agree, the
flux term drops out of the localized relative energy identity. -/
lemma localized_relative_energy_identity_of_flat (u₀ w₀ : Vec → Vec) (v w : Vec → ℝ → Vec)
    (p q : Vec → ℝ → ℝ) (h : EulerGlobalSmoothSolution u₀ v p)
    (h' : EulerGlobalSmoothSolution w₀ w q) (χ : Vec → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (t : ℝ) (ht : 0 < t)
    (hflat : ∀ x : Vec, fderiv ℝ χ x = 0 ∨ v x t = w x t) :
    HasDerivAt (fun s => ∫ x : Vec, χ x * (‖v x s - w x s‖ ^ 2 / 2))
      (- ∫ x : Vec, χ x * inner ℝ (v x t - w x t)
            (fderiv ℝ (fun y => w y t) x (v x t - w x t))) t := by
  have key := localized_relative_energy_identity u₀ w₀ v w p q h h' χ hχ hχc t ht
  have h0 : (∫ x : Vec, fderiv ℝ χ x ((‖v x t - w x t‖ ^ 2 / 2) • v x t
          + (p x t - q x t) • (v x t - w x t))) = 0 := by
    have : (fun x : Vec => fderiv ℝ χ x ((‖v x t - w x t‖ ^ 2 / 2) • v x t
          + (p x t - q x t) • (v x t - w x t))) = fun _ => 0 := by
      funext x
      rcases hflat x with hx | hx
      · rw [hx]; simp
      · rw [hx]; simp
    rw [this, integral_zero]
  rw [h0, zero_sub] at key
  exact key

/-- A continuous nonnegative integrable function with zero integral vanishes everywhere. -/
lemma eq_zero_of_integral_eq_zero (f : Vec → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hfi : MeasureTheory.Integrable f) (hint : ∫ x : Vec, f x = 0) : ∀ x : Vec, f x = 0 := by
  have h1 : f =ᵐ[MeasureTheory.volume] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg hf0 hfi).1 hint
  have h2 : f = 0 := (Continuous.ae_eq_iff_eq MeasureTheory.volume hf continuous_zero).1 h1
  intro x
  exact congrFun h2 x

/-- The localized relative energy of two solutions is continuous on a closed time interval. -/
lemma continuousOn_localized_relative_energy (u₀ w₀ : Vec → Vec) (v w : Vec → ℝ → Vec)
    (p q : Vec → ℝ → ℝ) (h : EulerGlobalSmoothSolution u₀ v p)
    (h' : EulerGlobalSmoothSolution w₀ w q) (χ : Vec → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (t : ℝ) :
    ContinuousOn (fun s => ∫ x : Vec, χ x * (‖v x s - w x s‖ ^ 2 / 2)) (Set.Icc 0 t) := by
  have hv := h.velocity_smooth
  have hw' := h'.velocity_smooth
  have hχcont : Continuous χ := hχ.continuous
  have hz : ContinuousOn (fun q : Vec × ℝ => v q.1 q.2 - w q.1 q.2) (Set.univ ×ˢ Set.Ici 0) :=
    hv.continuousOn.sub hw'.continuousOn
  set K : Vec × ℝ → ℝ := fun q => χ q.1 * (‖v q.1 q.2 - w q.1 q.2‖ ^ 2 / 2) with hKdef
  have hKc : ContinuousOn K (Set.univ ×ˢ Set.Ici 0) :=
    (hχcont.comp continuous_fst).continuousOn.mul ((hz.norm.pow 2).div_const 2)
  have hC : IsCompact (tsupport χ ×ˢ Set.Icc 0 t) := hχc.isCompact.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn
    (hKc.mono (fun q hq => ⟨Set.mem_univ _, hq.2.1⟩))
  intro s hs
  refine MeasureTheory.continuousWithinAt_of_dominated
    (bound := (tsupport χ).indicator (fun _ => B)) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hχcont.mul (((((slice_contDiff v hv r hr.1).continuous).sub
      (slice_contDiff w hw' r hr.1).continuous).norm.pow 2).div_const 2)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ tsupport χ
    · rw [Set.indicator_of_mem hx]
      exact hB (x, r) ⟨hx, hr⟩
    · rw [Set.indicator_of_notMem hx]
      simp [image_eq_zero_of_notMem_tsupport hx]
  · exact (continuousOn_const.integrableOn_compact hχc.isCompact).integrable_indicator
      (isClosed_tsupport χ).measurableSet
  · refine Filter.Eventually.of_forall fun x => ?_
    have hm : Set.MapsTo (fun r : ℝ => (x, r)) (Set.Icc 0 t) (Set.univ ×ˢ Set.Ici 0) :=
      fun r hr => ⟨Set.mem_univ _, hr.1⟩
    exact (hKc.comp (Continuous.continuousOn (by fun_prop)) hm) s hs

/-- Pointwise bound for the stretching term of the relative energy balance. -/
lemma abs_inner_clm_le (A : Vec →L[ℝ] Vec) (z : Vec) :
    |inner ℝ z (A z)| ≤ ‖A‖ * ‖z‖ ^ 2 := by
  calc |inner ℝ z (A z)| ≤ ‖z‖ * ‖A z‖ := abs_real_inner_le_norm z (A z)
    _ ≤ ‖z‖ * (‖A‖ * ‖z‖) := mul_le_mul_of_nonneg_left (A.le_opNorm z) (norm_nonneg z)
    _ = ‖A‖ * ‖z‖ ^ 2 := by ring

/-- Integral bound for the stretching term of the relative energy against a nonnegative cutoff. -/
lemma abs_integral_stretching_le (χ : Vec → ℝ) (hχ0 : ∀ x, 0 ≤ χ x) (z : Vec → Vec)
    (A : Vec → Vec →L[ℝ] Vec) (L : ℝ) (hA : ∀ x, χ x ≠ 0 → ‖A x‖ ≤ L)
    (hint : Integrable (fun x : Vec => χ x * (‖z x‖ ^ 2 / 2))) :
    |∫ x : Vec, χ x * inner ℝ (z x) (A x (z x))|
      ≤ 2 * L * ∫ x : Vec, χ x * (‖z x‖ ^ 2 / 2) := by
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
    (hint.const_mul (2 * L)) (Filter.Eventually.of_forall fun x => ?_)
  show |χ x * inner ℝ (z x) (A x (z x))| ≤ 2 * L * (χ x * (‖z x‖ ^ 2 / 2))
  rw [abs_mul, abs_of_nonneg (hχ0 x)]
  by_cases hx : χ x = 0
  · simp [hx]
  · have h1 := abs_inner_clm_le (A x) (z x)
    have h2 : ‖A x‖ * ‖z x‖ ^ 2 ≤ L * ‖z x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hA x hx) (by positivity)
    calc χ x * |inner ℝ (z x) (A x (z x))| ≤ χ x * (L * ‖z x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (hχ0 x)
      _ = 2 * L * (χ x * (‖z x‖ ^ 2 / 2)) := by ring

/-- Gronwall step: a nonnegative function on a closed interval that is continuous, vanishes at
the left end and has derivative at most K times itself in the interior vanishes identically. -/
lemma eq_zero_of_deriv_le_mul (E E' : ℝ → ℝ) (t K : ℝ)
    (hc : ContinuousOn E (Set.Icc 0 t)) (h0 : E 0 = 0) (hnn : ∀ s ∈ Set.Icc 0 t, 0 ≤ E s)
    (hd : ∀ s ∈ Set.Ioo 0 t, HasDerivAt E (E' s) s)
    (hb : ∀ s ∈ Set.Ioo 0 t, E' s ≤ K * E s) :
    ∀ s ∈ Set.Icc 0 t, E s = 0 := by
  have hg : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun r => E r * Real.exp (-K * r))
      (E' s * Real.exp (-K * s) + E s * (Real.exp (-K * s) * (-K * 1))) s := fun s hs =>
    (hd s hs).mul (((hasDerivAt_id' s).const_mul (-K)).exp)
  have hgc : ContinuousOn (fun r => E r * Real.exp (-K * r)) (Set.Icc 0 t) :=
    hc.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hanti : AntitoneOn (fun r => E r * Real.exp (-K * r)) (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hgc ?_ ?_
    · rw [interior_Icc]
      exact fun s hs => (hg s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hg s hs).deriv]
      have he : 0 < Real.exp (-K * s) := Real.exp_pos _
      nlinarith [hb s hs, mul_nonneg (sub_nonneg.2 (hb s hs)) he.le]
  intro s hs
  have h1 : E s * Real.exp (-K * s) ≤ E 0 * Real.exp (-K * 0) :=
    hanti (Set.left_mem_Icc.2 (hs.1.trans hs.2)) hs hs.1
  rw [h0, zero_mul] at h1
  have he : 0 < Real.exp (-K * s) := Real.exp_pos _
  have h2 : 0 ≤ E s := hnn s hs
  have h3 : E s ≤ 0 := by
    by_contra hpos
    have := mul_pos (not_le.mp hpos) he
    linarith
  exact le_antisymm h3 h2

/-- OPEN CORE (finite time breakdown for unforced 3D Euler, formal-conjectures convention with
the trace divergence). By ivcd_iff_trace_form and solution_iff_trace_form this is exactly the
negation of the target, so it is the open regularity problem itself. The problem brief reports
that such a breakdown theorem was announced by OpenAI in Sep 2026 (repository
openai/NavierStokesAndEuler, theorem Euler.euler_breakdown_R3); that formalization is not
available here, its match with this statement has not been checked, and nothing is taken from
it. This lemma is NOT proved. Everything else in this file is proved. -/
lemma euler_breakdown_core :
    ∃ u₀ : Vec → Vec,
      (∀ x, LinearMap.trace ℝ Vec (fderiv ℝ u₀ x : Vec →ₗ[ℝ] Vec) = 0) ∧
      ContDiff ℝ ∞ u₀ ∧
      (∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x : Vec,
        ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖) ^ K) ∧
      ¬ ∃ (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ),
        (∀ x : Vec, ∀ t ≥ 0, derivWithin (v x ·) (Set.Ici 0) t
          + fderiv ℝ (v · t) x (v x t) = -gradient (p · t) x) ∧
        (∀ x : Vec, ∀ t ≥ 0,
          LinearMap.trace ℝ Vec (fderiv ℝ (v · t) x : Vec →ₗ[ℝ] Vec) = 0) ∧
        (∀ x : Vec, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (Function.uncurry v) (Set.univ ×ˢ Set.Ici 0) ∧
        ContDiffOn ℝ ∞ (Function.uncurry p) (Set.univ ×ˢ Set.Ici 0) ∧
        (∀ t ≥ 0, MemLp (fun x => ‖v x t‖) 2 (volume : Measure Vec)) ∧
        ∃ E : ℝ, ∀ t ≥ 0, (∫ x : Vec, ‖v x t‖ ^ 2) < E := by
  sorry

/-- The breakdown core in the vocabulary of this statement: admissible data with no global
smooth finite energy solution. Proved from euler_breakdown_core and divergence_eq_trace. -/
lemma exists_blowup_data :
    ∃ u₀ : Vec → Vec, InitialVelocityConditionDecay u₀ ∧
      ∀ (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ), ¬ EulerGlobalSmoothSolution u₀ v p := by
  obtain ⟨u₀, hdiv, hsm, hdec, hno⟩ := euler_breakdown_core
  exact ⟨u₀, (ivcd_iff_trace_form u₀).2 ⟨hdiv, hsm, hdec⟩,
    fun v p hvp => hno ⟨v, p, (solution_iff_trace_form u₀ v p).1 hvp⟩⟩

end OMA.EulerAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_regularity_of_solutions_of_euler_equations.main) := by
  intro h
  obtain ⟨u₀, hu₀, hno⟩ := OMA.EulerAux.exists_blowup_data
  obtain ⟨v, p, hvp⟩ := h u₀ hu₀
  exact hno v p hvp
