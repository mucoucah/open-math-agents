import OMAStatements.S_wpc_restriction_conjecture

-- Problem: Stein's Fourier restriction conjecture
-- Upstream: formal-conjectures statements/wpc-restriction-conjecture.lean:0 (declaration OMA.S_wpc_restriction_conjecture.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- CREDIT: the definitions sphereMeasure, sphericalExtension, conjugateExponent and the STATEMENT of
-- OMA.RestrictionPartial.core are copied from openai/math (commit 3344da5, authors OpenAI,
-- license Apache-2.0, https://github.com/openai/math), paper: Local smoothing for the Euclidean
-- wave equation (October 25 2026), repo path lean/ComparatorChallenges/LocalSmoothing.lean,
-- theorem spherical_restriction (proof file OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean).
-- The proof of core is NOT ported here: it is the one open gap of this partial file.
-- Everything else (the normalisation bridge and OMA.solution from core) is own work.

open MeasureTheory
open scoped ENNReal

namespace OMA.RestrictionPartial

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Surface measure on the unit sphere, viewed as a measure on ambient space (openai/math). -/
noncomputable def sphereMeasure (n : ℕ) : Measure (Space n) :=
  (volume : Measure (Space n)).toSphere.map Subtype.val

/-- Extension operator in the angular-frequency normalisation (openai/math). -/
noncomputable def sphericalExtension {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω ∂sphereMeasure n

noncomputable def conjugateExponent (a : ℝ≥0∞) : ℝ :=
  if a = ∞ then 1 else a.toReal / (a.toReal - 1)

/-- OPEN GAP. Verbatim statement of openai/math spherical_restriction (spherical restriction in
extension form, strict mixed range). Only the case a = top is used below. -/
theorem core :
    ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ≥0∞, 1 < a → ∀ b : ℝ,
      2 * (n : ℝ) / (n - 1) < b →
      ((n : ℝ) + 1) / ((n : ℝ) - 1) * conjugateExponent a < b →
      ∃ C : ℝ, 0 < C ∧ ∀ g : Space n → ℂ, MemLp g a (sphereMeasure n) →
        MemLp (sphericalExtension g) (ENNReal.ofReal b) ∧
        eLpNorm (sphericalExtension g) (ENNReal.ofReal b) volume ≤
          ENNReal.ofReal C * eLpNorm g a (sphereMeasure n) := by
  sorry

/-- The target extension operator (2 pi normalisation, functions on the sphere subtype) is the
angular-frequency extension operator of the zero extension, evaluated at 2 pi x. -/
theorem extension_eq (n : ℕ) (f : Metric.sphere (0 : Space n) 1 → ℂ) (x : Space n) :
    OMA.S_wpc_restriction_conjecture.extension n f x =
      sphericalExtension (Function.extend Subtype.val f (fun _ => 0)) ((2 * Real.pi) • x) := by
  unfold OMA.S_wpc_restriction_conjecture.extension sphericalExtension sphereMeasure
  rw [(MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet).integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Subtype.val_injective.extend_apply, real_inner_smul_left]
  push_cast
  ring_nf

/-- The zero extension keeps the pointwise bound. -/
theorem extend_norm_le {n : ℕ} (f : Metric.sphere (0 : Space n) 1 → ℂ) (M : NNReal)
    (hM : ∀ ω, ‖f ω‖ ≤ M) (y : Space n) :
    ‖Function.extend Subtype.val f (fun _ => 0) y‖ ≤ M := by
  by_cases h : ∃ a : Metric.sphere (0 : Space n) 1, (a : Space n) = y
  · obtain ⟨a, rfl⟩ := h
    rw [Subtype.val_injective.extend_apply]
    exact hM a
  · rw [Function.extend_apply' _ _ _ h]
    simp

/-- Precomposition with the dilation by 2 pi does not increase any L^q norm. -/
theorem dilation_le {n : ℕ} (h : Space n → ℂ) (q : ℝ≥0∞) :
    eLpNorm (fun x => h ((2 * Real.pi) • x)) q volume ≤ eLpNorm h q volume := by
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by
    have := Real.pi_gt_three
    linarith
  have hne : (2 * Real.pi) ≠ 0 := by positivity
  have hemb : MeasurableEmbedding (fun x : Space n => (2 * Real.pi) • x) :=
    measurableEmbedding_const_smul₀ hne
  have h1 : eLpNorm (fun x => h ((2 * Real.pi) • x)) q volume =
      eLpNorm h q (Measure.map (fun x : Space n => (2 * Real.pi) • x) volume) :=
    (hemb.eLpNorm_map_measure).symm
  rw [h1, Measure.map_addHaar_smul _ hne]
  refine eLpNorm_mono_measure h ?_
  refine Measure.le_iff.2 fun s _ => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  refine mul_le_of_le_one_left' ?_
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_one.le
  rw [abs_inv, abs_pow]
  refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
  rw [abs_of_pos (by positivity)]
  exact h2pi

end OMA.RestrictionPartial

open OMA.RestrictionPartial

theorem OMA.solution : type_of% @OMA.S_wpc_restriction_conjecture.main := by
  intro n hn p hp
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcond : ((n : ℝ) + 1) / ((n : ℝ) - 1) * conjugateExponent ⊤ < p := by
    have h1 : conjugateExponent ⊤ = 1 := by simp [conjugateExponent]
    rw [h1, mul_one]
    refine lt_of_le_of_lt ?_ hp
    have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  obtain ⟨C, hC, hcore⟩ := core n hn ⊤ (by simp) p hp hcond
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, fun f M hf hM => ?_⟩
  have hemb : MeasurableEmbedding (Subtype.val : Metric.sphere (0 : Space n) 1 → Space n) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet
  have hgmeas : Measurable (Function.extend Subtype.val f (fun _ => (0 : ℂ))) :=
    hemb.measurable_extend hf measurable_const
  have hgnorm : eLpNorm (Function.extend Subtype.val f (fun _ => (0 : ℂ))) ⊤ (sphereMeasure n)
      ≤ M := by
    rw [eLpNorm_exponent_top]
    refine (eLpNormEssSup_le_of_ae_bound (C := (M : ℝ))
      (Filter.Eventually.of_forall fun y => extend_norm_le f M hM y)).trans ?_
    exact le_of_eq ENNReal.ofReal_coe_nnreal
  have hgmem : MemLp (Function.extend Subtype.val f (fun _ => (0 : ℂ))) ⊤ (sphereMeasure n) :=
    ⟨hgmeas.aestronglyMeasurable, lt_of_le_of_lt hgnorm ENNReal.coe_lt_top⟩
  have hfun : OMA.S_wpc_restriction_conjecture.extension n f =
      fun x => sphericalExtension (Function.extend Subtype.val f (fun _ => (0 : ℂ)))
        ((2 * Real.pi) • x) := by
    funext x
    exact extension_eq n f x
  rw [hfun]
  calc eLpNorm (fun x => sphericalExtension (Function.extend Subtype.val f (fun _ => (0 : ℂ)))
          ((2 * Real.pi) • x)) (ENNReal.ofReal p) volume
      ≤ eLpNorm (sphericalExtension (Function.extend Subtype.val f (fun _ => (0 : ℂ))))
          (ENNReal.ofReal p) volume := dilation_le _ _
    _ ≤ ENNReal.ofReal C *
          eLpNorm (Function.extend Subtype.val f (fun _ => (0 : ℂ))) ⊤ (sphereMeasure n) :=
        (hcore _ hgmem).2
    _ ≤ ENNReal.ofReal C * M := by gcongr
