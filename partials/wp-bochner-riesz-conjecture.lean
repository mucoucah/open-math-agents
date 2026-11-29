import OMAStatements.S_wp_bochner_riesz_conjecture

-- Problem: Bochner–Riesz conjecture
-- Upstream: formal-conjectures statements/wp-bochner-riesz-conjecture.lean:0 (declaration OMA.S_wp_bochner_riesz_conjecture.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- PARTIAL (leg 2, fable): glue only.  The target is reduced to ONE open lemma, BRPartial.core,
-- whose three conjuncts are
--   (S1) n = 1 : every positive order is bounded (the kernel is integrable),
--   (S2) n >= 2: the strict Bochner-Riesz range is bounded (the conjecture itself),
--   (N)  n >= 2: unboundedness at or below the critical index (classical necessity).
-- CREDIT / SOURCE for the missing pieces (not copied here, only pointed to):
--   openai/math (https://github.com/openai/math, Apache-2.0), paper
--   Local smoothing for the Euclidean wave equation (October 25, 2026),
--   lean/ComparatorChallenges/LocalSmoothing.lean, theorem bochner_riesz (covers S2 in the
--   angular-frequency normalisation, n >= 2, sufficiency only), and
--   lean/OAI/Analysis/Fourier/Radial/BREndpoints.lean, bochnerRiesz_high_order_all_exponents
--   (covers S1).  The necessity half (N) is not part of that comparator statement.
-- Proved here: the glue (OMA.solution from core) and the normalisation bridge
--   bochnerRieszR_two_pi / sufficiency_of_openai_statements (openai-shaped S1, S2 imply ours).

open MeasureTheory
open scoped FourierTransform ENNReal NNReal

namespace OMA.BRPartial

open OMA.S_wp_bochner_riesz_conjecture

/-- The a-priori bound of the target: the unit-radius Bochner-Riesz multiplier of order `δ`
is bounded on `L^p` over Schwartz functions. -/
abbrev BRBounded (n : ℕ) (p δ : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ f : SchwartzMap (Euclidean n) ℂ,
    eLpNorm (bochnerRiesz δ f) (ENNReal.ofReal p) volume ≤
      (C : ℝ≥0∞) * eLpNorm (f : Euclidean n → ℂ) (ENNReal.ofReal p) volume

/-- For `1 < p` the quantity `|1/p - 1/2|` is at most `1/2`. -/
lemma abs_inv_sub_half_le {p : ℝ} (hp : 1 < p) : |1 / p - 1 / 2| ≤ 1 / 2 := by
  have h0 : 0 < 1 / p := by positivity
  have h1 : 1 / p < 1 := by
    rw [div_lt_one (by linarith)]
    exact hp
  rw [abs_le]
  constructor <;> linarith

/-- In dimension one the critical index is zero for every `1 < p`. -/
lemma critical_index_one {p : ℝ} (hp : 1 < p) :
    max (((1 : ℕ) : ℝ) * |1 / p - 1 / 2| - 1 / 2) 0 = 0 := by
  have h := abs_inv_sub_half_le hp
  apply max_eq_right
  rw [Nat.cast_one, one_mul]
  linarith

/-- If the critical index is not below `δ` and `0 < δ`, then `δ` is at most the unclipped
index `n |1/p - 1/2| - 1/2`. -/
lemma le_unclipped_of_not_lt {n : ℕ} {p δ : ℝ} (hδ : 0 < δ)
    (h : ¬ max ((n : ℝ) * |1 / p - 1 / 2| - 1 / 2) 0 < δ) :
    δ ≤ (n : ℝ) * |1 / p - 1 / 2| - 1 / 2 := by
  rw [not_lt] at h
  rcases le_max_iff.mp h with h | h
  · exact h
  · linarith

/-- A positive order at or below the unclipped index forces dimension at least two. -/
lemma two_le_of_le_unclipped {n : ℕ} (hn : 1 ≤ n) {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ)
    (h : δ ≤ (n : ℝ) * |1 / p - 1 / 2| - 1 / 2) : 2 ≤ n := by
  by_contra hn2
  have h1 : n = 1 := by omega
  subst h1
  have habs := abs_inv_sub_half_le hp
  rw [Nat.cast_one, one_mul] at h
  linarith

/-! ### Normalisation bridge to the openai/math statements

The definitions below restate, over `Euclidean n`, the angular-frequency operators of
openai/math lean/ComparatorChallenges/LocalSmoothing.lean (Apache-2.0).  The lemmas are our own
proofs: at radius `2 * Real.pi` the angular-frequency Bochner-Riesz mean is the operator of the
target, so the two sufficiency conjuncts of `core` follow from statements of the openai/math
shape (`sufficiency_of_openai_statements`). -/

/-- Angular-frequency Fourier transform (convention of the openai/math comparator file). -/
noncomputable def angularFourier {n : ℕ} (f : Euclidean n → ℂ) (ξ : Euclidean n) : ℂ :=
  ∫ x, Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f x

/-- Angular-frequency inverse Fourier transform (same convention). -/
noncomputable def angularInverse {n : ℕ} (g : Euclidean n → ℂ) (x : Euclidean n) : ℂ :=
  (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
    ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ

/-- Bochner-Riesz symbol at radius `R`. -/
noncomputable def symbolR {n : ℕ} (δ R : ℝ) (ξ : Euclidean n) : ℝ :=
  (max (1 - (‖ξ‖ / R) ^ 2) 0) ^ δ

/-- Bochner-Riesz mean at radius `R` in the angular-frequency convention. -/
noncomputable def bochnerRieszR {n : ℕ} (δ R : ℝ) (f : Euclidean n → ℂ) : Euclidean n → ℂ :=
  angularInverse (fun ξ ↦ symbolR δ R ξ • angularFourier f ξ)

lemma angularFourier_two_pi_smul {n : ℕ} (f : Euclidean n → ℂ) (η : Euclidean n) :
    angularFourier f ((2 * Real.pi) • η) = 𝓕 f η := by
  rw [Real.fourier_eq', angularFourier]
  congr 1 with v
  rw [smul_eq_mul, inner_smul_right]
  congr 2
  push_cast
  ring

lemma symbolR_two_pi_smul {n : ℕ} (δ : ℝ) (η : Euclidean n) :
    symbolR δ (2 * Real.pi) ((2 * Real.pi) • η) = (max (1 - ‖η‖ ^ 2) 0) ^ δ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [symbolR, norm_smul, Real.norm_eq_abs, abs_of_pos hpi, mul_div_cancel_left₀ _ hpi.ne']

lemma angularInverse_eq {n : ℕ} (g : Euclidean n → ℂ) (x : Euclidean n) :
    angularInverse g x = 𝓕⁻ (fun η => g ((2 * Real.pi) • η)) x := by
  have hpos : (0 : ℝ) < ((2 * Real.pi) ^ n)⁻¹ := by positivity
  rw [Real.fourierInv_eq', angularInverse]
  have h := MeasureTheory.Measure.integral_comp_smul (volume : Measure (Euclidean n))
    (fun ξ : Euclidean n => Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ)
    (2 * Real.pi)
  rw [finrank_euclideanSpace_fin, abs_of_pos hpos] at h
  rw [← h]
  congr 1 with η
  rw [smul_eq_mul, inner_smul_right, real_inner_comm]
  congr 2
  push_cast
  ring

lemma bochnerRieszR_two_pi {n : ℕ} (δ : ℝ) (f : SchwartzMap (Euclidean n) ℂ) :
    bochnerRieszR δ (2 * Real.pi) (f : Euclidean n → ℂ) = bochnerRiesz δ f := by
  funext x
  rw [bochnerRieszR, angularInverse_eq, bochnerRiesz]
  refine congrArg (fun g : Euclidean n → ℂ => 𝓕⁻ g x) ?_
  funext η
  rw [symbolR_two_pi_smul, angularFourier_two_pi_smul, Complex.real_smul]

/-- The shape of the openai/math statements (body of their BochnerRieszConjecture at one
triple): a bound uniform in the radius, in the angular-frequency convention. -/
def OAIBound (n : ℕ) (p : ℝ≥0∞) (δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ f : SchwartzMap (Euclidean n) ℂ,
    MemLp (bochnerRieszR δ R f) p volume ∧
    eLpNorm (bochnerRieszR δ R f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume

lemma BRBounded_of_OAIBound {n : ℕ} {p δ : ℝ} (h : OAIBound n (ENNReal.ofReal p) δ) :
    BRBounded n p δ := by
  obtain ⟨C, _, hb⟩ := h
  refine ⟨C.toNNReal, fun f => ?_⟩
  have h2 := (hb (2 * Real.pi) (by positivity) f).2
  rw [bochnerRieszR_two_pi] at h2
  exact h2

lemma toReal_inv_ofReal {p : ℝ} (hp : 1 < p) : ((ENNReal.ofReal p)⁻¹).toReal = 1 / p := by
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith), one_div]

lemma one_le_ofReal {p : ℝ} (hp : 1 < p) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hp.le

/-- The two sufficiency conjuncts of `core` follow from statements of the exact shape proved
in openai/math (S1: BREndpoints, bochnerRiesz_high_order_all_exponents at n = 1;
S2: the comparator theorem bochner_riesz). -/
lemma sufficiency_of_openai_statements
    (hS1 : ∀ p : ℝ≥0∞, 1 ≤ p → ∀ δ : ℝ, 0 < δ → OAIBound 1 p δ)
    (hS2 : ∀ (n : ℕ), 2 ≤ n → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ δ : ℝ,
        max ((n : ℝ) * |(p⁻¹).toReal - 1 / 2| - 1 / 2) 0 < δ → OAIBound n p δ) :
    (∀ p δ : ℝ, 1 < p → 0 < δ → BRBounded 1 p δ) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ p δ : ℝ, 1 < p → 0 < δ →
        max ((n : ℝ) * |1 / p - 1 / 2| - 1 / 2) 0 < δ → BRBounded n p δ) := by
  constructor
  · intro p δ hp hδ
    exact BRBounded_of_OAIBound (hS1 _ (one_le_ofReal hp) δ hδ)
  · intro n hn p δ hp _ h
    refine BRBounded_of_OAIBound (hS2 n hn _ (one_le_ofReal hp) δ ?_)
    rw [toReal_inv_ofReal hp]
    exact h

/-- The dimension-one hypothesis of `sufficiency_of_openai_statements` follows from the
high-order theorem in its openai/math shape (constant uniform in the exponent). -/
lemma hS1_of_high_order
    (h : ∀ δ : ℝ, (((1 : ℕ) : ℝ) - 1) / 2 < δ → ∃ C : ℝ, 0 < C ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ R : ℝ, 0 < R → ∀ f : SchwartzMap (Euclidean 1) ℂ,
        MemLp (bochnerRieszR δ R f) p volume ∧
        eLpNorm (bochnerRieszR δ R f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume) :
    ∀ p : ℝ≥0∞, 1 ≤ p → ∀ δ : ℝ, 0 < δ → OAIBound 1 p δ := by
  intro p hp δ hδ
  obtain ⟨C, hC, hb⟩ := h δ (by simpa using hδ)
  exact ⟨C, hC, fun R hR f => hb p hp R hR f⟩

/-- THE OPEN CORE (the only gap of this file).
(S1) dimension one, every positive order;
(S2) dimension at least two, strict Bochner-Riesz range (Carleson-Sjolin for n = 2, the
     Bochner-Riesz conjecture for n >= 3);
(N)  dimension at least two, failure at or below the critical index. -/
lemma core :
    (∀ p δ : ℝ, 1 < p → 0 < δ → BRBounded 1 p δ) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ p δ : ℝ, 1 < p → 0 < δ →
        max ((n : ℝ) * |1 / p - 1 / 2| - 1 / 2) 0 < δ → BRBounded n p δ) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ p δ : ℝ, 1 < p → 0 < δ →
        δ ≤ (n : ℝ) * |1 / p - 1 / 2| - 1 / 2 → ¬ BRBounded n p δ) := by
  sorry

end OMA.BRPartial

theorem OMA.solution : type_of% @OMA.S_wp_bochner_riesz_conjecture.main := by
  intro n hn p δ hp hδ
  obtain ⟨hS1, hS2, hN⟩ := OMA.BRPartial.core
  constructor
  · intro hB
    by_contra hlt
    have hle := OMA.BRPartial.le_unclipped_of_not_lt hδ hlt
    have hn2 := OMA.BRPartial.two_le_of_le_unclipped hn hp hδ hle
    exact hN n hn2 p δ hp hδ hle hB
  · intro h
    by_cases hn2 : 2 ≤ n
    · exact hS2 n hn2 p δ hp hδ h
    · have h1 : n = 1 := by omega
      subst h1
      exact hS1 p δ hp hδ
