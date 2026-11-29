/-
CREDIT:
Glue adapted from the merged upstream reductions by Banana Bae (lefttosolve2/open-math-agents):
  https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-falconer-s-conjecture.R1.lean
  https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-falconer-s-conjecture.R1.H2.R1.lean
Those files are adapted from OpenAI, openai/math@3344da59991ed94f9ba711217b29c1d760badfa6,
paper: The Falconer distance conjecture in all dimensions (September 23 2026),
repo path lean/OAI/MeasureTheory/Falconer (Estimates.SixInputsMain), license Apache-2.0.
-/

import OMAStatements.S_wp_falconer_s_conjecture

/-
PARTIAL PROOF (relay). OMA.solution is proved from three open leaves, which are exactly the
open steps of the merged upstream reduction tree:
  planar_case   = wp-falconer-s-conjecture.R1.H1        (d = 2)
  endgame_case  = wp-falconer-s-conjecture.R1.H2.R1.H1  (prepared pair gives positive measure)
  descent_case  = wp-falconer-s-conjecture.R1.H2.R1.H2  (dimension descent and pair preparation)
Everything else (step_case, OMA.solution) is complete.
-/
namespace OMA.FalconerPartial
open MeasureTheory
open scoped ENNReal

/-- Statement of the planar case (upstream R1.H1). -/
def PlanarStmt : Prop :=
  ∀ E : Set (EuclideanSpace ℝ (Fin 2)), IsCompact E → 1 < dimH E →
    0 < volume {r : ℝ | ∃ x ∈ E, ∃ y ∈ E, dist x y = r}

/-- Statement of the inductive step for d at least 3 (upstream R1.H2). -/
def StepStmt : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    (∀ k : ℕ, k < d → 2 ≤ k → ∀ E : Set (EuclideanSpace ℝ (Fin k)), IsCompact E →
      (k : ℝ≥0∞)/2 < dimH E → 0 < volume {r : ℝ | ∃ x ∈ E, ∃ y ∈ E, dist x y = r}) →
    ∀ E : Set (EuclideanSpace ℝ (Fin d)), IsCompact E → (d : ℝ≥0∞)/2 < dimH E →
      0 < volume {r : ℝ | ∃ x ∈ E, ∃ y ∈ E, dist x y = r}

/-- Statement of the prepared-pair endgame (upstream R1.H2.R1.H1). -/
def EndgameStmt : Prop :=
  ∀ d : ℕ, 3 ≤ d → let X := EuclideanSpace ℝ (Fin d)
  ∀ E : Set X, IsCompact E → ∀ μ ν : Measure X, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
  ∀ s C r : ℝ, ∀ w : X, (d : ℝ)/2 < s → 0 < C → 0 < r → ‖w‖ = 1 → μ.support ⊆ E → ν.support ⊆ E →
  (∀ x : X, ∀ t > 0, μ (Metric.ball x t) ≤ ENNReal.ofReal (C * t ^ s) ∧
    ν (Metric.ball x t) ≤ ENNReal.ofReal (C * t ^ s)) →
  (∀ x ∈ μ.support, ∀ y ∈ ν.support,
    r/2 ≤ dist x y ∧ dist x y ≤ 2*r ∧ dist (‖y - x‖⁻¹ • (y - x)) w < 1/8) →
  (∀ ω : ℝ, 0 < ω → ω ≤ 1 → ∃ Γ : ℕ → Set (X × X),
    (∀ N, MeasurableSet (Γ N)) ∧ Antitone Γ ∧ 0 < (μ.prod ν) (⋂ N, Γ N) ∧
    (∀ N, Γ N ⊆ μ.support ×ˢ ν.support) ∧
    (∀ N : ℕ, ∃ n : ℕ, (n : ℝ) ≤ (2:ℝ)^(2*(d:ℝ)*ω*(N:ℝ)) ∧ ∃ A B : Fin n → Set X,
      (∀ i, MeasurableSet (A i) ∧ MeasurableSet (B i)) ∧
      (Pairwise fun i j => Disjoint (A i ×ˢ B i) (A j ×ˢ B j)) ∧ Γ N = ⋃ i, A i ×ˢ B i) ∧
    ∀ e : ℝ, 0 < e → ∃ c C' : ℝ, 0 < c ∧ 0 < C' ∧ ∃ K : ℕ, ∀ N ≥ K, ∃ B : Set (X × X),
      MeasurableSet B ∧ B ⊆ Γ N ∧ (μ.prod ν) B ≤ ENNReal.ofReal (C' * ((2:ℝ)^N)^(-c)) ∧
      (∀ x ∈ μ.support, ∀ v : X, ‖v‖ = 1 → ∀ u : ℝ, ((2:ℝ)^N)⁻¹ ≤ u → u ≤ 1 →
        ν {y | (x, y) ∈ Γ N \ B ∧ dist (‖y - x‖⁻¹ • (y - x)) v < u} ≤
          ENNReal.ofReal (((2:ℝ)^N)^e * u^((d:ℝ)/2))) ∧
      (∀ y ∈ ν.support, ∀ v : X, ‖v‖ = 1 → ∀ u : ℝ, ((2:ℝ)^N)⁻¹ ≤ u → u ≤ 1 →
        μ {x | (x, y) ∈ Γ N \ B ∧ dist (‖x - y‖⁻¹ • (x - y)) v < u} ≤
          ENNReal.ofReal (((2:ℝ)^N)^e * u^((d:ℝ)/2)))) →
  0 < volume {t : ℝ | ∃ x ∈ E, ∃ y ∈ E, dist x y = t}

/-- Statement of the dimension descent and pair preparation (upstream R1.H2.R1.H2). -/
def DescentStmt : Prop :=
  ∀ d : ℕ, 3 ≤ d →
  (∀ k : ℕ, k < d → 2 ≤ k → ∀ E : Set (EuclideanSpace ℝ (Fin k)), IsCompact E →
    (k : ℝ≥0∞)/2 < dimH E → 0 < volume {r : ℝ | ∃ x ∈ E, ∃ y ∈ E, dist x y = r}) →
  let X := EuclideanSpace ℝ (Fin d)
  ∀ E : Set X, IsCompact E → (d : ℝ≥0∞)/2 < dimH E →
  0 < volume {t : ℝ | ∃ x ∈ E, ∃ y ∈ E, dist x y = t} ∨
  ∃ μ ν : Measure X, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
  ∃ s C r : ℝ, ∃ w : X, (d : ℝ)/2 < s ∧ 0 < C ∧ 0 < r ∧ ‖w‖ = 1 ∧ μ.support ⊆ E ∧ ν.support ⊆ E ∧
  (∀ x : X, ∀ t > 0, μ (Metric.ball x t) ≤ ENNReal.ofReal (C * t ^ s) ∧
    ν (Metric.ball x t) ≤ ENNReal.ofReal (C * t ^ s)) ∧
  (∀ x ∈ μ.support, ∀ y ∈ ν.support,
    r/2 ≤ dist x y ∧ dist x y ≤ 2*r ∧ dist (‖y - x‖⁻¹ • (y - x)) w < 1/8) ∧
  (∀ ω : ℝ, 0 < ω → ω ≤ 1 → ∃ Γ : ℕ → Set (X × X),
    (∀ N, MeasurableSet (Γ N)) ∧ Antitone Γ ∧ 0 < (μ.prod ν) (⋂ N, Γ N) ∧
    (∀ N, Γ N ⊆ μ.support ×ˢ ν.support) ∧
    (∀ N : ℕ, ∃ n : ℕ, (n : ℝ) ≤ (2:ℝ)^(2*(d:ℝ)*ω*(N:ℝ)) ∧ ∃ A B : Fin n → Set X,
      (∀ i, MeasurableSet (A i) ∧ MeasurableSet (B i)) ∧
      (Pairwise fun i j => Disjoint (A i ×ˢ B i) (A j ×ˢ B j)) ∧ Γ N = ⋃ i, A i ×ˢ B i) ∧
    ∀ e : ℝ, 0 < e → ∃ c C' : ℝ, 0 < c ∧ 0 < C' ∧ ∃ K : ℕ, ∀ N ≥ K, ∃ B : Set (X × X),
      MeasurableSet B ∧ B ⊆ Γ N ∧ (μ.prod ν) B ≤ ENNReal.ofReal (C' * ((2:ℝ)^N)^(-c)) ∧
      (∀ x ∈ μ.support, ∀ v : X, ‖v‖ = 1 → ∀ u : ℝ, ((2:ℝ)^N)⁻¹ ≤ u → u ≤ 1 →
        ν {y | (x, y) ∈ Γ N \ B ∧ dist (‖y - x‖⁻¹ • (y - x)) v < u} ≤
          ENNReal.ofReal (((2:ℝ)^N)^e * u^((d:ℝ)/2))) ∧
      (∀ y ∈ ν.support, ∀ v : X, ‖v‖ = 1 → ∀ u : ℝ, ((2:ℝ)^N)⁻¹ ≤ u → u ≤ 1 →
        μ {x | (x, y) ∈ Γ N \ B ∧ dist (‖x - y‖⁻¹ • (x - y)) v < u} ≤
          ENNReal.ofReal (((2:ℝ)^N)^e * u^((d:ℝ)/2))))

/-- Glue (upstream R1.H2.R1.main): descent plus endgame give the inductive step. -/
theorem step_of_descent_endgame : EndgameStmt → DescentStmt → StepStmt := by
  intro hend hdesc d hd hlow E hE hdim
  rcases hdesc d hd hlow E hE hdim with h | ⟨μ, ν, hμp, hνp, s, C, r, w, hs, hC, hr, hw, hμ, hν, hf, hg, hΓ⟩
  · exact h
  · exact hend d hd E hE μ ν hμp hνp s C r w hs hC hr hw hμ hν hf hg hΓ

/-- Glue (upstream R1.main): strong induction on the dimension. -/
theorem solution_of_planar_step :
    PlanarStmt → StepStmt → type_of% @OMA.S_wp_falconer_s_conjecture.main := by
  intro base step d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd E hE hdim
    by_cases h : d = 2
    · subst d
      have he : (2 : ℝ≥0∞)/2 = 1 := ENNReal.div_self (by norm_num) (by norm_num)
      exact (base E hE (by simpa only [Nat.cast_ofNat, he] using hdim)).ne'
    · exact (step d (by omega) (fun k hk hk2 K hK hdimK =>
        pos_iff_ne_zero.mpr (ih k hk hk2 K hK hdimK)) E hE hdim).ne'

/-- OPEN LEAF 1 (upstream R1.H1): the planar Falconer distance theorem. -/
theorem planar_case : PlanarStmt := by
  sorry

/-- OPEN LEAF 2 (upstream R1.H2.R1.H1): prepared pair gives a distance set of positive measure. -/
theorem endgame_case : EndgameStmt := by
  sorry

/-- OPEN LEAF 3 (upstream R1.H2.R1.H2): charged-plane dimension descent and pair preparation. -/
theorem descent_case : DescentStmt := by
  sorry

theorem step_case : StepStmt :=
  step_of_descent_endgame endgame_case descent_case

end OMA.FalconerPartial

theorem OMA.solution : type_of% @OMA.S_wp_falconer_s_conjecture.main := by
  exact OMA.FalconerPartial.solution_of_planar_step
    OMA.FalconerPartial.planar_case OMA.FalconerPartial.step_case
