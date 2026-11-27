import FormalConjectures.GreensOpenProblems.«97»

-- Reduction Green97.green_97.variants.simkin.R3 of Simkin's theorem.
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Simkin, Adv. Math. 427 (2023), Theorem 1.1. S is the set of entropy scores of finite
square step densities, exactly as in reduction R2. R2 asks in one hypothesis that the
normalised count converges to exp (sup S). Here that hypothesis is split into its two
independent halves, which are proved by entirely different methods in the paper.

H1 is the entropy upper bound (Section 3 of the paper): if u bounds S from above, then
eventually Q(n)^(1/n)/n stays below any number exceeding exp u.
H2 is the constructive lower bound (random greedy plus absorbers, Sections 4 and 5): every
finite step density with score t yields Q(n)^(1/n)/n eventually above any number below exp t.
H3 is a uniform upper certificate u < -1.94 for S (no counting).
H4 is a single finite lower witness t > -1.9449 in S (no counting).
If R2.H1 holds then H1 and H2 hold, so nothing true is lost.
-/

namespace OMA.R_Green97_green_97_variants_simkin_R3
open Filter Topology

/-- Entropy upper bound: any upper bound u of the scores bounds the limsup by exp u. -/
def H1 : Prop :=
  let S : Set ℝ := {r | ∃ N : ℕ, 0 < N ∧ ∃ A : Fin N → Fin N → ℝ,
    let f := fun x : ℝ ↦ x * Real.log x
    let d := fun (b : Bool) (k : ℕ) ↦ 1 - (∑ i : Fin N, ∑ j : Fin N,
      if i.val + j.val + 1 = k then A i (if b then j.rev else j) else 0) / N
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = N) ∧ (∀ j, ∑ i, A i j = N) ∧
    (∀ b (k : Fin (2*N+1)), 0 ≤ d b k.val) ∧ r = -3 - (∑ i, ∑ j, f (A i j)) / (N : ℝ)^2 -
      (∑ b : Bool, ∑ k : Fin (2*N), ∫ t in (0:ℝ)..1,
        f ((1-t) * d b k.val + t * d b (k.val+1))) / N}
  ∀ u : ℝ, (∀ t ∈ S, t ≤ u) → ∀ a : ℝ, Real.exp u < a →
    ∀ᶠ n : ℕ in atTop, (Green97.numQueens n : ℝ) ^ ((1 : ℝ) / n) / n < a

/-- Constructive lower bound: every score t bounds the liminf from below by exp t. -/
def H2 : Prop :=
  let S : Set ℝ := {r | ∃ N : ℕ, 0 < N ∧ ∃ A : Fin N → Fin N → ℝ,
    let f := fun x : ℝ ↦ x * Real.log x
    let d := fun (b : Bool) (k : ℕ) ↦ 1 - (∑ i : Fin N, ∑ j : Fin N,
      if i.val + j.val + 1 = k then A i (if b then j.rev else j) else 0) / N
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = N) ∧ (∀ j, ∑ i, A i j = N) ∧
    (∀ b (k : Fin (2*N+1)), 0 ≤ d b k.val) ∧ r = -3 - (∑ i, ∑ j, f (A i j)) / (N : ℝ)^2 -
      (∑ b : Bool, ∑ k : Fin (2*N), ∫ t in (0:ℝ)..1,
        f ((1-t) * d b k.val + t * d b (k.val+1))) / N}
  ∀ t ∈ S, ∀ a : ℝ, a < Real.exp t →
    ∀ᶠ n : ℕ in atTop, a < (Green97.numQueens n : ℝ) ^ ((1 : ℝ) / n) / n

/-- Uniform upper certificate with a strict margin. -/
def H3 : Prop :=
  let S : Set ℝ := {r | ∃ N : ℕ, 0 < N ∧ ∃ A : Fin N → Fin N → ℝ,
    let f := fun x : ℝ ↦ x * Real.log x
    let d := fun (b : Bool) (k : ℕ) ↦ 1 - (∑ i : Fin N, ∑ j : Fin N,
      if i.val + j.val + 1 = k then A i (if b then j.rev else j) else 0) / N
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = N) ∧ (∀ j, ∑ i, A i j = N) ∧
    (∀ b (k : Fin (2*N+1)), 0 ≤ d b k.val) ∧ r = -3 - (∑ i, ∑ j, f (A i j)) / (N : ℝ)^2 -
      (∑ b : Bool, ∑ k : Fin (2*N), ∫ t in (0:ℝ)..1,
        f ((1-t) * d b k.val + t * d b (k.val+1))) / N}
  ∃ u : ℝ, u < -1.94 ∧ ∀ t ∈ S, t ≤ u

/-- A finite step density giving a strict lower certificate. -/
def H4 : Prop :=
  let S : Set ℝ := {r | ∃ N : ℕ, 0 < N ∧ ∃ A : Fin N → Fin N → ℝ,
    let f := fun x : ℝ ↦ x * Real.log x
    let d := fun (b : Bool) (k : ℕ) ↦ 1 - (∑ i : Fin N, ∑ j : Fin N,
      if i.val + j.val + 1 = k then A i (if b then j.rev else j) else 0) / N
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = N) ∧ (∀ j, ∑ i, A i j = N) ∧
    (∀ b (k : Fin (2*N+1)), 0 ≤ d b k.val) ∧ r = -3 - (∑ i, ∑ j, f (A i j)) / (N : ℝ)^2 -
      (∑ b : Bool, ∑ k : Fin (2*N), ∫ t in (0:ℝ)..1,
        f ((1-t) * d b k.val + t * d b (k.val+1))) / N}
  ∃ t ∈ S, -1.9449 < t

/-- Abstract glue: matching limsup and liminf bounds through the supremum of S. -/
theorem key (S : Set ℝ) (g : ℕ → ℝ)
    (h1 : ∀ u : ℝ, (∀ t ∈ S, t ≤ u) → ∀ a : ℝ, Real.exp u < a → ∀ᶠ n : ℕ in atTop, g n < a)
    (h2 : ∀ t ∈ S, ∀ a : ℝ, a < Real.exp t → ∀ᶠ n : ℕ in atTop, a < g n)
    (h3 : ∃ u : ℝ, u < -1.94 ∧ ∀ t ∈ S, t ≤ u)
    (h4 : ∃ t ∈ S, -1.9449 < t) :
    ∃ α : ℝ, 1.94 < α ∧ α < 1.9449 ∧ Tendsto g atTop (𝓝 (Real.exp (-α))) := by
  obtain ⟨u, hu, hub⟩ := h3
  obtain ⟨t0, ht0, ht0'⟩ := h4
  have hne : S.Nonempty := ⟨t0, ht0⟩
  have hbdd : BddAbove S := ⟨u, hub⟩
  have hlub : IsLUB S (sSup S) := isLUB_csSup hne hbdd
  have hsu : sSup S ≤ u := hlub.2 hub
  have hts : t0 ≤ sSup S := hlub.1 ht0
  refine ⟨-sSup S, by linarith, by linarith, ?_⟩
  rw [neg_neg]
  rw [tendsto_order]
  constructor
  · intro a ha
    by_cases hapos : 0 < a
    · have hlog : Real.log a < sSup S := by
        rw [Real.log_lt_iff_lt_exp hapos]; exact ha
      obtain ⟨t, htS, hlt, -⟩ := hlub.exists_between hlog
      refine h2 t htS a ?_
      rw [← Real.log_lt_iff_lt_exp hapos]; exact hlt
    · exact h2 t0 ht0 a (lt_of_le_of_lt (not_lt.mp hapos) (Real.exp_pos _))
  · intro a ha
    exact h1 (sSup S) (fun t ht => hlub.1 ht) a ha

theorem main : H1 → H2 → H3 → H4 → type_of% @Green97.green_97.variants.simkin := by
  intro h1 h2 h3 h4
  exact key _ _ h1 h2 h3 h4

end OMA.R_Green97_green_97_variants_simkin_R3
