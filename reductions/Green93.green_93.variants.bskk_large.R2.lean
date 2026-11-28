import FormalConjectures.GreensOpenProblems.«93»

-- Reduction Green93.green_93.variants.bskk_large.R2 of Ben Green's Open Problem 93 — bskk large
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Split by coefficient height: H1 is the polynomial-height regime M ≤ n, H2 the
-- super-polynomial regime n < M ≤ exp(n^(1/3)). Both are stated as counts of reducible
-- eligible vectors; main does the probability glue (nonempty sample, complement count,
-- min of exponents, max of thresholds).

namespace OMA.R_Green93_green_93_variants_bskk_large_R2

open Polynomial

/-- Reducible eligible vectors are a fraction at most n^(-c) when 34 ≤ M ≤ n. -/
def H1 : Prop := by
  classical
  exact ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ M n : ℕ, 34 ≤ M → M ≤ n → n₀ ≤ n →
    let eligible := (Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
      (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0
    ((eligible.filter fun a => ¬ Irreducible (Green93.monicPoly fun j => (a j : ℕ))).card : ℝ) ≤
      (n : ℝ) ^ (-c) * eligible.card

/-- Reducible eligible vectors are a fraction at most n^(-c) when n < M and (log M)^3 ≤ n. -/
def H2 : Prop := by
  classical
  exact ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ M n : ℕ, n < M → n₀ ≤ n →
    (Real.log (M : ℝ)) ^ 3 ≤ n →
    let eligible := (Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
      (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0
    ((eligible.filter fun a => ¬ Irreducible (Green93.monicPoly fun j => (a j : ℕ))).card : ℝ) ≤
      (n : ℝ) ^ (-c) * eligible.card

lemma monicPoly_coeff_zero {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℕ) :
    (Green93.monicPoly a).coeff 0 = (a ⟨0, hn⟩ : ℤ) := by
  unfold Green93.monicPoly
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  have h0 : (0 : ℕ) ≠ n := by omega
  rw [if_neg h0, zero_add]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
    rw [if_neg (Ne.symm this)]
  · simp

lemma eligible_nonempty (M n : ℕ) (hM : 1 ≤ M) :
    (Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
      (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0).Nonempty := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨default, ?_⟩
    simp [Green93.monicPoly]; exact Subsingleton.elim _ _
  · refine ⟨fun _ => ⟨1, by omega⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [monicPoly_coeff_zero hn]
    simp

theorem main : H1 → H2 → type_of% @Green93.green_93.variants.bskk_large := by
  classical
  intro h1 h2
  obtain ⟨c₁, hc₁, n₁, b₁⟩ := h1
  obtain ⟨c₂, hc₂, n₂, b₂⟩ := h2
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max 1 (max n₁ n₂), fun M n hM hn hlog => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 (max n₁ n₂)).trans hn
  have hmax : max n₁ n₂ ≤ n := (le_max_right 1 (max n₁ n₂)).trans hn
  set E := (Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
      (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0) with hE
  have hb : ((E.filter fun a ↦ ¬ Irreducible (Green93.monicPoly fun j ↦ (a j : ℕ))).card : ℝ)
      ≤ (n : ℝ) ^ (-min c₁ c₂) * (E.card : ℝ) := by
    have nreal : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
    have hcard0 : (0 : ℝ) ≤ E.card := by positivity
    rcases le_or_gt M n with hMn | hMn
    · have h := b₁ M n hM hMn ((le_max_left n₁ n₂).trans hmax)
      have hp := Real.rpow_le_rpow_of_exponent_le nreal (neg_le_neg (min_le_left c₁ c₂))
      have h' : ((E.filter fun a ↦ ¬ Irreducible (Green93.monicPoly fun j ↦ (a j : ℕ))).card : ℝ)
          ≤ (n : ℝ) ^ (-c₁) * (E.card : ℝ) := by convert h using 4
      nlinarith
    · have h := b₂ M n hMn ((le_max_right n₁ n₂).trans hmax) hlog
      have hp := Real.rpow_le_rpow_of_exponent_le nreal (neg_le_neg (min_le_right c₁ c₂))
      have h' : ((E.filter fun a ↦ ¬ Irreducible (Green93.monicPoly fun j ↦ (a j : ℕ))).card : ℝ)
          ≤ (n : ℝ) ^ (-c₂) * (E.card : ℝ) := by convert h using 4
      nlinarith
  have hEpos : (0 : ℝ) < E.card := by
    exact_mod_cast (eligible_nonempty M n (by omega)).card_pos
  have hsplit := Finset.card_filter_add_card_filter_not (s := E)
    (p := fun a ↦ Irreducible (Green93.monicPoly fun j ↦ (a j : ℕ)))
  have hI : (Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
      (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
        Irreducible (Green93.monicPoly fun j ↦ (a j : ℕ))) =
      E.filter (fun a ↦ Irreducible (Green93.monicPoly fun j ↦ (a j : ℕ))) := by
    rw [hE, Finset.filter_filter]
  unfold Green93.irreducibleProb
  rw [hI, ← hE, le_div_iff₀ hEpos]
  have hcast : ((E.filter fun a ↦ Irreducible (Green93.monicPoly fun j ↦ (a j : ℕ))).card : ℝ)
      + ((E.filter fun a ↦ ¬ Irreducible (Green93.monicPoly fun j ↦ (a j : ℕ))).card : ℝ)
      = E.card := by exact_mod_cast hsplit
  nlinarith

end OMA.R_Green93_green_93_variants_bskk_large_R2
