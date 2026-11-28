import FormalConjectures.ErdosProblems.«360»

/-!
# Reduction of Vu's lower bound for Erdős 360

Glue: `f n` is attained by an admissible partition (the singleton partition shows the defining
set is nonempty), so it suffices to show that, for some `c > 0` and all large `n`, every partition
of `{1, ..., n - 1}` into at most `c * n^(1/3) / log n` classes has a class representing `n` as a
sum of distinct elements. This Ramsey-type subset-sum statement is split according to whether
`n` is prime (where `n / φ(n)` is bounded and the arithmetic obstructions are absent) or composite
(where divisibility obstructions such as classes of multiples of a prime factor appear).
-/

-- Reduction Erdos360.erdos_360.variants.vu.R1
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos360_erdos_360_variants_vu_R1

open Filter Asymptotics

/-- Prime case: for prime `n`, a partition of `{1, ..., n - 1}` into at most
`c * n^(1/3) / log n` classes has a class with a subset summing to `n`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n.Prime →
    ∀ P : Finpartition (Finset.Icc 1 (n - 1)),
      (P.parts.card : ℝ) ≤ c * ((n : ℝ) ^ (1 / 3 : ℝ) / Real.log n) →
      ∃ A ∈ P.parts, n ∈ subsetSums (A : Set ℕ)

/-- Composite case: for non-prime `n`, a partition of `{1, ..., n - 1}` into at most
`c * n^(1/3) / log n` classes has a class with a subset summing to `n`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ n.Prime →
    ∀ P : Finpartition (Finset.Icc 1 (n - 1)),
      (P.parts.card : ℝ) ≤ c * ((n : ℝ) ^ (1 / 3 : ℝ) / Real.log n) →
      ∃ A ∈ P.parts, n ∈ subsetSums (A : Set ℕ)

lemma exists_partition_card_f {n : ℕ} (hn : 1 ≤ n) :
    ∃ P : Finpartition (Finset.Icc 1 (n - 1)),
      P.parts.card = Erdos360.f n ∧ ∀ A ∈ P.parts, n ∉ subsetSums (A : Set ℕ) := by
  have hne : ({r : ℕ | ∃ P : Finpartition (Finset.Icc 1 (n - 1)),
      P.parts.card = r ∧ ∀ A ∈ P.parts, n ∉ subsetSums (A : Set ℕ)} : Set ℕ).Nonempty := by
    refine ⟨(⊥ : Finpartition (Finset.Icc 1 (n - 1))).parts.card, ⊥, rfl, ?_⟩
    intro A hA hmem
    rw [Finpartition.parts_bot, Finset.mem_map] at hA
    obtain ⟨x, hx, rfl⟩ := hA
    obtain ⟨B, hB, hsum⟩ := hmem
    have hBsub : B ⊆ {x} := fun y hy => by simpa using hB hy
    rcases Finset.subset_singleton_iff.mp hBsub with rfl | rfl
    · simp at hsum
      omega
    · simp only [Finset.sum_singleton] at hsum
      simp only [Finset.mem_Icc] at hx
      omega
  exact Nat.sInf_mem hne

lemma vu_of_core (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ P : Finpartition (Finset.Icc 1 (n - 1)),
      (P.parts.card : ℝ) ≤ c * ((n : ℝ) ^ (1 / 3 : ℝ) / Real.log n) →
      ∃ A ∈ P.parts, n ∈ subsetSums (A : Set ℕ)) :
    (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ) / Real.log n) =O[atTop]
      (fun n : ℕ ↦ (Erdos360.f n : ℝ)) := by
  obtain ⟨c, hc, hev⟩ := h
  refine IsBigO.of_bound (1 / c) ?_
  filter_upwards [hev, eventually_ge_atTop 1] with n hn h1
  obtain ⟨P, hcard, hfree⟩ := exists_partition_card_f h1
  have hlt : c * ((n : ℝ) ^ (1 / 3 : ℝ) / Real.log n) < (Erdos360.f n : ℝ) := by
    by_contra hle'
    have hle := not_lt.mp hle'
    obtain ⟨A, hA, hmem⟩ := hn P (by rw [hcard]; exact hle)
    exact hfree A hA hmem
  have hg : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) / Real.log n := by
    apply div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    exact Real.log_natCast_nonneg n
  rw [Real.norm_of_nonneg hg, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
  linarith [mul_comm c ((n : ℝ) ^ (1 / 3 : ℝ) / Real.log n)]

theorem main : H1 → H2 → type_of% @Erdos360.erdos_360.variants.vu := by
  rintro ⟨c1, hc1, N1, h1⟩ ⟨c2, hc2, N2, h2⟩
  apply vu_of_core
  refine ⟨min c1 c2, lt_min hc1 hc2, ?_⟩
  filter_upwards [eventually_ge_atTop (max N1 N2)] with n hn P hP
  have hg : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) / Real.log n := by
    apply div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    exact Real.log_natCast_nonneg n
  by_cases hp : n.Prime
  · refine h1 n (le_trans (le_max_left _ _) hn) hp P (le_trans hP ?_)
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hg
  · refine h2 n (le_trans (le_max_right _ _) hn) hp P (le_trans hP ?_)
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hg

end OMA.R_Erdos360_erdos_360_variants_vu_R1
