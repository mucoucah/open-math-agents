import FormalConjectures.ErdosProblems.«647»
-- Problem: Erdős Problem 647 — lim
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/647.lean:51 (declaration Erdos647.erdos_647.variants.lim)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- CREDIT: the pure-Nat cover reformulation used below has the same shape as the open reduction
--   PR #88648 by @Oceanswave (https://github.com/lefttosolve2/open-math-agents/pull/88648,
--   reductions/Erdos647.erdos_647.variants.lim.R1.lean); its glue direction is also proved in open
--   PR #103898 by @shakayami (https://github.com/lefttosolve2/open-math-agents/pull/103898).
--   The Lean below was written independently of both files.
--
-- STATUS: PARTIAL. The target is a faithful form of an open Erdos-Selfridge conjecture.
-- Everything is reduced to ONE open pure-Nat lemma, E647.core_open (the only gap below).
-- Compiled: lim_of_cover, cover_of_lim (so nothing is lost), four_le_card_divisors_two_mul,
-- cover_two (levels M <= 2 for n >= 8), core (glue of levels), five_le_card_divisors_four_mul,
-- cover_three_of_not_four_dvd (level 3 when 4 does not divide n; not needed by the main chain).
-- cover_three_of_not_twentyfour_dvd (level 3 when 24 does not divide n, n >= 44; side lemma).

open Filter ArithmeticFunction.sigma

namespace E647

/-- Glue: the pure-Nat cover statement implies the limit statement. -/
theorem lim_of_cover
    (h : ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, m < n ∧ n + M ≤ m + m.divisors.card) :
    atTop.Tendsto (fun n ↦ ⨆ m : Fin n, σ 0 m + m - n) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨N, hN⟩ := h M
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨m, hm, hle⟩ := hN n hn
  have hb : BddAbove (Set.range fun k : Fin n => σ 0 (k : ℕ) + (k : ℕ) - n) :=
    (Set.finite_range _).bddAbove
  have h1 : σ 0 m + m - n ≤ ⨆ k : Fin n, σ 0 (k : ℕ) + (k : ℕ) - n :=
    le_ciSup hb ⟨m, hm⟩
  have h2 : σ 0 m = m.divisors.card := ArithmeticFunction.sigma_zero_apply m
  exact le_trans (by omega) h1

/-- Converse glue: the limit statement implies the pure-Nat cover statement.
So the cover statement is equivalent to the target and the reduction loses nothing. -/
theorem cover_of_lim
    (h : atTop.Tendsto (fun n ↦ ⨆ m : Fin n, σ 0 m + m - n) atTop) :
    ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, m < n ∧ n + M ≤ m + m.divisors.card := by
  intro M
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 h (M + 1))
  refine ⟨N + 1, fun n hn => ?_⟩
  have hNn : N ≤ n := by omega
  have hM := hN n hNn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨k, hk⟩ :=
    exists_eq_ciSup_of_finite (f := fun k : Fin n => σ 0 (k : ℕ) + (k : ℕ) - n)
  refine ⟨k, k.2, ?_⟩
  have h2 : σ 0 (k : ℕ) = (k : ℕ).divisors.card := ArithmeticFunction.sigma_zero_apply _
  have h3 : M + 1 ≤ σ 0 (k : ℕ) + (k : ℕ) - n := hM.trans hk.symm.le
  omega

/-- An even number `2 * k` with `k ≥ 3` has at least the four divisors `1, 2, k, 2 * k`. -/
theorem four_le_card_divisors_two_mul (k : ℕ) (hk : 3 ≤ k) : 4 ≤ (2 * k).divisors.card := by
  have hsub : ({1, 2, k, 2 * k} : Finset ℕ) ⊆ (2 * k).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    rcases hd with rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact dvd_rfl
  have h1 : (1 : ℕ) ∉ ({2, k, 2 * k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : (2 : ℕ) ∉ ({k, 2 * k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h3 : k ∉ ({2 * k} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have hcard : ({1, 2, k, 2 * k} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  calc 4 = ({1, 2, k, 2 * k} : Finset ℕ).card := hcard.symm
    _ ≤ (2 * k).divisors.card := Finset.card_le_card hsub

/-- Levels `M ≤ 2`, elementary: for `n ≥ 8` some `m < n` has `n + 2 ≤ m + τ(m)`.
For odd `n` take `m = n - 1`, for even `n` take `m = n - 2`. -/
theorem cover_two (n : ℕ) (hn : 8 ≤ n) : ∃ m : ℕ, m < n ∧ n + 2 ≤ m + m.divisors.card := by
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · have h := four_le_card_divisors_two_mul (k - 1) (by omega)
    refine ⟨2 * (k - 1), by omega, ?_⟩
    omega
  · have h := four_le_card_divisors_two_mul k (by omega)
    refine ⟨2 * k, by omega, ?_⟩
    omega

/-- A multiple `4 * k` with `k ≥ 3` has at least the five divisors `1, 2, 4, 2 * k, 4 * k`. -/
theorem five_le_card_divisors_four_mul (k : ℕ) (hk : 3 ≤ k) : 5 ≤ (4 * k).divisors.card := by
  have hsub : ({1, 2, 4, 2 * k, 4 * k} : Finset ℕ) ⊆ (4 * k).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact Dvd.intro (2 * k) (by ring)
    · exact dvd_mul_right _ _
    · exact Dvd.intro 2 (by ring)
    · exact dvd_rfl
  have h1 : (1 : ℕ) ∉ ({2, 4, 2 * k, 4 * k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : (2 : ℕ) ∉ ({4, 2 * k, 4 * k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h3 : (4 : ℕ) ∉ ({2 * k, 4 * k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h4 : 2 * k ∉ ({4 * k} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have hcard : ({1, 2, 4, 2 * k, 4 * k} : Finset ℕ).card = 5 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4, Finset.card_singleton]
  calc 5 = ({1, 2, 4, 2 * k, 4 * k} : Finset ℕ).card := hcard.symm
    _ ≤ (4 * k).divisors.card := Finset.card_le_card hsub

/-- Level `M = 3` away from the hard class: if `4` does not divide `n` and `n ≥ 11`, some
`m < n` has `n + 3 ≤ m + τ(m)` (odd `n`: `m = n - 1`; `n = 4 * j + 2`: `m = n - 2`).
So the open part of level `3` lies inside the class `4 ∣ n`. -/
theorem cover_three_of_not_four_dvd (n : ℕ) (hn : 11 ≤ n) (h4 : ¬ 4 ∣ n) :
    ∃ m : ℕ, m < n ∧ n + 3 ≤ m + m.divisors.card := by
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := by
      rcases Nat.even_or_odd' k with ⟨j, hj | hj⟩
      · exact absurd (Dvd.intro j (by omega)) h4
      · exact ⟨j, hj⟩
    have h := five_le_card_divisors_four_mul j (by omega)
    refine ⟨4 * j, by omega, ?_⟩
    omega
  · have h := four_le_card_divisors_two_mul k (by omega)
    refine ⟨2 * k, by omega, ?_⟩
    omega

/-- `3 * k` with `k ≥ 4` has at least the four divisors `1, 3, k, 3 * k`. -/
theorem four_le_card_divisors_three_mul (k : ℕ) (hk : 4 ≤ k) : 4 ≤ (3 * k).divisors.card := by
  have hsub : ({1, 3, k, 3 * k} : Finset ℕ) ⊆ (3 * k).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    rcases hd with rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact dvd_rfl
  have h1 : (1 : ℕ) ∉ ({3, k, 3 * k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : (3 : ℕ) ∉ ({k, 3 * k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h3 : k ∉ ({3 * k} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have hcard : ({1, 3, k, 3 * k} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  calc 4 = ({1, 3, k, 3 * k} : Finset ℕ).card := hcard.symm
    _ ≤ (3 * k).divisors.card := Finset.card_le_card hsub

/-- `6 * k` with `k ≥ 2` has at least the five divisors `1, 2, 3, 6, 6 * k`. -/
theorem five_le_card_divisors_six_mul (k : ℕ) (hk : 2 ≤ k) : 5 ≤ (6 * k).divisors.card := by
  have hsub : ({1, 2, 3, 6, 6 * k} : Finset ℕ) ⊆ (6 * k).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact Dvd.intro (3 * k) (by ring)
    · exact Dvd.intro (2 * k) (by ring)
    · exact dvd_mul_right _ _
    · exact dvd_rfl
  have h1 : (1 : ℕ) ∉ ({2, 3, 6, 6 * k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : (2 : ℕ) ∉ ({3, 6, 6 * k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h3 : (3 : ℕ) ∉ ({6, 6 * k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h4 : (6 : ℕ) ∉ ({6 * k} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have hcard : ({1, 2, 3, 6, 6 * k} : Finset ℕ).card = 5 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4, Finset.card_singleton]
  calc 5 = ({1, 2, 3, 6, 6 * k} : Finset ℕ).card := hcard.symm
    _ ≤ (6 * k).divisors.card := Finset.card_le_card hsub

/-- `8 * j` with `j ≥ 5` has at least the seven divisors `1, 2, 4, 8, 2 * j, 4 * j, 8 * j`. -/
theorem seven_le_card_divisors_eight_mul (j : ℕ) (hj : 5 ≤ j) : 7 ≤ (8 * j).divisors.card := by
  have hsub : ({1, 2, 4, 8, 2 * j, 4 * j, 8 * j} : Finset ℕ) ⊆ (8 * j).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact Dvd.intro (4 * j) (by ring)
    · exact Dvd.intro (2 * j) (by ring)
    · exact dvd_mul_right _ _
    · exact Dvd.intro 4 (by ring)
    · exact Dvd.intro 2 (by ring)
    · exact dvd_rfl
  have h1 : (1 : ℕ) ∉ ({2, 4, 8, 2 * j, 4 * j, 8 * j} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : (2 : ℕ) ∉ ({4, 8, 2 * j, 4 * j, 8 * j} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h3 : (4 : ℕ) ∉ ({8, 2 * j, 4 * j, 8 * j} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h4 : (8 : ℕ) ∉ ({2 * j, 4 * j, 8 * j} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h5 : 2 * j ∉ ({4 * j, 8 * j} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h6 : 4 * j ∉ ({8 * j} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have hcard : ({1, 2, 4, 8, 2 * j, 4 * j, 8 * j} : Finset ℕ).card = 7 := by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
      Finset.card_insert_of_notMem h5, Finset.card_insert_of_notMem h6, Finset.card_singleton]
  calc 7 = ({1, 2, 4, 8, 2 * j, 4 * j, 8 * j} : Finset ℕ).card := hcard.symm
    _ ≤ (8 * j).divisors.card := Finset.card_le_card hsub

/-- Level `M = 3` outside the hard class: if `24` does not divide `n` and `n ≥ 44`, some
`m < n` has `n + 3 ≤ m + τ(m)`. So the open part of level `3` lies inside the class `24 ∣ n`. -/
theorem cover_three_of_not_twentyfour_dvd (n : ℕ) (hn : 44 ≤ n) (h : ¬ 24 ∣ n) :
    ∃ m : ℕ, m < n ∧ n + 3 ≤ m + m.divisors.card := by
  by_cases h2 : n % 2 = 1
  · have h' := four_le_card_divisors_two_mul (n / 2) (by omega)
    refine ⟨2 * (n / 2), by omega, ?_⟩
    omega
  by_cases h4 : n % 4 = 2
  · have h' := five_le_card_divisors_four_mul (n / 4) (by omega)
    refine ⟨4 * (n / 4), by omega, ?_⟩
    omega
  by_cases h8 : n % 8 = 4
  · have h' := seven_le_card_divisors_eight_mul (n / 8) (by omega)
    refine ⟨8 * (n / 8), by omega, ?_⟩
    omega
  by_cases h31 : n % 3 = 1
  · have h' := four_le_card_divisors_three_mul (n / 3) (by omega)
    refine ⟨3 * (n / 3), by omega, ?_⟩
    omega
  by_cases h32 : n % 3 = 2
  · have h' := five_le_card_divisors_six_mul (n / 6) (by omega)
    refine ⟨6 * (n / 6), by omega, ?_⟩
    omega
  · exact absurd (Nat.dvd_of_mod_eq_zero (by omega)) h

/-- OPEN core (the only gap): the conjecture for the levels `M ≥ 3`, in pure-Nat form, where at
level `M = 3` only the class `24 ∣ n` is left. Already `M = 3` says that only finitely many `n`
satisfy the main problem `erdos_647`. -/
theorem core_open (M : ℕ) (hM : 3 ≤ M) :
    ∃ N : ℕ, ∀ n ≥ N, (M = 3 → 24 ∣ n) → ∃ m : ℕ, m < n ∧ n + M ≤ m + m.divisors.card := by
  sorry

/-- Levels `M ≥ 3` from the open core; level `3` off the class `24 ∣ n` is elementary. -/
theorem core_ge_three (M : ℕ) (hM : 3 ≤ M) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, m < n ∧ n + M ≤ m + m.divisors.card := by
  obtain ⟨N, hN⟩ := core_open M hM
  refine ⟨N + 44, fun n hn => ?_⟩
  by_cases h : M = 3 → 24 ∣ n
  · exact hN n (by omega) h
  · have hM3 : M = 3 := by
      by_contra hne
      exact h (fun h3 => absurd h3 hne)
    have h24 : ¬ 24 ∣ n := fun hd => h (fun _ => hd)
    obtain ⟨m, hm, hle⟩ := cover_three_of_not_twentyfour_dvd n (by omega) h24
    exact ⟨m, hm, by omega⟩

/-- All levels: `M ≤ 2` from `cover_two`, `M ≥ 3` from the open core. -/
theorem core : ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, m < n ∧ n + M ≤ m + m.divisors.card := by
  intro M
  by_cases hM : 3 ≤ M
  · exact core_ge_three M hM
  · refine ⟨8, fun n hn => ?_⟩
    obtain ⟨m, hm, h⟩ := cover_two n hn
    exact ⟨m, hm, by omega⟩

end E647

theorem OMA.solution : type_of% @Erdos647.erdos_647.variants.lim := by
  exact E647.lim_of_cover E647.core
