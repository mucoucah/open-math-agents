import FormalConjectures.ErdosProblems.«538»

/-
STATUS: PARTIAL, NOT SUBMITTABLE. One open lemma (OMA.core). The value in OMA.answer is a CANDIDATE only.

Erdos Problem 538, main statement (answer type): for fixed r >= 2 find an explicit f with
maxMass r N ~ f r N as N -> infinity. This asymptotic is OPEN. Only the order
log N / log log N is known (matching-order variant; Colin Snyder and GPT-5.6, Lean source in
plby/lean-proofs, src/latest/ErdosProblems/Erdos538, 41 files; it proves the variant only,
constants 2r above and 1/8192 below, so it cannot give the asymptotic and is not used here).

What is known on paper about the constant c_r = lim maxMass r N * log log N / log N (if it exists):
* Erdos: c_r <= r (double count pairs (p, a), p <= P, against m = p a <= N P).
* Sharper (this relay, paper sketch only, not in Lean): c_r <= r - 1. For a in A and a prime p,
  the parent m = a p has the child a, so at most r - 1 primes q | a, q != p, have (a / q) p in A.
  Summing 1 / (a p) over a in A and p <= N, writing b = a / q and D_b = sum of 1 / q over primes q
  with b q in A, gives sum_b D_b ^ 2 / b <= (r - 1) mass S + small, and Cauchy-Schwarz with
  sum_b D_b / b = sum_{a in A} omega(a) / a (about log log N * mass) gives
  mass <= (1 + o(1)) (r - 1) log N / log log N.
* No construction reaching r - 1 is known; the analogous uniform Turan problem (K4 minus an edge)
  is open, so the candidate below may be false.
-/

open Asymptotics Filter

namespace OMA538


/-- The empty set is admissible, so the supremum in `maxMass` is over a nonempty family. -/
lemma admissible_empty (r N : ℕ) : Erdos538.Admissible r N ∅ := by
  refine ⟨by simp, fun m => ?_⟩
  simp [Erdos538.representations]

/-- An admissible set lies in `{1, …, N}`. -/
lemma admissible_subset_Icc {r N : ℕ} {A : Finset ℕ} (h : Erdos538.Admissible r N A) :
    A ⊆ Finset.Icc 1 N := by
  intro a ha
  exact Finset.mem_Icc.mpr (h.1 a ha)

/-- Trivial bound: the reciprocal mass of an admissible set is at most the harmonic sum. -/
lemma mass_le_harmonic {r N : ℕ} {A : Finset ℕ} (h : Erdos538.Admissible r N A) :
    (Erdos538.reciprocalMass A : ℝ) ≤ ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / a := by
  unfold Erdos538.reciprocalMass
  push_cast
  exact Finset.sum_le_sum_of_subset_of_nonneg (admissible_subset_Icc h)
    (fun i _ _ => by positivity)

/-- The family of admissible masses is bounded above. -/
lemma bddAbove_masses (r N : ℕ) :
    BddAbove ((fun A => (Erdos538.reciprocalMass A : ℝ)) '' {A : Finset ℕ | Erdos538.Admissible r N A}) := by
  refine ⟨∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / a, ?_⟩
  rintro x ⟨A, hA, rfl⟩
  exact mass_le_harmonic hA

/-- Every admissible set has mass at most `maxMass`. -/
lemma mass_le_maxMass {r N : ℕ} {A : Finset ℕ} (h : Erdos538.Admissible r N A) :
    (Erdos538.reciprocalMass A : ℝ) ≤ Erdos538.maxMass r N :=
  le_csSup (bddAbove_masses r N) ⟨A, h, rfl⟩

/-- `maxMass` is at most any uniform bound on admissible masses. -/
lemma maxMass_le {r N : ℕ} {B : ℝ}
    (h : ∀ A : Finset ℕ, Erdos538.Admissible r N A → (Erdos538.reciprocalMass A : ℝ) ≤ B) :
    Erdos538.maxMass r N ≤ B := by
  refine csSup_le ⟨_, ∅, admissible_empty r N, rfl⟩ ?_
  rintro x ⟨A, hA, rfl⟩
  exact h A hA

/-- `maxMass` is nonnegative. -/
lemma maxMass_nonneg (r N : ℕ) : 0 ≤ Erdos538.maxMass r N := by
  have h := mass_le_maxMass (admissible_empty r N)
  simpa [Erdos538.reciprocalMass] using h

end OMA538

/-- CANDIDATE value only (the proved-on-paper upper constant `r - 1`); the true asymptotic is open. -/
noncomputable def OMA.answer : ℕ → ℕ → ℝ :=
  fun r N => ((r : ℝ) - 1) * Real.log N / Real.log (Real.log N)

/-- The candidate value is positive for `r ≥ 2` and `N ≥ 3`. -/
lemma OMA538.answer_pos {r N : ℕ} (hr : 2 ≤ r) (hN : 3 ≤ N) : 0 < OMA.answer r N := by
  have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hN' : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have he : Real.exp 1 < (N : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hN'
  have hlog : 1 < Real.log N := by
    have h := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  have hloglog : 0 < Real.log (Real.log N) := Real.log_pos hlog
  unfold OMA.answer
  have h1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < Real.log N := by linarith
  positivity

/-- Glue (proved): two one-sided `(1 ± ε)` bounds, eventually in `N`, give the asymptotic. -/
lemma OMA538.core_of_bounds (r : ℕ) (hr : 2 ≤ r)
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      Erdos538.maxMass r N ≤ (1 + ε) * OMA.answer r N)
    (hlo : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      (1 - ε) * OMA.answer r N ≤ Erdos538.maxMass r N) :
    Erdos538.maxMass r ~[atTop] OMA.answer r := by
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < OMA.answer r N := by
    filter_upwards [eventually_ge_atTop 3] with N hN using OMA538.answer_pos hr hN
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hup c hc, hlo c hc, hpos] with N h1 h2 h3
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h3, abs_le]
  constructor <;> nlinarith [h1, h2, h3]

/-- OPEN: the asymptotic of `maxMass`. This is the whole research content of the problem. -/
theorem OMA.core (r : ℕ) (hr : 2 ≤ r) : Erdos538.maxMass r ~[atTop] OMA.answer r := by
  sorry

theorem OMA.solution : Erdos538.erdos_538.answer = OMA.answer → type_of% @Erdos538.erdos_538 := by
  intro h
  rw [h]
  exact OMA.core
