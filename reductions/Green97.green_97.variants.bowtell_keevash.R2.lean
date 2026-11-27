import FormalConjectures.GreensOpenProblems.«97»

-- Reduction Green97.green_97.variants.bowtell_keevash.R2 of Bowtell and Keevash.
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Reduction of the Bowtell-Keevash theorem [BoKe21, Theorem 1.2] to the logarithmic
asymptotic `log T(n) / n - log n -> -3` on the two residue classes `n = 1 (mod 6)` (H1) and
`n = 5 (mod 6)` (H2) separately. In `main`, the two classes are recombined (the filter
`toroidalDegrees` is the supremum of the two class filters), positivity of `T(n)` is derived
from the logarithmic asymptotic (`T(n) = 0` would give `-log n`, unbounded below), and the
exponential is taken via `exp (log T(n) / n - log n) = T(n)^(1/n) / n`. -/

namespace OMA.R_Green97_green_97_variants_bowtell_keevash_R2

open Filter Topology Green97

/-- Logarithmic Bowtell-Keevash asymptotic for `n = 1 (mod 6)`. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ ↦ Real.log (numToroidalQueens n : ℝ) / (n : ℝ) - Real.log (n : ℝ))
    (atTop ⊓ 𝓟 {n : ℕ | n % 6 = 1}) (𝓝 (-3))

/-- Logarithmic Bowtell-Keevash asymptotic for `n = 5 (mod 6)`. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ ↦ Real.log (numToroidalQueens n : ℝ) / (n : ℝ) - Real.log (n : ℝ))
    (atTop ⊓ 𝓟 {n : ℕ | n % 6 = 5}) (𝓝 (-3))

theorem main : H1 → H2 → type_of% @Green97.green_97.variants.bowtell_keevash := by
  intro h1 h2
  have hF : toroidalDegrees =
      (atTop ⊓ 𝓟 {n : ℕ | n % 6 = 1}) ⊔ (atTop ⊓ 𝓟 {n : ℕ | n % 6 = 5}) := by
    unfold toroidalDegrees
    rw [← inf_sup_left, sup_principal]
    rfl
  have h : Tendsto
      (fun n : ℕ ↦ Real.log (numToroidalQueens n : ℝ) / (n : ℝ) - Real.log (n : ℝ))
      toroidalDegrees (𝓝 (-3)) := by
    rw [hF]
    exact h1.sup h2
  have hpos : ∀ᶠ n : ℕ in toroidalDegrees, 0 < numToroidalQueens n := by
    have e1 : ∀ᶠ n : ℕ in toroidalDegrees,
        -4 < Real.log (numToroidalQueens n : ℝ) / (n : ℝ) - Real.log (n : ℝ) :=
      h (Ioi_mem_nhds (by norm_num))
    have e2 : ∀ᶠ n : ℕ in toroidalDegrees, Real.exp 4 < (n : ℝ) := by
      apply Filter.Eventually.filter_mono inf_le_left
      obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp 4)
      filter_upwards [eventually_ge_atTop N] with n hn
      exact lt_of_lt_of_le hN (by exact_mod_cast hn)
    filter_upwards [e1, e2] with n hn hn2
    by_contra hc
    have h0 : numToroidalQueens n = 0 := by omega
    rw [h0] at hn
    simp only [Nat.cast_zero, Real.log_zero, zero_div, zero_sub] at hn
    have : 4 < Real.log (n : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos 4) hn2)]
      exact hn2
    linarith
  refine ((Real.continuous_exp.tendsto (-3)).comp h).congr' ?_
  have hge1 : ∀ᶠ n : ℕ in toroidalDegrees, 1 ≤ n :=
    Filter.Eventually.filter_mono inf_le_left (eventually_ge_atTop 1)
  filter_upwards [hge1, hpos] with n hn hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hT_pos : (0 : ℝ) < (numToroidalQueens n : ℝ) := Nat.cast_pos.2 hp
  simp only [Function.comp_apply]
  rw [Real.exp_sub, Real.exp_log hn_pos, Real.rpow_def_of_pos hT_pos]
  rw [mul_one_div]

end OMA.R_Green97_green_97_variants_bowtell_keevash_R2
