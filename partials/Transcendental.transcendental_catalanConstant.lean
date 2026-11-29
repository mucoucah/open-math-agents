import FormalConjectures.Wikipedia.Transcendental

-- Problem: Open questions on transcendence of numbers — transcendental catalanConstant
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/Transcendental.lean:155 (declaration Transcendental.transcendental_catalanConstant)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-- The defining series of the Catalan constant is (absolutely) summable, so the
`tsum` in `catalanConstant` is the genuine constant and not the junk value `0`. -/
theorem OMA.catalan_summable :
    Summable (fun n : ℕ => (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2) := by
  have h2 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have hbase : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have h := (summable_nat_add_iff 1).mpr hbase
    refine h.congr ?_
    intro n
    show (1 : ℝ) / (((n + 1 : ℕ) : ℝ)) ^ 2 = 1 / ((n : ℝ) + 1) ^ 2
    rw [Nat.cast_add, Nat.cast_one]
  refine Summable.of_norm_bounded (g := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) h2 ?_
  intro n
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow]
  rw [Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 * (n : ℝ) + 1 by positivity)]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [sq_nonneg (n : ℝ), hn0]

/-- The Catalan constant is the sum of its defining series. -/
theorem OMA.catalan_hasSum :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2) catalanConstant :=
  OMA.catalan_summable.hasSum

theorem OMA.solution : type_of% @Transcendental.transcendental_catalanConstant := by
  sorry
