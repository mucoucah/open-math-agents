import OMAStatements.S_wp_find_the_value_of_the_de_bruijn_newman_constant

-- Problem: Find the value of the De Bruijn–Newman constant.
-- Upstream: formal-conjectures statements/wp-find-the-value-of-the-de-bruijn-newman-constant.lean:0 (declaration OMA.S_wp_find_the_value_of_the_de_bruijn_newman_constant.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
PARTIAL (relay leg 2). The target is the statement that the de Bruijn-Newman constant is 0.
Given the Rodgers-Tao theorem (Newman conjecture, the constant is nonnegative) this is
equivalent to the Riemann Hypothesis, so the one remaining gap (`deep_inputs`) is exactly
RH (in the form: H_0 has only real zeros) together with Rodgers-Tao.

Everything else below is proved: the order-theoretic reduction of the target to those two
inputs, plus elementary symmetries of H_t.
-/

namespace OMA.DBN

open OMA.S_wp_find_the_value_of_the_de_bruijn_newman_constant

/-- The set of times whose infimum is the de Bruijn-Newman constant. -/
def S : Set ℝ := {t : ℝ | ∀ z : ℂ, H t z = 0 → z.im = 0}

theorem Lambda_eq_sInf : Λ = sInf S := rfl

theorem mem_S_iff (t : ℝ) : t ∈ S ↔ ∀ z : ℂ, H t z = 0 → z.im = 0 := Iff.rfl

/-- Rodgers-Tao form of the lower bound gives that `S` is bounded below by 0. -/
theorem nonneg_of_mem_S
    (hRT : ∀ t : ℝ, t < 0 → ∃ z : ℂ, H t z = 0 ∧ z.im ≠ 0) :
    ∀ t ∈ S, (0 : ℝ) ≤ t := by
  intro t ht
  by_contra hneg
  obtain ⟨z, hz, hzim⟩ := hRT t (not_le.mp hneg)
  exact hzim (ht z hz)

/-- Lower bound half: Rodgers-Tao plus nonemptiness gives `0 ≤ Λ`. -/
theorem Lambda_nonneg_of
    (hRT : ∀ t : ℝ, t < 0 → ∃ z : ℂ, H t z = 0 ∧ z.im ≠ 0)
    (hne : S.Nonempty) : 0 ≤ Λ :=
  le_csInf hne (nonneg_of_mem_S hRT)

/-- Upper bound half: if `S` is bounded below and contains arbitrarily small positive
times (or 0), then `Λ ≤ 0`. -/
theorem Lambda_nonpos_of
    (hbdd : BddBelow S)
    (hRH : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, t < ε ∧ ∀ z : ℂ, H t z = 0 → z.im = 0) :
    Λ ≤ 0 := by
  by_contra hcon
  obtain ⟨t, htε, ht⟩ := hRH Λ (not_le.mp hcon)
  have h1 : Λ ≤ t := csInf_le hbdd ht
  linarith

/-- Order-theoretic reduction of the target to the two deep inputs (weak RH form). -/
theorem Lambda_eq_zero_of
    (hRT : ∀ t : ℝ, t < 0 → ∃ z : ℂ, H t z = 0 ∧ z.im ≠ 0)
    (hRH : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, t < ε ∧ ∀ z : ℂ, H t z = 0 → z.im = 0) :
    Λ = 0 := by
  have hlb : ∀ t ∈ S, (0 : ℝ) ≤ t := nonneg_of_mem_S hRT
  have hne : S.Nonempty := by
    obtain ⟨t, -, ht⟩ := hRH 1 one_pos
    exact ⟨t, ht⟩
  have hbdd : BddBelow S := ⟨0, fun t ht => hlb t ht⟩
  exact le_antisymm (Lambda_nonpos_of hbdd hRH) (Lambda_nonneg_of hRT hne)

/-- Reduction with RH in the form: `H 0` has only real zeros. -/
theorem Lambda_eq_zero_of_zero_mem
    (hRT : ∀ t : ℝ, t < 0 → ∃ z : ℂ, H t z = 0 ∧ z.im ≠ 0)
    (hRH : ∀ z : ℂ, H 0 z = 0 → z.im = 0) : Λ = 0 :=
  Lambda_eq_zero_of hRT (fun _ hε => ⟨0, hε, hRH⟩)

/-- `H t` is an even function of `z`. -/
theorem H_neg (t : ℝ) (z : ℂ) : H t (-z) = H t z := by
  unfold H
  simp only [neg_mul, Complex.cos_neg]

/-- Zeros of `H t` are symmetric under `z ↦ -z`. -/
theorem H_neg_eq_zero_iff (t : ℝ) (z : ℂ) : H t (-z) = 0 ↔ H t z = 0 := by
  rw [H_neg]

/-- Riemann xi function in its entire normalisation:
`xi s = (1/2) * (s * (s - 1) * completedRiemannZeta₀ s + 1)`, which equals
`(1/2) * s * (s - 1) * completedRiemannZeta s` away from `s = 0, 1`. -/
noncomputable def xi (s : ℂ) : ℂ := (1 / 2 : ℂ) * (s * (s - 1) * completedRiemannZeta₀ s + 1)

theorem xi_zero : xi 0 = 1 / 2 := by simp [xi]

theorem xi_one : xi 1 = 1 / 2 := by simp [xi]

theorem xi_eq_of_ne (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = (1 / 2 : ℂ) * (s * (s - 1) * completedRiemannZeta s) := by
  have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have e1 : s * (s - 1) * (1 / s) = s - 1 := by
    calc s * (s - 1) * (1 / s) = (s - 1) * (s * (1 / s)) := by ring
      _ = (s - 1) * 1 := by rw [mul_one_div_cancel h0]
      _ = s - 1 := mul_one _
  have e2 : s * (s - 1) * (1 / (1 - s)) = -s := by
    calc s * (s - 1) * (1 / (1 - s)) = -s * ((1 - s) * (1 / (1 - s))) := by ring
      _ = -s * 1 := by rw [mul_one_div_cancel h1']
      _ = -s := mul_one _
  have e3 : s * (s - 1) * (completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)) =
      s * (s - 1) * completedRiemannZeta₀ s - s * (s - 1) * (1 / s)
        - s * (s - 1) * (1 / (1 - s)) := by ring
  rw [xi, completedRiemannZeta_eq, e3, e1, e2]
  ring

/-- A zero of `xi` is a zero of the completed zeta function, away from `0` and `1`. -/
theorem completedRiemannZeta_eq_zero_of_xi_eq_zero {s : ℂ} (h : xi s = 0) :
    s ≠ 0 ∧ s ≠ 1 ∧ completedRiemannZeta s = 0 := by
  have h0 : s ≠ 0 := by
    rintro rfl
    rw [xi_zero] at h
    norm_num at h
  have h1 : s ≠ 1 := by
    rintro rfl
    rw [xi_one] at h
    norm_num at h
  refine ⟨h0, h1, ?_⟩
  rw [xi_eq_of_ne s h0 h1] at h
  have h1' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h2 : s * (s - 1) * completedRiemannZeta s = 0 := by
    rcases mul_eq_zero.mp h with h' | h'
    · norm_num at h'
    · exact h'
  rcases mul_eq_zero.mp h2 with h3 | h3
  · rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 h0
    · exact absurd h4 h1'
  · exact h3

theorem completedRiemannZeta_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    completedRiemannZeta s ≠ 0 := by
  have h0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    linarith
  have hz := riemannZeta_ne_zero_of_one_lt_re hs
  rw [riemannZeta_def_of_ne_zero h0] at hz
  intro hc
  rw [hc, zero_div] at hz
  exact hz rfl

/-- A zero of `xi` is a nontrivial zero of the Riemann zeta function. -/
theorem riemannZeta_zero_nontrivial_of_xi_eq_zero {s : ℂ} (h : xi s = 0) :
    riemannZeta s = 0 ∧ (¬∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1 := by
  obtain ⟨h0, h1, hL⟩ := completedRiemannZeta_eq_zero_of_xi_eq_zero h
  refine ⟨?_, ?_, h1⟩
  · rw [riemannZeta_def_of_ne_zero h0, hL, zero_div]
  · rintro ⟨n, hn⟩
    have hre : (1 - s) = ((2 * (n : ℝ) + 3 : ℝ) : ℂ) := by
      rw [hn]
      push_cast
      ring
    have h3 : completedRiemannZeta (1 - s) ≠ 0 := by
      apply completedRiemannZeta_ne_zero_of_one_lt_re
      rw [hre, Complex.ofReal_re]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [completedRiemannZeta_one_sub] at h3
    exact h3 hL

/-- Under the Riemann Hypothesis every zero of `xi` has real part `1/2`. -/
theorem re_eq_half_of_xi_eq_zero (hRH : RiemannHypothesis) {s : ℂ} (h : xi s = 0) :
    s.re = 1 / 2 := by
  obtain ⟨hz, hnt, h1⟩ := riemannZeta_zero_nontrivial_of_xi_eq_zero h
  exact hRH s hz hnt h1

theorem half_add_I_mul_re (z : ℂ) : (1 / 2 + Complex.I * z / 2).re = 1 / 2 - z.im / 2 := by
  have key : (1 / 2 + Complex.I * z / 2) =
      (((1 / 2 - z.im / 2 : ℝ)) : ℂ) + ((z.re / 2 : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    push_cast
    linear_combination ((z.im : ℂ) / 2) * Complex.I_sq
  rw [key, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]

/-- RH half of the target, reduced to the Mathlib `RiemannHypothesis` and the classical
identity `H 0 z = c * xi (1/2 + I z / 2)` (true with `c = 1/8`). -/
theorem real_zeros_of_RH_of_xi_identity (hRH : RiemannHypothesis)
    (c : ℂ) (hc : c ≠ 0)
    (hXi : ∀ z : ℂ, H 0 z = c * xi (1 / 2 + Complex.I * z / 2)) :
    ∀ z : ℂ, H 0 z = 0 → z.im = 0 := by
  intro z hz
  rw [hXi z] at hz
  have hxi : xi (1 / 2 + Complex.I * z / 2) = 0 := by
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h hc
    · exact h
  have hre := re_eq_half_of_xi_eq_zero hRH hxi
  rw [half_add_I_mul_re] at hre
  linarith

/-- Full conditional statement: the target follows from Rodgers-Tao, the Mathlib
`RiemannHypothesis` and the classical xi identity. -/
theorem Lambda_eq_zero_of_RT_RH_xi
    (hRT : ∀ t : ℝ, t < 0 → ∃ z : ℂ, H t z = 0 ∧ z.im ≠ 0)
    (hRH : RiemannHypothesis)
    (hXi : ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, H 0 z = c * xi (1 / 2 + Complex.I * z / 2)) :
    Λ = 0 := by
  obtain ⟨c, hc, hXi'⟩ := hXi
  exact Lambda_eq_zero_of_zero_mem hRT (real_zeros_of_RH_of_xi_identity hRH c hc hXi')

/-- OPEN (the whole difficulty; the single remaining gap of this file).
(1) Rodgers-Tao 2018 (Newman conjecture): for `t < 0`, `H t` has a non-real zero.
(2) The Riemann Hypothesis (Mathlib `RiemannHypothesis`), which is OPEN.
(3) Classical identity `H 0 z = (1/8) * xi (1/2 + I z / 2)` (Riemann; provable, not yet done). -/
theorem deep_inputs :
    (∀ t : ℝ, t < 0 → ∃ z : ℂ, H t z = 0 ∧ z.im ≠ 0) ∧
    RiemannHypothesis ∧
    (∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, H 0 z = c * xi (1 / 2 + Complex.I * z / 2)) := by
  sorry

end OMA.DBN

theorem OMA.solution : type_of% @OMA.S_wp_find_the_value_of_the_de_bruijn_newman_constant.main := by
  exact OMA.DBN.Lambda_eq_zero_of_RT_RH_xi OMA.DBN.deep_inputs.1 OMA.DBN.deep_inputs.2.1
    OMA.DBN.deep_inputs.2.2
