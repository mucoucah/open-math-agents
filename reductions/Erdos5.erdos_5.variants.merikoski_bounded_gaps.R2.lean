import FormalConjectures.ErdosProblems.«5»
import Mathlib

-- Reduction Erdos5.erdos_5.variants.merikoski_bounded_gaps.R2 of Erdős Problem 5 — merikoski bounded gaps
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1: Bombieri-Vinogradov. H2: the conditional Maynard-sieve step of Merikoski
-- (BV implies the strict four-shift theorem in prime normalisation).
-- The normalisation transfer (log p_n / log n -> 1) and the hole argument are proved here.

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R2

open Filter Real Erdos5
open scoped Topology

/-- Bombieri-Vinogradov theorem (level 1/2, fixed residues). -/
def H1 : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
    ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / Real.log x ^ B⌋₊,
      |∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % q = a q % q),
          Real.log p - x / (Nat.totient q : ℝ)| ≤ C * x / Real.log x ^ A

/-- Merikoski [Me20, Thm 1] conditional on Bombieri-Vinogradov: for four distinct
shifts, some difference is a limit point of p_(n+1)-p_n over log p_n. -/
def H2 : Prop :=
  (∀ A : ℝ, 0 < A → ∃ B C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
    ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / Real.log x ^ B⌋₊,
      |∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % q = a q % q),
          Real.log p - x / (Nat.totient q : ℝ)| ≤ C * x / Real.log x ^ A) →
  ∀ β : Fin 4 → ℝ, StrictMono β →
    ∃ i j, i < j ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun k => (primeGap (n k) : ℝ) / log (Nat.nth Nat.Prime (n k)))
        atTop (𝓝 (β j - β i))

/-- Chebyshev: theta x is at least x / 2 for large x. -/
theorem theta_half : ∀ᶠ x : ℝ in atTop, x / 2 ≤ Chebyshev.theta x := by
  have hsqrt : Real.sqrt =o[atTop] (id : ℝ → ℝ) := by
    refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
    filter_upwards [eventually_ge_atTop ((1 / ε) ^ 2)] with x hx
    have hx0 : 0 ≤ x := (sq_nonneg _).trans hx
    have hh : 1 / ε ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hx
    rw [div_le_iff₀ hε] at hh
    simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hx0,
      abs_of_nonneg (Real.sqrt_nonneg x)]
    nlinarith [Real.mul_self_sqrt hx0, Real.sqrt_nonneg x]
  have herr := (Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO hsqrt).bound
    (show (0 : ℝ) < 1 / 16 by norm_num)
  have hlog := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 32 by norm_num)
  filter_upwards [herr, hlog, eventually_ge_atTop (32 : ℝ)] with x he hl hx
  have hx0 : 0 ≤ x := by linarith
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hx0] at he hl
  have hl' := (le_abs_self (Real.log x)).trans hl
  have hlogadd : Real.log (x + 2) ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hpsi := Chebyshev.psi_ge' hx0
  have hdiff := (le_abs_self (Chebyshev.psi x - Chebyshev.theta x)).trans he
  have hprod := mul_le_mul_of_nonneg_left
    (show (2 / 3 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (show 0 ≤ x - 1 by linarith)
  linarith [Real.log_two_lt_d9]

/-- pi(x) is at least x / (2 log x) for large x. -/
theorem pi_ge : ∀ᶠ x : ℝ in atTop, x / (2 * Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  filter_upwards [theta_half, eventually_ge_atTop (3 : ℝ)] with x hx hx3
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 := Chebyshev.theta_le_psi x
  have h2 := Chebyshev.psi_le_primeCounting_mul_log' x
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- p_n is at most 5 n log n for large n. -/
theorem nth_prime_le : ∀ᶠ n : ℕ in atTop, (Nat.nth Nat.Prime n : ℝ) ≤ 5 * n * Real.log n := by
  have hx : Tendsto (fun n : ℕ => 5 * (n : ℝ) * Real.log n) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h3 := h1.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp h1)
    refine (h3.const_mul_atTop (show (0:ℝ) < 5 by norm_num)).congr fun n => ?_
    simp [Function.comp, mul_assoc]
  have hA := hx.eventually pi_ge
  have hB : ∀ᶠ n : ℕ in atTop, Real.log n ≤ 1 / 5 * n := by
    have := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 5 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually this] with n hn
    simp only [id_eq, Real.norm_eq_abs] at hn
    have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    rw [abs_of_nonneg h0] at hn
    exact (le_abs_self _).trans hn
  filter_upwards [hA, hB, eventually_ge_atTop 4] with n hA hB hn4
  have hn : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hlogn : 1 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  set x := 5 * (n : ℝ) * Real.log n with hxdef
  have hxpos : 0 < x := by positivity
  have hx2 : x ≤ (n : ℝ) ^ 2 := by
    rw [hxdef, sq]; nlinarith
  have hlogx : Real.log x ≤ 2 * Real.log n := by
    have := Real.log_le_log hxpos hx2
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlogxpos : 0 < Real.log x := Real.log_pos (by nlinarith)
  have hcount : (n : ℝ) + 1 ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    refine le_trans ?_ hA
    rw [le_div_iff₀ (by positivity)]
    calc ((n:ℝ) + 1) * (2 * Real.log x) ≤ ((n:ℝ) + 1) * (4 * Real.log n) := by
          apply mul_le_mul_of_nonneg_left (by linarith); positivity
      _ ≤ x := by rw [hxdef]; nlinarith
  have hlt : n < Nat.count Nat.Prime (⌊x⌋₊ + 1) := by
    have : n + 1 ≤ Nat.primeCounting ⌊x⌋₊ := by exact_mod_cast hcount
    unfold Nat.primeCounting Nat.primeCounting' at this
    omega
  have := Nat.nth_lt_of_lt_count hlt
  have h3 : Nat.nth Nat.Prime n ≤ ⌊x⌋₊ := by omega
  calc (Nat.nth Nat.Prime n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h3
    _ ≤ x := Nat.floor_le hxpos.le

/-- log p_n / log n tends to 1. -/
theorem log_ratio : Tendsto (fun n : ℕ => log (Nat.nth Nat.Prime n : ℝ) / log n) atTop (𝓝 1) := by
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun y : ℝ => (Real.log 5 + Real.log y) / y) atTop (𝓝 0) := by
    have a := (tendsto_const_nhds (x := Real.log 5)).div_atTop tendsto_id
    have b := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have := a.add b
    simp only [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp [add_div]
  have hup : Tendsto (fun n : ℕ => 1 + (Real.log 5 + Real.log (Real.log n)) / Real.log n)
      atTop (𝓝 1) := by
    simpa using (hsmall.comp hL).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 0 < Real.log n := Real.log_pos (by linarith)
    rw [le_div_iff₀ hlog, one_mul]
    apply Real.log_le_log (by linarith)
    have := Nat.add_two_le_nth_prime n
    exact_mod_cast (by omega : n ≤ Nat.nth Nat.Prime n)
  · filter_upwards [nth_prime_le, eventually_ge_atTop 3] with n hp hn
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 1 < Real.log n := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hppos : (0 : ℝ) < Nat.nth Nat.Prime n := by
      have := Nat.add_two_le_nth_prime n
      exact_mod_cast (by omega : 0 < Nat.nth Nat.Prime n)
    have h1 : Real.log (Nat.nth Nat.Prime n) ≤ Real.log (5 * n * Real.log n) :=
      Real.log_le_log hppos hp
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)] at h1
    rw [div_le_iff₀ (by linarith), add_mul, one_mul, div_mul_cancel₀ _ (by linarith)]
    linarith

/-- Transfer: a limit point in the prime normalisation is a limit point of normalizedGap. -/
theorem transfer {d : ℝ} {n : ℕ → ℕ} (hn : StrictMono n)
    (h : Tendsto (fun k => (primeGap (n k) : ℝ) / log (Nat.nth Nat.Prime (n k))) atTop (𝓝 d)) :
    d ∈ limitPointSet := by
  rw [mem_limitPointSet_iff]
  refine ⟨n, hn, ?_⟩
  have hr := (log_ratio.comp hn.tendsto_atTop)
  have hm := h.mul hr
  rw [mul_one] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk2 : 2 ≤ n k := le_trans hk (hn.id_le k)
  have hn' : (2 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast hk2
  have hp : (2 : ℝ) ≤ (Nat.nth Nat.Prime (n k) : ℝ) := by
    have := Nat.add_two_le_nth_prime (n k)
    exact_mod_cast (by omega : 2 ≤ Nat.nth Nat.Prime (n k))
  have hl1 : 0 < Real.log (Nat.nth Nat.Prime (n k) : ℝ) := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log (n k : ℝ) := Real.log_pos (by linarith)
  simp only [Function.comp, normalizedGap]
  field_simp

open Set

/-- If S has holes of every length, there is a map g with x < g x and
g x - y outside S whenever 0 <= y <= x. -/
theorem hole_map (S : Set ℝ)
    (holes : ∀ C : ℝ, 0 ≤ C → ∃ T : ℝ, 0 ≤ T ∧ ∀ z ∈ S, z < T ∨ T + C < z) :
    ∃ g : ℝ → ℝ, (∀ x, 0 ≤ x → x < g x) ∧ ∀ x y, 0 ≤ y → y ≤ x → g x - y ∉ S := by
  have h (x : ℝ) := holes (max x 0 + 1) (by linarith [le_max_right x 0])
  choose T hT hz using h
  refine ⟨fun x => T x + x + 1, fun x _ => by linarith [hT x], fun x y hy hyx hS => ?_⟩
  have : max x 0 = x := max_eq_left (hy.trans hyx)
  rcases hz x _ hS with h1 | h1
  · linarith
  · rw [this] at h1
    linarith

theorem main : H1 → H2 → type_of% @Erdos5.erdos_5.variants.merikoski_bounded_gaps := by
  intro hbv hcond
  by_contra! hno
  obtain ⟨g, hg1, hg2⟩ := hole_map limitPointSet (by
    intro C hC
    obtain ⟨T, hT, he⟩ := hno C hC
    refine ⟨T, hT, fun z hz => ?_⟩
    by_contra! hc
    have hx : z ∈ limitPointSet ∩ Icc T (T + C) := ⟨hz, hc.1, hc.2⟩
    rw [he] at hx
    exact hx)
  set b1 := g 0
  set b2 := g b1
  set b3 := g b2
  have h1 : 0 < b1 := hg1 0 le_rfl
  have h2 : b1 < b2 := hg1 b1 h1.le
  have h3 : b2 < b3 := hg1 b2 (h1.trans h2).le
  have hmono : StrictMono (![0, b1, b2, b3] : Fin 4 → ℝ) := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  obtain ⟨i, j, hij, n, hn, hlim⟩ := hcond hbv _ hmono
  have hmem := transfer hn hlim
  fin_cases i <;> fin_cases j <;> simp at hij hmem
  · exact hg2 0 0 le_rfl le_rfl (by simpa using hmem)
  · exact hg2 b1 0 le_rfl h1.le (by simpa using hmem)
  · exact hg2 b2 0 le_rfl (h1.trans h2).le (by simpa using hmem)
  · exact hg2 b1 b1 h1.le le_rfl hmem
  · exact hg2 b2 b1 h1.le h2.le hmem
  · exact hg2 b2 b2 (h1.trans h2).le le_rfl hmem

end OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R2
