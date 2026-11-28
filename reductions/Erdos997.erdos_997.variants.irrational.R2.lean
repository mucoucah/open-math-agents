import FormalConjectures.ErdosProblems.«997»

-- Reduction Erdos997.erdos_997.variants.irrational.R2 of Erdős Problem 997 — irrational
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Baire category argument. For every k the set of multipliers a having a window of k
consecutive primes p on which a p stays within 1/16 of a fixed residue c mod 1 is open, and it
contains every rational t as soon as there are k consecutive primes in a common residue class
modulo the denominator of t. A generic irrational in all these sets fails well-distribution
with eps = 1/8 on an interval of length 1/4 avoiding the arc around c.
The hypotheses are weak forms of Shiu (2000), strings of consecutive primes in one residue
class (any class), split by the parity of the modulus. -/

namespace OMA.R_Erdos997_erdos_997_variants_irrational_R2

open Set Filter

/-- Arbitrarily long strings of consecutive primes in a common residue class, odd modulus. -/
def H1 : Prop := ∀ q k : ℕ, Odd q →
  ∃ m r : ℕ, ∀ i, m ≤ i → i < m + k → Nat.nth Nat.Prime i ≡ r [MOD q]

/-- Arbitrarily long strings of consecutive primes in a common residue class, even modulus. -/
def H2 : Prop := ∀ q k : ℕ, 0 < q → Even q →
  ∃ m r : ℕ, ∀ i, m ≤ i → i < m + k → Nat.nth Nat.Prime i ≡ r [MOD q]

lemma avoid {x c : ℝ} (z : ℤ) (hz : |x - c - z| < 1/16) :
    (Int.fract c < 1/2 → Int.fract x ∉ Ico (5/8 : ℝ) (7/8)) ∧
    (1/2 ≤ Int.fract c → Int.fract x ∉ Ico (1/8 : ℝ) (3/8)) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hz
  have hx := Int.floor_add_fract x
  have hc := Int.floor_add_fract c
  have hc0 := Int.fract_nonneg c
  have hc1 := Int.fract_lt_one c
  set w : ℤ := ⌊x⌋ - ⌊c⌋ - z with hw
  have hw' : (w : ℝ) = ⌊x⌋ - ⌊c⌋ - z := by rw [hw]; push_cast; ring
  constructor
  · rintro hcl ⟨hf1, hf2⟩
    have a1 : (-1 : ℝ) < w := by linarith
    have a2 : (w : ℝ) < 0 := by linarith
    have b1 : (-1 : ℤ) < w := by exact_mod_cast a1
    have b2 : w < 0 := by exact_mod_cast a2
    omega
  · rintro hcl ⟨hf1, hf2⟩
    have a1 : (0 : ℝ) < w := by linarith
    have a2 : (w : ℝ) < 1 := by linarith
    have b1 : (0 : ℤ) < w := by exact_mod_cast a1
    have b2 : w < 1 := by exact_mod_cast a2
    omega

theorem main : H1 → H2 → type_of% @Erdos997.erdos_997.variants.irrational := by
  intro h1 h2
  have run : ∀ q k : ℕ, 0 < q →
      ∃ m r : ℕ, ∀ i, m ≤ i → i < m + k → Nat.nth Nat.Prime i ≡ r [MOD q] := by
    intro q k hq
    rcases Nat.even_or_odd q with he | ho
    · exact h2 q k hq he
    · exact h1 q k ho
  let W : ℕ → Set ℝ := fun k => ⋃ m : ℕ, ⋃ c : ℝ, ⋂ i ∈ Finset.Ioc m (m + k),
    ⋃ z : ℤ, {a : ℝ | |a * (Nat.nth Nat.Prime i : ℝ) - c - z| < 1/16}
  have ho (k : ℕ) : IsOpen (W k) :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_biInter_finset fun _ _ =>
      isOpen_iUnion fun _ => isOpen_lt (by fun_prop) continuous_const
  have hd (k : ℕ) : Dense (W k) := by
    apply (Rat.denseRange_cast (𝕜 := ℝ)).mono
    rintro _ ⟨t, rfl⟩
    obtain ⟨m, r, hm⟩ := run t.den (k + 1) t.den_pos
    refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨(t : ℝ) * r, mem_iInter₂.mpr fun i hi => ?_⟩⟩
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ioc.mp hi
    obtain ⟨v, hv⟩ := (Nat.modEq_iff_dvd.mp (hm i (by omega) (by omega)))
    have hv' : (r : ℝ) - (Nat.nth Nat.Prime i : ℝ) = t.den * (v : ℝ) := by
      exact_mod_cast hv
    refine mem_iUnion.mpr ⟨-(t.num * v), ?_⟩
    show |(t : ℝ) * (Nat.nth Nat.Prime i : ℝ) - (t : ℝ) * r - ((-(t.num * v) : ℤ) : ℝ)| < 1/16
    have hden : (t.den : ℝ) ≠ 0 := by exact_mod_cast t.den_nz
    have e : (t : ℝ) * (Nat.nth Nat.Prime i : ℝ) - (t : ℝ) * r = -(t.num * v : ℝ) := by
      rw [← mul_sub, ← neg_sub, hv', Rat.cast_def]
      field_simp
    rw [e]
    push_cast
    norm_num
  have hG : Dense ({x : ℝ | Irrational x} ∩ ⋂ k, W k) :=
    dense_irrational.inter_of_Gδ IsGδ.setOfPred_irrational
      (IsGδ.iInter_of_isOpen ho) (dense_iInter_of_isOpen ho hd)
  obtain ⟨a, ha, hu⟩ := hG.nonempty
  refine ⟨a, ha, fun hw => ?_⟩
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hw (1/8) (by norm_num))
  obtain ⟨m, hm⟩ := mem_iUnion.mp (mem_iInter.mp hu (k + 1))
  obtain ⟨c, hc⟩ := mem_iUnion.mp hm
  have hK : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → y - x = 1/4 →
      (∀ i ∈ Finset.Ioc m (m + (k + 1)),
        Int.fract (a * (Nat.nth Nat.Prime i : ℝ)) ∉ Ico x y) → False := by
    intro x y hx hxy hy hl hno
    have hc0 : ((Finset.Ioc m (m + (k + 1))).filter
        (fun i => Int.fract (a * (Nat.nth Nat.Prime i : ℝ)) ∈ Ico x y)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr hno
    have h := hk (k + 1) (by omega) m x y hx hxy hy
    simp only at h
    rw [hc0, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg, hl,
      abs_of_nonneg (by positivity)] at h
    linarith
  rcases lt_or_ge (Int.fract c) (1/2) with hlt | hge
  · refine key (5/8) (7/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun i hi => ?_
    obtain ⟨z, hz⟩ := mem_iUnion.mp (mem_iInter₂.mp hc i hi)
    exact (avoid z hz).1 hlt
  · refine key (1/8) (3/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun i hi => ?_
    obtain ⟨z, hz⟩ := mem_iUnion.mp (mem_iInter₂.mp hc i hi)
    exact (avoid z hz).2 hge

end OMA.R_Erdos997_erdos_997_variants_irrational_R2
