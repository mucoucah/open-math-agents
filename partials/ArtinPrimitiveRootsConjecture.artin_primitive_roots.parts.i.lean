import FormalConjectures.Wikipedia.ArtinPrimitiveRootsConjecture
-- Problem: Artin's Conjecture on Primitive Roots
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean:108 (declaration ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- PARTIAL (one sorry, OMA.core). The target is the unconditional Artin conjecture (open).
-- Compiled here: the primitive root criterion (OMA.orderOf_eq_iff), the rewriting of S a
-- into Hooley sieve form (OMA.S_eq), the truncation inclusion (OMA.S_subset_trunc), the
-- sieve sandwich for relative densities (OMA.hasDensity_of_sandwich), the description of
-- the sieve tail (OMA.trunc_diff_subset) and the glue from OMA.core to OMA.solution.
-- No external Lean was copied.

/-- Primitive root criterion: for a prime `p`, the residue of `a` has order `p - 1` iff it is
nonzero and no prime `q` dividing `p - 1` satisfies `a ^ ((p - 1) / q) = 1`. -/
theorem OMA.orderOf_eq_iff (a : ℤ) {p : ℕ} (hp : p.Prime) :
    orderOf (a : ZMod p) = p - 1 ↔
      ((a : ZMod p) ≠ 0 ∧
        ∀ q : ℕ, q.Prime → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1) := by
  have := Fact.mk hp
  have h2 := hp.two_le
  constructor
  · intro hord
    have ha0 : (a : ZMod p) ≠ 0 := by
      intro h0
      have h1 : (a : ZMod p) ^ (p - 1) = 1 := by
        rw [← hord]
        exact pow_orderOf_eq_one _
      rw [h0, zero_pow (by omega)] at h1
      exact zero_ne_one h1
    refine ⟨ha0, fun q hq hqd => ?_⟩
    refine pow_ne_one_of_lt_orderOf ?_ ?_
    · have hle : q ≤ p - 1 := Nat.le_of_dvd (by omega) hqd
      exact (Nat.div_pos hle hq.pos).ne'
    · rw [hord]
      exact Nat.div_lt_self (by omega) hq.one_lt
  · rintro ⟨ha0, hq⟩
    exact orderOf_eq_of_pow_and_pow_div_prime (by omega)
      (ZMod.pow_card_sub_one_eq_one ha0) hq

/-- `S a` in Hooley sieve form. -/
theorem OMA.S_eq (a : ℤ) : ArtinPrimitiveRootsConjecture.S a =
    {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
      ∀ q : ℕ, q.Prime → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1} := by
  ext p
  constructor
  · rintro ⟨hp, hord⟩
    exact ⟨hp, (OMA.orderOf_eq_iff a hp).1 hord⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, (OMA.orderOf_eq_iff a hp).2 h⟩

/-- Truncation: `S a` is contained in the set of primes passing the sieve conditions
for the primes `q ≤ y` only. (These truncated sets are Chebotarev sets.) -/
theorem OMA.S_subset_trunc (a : ℤ) (y : ℕ) : ArtinPrimitiveRootsConjecture.S a ⊆
    {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
      ∀ q : ℕ, q.Prime → q ≤ y → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1} := by
  intro p hp
  rw [OMA.S_eq a] at hp
  obtain ⟨hpp, ha0, hq⟩ := hp
  exact ⟨hpp, ha0, fun q hqp _ hqd => hq q hqp hqd⟩

/-- Sieve sandwich for relative densities: if `S ⊆ T y` for all `y` and for every `ε > 0`
some level `y` has `T y` of relative density within `ε` of `x` while `T y \ S` eventually
has partial density at most `ε`, then `S` has relative density `x`. -/
theorem OMA.hasDensity_of_sandwich (S P : Set ℕ) (T : ℕ → Set ℕ) (x : ℝ)
    (hST : ∀ y, S ⊆ T y)
    (h : ∀ ε > 0, ∃ y : ℕ, ∃ δ : ℝ, |δ - x| ≤ ε ∧ (T y).HasDensity δ P ∧
      ∀ᶠ b in Filter.atTop, (T y \ S).partialDensity P b ≤ ε) :
    S.HasDensity x P := by
  show Filter.Tendsto (fun b => S.partialDensity P b) Filter.atTop (nhds x)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, δ, hδ, hT, htail⟩ := h (ε / 4) (by positivity)
  have hT' : Filter.Tendsto (fun b => (T y).partialDensity P b) Filter.atTop (nhds δ) := hT
  rw [Metric.tendsto_atTop] at hT'
  obtain ⟨N1, hN1⟩ := hT' (ε / 4) (by positivity)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 htail
  refine ⟨max N1 N2, fun b hb => ?_⟩
  have h1 : dist ((T y).partialDensity P b) δ < ε / 4 :=
    hN1 b (le_trans (le_max_left _ _) hb)
  have h2 : (T y \ S).partialDensity P b ≤ ε / 4 := hN2 b (le_trans (le_max_right _ _) hb)
  have hfin : ∀ X : Set ℕ, ((X ∩ P) ∩ Set.Iio b).Finite := fun X =>
    (Set.finite_Iio b).subset Set.inter_subset_right
  have hU : (T y ∩ P) ∩ Set.Iio b =
      ((S ∩ P) ∩ Set.Iio b) ∪ (((T y \ S) ∩ P) ∩ Set.Iio b) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_Iio]
    constructor
    · rintro ⟨⟨hTn, hP⟩, hb⟩
      by_cases hS : n ∈ S
      · exact Or.inl ⟨⟨hS, hP⟩, hb⟩
      · exact Or.inr ⟨⟨⟨hTn, hS⟩, hP⟩, hb⟩
    · rintro (⟨⟨hS, hP⟩, hb⟩ | ⟨⟨⟨hTn, _⟩, hP⟩, hb⟩)
      · exact ⟨⟨hST y hS, hP⟩, hb⟩
      · exact ⟨⟨hTn, hP⟩, hb⟩
  have hD : Disjoint ((S ∩ P) ∩ Set.Iio b) (((T y \ S) ∩ P) ∩ Set.Iio b) := by
    rw [Set.disjoint_left]
    rintro n ⟨⟨hS, _⟩, _⟩ ⟨⟨⟨_, hnS⟩, _⟩, _⟩
    exact hnS hS
  have hcard : ((T y ∩ P) ∩ Set.Iio b).ncard =
      ((S ∩ P) ∩ Set.Iio b).ncard + (((T y \ S) ∩ P) ∩ Set.Iio b).ncard := by
    rw [hU, Set.ncard_union_eq hD (hfin S) (hfin (T y \ S))]
  have hsplit : (T y).partialDensity P b =
      S.partialDensity P b + (T y \ S).partialDensity P b := by
    show (((T y ∩ P) ∩ Set.Iio b).ncard : ℝ) / ((P ∩ Set.Iio b).ncard : ℝ) =
      (((S ∩ P) ∩ Set.Iio b).ncard : ℝ) / ((P ∩ Set.Iio b).ncard : ℝ) +
        ((((T y \ S) ∩ P) ∩ Set.Iio b).ncard : ℝ) / ((P ∩ Set.Iio b).ncard : ℝ)
    rw [hcard, Nat.cast_add, add_div]
  have hnn : 0 ≤ (T y \ S).partialDensity P b := by
    show (0 : ℝ) ≤ ((((T y \ S) ∩ P) ∩ Set.Iio b).ncard : ℝ) / ((P ∩ Set.Iio b).ncard : ℝ)
    positivity
  show dist (S.partialDensity P b) x < ε
  rw [Real.dist_eq] at h1 ⊢
  have h1' := abs_lt.1 h1
  have hδ' := abs_le.1 hδ
  rw [abs_lt]
  constructor <;> linarith [h1'.1, h1'.2, hδ'.1, hδ'.2]

/-- The tail of the sieve: a prime passing the level-`y` truncated sieve but not having `a`
as a primitive root has a witness prime `q > y` with `q ∣ p - 1` and `a ^ ((p - 1) / q) = 1`.
Showing that the relative upper density of the right-hand set tends to `0` as `y → ∞` would
suffice for `OMA.core` (this is Hooley's route); it is not known unconditionally. -/
theorem OMA.trunc_diff_subset (a : ℤ) (y : ℕ) :
    {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
      ∀ q : ℕ, q.Prime → q ≤ y → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1} \
        ArtinPrimitiveRootsConjecture.S a ⊆
    {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ y < q ∧ q ∣ p - 1 ∧
      (a : ZMod p) ^ ((p - 1) / q) = 1} := by
  rintro p ⟨⟨hp, ha0, hq⟩, hnS⟩
  rw [OMA.S_eq a] at hnS
  by_contra hcon
  refine hnS ⟨hp, ha0, fun q hqp hqd heq => ?_⟩
  by_cases hle : q ≤ y
  · exact hq q hqp hle hqd heq
  · exact hcon ⟨hp, q, hqp, not_le.1 hle, hqd, heq⟩

/-- REMAINING GAP (open problem): Hooley sieve data for Artin's conjecture. For every `ε > 0`
some truncation level `y` must satisfy: (1) the truncated sieve set has a relative density `δ`
within `ε` of `x` (Chebotarev for the Kummer fields plus convergence and positivity of the
Artin sum, known theorems), and (2) the primes passing the truncated sieve that still fail to
have `a` as a primitive root have partial density at most `ε` eventually. Part (2) is the open
part: Hooley proves it only under the Riemann hypothesis for the Kummer fields.
Note: this core forces `x` to be the limit of the truncated densities, so it is the
quantitative form of the conjecture (sufficient for the target, and what Hooley proves
conditionally); the target itself only asks for some positive density. -/
theorem OMA.core (a : ℤ) (ha : ¬IsSquare a) (ha' : a ≠ -1) :
    ∃ x > 0, ∀ ε > 0, ∃ y : ℕ, ∃ δ : ℝ, |δ - x| ≤ ε ∧
      ({p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
        ∀ q : ℕ, q.Prime → q ≤ y → q ∣ p - 1 →
          (a : ZMod p) ^ ((p - 1) / q) ≠ 1}).HasDensity δ {p | p.Prime} ∧
      ∀ᶠ b in Filter.atTop,
        ({p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
          ∀ q : ℕ, q.Prime → q ≤ y → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1} \
            ArtinPrimitiveRootsConjecture.S a).partialDensity {p | p.Prime} b ≤ ε := by
  sorry

theorem OMA.solution : type_of% @ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i := by
  intro a ha ha'
  obtain ⟨x, hx, h⟩ := OMA.core a ha ha'
  exact ⟨x, hx, OMA.hasDensity_of_sandwich (ArtinPrimitiveRootsConjecture.S a)
    {p : ℕ | p.Prime}
    (fun y => {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
      ∀ q : ℕ, q.Prime → q ≤ y → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1}) x
    (fun y => OMA.S_subset_trunc a y) h⟩
