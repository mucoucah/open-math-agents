import FormalConjectures.Paper.KaplanskyUInvariant
import Mathlib

-- Problem: Vishik's theorem
-- Upstream: formal-conjectures FormalConjectures/Paper/KaplanskyUInvariant.lean:195 (declaration KaplanskyUInvariant.u_invariant_values.variants.two_pow_add_one)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Adapted direct-limit field and diagonalization structure from OMA PRs (Robert Beathard, nine.R1.lean; rgoldman73-dev, kaplansky_conjecture.R1.H1.lean).
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.VishikTwoPowAddOne

open KaplanskyUInvariant QuadraticMap QuadraticForm Polynomial

noncomputable section

/-! ### Section 1: Basic field, RatFunc, and countability helpers -/

private lemma neZero_two_of_ringHom {K L : Type*} [Field K] [Field L] [NeZero (2 : K)]
    (f : K →+* L) : NeZero (2 : L) := by
  refine ⟨fun h => NeZero.ne (2 : K) (f.injective ?_)⟩
  rw [map_ofNat, map_zero, h]

private lemma exists_common_denom {R : Type*} [Field R] {ι : Type*} [Fintype ι]
    (v : ι → RatFunc R) :
    ∃ (d : Polynomial R) (p : ι → Polynomial R),
      d ≠ 0 ∧ ∀ i, algebraMap (Polynomial R) (RatFunc R) d * v i =
        algebraMap (Polynomial R) (RatFunc R) (p i) := by
  classical
  choose z hz using fun i => IsLocalization.surj (nonZeroDivisors (Polynomial R)) (v i)
  refine ⟨∏ i : ι, ((z i).2 : Polynomial R),
    fun i => (∏ j ∈ Finset.univ.erase i, ((z j).2 : Polynomial R)) * (z i).1, ?_, ?_⟩
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact nonZeroDivisors.ne_zero (z i).2.2
  · intro i
    have hsplit : (∏ j : ι, ((z j).2 : Polynomial R)) =
        (∏ j ∈ Finset.univ.erase i, ((z j).2 : Polynomial R)) * ((z i).2 : Polynomial R) := by
      rw [mul_comm]
      exact (Finset.mul_prod_erase Finset.univ (fun j : ι => ((z j).2 : Polynomial R))
        (Finset.mem_univ i)).symm
    rw [hsplit, map_mul, mul_assoc,
      mul_comm (algebraMap (Polynomial R) (RatFunc R) ((z i).2 : Polynomial R)),
      hz i, ← map_mul]

private lemma countable_polynomial {R : Type*} [Semiring R] [Countable R] :
    Countable (Polynomial R) := by
  classical
  refine Function.Injective.countable
    (f := fun p : Polynomial R =>
      (⟨p.support, p.coeff, fun _ => Polynomial.mem_support_iff⟩ : ℕ →₀ R)) ?_
  intro p q h
  ext n
  exact congrArg (fun g : ℕ →₀ R => g n) h

private lemma countable_ratFunc {R : Type*} [Field R] [Countable R] :
    Countable (RatFunc R) := by
  have : Countable (Polynomial R) := countable_polynomial
  have hsurj : Function.Surjective (fun pair : Polynomial R × nonZeroDivisors (Polynomial R) =>
      IsLocalization.mk' (RatFunc R) pair.1 pair.2) := by
    intro x
    obtain ⟨⟨p, q⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial R)) x
    exact ⟨⟨p, q⟩, h⟩
  exact hsurj.countable

private lemma ratFunc_X_ne_zero (K : Type*) [Field K] : (RatFunc.X : RatFunc K) ≠ 0 := by
  intro h
  have h1 : algebraMap (Polynomial K) (RatFunc K) Polynomial.X =
      algebraMap (Polynomial K) (RatFunc K) 0 := by
    rw [map_zero, ← RatFunc.algebraMap_X]
    exact h
  exact Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial K) (RatFunc K) h1)

/-! ### Section 2: Iterated rational function fields and generic diagonal forms -/

def IterRatFuncOver (K : Type) : ℕ → Type
  | 0 => K
  | n + 1 => RatFunc (IterRatFuncOver K n)

instance instFieldIterRatFuncOver (K : Type) [Field K] :
    ∀ n, Field (IterRatFuncOver K n)
  | 0 => inferInstanceAs (Field K)
  | n + 1 => by
      letI : Field (IterRatFuncOver K n) := instFieldIterRatFuncOver K n
      exact inferInstanceAs (Field (RatFunc (IterRatFuncOver K n)))

def iterRatFuncMap (K : Type) [Field K] :
    ∀ n, K →+* IterRatFuncOver K n
  | 0 => RingHom.id K
  | n + 1 => RatFunc.C.comp (iterRatFuncMap K n)

instance instNeZeroTwoIterRatFuncOver (K : Type) [Field K] [NeZero (2 : K)] (n : ℕ) :
    NeZero (2 : IterRatFuncOver K n) :=
  neZero_two_of_ringHom (iterRatFuncMap K n)

instance instCountableIterRatFuncOver (K : Type) [Field K] [Countable K] :
    ∀ n, Countable (IterRatFuncOver K n)
  | 0 => inferInstanceAs (Countable K)
  | n + 1 => by
      letI : Countable (IterRatFuncOver K n) := instCountableIterRatFuncOver K n
      exact countable_ratFunc

def iterVar (K : Type) [Field K] : ∀ n, Fin n → IterRatFuncOver K n
  | 0 => Fin.elim0
  | n + 1 => Fin.snoc (fun i : Fin n => RatFunc.C (iterVar K n i)) RatFunc.X

lemma iterVar_ne_zero (K : Type) [Field K] :
    ∀ (n : ℕ) (i : Fin n), iterVar K n i ≠ 0
  | 0, i => Fin.elim0 i
  | n + 1, i => by
      refine Fin.lastCases ?_ ?_ i
      · change Fin.snoc (fun j : Fin n => RatFunc.C (iterVar K n j)) RatFunc.X (Fin.last n) ≠ 0
        rw [Fin.snoc_last]
        exact ratFunc_X_ne_zero (IterRatFuncOver K n)
      · intro j
        change Fin.snoc (fun j : Fin n => RatFunc.C (iterVar K n j)) RatFunc.X j.castSucc ≠ 0
        rw [Fin.snoc_castSucc]
        intro h
        exact iterVar_ne_zero K n j (RatFunc.C.injective (by rw [h, map_zero]))

/-! ### Section 3: Elementary anisotropy of the generic diagonal form -/

private lemma coeff_sq_two_mul_of_natDegree_le {K : Type*} [CommRing K]
    (p : Polynomial K) {d : ℕ} (hd : p.natDegree ≤ d) :
    (p ^ 2).coeff (2 * d) = (p.coeff d) ^ 2 := by
  rw [sq, sq, Polynomial.coeff_mul, two_mul]
  rw [Finset.sum_eq_single (d, d)]
  · rfl
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    have hlt : d < x.1 ∨ d < x.2 := by
      by_contra h
      push_neg at h
      apply hne
      ext <;> omega
    rcases hlt with h1 | h2
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd h1), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd h2), mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_antidiagonal.mpr rfl))

private lemma coeff_sq_eq_zero_of_two_mul_lt {K : Type*} [CommRing K]
    (p : Polynomial K) {k : ℕ} (hk : 2 * p.natDegree < k) :
    (p ^ 2).coeff k = 0 := by
  rw [sq, Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.mem_antidiagonal] at hx
  have hlt : p.natDegree < x.1 ∨ p.natDegree < x.2 := by omega
  rcases hlt with h1 | h2
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, zero_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2, mul_zero]

private lemma diag_anisotropic_snoc_X {K : Type} [Field K] {m : ℕ} (a : Fin m → K)
    (ha : ∀ x : Fin m → K, (∑ i : Fin m, a i * x i ^ 2) = 0 → x = 0) :
    ∀ y : Fin (m + 1) → RatFunc K,
      (∑ i : Fin (m + 1), Fin.snoc (fun j => RatFunc.C (a j)) RatFunc.X i * y i ^ 2) = 0 →
      y = 0 := by
  classical
  intro y hy
  obtain ⟨d, p, hd0, hdp⟩ := exists_common_denom y
  have hAlg : ∀ c : K, RatFunc.C c = algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c) := by
    intro c
    exact (RatFunc.algebraMap_C c).symm
  have hpoly_rat : algebraMap (Polynomial K) (RatFunc K)
      ((∑ j : Fin m, Polynomial.C (a j) * (p j.castSucc) ^ 2) +
        Polynomial.X * (p (Fin.last m)) ^ 2) = 0 := by
    rw [map_add, map_sum, map_mul, map_pow, RatFunc.algebraMap_X]
    have hsum : (∑ j : Fin m, algebraMap (Polynomial K) (RatFunc K)
          (Polynomial.C (a j) * (p j.castSucc) ^ 2)) =
        (algebraMap (Polynomial K) (RatFunc K) d) ^ 2 *
          (∑ j : Fin m, RatFunc.C (a j) * (y j.castSucc) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, ← hAlg (a j), ← hdp j.castSucc]
      ring
    have hlast : RatFunc.X * (algebraMap (Polynomial K) (RatFunc K) (p (Fin.last m))) ^ 2 =
        (algebraMap (Polynomial K) (RatFunc K) d) ^ 2 *
          (RatFunc.X * (y (Fin.last m)) ^ 2) := by
      rw [← hdp (Fin.last m)]
      ring
    rw [hsum, hlast, ← mul_add]
    have hy' : (∑ j : Fin m, RatFunc.C (a j) * (y j.castSucc) ^ 2) +
        RatFunc.X * (y (Fin.last m)) ^ 2 = 0 := by
      rw [Fin.sum_univ_castSucc] at hy
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hy
    rw [hy', mul_zero]
  have hpoly : (∑ j : Fin m, Polynomial.C (a j) * (p j.castSucc) ^ 2) +
      Polynomial.X * (p (Fin.last m)) ^ 2 = 0 :=
    IsFractionRing.injective (Polynomial K) (RatFunc K) (by rw [hpoly_rat, map_zero])
  have hp_zero : ∀ i : Fin (m + 1), p i = 0 := by
    by_contra hne
    push_neg at hne
    let q : Polynomial K := p (Fin.last m)
    let r : Fin m → Polynomial K := fun j => p j.castSucc
    let S : Finset (Fin m) := Finset.univ.filter fun j => r j ≠ 0
    by_cases hS : S.Nonempty
    · let d₁ : ℕ := S.sup fun j => (r j).natDegree
      obtain ⟨j₀, hj₀S, hj₀deg⟩ := Finset.exists_mem_eq_sup S hS (fun j => (r j).natDegree)
      have hj₀ne : r j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
      have hr_le : ∀ j : Fin m, (r j).natDegree ≤ d₁ := by
        intro j
        by_cases hj : r j = 0
        · rw [hj, Polynomial.natDegree_zero]
          exact Nat.zero_le d₁
        · exact Finset.le_sup (f := fun j => (r j).natDegree)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      by_cases hq : q = 0 ∨ q.natDegree < d₁
      · have hc := congrArg (fun f => f.coeff (2 * d₁)) hpoly
        rw [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.finset_sum_coeff] at hc
        have hq_coeff : (Polynomial.X * q ^ 2).coeff (2 * d₁) = 0 := by
          rcases hq with hq0 | hqlt
          · simp [hq0]
          · cases h2d : 2 * d₁ with
            | zero => omega
            | succ k =>
              rw [Polynomial.coeff_X_mul]
              exact coeff_sq_eq_zero_of_two_mul_lt q (by omega)
        rw [hq_coeff, add_zero] at hc
        have hsum_coeff : (∑ j : Fin m, (Polynomial.C (a j) * (r j) ^ 2).coeff (2 * d₁)) =
            ∑ j : Fin m, a j * ((r j).coeff d₁) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.coeff_C_mul, coeff_sq_two_mul_of_natDegree_le (r j) (hr_le j)]
        rw [hsum_coeff] at hc
        have hcoeff0 := congrFun (ha (fun j => (r j).coeff d₁) hc) j₀
        have hlead : (r j₀).leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, hj₀deg]
          exact hcoeff0
        exact Polynomial.leadingCoeff_ne_zero.mpr hj₀ne hlead
      · push_neg at hq
        rcases hq with ⟨hq0, hle⟩
        let d₂ : ℕ := q.natDegree
        have hc := congrArg (fun f => f.coeff (2 * d₂ + 1)) hpoly
        rw [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.finset_sum_coeff] at hc
        have hsum0 : (∑ j : Fin m, (Polynomial.C (a j) * (r j) ^ 2).coeff (2 * d₂ + 1)) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          rw [Polynomial.coeff_C_mul,
            coeff_sq_eq_zero_of_two_mul_lt (r j) (by have := hr_le j; omega), mul_zero]
        rw [hsum0, zero_add, Polynomial.coeff_X_mul,
          coeff_sq_two_mul_of_natDegree_le q le_rfl] at hc
        have hlead : q.leadingCoeff = 0 := sq_eq_zero_iff.mp hc
        exact Polynomial.leadingCoeff_ne_zero.mpr hq0 hlead
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hr0 : ∀ j : Fin m, r j = 0 := by
        intro j
        by_contra hj
        have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        rw [hS] at hmem
        exact Finset.notMem_empty j hmem
      have hq_eq : Polynomial.X * q ^ 2 = 0 := by
        have hsum0 : (∑ j : Fin m, Polynomial.C (a j) * (r j) ^ 2) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          rw [hr0 j, zero_pow two_ne_zero, mul_zero]
        simpa only [r, q, hsum0, zero_add] using hpoly
      have hq0 : q = 0 := by
        rcases mul_eq_zero.mp hq_eq with hX | hq2
        · exact absurd hX Polynomial.X_ne_zero
        · exact sq_eq_zero_iff.mp hq2
      rcases hne with ⟨i, hi⟩
      refine Fin.lastCases ?_ ?_ i hi
      · exact hq0
      · intro j
        exact hr0 j
  have hd_alg_ne : algebraMap (Polynomial K) (RatFunc K) d ≠ 0 := by
    intro h
    exact hd0 (IsFractionRing.injective (Polynomial K) (RatFunc K) (by rw [h, map_zero]))
  funext i
  have h0 : algebraMap (Polynomial K) (RatFunc K) d * y i = 0 := by
    rw [hdp i, hp_zero i, map_zero]
  exact (mul_eq_zero.mp h0).resolve_left hd_alg_ne

theorem genericDiag_anisotropic :
    ∀ (n : ℕ) (x : Fin n → IterRatFuncOver ℚ n),
      (∑ i : Fin n, iterVar ℚ n i * x i ^ 2) = 0 → x = 0
  | 0, x, _ => Subsingleton.elim x 0
  | n + 1, x, hx =>
      diag_anisotropic_snoc_X (iterVar ℚ n) (genericDiag_anisotropic n) x hx

/-! ### Section 4: Explicit quadratic field extension and quadric function field -/

private lemma poly_quad_not_sq {L : Type*} [Field L] [NeZero (2 : L)]
    {c₀ c₂ : L} (hc₀ : c₀ ≠ 0) (hc₂ : c₂ ≠ 0)
    (p q : Polynomial L) (hq : q ≠ 0) :
    p ^ 2 ≠ (Polynomial.C c₀ + Polynomial.C c₂ * Polynomial.X ^ 2) * q ^ 2 := by
  intro heq
  let f : Polynomial L := Polynomial.C c₀ + Polynomial.C c₂ * Polynomial.X ^ 2
  let g : Polynomial L := EuclideanDomain.gcd p q
  have hg_dvd_p : g ∣ p := EuclideanDomain.gcd_dvd_left p q
  have hg_dvd_q : g ∣ q := EuclideanDomain.gcd_dvd_right p q
  obtain ⟨p₁, hp₁⟩ := hg_dvd_p
  obtain ⟨q₁, hq₁⟩ := hg_dvd_q
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, zero_mul] at hq₁
    exact hq hq₁
  have hbez : g = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
    EuclideanDomain.gcd_eq_gcd_ab p q
  have hcop_eq : p₁ * EuclideanDomain.gcdA p q + q₁ * EuclideanDomain.gcdB p q = 1 := by
    apply mul_left_cancel₀ hg0
    calc
      g * (p₁ * EuclideanDomain.gcdA p q + q₁ * EuclideanDomain.gcdB p q)
          = (g * p₁) * EuclideanDomain.gcdA p q + (g * q₁) * EuclideanDomain.gcdB p q := by ring
      _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by rw [← hp₁, ← hq₁]
      _ = g := hbez.symm
      _ = g * 1 := (mul_one g).symm
  have hcop : IsCoprime p₁ q₁ :=
    ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, by
      simpa [mul_comm] using hcop_eq⟩
  have hcop2 : IsCoprime (p₁ ^ 2) (q₁ ^ 2) := (hcop.pow_left).pow_right
  have heq1 : p₁ ^ 2 = f * q₁ ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg0)
    calc
      g ^ 2 * p₁ ^ 2 = (g * p₁) ^ 2 := by ring
      _ = p ^ 2 := by rw [← hp₁]
      _ = f * q ^ 2 := heq
      _ = f * (g * q₁) ^ 2 := by rw [hq₁]
      _ = g ^ 2 * (f * q₁ ^ 2) := by ring
  have hunit_q2 : IsUnit (q₁ ^ 2) := by
    rcases hcop2 with ⟨u, v, huv⟩
    refine isUnit_of_dvd_one ⟨u * f + v, ?_⟩
    calc
      1 = u * p₁ ^ 2 + v * q₁ ^ 2 := huv.symm
      _ = u * (f * q₁ ^ 2) + v * q₁ ^ 2 := by rw [heq1]
      _ = q₁ ^ 2 * (u * f + v) := by ring
  have hunit_q : IsUnit q₁ := isUnit_of_pow_eq_one_or_isUnit hunit_q2
  have hq₁_deg : q₁.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit_q
  have hq₁_eq : q₁ = Polynomial.C (q₁.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq₁_deg
  let u : L := q₁.coeff 0
  have hu0 : u ≠ 0 := by
    intro hu
    have hq₁0 : q₁ = 0 := by rw [hq₁_eq, hu, map_zero]
    rw [hq₁0, mul_zero] at hq₁
    exact hq hq₁
  have hp₁_sq : p₁ ^ 2 = Polynomial.C (c₀ * u ^ 2) + Polynomial.C (c₂ * u ^ 2) * Polynomial.X ^ 2 := by
    rw [heq1, hq₁_eq]
    simp only [f, map_mul, map_pow]
    ring
  have hf_deg : (Polynomial.C (c₀ * u ^ 2) +
      Polynomial.C (c₂ * u ^ 2) * Polynomial.X ^ 2).natDegree = 2 := by
    have h1 : (Polynomial.C (c₂ * u ^ 2) * Polynomial.X ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul_X_pow 2 (mul_ne_zero hc₂ (pow_ne_zero 2 hu0))]
    have h2 : (Polynomial.C (c₀ * u ^ 2)).natDegree <
        (Polynomial.C (c₂ * u ^ 2) * Polynomial.X ^ 2).natDegree := by
      rw [Polynomial.natDegree_C, h1]
      omega
    rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]
  have hp₁_deg : p₁.natDegree = 1 := by
    have hsq_deg : (p₁ ^ 2).natDegree = 2 * p₁.natDegree := by
      rw [sq, Polynomial.natDegree_mul_self]
    rw [hp₁_sq, hf_deg] at hsq_deg
    omega
  have hc0_eq : (p₁.coeff 0) ^ 2 = c₀ * u ^ 2 := by
    have h := congrArg (fun r => r.coeff 0) hp₁_sq
    simp only [sq, Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte, mul_zero, add_zero] at h
    exact h
  have hc2_eq : (p₁.coeff 1) ^ 2 = c₂ * u ^ 2 := by
    have h := congrArg (fun r => r.coeff 2) hp₁_sq
    rw [show (2 : ℕ) = 2 * 1 from rfl,
      coeff_sq_two_mul_of_natDegree_le p₁ (by omega)] at h
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, OfNat.ofNat_ne_zero, ↓reduceIte,
      zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_one] at h
    exact h
  have hc1_eq : 2 * p₁.coeff 0 * p₁.coeff 1 = 0 := by
    have h := congrArg (fun r => r.coeff 1) hp₁_sq
    simp only [sq, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_insert, Finset.mem_map, Finset.mem_singleton,
      Function.Embedding.coeFn_mk, Prod.mk.injEq, zero_ne_one, and_false, exists_false,
      not_false_eq_true, Finset.sum_map, Finset.sum_singleton, Polynomial.coeff_add,
      Polynomial.coeff_C, one_ne_zero, ↓reduceIte, zero_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, OfNat.one_ne_ofNat, mul_zero] at h
    linear_combination h
  have ha0 : p₁.coeff 0 ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hc0_eq
    exact mul_ne_zero hc₀ (pow_ne_zero 2 hu0) hc0_eq.symm
  have ha1 : p₁.coeff 1 ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hc2_eq
    exact mul_ne_zero hc₂ (pow_ne_zero 2 hu0) hc2_eq.symm
  exact mul_ne_zero (mul_ne_zero (NeZero.ne (2 : L)) ha0) ha1 hc1_eq
where
  isUnit_of_pow_eq_one_or_isUnit {R : Type*} [CommMonoid R] {x : R}
      (hx : IsUnit (x ^ 2)) : IsUnit x := by
    rw [sq] at hx
    exact isUnit_of_mul_isUnit_left hx

private lemma ratFunc_quad_not_sq {L : Type*} [Field L] [NeZero (2 : L)]
    {c₀ c₂ : L} (hc₀ : c₀ ≠ 0) (hc₂ : c₂ ≠ 0) :
    ∀ x : RatFunc L, x ^ 2 ≠ RatFunc.C c₀ + RatFunc.C c₂ * RatFunc.X ^ 2 := by
  intro x hx
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial L)) x
  have hq0 : (q : Polynomial L) ≠ 0 := nonZeroDivisors.ne_zero q.2
  have hpoly_rat : algebraMap (Polynomial L) (RatFunc L) (p ^ 2) =
      algebraMap (Polynomial L) (RatFunc L)
        ((Polynomial.C c₀ + Polynomial.C c₂ * Polynomial.X ^ 2) * (q : Polynomial L) ^ 2) := by
    rw [map_pow, ← hpq, mul_pow, map_mul, map_add, map_mul, map_pow, map_pow,
      RatFunc.algebraMap_C, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [hx]
    ring
  have hpoly : p ^ 2 =
      (Polynomial.C c₀ + Polynomial.C c₂ * Polynomial.X ^ 2) * (q : Polynomial L) ^ 2 :=
    IsFractionRing.injective (Polynomial L) (RatFunc L) hpoly_rat
  exact poly_quad_not_sq hc₀ hc₂ p q hq0 hpoly

private lemma sum_iterVar_sq_add_const_ne_zero (K : Type) [Field K] :
    ∀ (k : ℕ) (b : Fin k → K) (c : K), c ≠ 0 →
      iterRatFuncMap K k c +
        ∑ j : Fin k, iterRatFuncMap K k (b j) * (iterVar K k j) ^ 2 ≠ 0
  | 0, _, c, hc => by
      simpa [iterRatFuncMap] using hc
  | k + 1, b, c, hc => by
      let s : IterRatFuncOver K k :=
        iterRatFuncMap K k c +
          ∑ j : Fin k, iterRatFuncMap K k (b j.castSucc) * (iterVar K k j) ^ 2
      have hs : s ≠ 0 := sum_iterVar_sq_add_const_ne_zero K k (fun j => b j.castSucc) c hc
      let t : IterRatFuncOver K k := iterRatFuncMap K k (b (Fin.last k))
      have heq : iterRatFuncMap K (k + 1) c +
          ∑ j : Fin (k + 1), iterRatFuncMap K (k + 1) (b j) * (iterVar K (k + 1) j) ^ 2 =
          RatFunc.C s + RatFunc.C t * RatFunc.X ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        change RatFunc.C (iterRatFuncMap K k c) +
          ((∑ j : Fin k, RatFunc.C (iterRatFuncMap K k (b j.castSucc)) *
            (Fin.snoc (fun i : Fin k => RatFunc.C (iterVar K k i)) RatFunc.X j.castSucc) ^ 2) +
            RatFunc.C (iterRatFuncMap K k (b (Fin.last k))) *
            (Fin.snoc (fun i : Fin k => RatFunc.C (iterVar K k i)) RatFunc.X (Fin.last k)) ^ 2) =
          RatFunc.C s + RatFunc.C t * RatFunc.X ^ 2
        simp only [Fin.snoc_castSucc, Fin.snoc_last, s, t, map_add, map_sum, map_mul, map_pow]
        ring
      rw [heq]
      intro h0
      have hpoly_rat : algebraMap (Polynomial (IterRatFuncOver K k)) (RatFunc (IterRatFuncOver K k))
          (Polynomial.C s + Polynomial.C t * Polynomial.X ^ 2) =
          algebraMap (Polynomial (IterRatFuncOver K k)) (RatFunc (IterRatFuncOver K k)) 0 := by
        rw [map_zero, map_add, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_C,
          RatFunc.algebraMap_X]
        exact h0
      have hpoly : Polynomial.C s + Polynomial.C t * Polynomial.X ^ 2 = 0 :=
        IsFractionRing.injective _ _ hpoly_rat
      have hc0 := congrArg (fun p => p.coeff 0) hpoly
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte, mul_zero, add_zero,
        Polynomial.coeff_zero] at hc0
      exact hs hc0

private def quadField {R : Type} [Field R] (d : R) (hd : ∀ x : R, x ^ 2 ≠ d) :
    Field (QuadraticAlgebra R d 0) :=
  let invFun : QuadraticAlgebra R d 0 → QuadraticAlgebra R d 0 := fun z =>
    ⟨z.re * (z.re ^ 2 - d * z.im ^ 2)⁻¹, -(z.im * (z.re ^ 2 - d * z.im ^ 2)⁻¹)⟩
  { toCommRing := inferInstance
    inv := invFun
    exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg QuadraticAlgebra.re h)⟩
    inv_zero := by
      ext <;> simp [invFun]
    mul_inv_cancel := by
      intro z hz
      have hnorm : z.re ^ 2 - d * z.im ^ 2 ≠ 0 := by
        intro h0
        by_cases him : z.im = 0
        · have hre : z.re = 0 := by
            rw [him, zero_pow two_ne_zero, mul_zero, sub_zero] at h0
            exact sq_eq_zero_iff.mp h0
          apply hz
          ext <;> assumption
        · apply hd (z.re / z.im)
          rw [div_pow]
          have h1 : z.re ^ 2 = d * z.im ^ 2 := sub_eq_zero.mp h0
          rw [h1, mul_div_cancel_right₀ d (pow_ne_zero 2 him)]
      ext
      · change z.re * (z.re * (z.re ^ 2 - d * z.im ^ 2)⁻¹) +
            d * (z.im * -(z.im * (z.re ^ 2 - d * z.im ^ 2)⁻¹)) = 1
        have h : z.re * (z.re * (z.re ^ 2 - d * z.im ^ 2)⁻¹) +
            d * (z.im * -(z.im * (z.re ^ 2 - d * z.im ^ 2)⁻¹)) =
            (z.re ^ 2 - d * z.im ^ 2) * (z.re ^ 2 - d * z.im ^ 2)⁻¹ := by ring
        rw [h, mul_inv_cancel₀ hnorm]
      · change z.re * -(z.im * (z.re ^ 2 - d * z.im ^ 2)⁻¹) +
            z.im * (z.re * (z.re ^ 2 - d * z.im ^ 2)⁻¹) +
            0 * (z.im * -(z.im * (z.re ^ 2 - d * z.im ^ 2)⁻¹)) = 0
        ring
    nnqsmul := _
    qsmul := _ }

private lemma countable_quadraticAlgebra {R : Type} [CommRing R] [Countable R] (d : R) :
    Countable (QuadraticAlgebra R d 0) := by
  refine Function.Injective.countable
    (f := fun z : QuadraticAlgebra R d 0 => (z.re, z.im)) ?_
  intro z₁ z₂ h
  ext
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-! ### Section 5: Concrete function field of a non-degenerate diagonal quadric -/

def quadricBaseConst {K : Type} [Field K] {k : ℕ} (b : Fin (k + 3) → K) :
    IterRatFuncOver K k :=
  -(iterRatFuncMap K k (b ⟨k + 1, by omega⟩))⁻¹ *
    (iterRatFuncMap K k (b ⟨k + 2, by omega⟩) +
      ∑ j : Fin k, iterRatFuncMap K k (b ⟨j.val, by omega⟩) * (iterVar K k j) ^ 2)

def quadricLeadConst {K : Type} [Field K] {k : ℕ} (b : Fin (k + 3) → K) :
    IterRatFuncOver K k :=
  -(iterRatFuncMap K k (b ⟨k + 1, by omega⟩))⁻¹ *
    iterRatFuncMap K k (b ⟨k, by omega⟩)

def quadricRadicand {K : Type} [Field K] {k : ℕ} (b : Fin (k + 3) → K) :
    RatFunc (IterRatFuncOver K k) :=
  RatFunc.C (quadricBaseConst b) + RatFunc.C (quadricLeadConst b) * RatFunc.X ^ 2

lemma quadricRadicand_not_sq {K : Type} [Field K] [NeZero (2 : K)] {k : ℕ}
    (b : Fin (k + 3) → K) (hb : ∀ j, b j ≠ 0) :
    ∀ x : RatFunc (IterRatFuncOver K k), x ^ 2 ≠ quadricRadicand b := by
  have hinv_ne : -(iterRatFuncMap K k (b ⟨k + 1, by omega⟩))⁻¹ ≠ 0 := by
    refine neg_ne_zero.mpr (inv_ne_zero ?_)
    intro h
    exact hb ⟨k + 1, by omega⟩ ((iterRatFuncMap K k).injective (by rw [h, map_zero]))
  have hc0 : quadricBaseConst b ≠ 0 :=
    mul_ne_zero hinv_ne (sum_iterVar_sq_add_const_ne_zero K k
      (fun j => b ⟨j.val, by omega⟩) (b ⟨k + 2, by omega⟩) (hb ⟨k + 2, by omega⟩))
  have hc2 : quadricLeadConst b ≠ 0 := by
    refine mul_ne_zero hinv_ne ?_
    intro h
    exact hb ⟨k, by omega⟩ ((iterRatFuncMap K k).injective (by rw [h, map_zero]))
  exact ratFunc_quad_not_sq hc0 hc2

def QuadricFuncField (K : Type) [Field K] [NeZero (2 : K)] {k : ℕ}
    (b : Fin (k + 3) → K) (_hb : ∀ j, b j ≠ 0) : Type :=
  QuadraticAlgebra (RatFunc (IterRatFuncOver K k)) (quadricRadicand b) 0

local instance instFieldQuadricFuncField (K : Type) [Field K] [NeZero (2 : K)] {k : ℕ}
    (b : Fin (k + 3) → K) (hb : ∀ j, b j ≠ 0) :
    Field (QuadricFuncField K b hb) :=
  quadField (quadricRadicand b) (quadricRadicand_not_sq b hb)

def quadricMap (K : Type) [Field K] [NeZero (2 : K)] {k : ℕ}
    (b : Fin (k + 3) → K) (hb : ∀ j, b j ≠ 0) :
    K →+* QuadricFuncField K b hb :=
  (algebraMap (RatFunc (IterRatFuncOver K k)) (QuadricFuncField K b hb)).comp
    (RatFunc.C.comp (iterRatFuncMap K k))

local instance instNeZeroTwoQuadricFuncField (K : Type) [Field K] [NeZero (2 : K)] {k : ℕ}
    (b : Fin (k + 3) → K) (hb : ∀ j, b j ≠ 0) :
    NeZero (2 : QuadricFuncField K b hb) :=
  neZero_two_of_ringHom (quadricMap K b hb)

def instCountableQuadricFuncField (K : Type) [Field K] [NeZero (2 : K)] [Countable K] {k : ℕ}
    (b : Fin (k + 3) → K) (hb : ∀ j, b j ≠ 0) :
    Countable (QuadricFuncField K b hb) :=
  letI : Countable (RatFunc (IterRatFuncOver K k)) := countable_ratFunc
  countable_quadraticAlgebra (quadricRadicand b)

lemma quadricFuncField_isotropic (K : Type) [Field K] [NeZero (2 : K)] {k : ℕ}
    (b : Fin (k + 3) → K) (hb : ∀ j, b j ≠ 0) :
    ∃ y : Fin (k + 3) → QuadricFuncField K b hb,
      y ≠ 0 ∧ (∑ j : Fin (k + 3), quadricMap K b hb (b j) * y j ^ 2) = 0 := by
  let R := RatFunc (IterRatFuncOver K k)
  let ιR : R →+* QuadricFuncField K b hb := algebraMap R (QuadricFuncField K b hb)
  let y : Fin (k + 3) → QuadricFuncField K b hb := fun j =>
    if h1 : j.val < k then ιR (RatFunc.C (iterVar K k ⟨j.val, h1⟩))
    else if j.val = k then ιR RatFunc.X
    else if j.val = k + 1 then QuadraticAlgebra.omega
    else 1
  refine ⟨y, ?_, ?_⟩
  · intro hy0
    have hlast : y ⟨k + 2, by omega⟩ = 0 := congrFun hy0 ⟨k + 2, by omega⟩
    have hy_last : y ⟨k + 2, by omega⟩ = 1 := by
      simp only [y]
      split_ifs <;> omega
    rw [hy_last] at hlast
    exact one_ne_zero hlast
  · have hω2 : (QuadraticAlgebra.omega : QuadricFuncField K b hb) ^ 2 =
        ιR (quadricRadicand b) := by
      rw [sq]
      exact QuadraticAlgebra.omega_mul_omega_eq_algebraMap
    have hsplit : (∑ j : Fin (k + 3), quadricMap K b hb (b j) * y j ^ 2) =
        (∑ j : Fin k, quadricMap K b hb (b ⟨j.val, by omega⟩) *
          (ιR (RatFunc.C (iterVar K k j))) ^ 2) +
        quadricMap K b hb (b ⟨k, by omega⟩) * (ιR RatFunc.X) ^ 2 +
        quadricMap K b hb (b ⟨k + 1, by omega⟩) * ιR (quadricRadicand b) +
        quadricMap K b hb (b ⟨k + 2, by omega⟩) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have h1 : ∀ j : Fin k, y j.castSucc.castSucc.castSucc =
          ιR (RatFunc.C (iterVar K k j)) := by
        intro j
        simp only [y, Fin.val_castSucc, j.isLt, ↓reduceDIte]
      have h2 : y (Fin.last k).castSucc.castSucc = ιR RatFunc.X := by
        simp only [y, Fin.val_castSucc, Fin.val_last, lt_irrefl, ↓reduceDIte, ↓reduceIte]
      have h3 : y (Fin.last (k + 1)).castSucc = QuadraticAlgebra.omega := by
        simp only [y, Fin.val_castSucc, Fin.val_last]
        split_ifs <;> omega
      have h4 : y (Fin.last (k + 2)) = 1 := by
        simp only [y, Fin.val_last]
        split_ifs <;> omega
      simp only [h1, h2, h3, h4, hω2, one_pow, mul_one]
      rfl
    rw [hsplit]
    have hbk1 : iterRatFuncMap K k (b ⟨k + 1, by omega⟩) ≠ 0 := by
      intro h
      exact hb ⟨k + 1, by omega⟩ ((iterRatFuncMap K k).injective (by rw [h, map_zero]))
    have hR : (∑ j : Fin k,
          RatFunc.C (iterRatFuncMap K k (b ⟨j.val, by omega⟩)) *
            (RatFunc.C (iterVar K k j)) ^ 2) +
        RatFunc.C (iterRatFuncMap K k (b ⟨k, by omega⟩)) * RatFunc.X ^ 2 +
        RatFunc.C (iterRatFuncMap K k (b ⟨k + 1, by omega⟩)) * quadricRadicand b +
        RatFunc.C (iterRatFuncMap K k (b ⟨k + 2, by omega⟩)) = 0 := by
      unfold quadricRadicand quadricBaseConst quadricLeadConst
      rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul]
      have hmul1 : iterRatFuncMap K k (b ⟨k + 1, by omega⟩) *
          (-(iterRatFuncMap K k (b ⟨k + 1, by omega⟩))⁻¹ *
            (iterRatFuncMap K k (b ⟨k + 2, by omega⟩) +
              ∑ j : Fin k, iterRatFuncMap K k (b ⟨j.val, by omega⟩) * (iterVar K k j) ^ 2)) =
          -(iterRatFuncMap K k (b ⟨k + 2, by omega⟩) +
            ∑ j : Fin k, iterRatFuncMap K k (b ⟨j.val, by omega⟩) * (iterVar K k j) ^ 2) := by
        rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hbk1, one_mul, neg_mul, one_mul]
      have hmul2 : iterRatFuncMap K k (b ⟨k + 1, by omega⟩) *
          (-(iterRatFuncMap K k (b ⟨k + 1, by omega⟩))⁻¹ *
            iterRatFuncMap K k (b ⟨k, by omega⟩)) =
          -iterRatFuncMap K k (b ⟨k, by omega⟩) := by
        rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hbk1, one_mul, neg_mul, one_mul]
      rw [hmul1, hmul2]
      simp only [map_neg, map_add, map_sum, map_mul, map_pow]
      ring
    have hmap := congrArg ιR hR
    simp only [map_zero, map_add, map_sum, map_mul, map_pow] at hmap
    exact hmap

/-! ### Section 6: Finite towers of quadric function fields -/

inductive QuadricTower (k : ℕ) :
    ∀ (K : Type) [Field K] [NeZero (2 : K)], (IterRatFuncOver ℚ (k + 2) →+* K) → Prop
  | base : QuadricTower k (IterRatFuncOver ℚ (k + 2)) (RingHom.id _)
  | step {K : Type} [Field K] [NeZero (2 : K)] {f : IterRatFuncOver ℚ (k + 2) →+* K}
      (h : QuadricTower k K f) (b : Fin (k + 3) → K) (hb : ∀ j, b j ≠ 0) :
      QuadricTower k (QuadricFuncField K b hb) ((quadricMap K b hb).comp f)

/-! ### Section 7: Direct limit of a countable directed sequence of fields -/

private lemma exists_trans_maps (K : ℕ → Type) [∀ n, Field (K n)]
    (step : ∀ n, K n →+* K (n + 1)) :
    ∃ trans : ∀ (m n : ℕ), m ≤ n → K m →+* K n,
      (∀ (m : ℕ) (x : K m), trans m m le_rfl x = x) ∧
      (∀ {m n : ℕ} (h : m ≤ n) (x : K m),
        trans m (n + 1) (Nat.le_succ_of_le h) x = step n (trans m n h x)) ∧
      (∀ {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) (x : K l),
        trans m n h₂ (trans l m h₁ x) = trans l n (le_trans h₁ h₂) x) := by
  let trans : ∀ (m n : ℕ), m ≤ n → K m →+* K n := fun m =>
    Nat.rec
      (fun h => by
        have hm : m = 0 := Nat.eq_zero_of_le_zero h
        subst hm
        exact RingHom.id (K 0))
      (fun n ih h =>
        if hlt : m ≤ n then (step n).comp (ih hlt)
        else by
          have hm : m = n + 1 := by omega
          subst hm
          exact RingHom.id (K (n + 1)))
  have trans_self : ∀ (m : ℕ) (x : K m), trans m m le_rfl x = x := by
    intro m x
    cases m with
    | zero => rfl
    | succ n =>
      dsimp only [trans]
      split_ifs with hlt
      · exact absurd hlt (Nat.not_succ_le_self n)
      · rfl
  have trans_succ : ∀ {m n : ℕ} (h : m ≤ n) (x : K m),
      trans m (n + 1) (Nat.le_succ_of_le h) x = step n (trans m n h x) := by
    intro m n h x
    dsimp only [trans]
    split_ifs
    rfl
  have trans_comp : ∀ {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) (x : K l),
      trans m n h₂ (trans l m h₁ x) = trans l n (le_trans h₁ h₂) x := by
    intro l m n
    induction n with
    | zero =>
      intro h₁ h₂ x
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h₂
      obtain rfl : l = 0 := Nat.eq_zero_of_le_zero h₁
      rfl
    | succ n ih =>
      intro h₁ h₂ x
      by_cases hmn : m ≤ n
      · rw [trans_succ hmn, trans_succ (le_trans h₁ hmn), ih h₁ hmn]
      · have hm : m = n + 1 := by omega
        subst hm
        rw [trans_self]
  exact ⟨trans, trans_self, trans_succ, trans_comp⟩

private lemma exists_direct_limit_field (K : ℕ → Type) [∀ n, Field (K n)]
    (step : ∀ n, K n →+* K (n + 1)) :
    ∃ (F : Type) (_ : Field F) (emb : ∀ n, K n →+* F),
      (∀ n (x : K n), emb (n + 1) (step n x) = emb n x) ∧
      (∀ (d : ℕ) (v : Fin d → F), ∃ (N : ℕ) (w : Fin d → K N),
        ∀ i : Fin d, emb N (w i) = v i) := by
  obtain ⟨trans, trans_self, trans_succ, trans_comp⟩ := exists_trans_maps K step
  let Rel : (Σ n : ℕ, K n) → (Σ n : ℕ, K n) → Prop := fun p q =>
    ∃ (k : ℕ) (hp : p.1 ≤ k) (hq : q.1 ≤ k), trans p.1 k hp p.2 = trans q.1 k hq q.2
  have hRefl : ∀ p, Rel p p := fun p => ⟨p.1, le_rfl, le_rfl, rfl⟩
  have hSymm : ∀ {p q}, Rel p q → Rel q p := fun ⟨k, hp, hq, heq⟩ => ⟨k, hq, hp, heq.symm⟩
  have hTrans : ∀ {p q r}, Rel p q → Rel q r → Rel p r := by
    rintro p q r ⟨k₁, hp, hq₁, heq₁⟩ ⟨k₂, hq₂, hr, heq₂⟩
    let M := max k₁ k₂
    refine ⟨M, le_trans hp (le_max_left _ _), le_trans hr (le_max_right _ _), ?_⟩
    rw [← trans_comp hp (le_max_left k₁ k₂), heq₁, trans_comp,
      ← trans_comp hq₂ (le_max_right k₁ k₂), heq₂, trans_comp]
  let s : Setoid (Σ n : ℕ, K n) := ⟨Rel, ⟨hRefl, hSymm, hTrans⟩⟩
  let F : Type := Quotient s
  have hRel_trans : ∀ {m n : ℕ} (h : m ≤ n) (x : K m), Rel ⟨m, x⟩ ⟨n, trans m n h x⟩ := by
    intro m n h x
    exact ⟨n, h, le_rfl, by rw [trans_self]⟩
  let fZero : F := Quotient.mk s ⟨0, 0⟩
  let fOne : F := Quotient.mk s ⟨0, 1⟩
  let fAdd : F → F → F := Quotient.lift₂
    (fun p q => Quotient.mk s ⟨max p.1 q.1,
      trans p.1 (max p.1 q.1) (le_max_left _ _) p.2 +
      trans q.1 (max p.1 q.1) (le_max_right _ _) q.2⟩)
    (by
      intro p₁ q₁ p₂ q₂ hp hq
      apply Quotient.sound
      rcases hp with ⟨k₁, hp₁, hp₂, hep⟩
      rcases hq with ⟨k₂, hq₁, hq₂, heq⟩
      let M := max (max (max p₁.1 q₁.1) (max p₂.1 q₂.1)) (max k₁ k₂)
      have h1 : max p₁.1 q₁.1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
      have h2 : max p₂.1 q₂.1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
      have hk1 : k₁ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      have hk2 : k₂ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
      refine ⟨M, h1, h2, ?_⟩
      rw [map_add, map_add, trans_comp, trans_comp, trans_comp, trans_comp]
      have ep : trans p₁.1 M (le_trans (le_max_left _ _) h1) p₁.2 =
          trans p₂.1 M (le_trans (le_max_left _ _) h2) p₂.2 := by
        rw [← trans_comp hp₁ hk1, ← trans_comp hp₂ hk1, hep]
      have eq : trans q₁.1 M (le_trans (le_max_right _ _) h1) q₁.2 =
          trans q₂.1 M (le_trans (le_max_right _ _) h2) q₂.2 := by
        rw [← trans_comp hq₁ hk2, ← trans_comp hq₂ hk2, heq]
      rw [ep, eq])
  let fMul : F → F → F := Quotient.lift₂
    (fun p q => Quotient.mk s ⟨max p.1 q.1,
      trans p.1 (max p.1 q.1) (le_max_left _ _) p.2 *
      trans q.1 (max p.1 q.1) (le_max_right _ _) q.2⟩)
    (by
      intro p₁ q₁ p₂ q₂ hp hq
      apply Quotient.sound
      rcases hp with ⟨k₁, hp₁, hp₂, hep⟩
      rcases hq with ⟨k₂, hq₁, hq₂, heq⟩
      let M := max (max (max p₁.1 q₁.1) (max p₂.1 q₂.1)) (max k₁ k₂)
      have h1 : max p₁.1 q₁.1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
      have h2 : max p₂.1 q₂.1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
      have hk1 : k₁ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      have hk2 : k₂ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
      refine ⟨M, h1, h2, ?_⟩
      rw [map_mul, map_mul, trans_comp, trans_comp, trans_comp, trans_comp]
      have ep : trans p₁.1 M (le_trans (le_max_left _ _) h1) p₁.2 =
          trans p₂.1 M (le_trans (le_max_left _ _) h2) p₂.2 := by
        rw [← trans_comp hp₁ hk1, ← trans_comp hp₂ hk1, hep]
      have eq : trans q₁.1 M (le_trans (le_max_right _ _) h1) q₁.2 =
          trans q₂.1 M (le_trans (le_max_right _ _) h2) q₂.2 := by
        rw [← trans_comp hq₁ hk2, ← trans_comp hq₂ hk2, heq]
      rw [ep, eq])
  let fNeg : F → F := Quotient.lift (fun p => Quotient.mk s ⟨p.1, -p.2⟩) (by
    intro p₁ p₂ ⟨k, h1, h2, heq⟩
    apply Quotient.sound
    exact ⟨k, h1, h2, by rw [map_neg, map_neg, heq]⟩)
  let fInv : F → F := Quotient.lift (fun p => Quotient.mk s ⟨p.1, p.2⁻¹⟩) (by
    intro p₁ p₂ ⟨k, h1, h2, heq⟩
    apply Quotient.sound
    exact ⟨k, h1, h2, by rw [map_inv₀, map_inv₀, heq]⟩)
  have mk_eq_trans : ∀ {m n : ℕ} (h : m ≤ n) (x : K m),
      Quotient.mk s ⟨m, x⟩ = Quotient.mk s ⟨n, trans m n h x⟩ :=
    fun h x => Quotient.sound (hRel_trans h x)
  have fAdd_same : ∀ (n : ℕ) (x y : K n),
      fAdd (Quotient.mk s ⟨n, x⟩) (Quotient.mk s ⟨n, y⟩) = Quotient.mk s ⟨n, x + y⟩ := by
    intro n x y
    apply Quotient.sound
    refine ⟨n, max_le le_rfl le_rfl, le_rfl, ?_⟩
    rw [map_add, trans_comp, trans_comp, trans_self, trans_self, trans_self]
  have fMul_same : ∀ (n : ℕ) (x y : K n),
      fMul (Quotient.mk s ⟨n, x⟩) (Quotient.mk s ⟨n, y⟩) = Quotient.mk s ⟨n, x * y⟩ := by
    intro n x y
    apply Quotient.sound
    refine ⟨n, max_le le_rfl le_rfl, le_rfl, ?_⟩
    rw [map_mul, trans_comp, trans_comp, trans_self, trans_self, trans_self]
  have hf_add_assoc : ∀ a b c : F, fAdd (fAdd a b) c = fAdd a (fAdd b c) := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ => ?_
    let M := max (max i j) k
    have hi : i ≤ M := le_trans (le_max_left i j) (le_max_left _ k)
    have hj : j ≤ M := le_trans (le_max_right i j) (le_max_left _ k)
    have hk : k ≤ M := le_max_right _ k
    rw [mk_eq_trans hi x, mk_eq_trans hj y, mk_eq_trans hk z,
      fAdd_same, fAdd_same, fAdd_same, fAdd_same, add_assoc]
  have hf_zero_add : ∀ a : F, fAdd fZero a = a := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ => ?_
    change fAdd (Quotient.mk s ⟨0, 0⟩) (Quotient.mk s ⟨i, x⟩) = Quotient.mk s ⟨i, x⟩
    rw [mk_eq_trans (Nat.zero_le i) 0, map_zero, fAdd_same, zero_add]
  have hf_add_zero : ∀ a : F, fAdd a fZero = a := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ => ?_
    change fAdd (Quotient.mk s ⟨i, x⟩) (Quotient.mk s ⟨0, 0⟩) = Quotient.mk s ⟨i, x⟩
    rw [mk_eq_trans (Nat.zero_le i) 0, map_zero, fAdd_same, add_zero]
  have hf_neg_add_cancel : ∀ a : F, fAdd (fNeg a) a = fZero := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ => ?_
    change fAdd (Quotient.mk s ⟨i, -x⟩) (Quotient.mk s ⟨i, x⟩) = Quotient.mk s ⟨0, 0⟩
    rw [fAdd_same, neg_add_cancel, mk_eq_trans (Nat.zero_le i) 0, map_zero]
  have hf_add_comm : ∀ a b : F, fAdd a b = fAdd b a := by
    intro a b
    refine Quotient.inductionOn₂ a b fun ⟨i, x⟩ ⟨j, y⟩ => ?_
    rw [mk_eq_trans (le_max_left i j) x, mk_eq_trans (le_max_right i j) y,
      fAdd_same, fAdd_same, add_comm]
  have hf_mul_assoc : ∀ a b c : F, fMul (fMul a b) c = fMul a (fMul b c) := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ => ?_
    let M := max (max i j) k
    have hi : i ≤ M := le_trans (le_max_left i j) (le_max_left _ k)
    have hj : j ≤ M := le_trans (le_max_right i j) (le_max_left _ k)
    have hk : k ≤ M := le_max_right _ k
    rw [mk_eq_trans hi x, mk_eq_trans hj y, mk_eq_trans hk z,
      fMul_same, fMul_same, fMul_same, fMul_same, mul_assoc]
  have hf_one_mul : ∀ a : F, fMul fOne a = a := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ => ?_
    change fMul (Quotient.mk s ⟨0, 1⟩) (Quotient.mk s ⟨i, x⟩) = Quotient.mk s ⟨i, x⟩
    rw [mk_eq_trans (Nat.zero_le i) 1, map_one, fMul_same, one_mul]
  have hf_mul_one : ∀ a : F, fMul a fOne = a := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ => ?_
    change fMul (Quotient.mk s ⟨i, x⟩) (Quotient.mk s ⟨0, 1⟩) = Quotient.mk s ⟨i, x⟩
    rw [mk_eq_trans (Nat.zero_le i) 1, map_one, fMul_same, mul_one]
  have hf_zero_mul : ∀ a : F, fMul fZero a = fZero := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ => ?_
    change fMul (Quotient.mk s ⟨0, 0⟩) (Quotient.mk s ⟨i, x⟩) = Quotient.mk s ⟨0, 0⟩
    rw [mk_eq_trans (Nat.zero_le i) 0, map_zero, fMul_same, zero_mul]
  have hf_mul_zero : ∀ a : F, fMul a fZero = fZero := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ => ?_
    change fMul (Quotient.mk s ⟨i, x⟩) (Quotient.mk s ⟨0, 0⟩) = Quotient.mk s ⟨0, 0⟩
    rw [mk_eq_trans (Nat.zero_le i) 0, map_zero, fMul_same, mul_zero]
  have hf_left_distrib : ∀ a b c : F, fMul a (fAdd b c) = fAdd (fMul a b) (fMul a c) := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ => ?_
    let M := max (max i j) k
    have hi : i ≤ M := le_trans (le_max_left i j) (le_max_left _ k)
    have hj : j ≤ M := le_trans (le_max_right i j) (le_max_left _ k)
    have hk : k ≤ M := le_max_right _ k
    rw [mk_eq_trans hi x, mk_eq_trans hj y, mk_eq_trans hk z,
      fAdd_same, fMul_same, fMul_same, fMul_same, fAdd_same, left_distrib]
  have hf_right_distrib : ∀ a b c : F, fMul (fAdd a b) c = fAdd (fMul a c) (fMul b c) := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ => ?_
    let M := max (max i j) k
    have hi : i ≤ M := le_trans (le_max_left i j) (le_max_left _ k)
    have hj : j ≤ M := le_trans (le_max_right i j) (le_max_left _ k)
    have hk : k ≤ M := le_max_right _ k
    rw [mk_eq_trans hi x, mk_eq_trans hj y, mk_eq_trans hk z,
      fAdd_same, fMul_same, fMul_same, fMul_same, fAdd_same, right_distrib]
  have hf_mul_comm : ∀ a b : F, fMul a b = fMul b a := by
    intro a b
    refine Quotient.inductionOn₂ a b fun ⟨i, x⟩ ⟨j, y⟩ => ?_
    rw [mk_eq_trans (le_max_left i j) x, mk_eq_trans (le_max_right i j) y,
      fMul_same, fMul_same, mul_comm]
  let fNsmul : ℕ → F → F := fun n x => Nat.rec fZero (fun _ acc => fAdd acc x) n
  let fZsmul : ℤ → F → F := fun z x =>
    match z with
    | Int.ofNat n => fNsmul n x
    | Int.negSucc n => fNeg (fNsmul (n + 1) x)
  let hCR : CommRing F :=
    { add := fAdd
      zero := fZero
      neg := fNeg
      mul := fMul
      one := fOne
      add_assoc := hf_add_assoc
      zero_add := hf_zero_add
      add_zero := hf_add_zero
      neg_add_cancel := hf_neg_add_cancel
      add_comm := hf_add_comm
      mul_assoc := hf_mul_assoc
      one_mul := hf_one_mul
      mul_one := hf_mul_one
      zero_mul := hf_zero_mul
      mul_zero := hf_mul_zero
      left_distrib := hf_left_distrib
      right_distrib := hf_right_distrib
      mul_comm := hf_mul_comm
      nsmul := fNsmul
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul := fZsmul
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl }
  have hf_nontriv : ∃ a b : F, a ≠ b := by
    refine ⟨fZero, fOne, fun h => ?_⟩
    have hrel : Rel ⟨0, 0⟩ ⟨0, 1⟩ := Quotient.exact (s := s) h
    rcases hrel with ⟨k, h0, _, heq⟩
    rw [map_zero, map_one] at heq
    exact zero_ne_one heq
  have hf_mul_inv_cancel : ∀ a : F, a ≠ fZero → fMul a (fInv a) = fOne := by
    intro a
    refine Quotient.inductionOn a fun ⟨i, x⟩ hne => ?_
    have hx0 : x ≠ 0 := by
      intro h0
      apply hne
      subst h0
      change Quotient.mk s ⟨i, 0⟩ = Quotient.mk s ⟨0, 0⟩
      rw [mk_eq_trans (Nat.zero_le i) 0, map_zero]
    change fMul (Quotient.mk s ⟨i, x⟩) (Quotient.mk s ⟨i, x⁻¹⟩) = Quotient.mk s ⟨0, 1⟩
    rw [fMul_same, mul_inv_cancel₀ hx0, mk_eq_trans (Nat.zero_le i) 1, map_one]
  have hf_inv_zero : fInv fZero = fZero := by
    apply Quotient.sound
    exact ⟨0, le_rfl, le_rfl, by simp⟩
  let hFieldF : Field F :=
    { toCommRing := hCR
      inv := fInv
      exists_pair_ne := hf_nontriv
      mul_inv_cancel := hf_mul_inv_cancel
      inv_zero := hf_inv_zero
      nnqsmul := _
      qsmul := _ }
  let emb : ∀ n, K n →+* F := fun n =>
    { toFun := fun x => Quotient.mk s ⟨n, x⟩
      map_one' := by
        change Quotient.mk s ⟨n, 1⟩ = Quotient.mk s ⟨0, 1⟩
        rw [mk_eq_trans (Nat.zero_le n) 1, map_one]
      map_mul' := fun x y => (fMul_same n x y).symm
      map_zero' := by
        change Quotient.mk s ⟨n, 0⟩ = Quotient.mk s ⟨0, 0⟩
        rw [mk_eq_trans (Nat.zero_le n) 0, map_zero]
      map_add' := fun x y => (fAdd_same n x y).symm }
  refine ⟨F, hFieldF, emb, ?_, ?_⟩
  · intro n x
    apply Quotient.sound
    exact ⟨n + 1, le_rfl, Nat.le_succ n, by rw [trans_self, trans_succ le_rfl, trans_self]⟩
  · intro d v
    have hex : ∀ i : Fin d, ∃ p : Σ n : ℕ, K n, Quotient.mk s p = v i :=
      fun i => Quotient.exists_rep (v i)
    choose p hp using hex
    let N : ℕ := Finset.univ.sup fun i : Fin d => (p i).1
    let w : Fin d → K N := fun i =>
      trans (p i).1 N (Finset.le_sup (f := fun i : Fin d => (p i).1) (Finset.mem_univ i)) (p i).2
    refine ⟨N, w, fun i => ?_⟩
    change Quotient.mk s ⟨N, w i⟩ = v i
    rw [← mk_eq_trans (Finset.le_sup (f := fun i : Fin d => (p i).1) (Finset.mem_univ i)) (p i).2]
    exact hp i

/-! ### Section 8: Orthogonal diagonalization reduction for arbitrary dimension `n` -/

lemma isGreatest_anisotropicDims_of_forms (F : Type) [Field F] [NeZero (2 : F)] (n : ℕ)
    (a : Fin n → F)
    (ha : ∀ x : Fin n → F, (∑ i : Fin n, a i * x i ^ 2) = 0 → x = 0)
    (hb : ∀ b : Fin (n + 1) → F, ∃ y : Fin (n + 1) → F, y ≠ 0 ∧
      (∑ j : Fin (n + 1), b j * y j ^ 2) = 0) :
    IsGreatest (QuadraticForm.anisotropicDims F) n := by
  refine ⟨?_, ?_⟩
  · rw [QuadraticForm.mem_anisotropicDims_iff]
    refine ⟨QuadraticMap.weightedSumSquares F a, fun x hx => ha x ?_⟩
    simpa only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, sq] using hx
  · intro m hm
    rcases QuadraticForm.mem_anisotropicDims_iff.mp hm with ⟨Q, hQ⟩
    by_contra hlt
    have hm1 : n + 1 ≤ m := by omega
    let _ : Invertible (2 : F) := invertibleOfNonzero (NeZero.ne (2 : F))
    obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
    have hfr : Module.finrank F (Fin m → F) = m := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    let embN : Fin (n + 1) ↪ Fin (Module.finrank F (Fin m → F)) :=
      ⟨fun j => ⟨j.val, by omega⟩, fun j₁ j₂ h =>
        Fin.ext (congrArg (Fin.val (n := Module.finrank F (Fin m → F))) h)⟩
    let b : Fin (n + 1) → F := fun j => w (embN j)
    obtain ⟨y, hy0, hy_eq⟩ := hb b
    let z : Fin (Module.finrank F (Fin m → F)) → F := fun i =>
      if hi : i.val < n + 1 then y ⟨i.val, hi⟩ else 0
    have hz_emb : ∀ j : Fin (n + 1), z (embN j) = y j := by
      intro j
      change (if hi : j.val < n + 1 then y ⟨j.val, hi⟩ else 0) = y j
      split_ifs with hi
      · rfl
      · exact absurd j.isLt hi
    have hz_ne : z ≠ 0 := by
      intro hz0
      apply hy0
      funext j
      have h0 : z (embN j) = 0 := congrFun hz0 (embN j)
      rwa [hz_emb j] at h0
    have hz_val : QuadraticMap.weightedSumSquares F w z = 0 := by
      rw [QuadraticMap.weightedSumSquares_apply]
      have hsub : (Finset.univ.map embN) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_map]
        have hterm : ∀ j : Fin (n + 1),
            w (embN j) • (z (embN j) * z (embN j)) = b j * y j ^ 2 := by
          intro j
          rw [hz_emb j, smul_eq_mul, sq]
        simp only [hterm]
        exact hy_eq
      · intro i _ hi
        have hge : ¬ i.val < n + 1 := by
          intro hlt1
          apply hi
          rw [Finset.mem_map]
          exact ⟨⟨i.val, hlt1⟩, Finset.mem_univ _, Fin.ext rfl⟩
        change w i • ((if h : i.val < n + 1 then y ⟨i.val, h⟩ else 0) *
          (if h : i.val < n + 1 then y ⟨i.val, h⟩ else 0)) = 0
        simp [hge]
    have hv0 : e.symm z = 0 := hQ (e.symm z) (by rw [e.symm.map_app, hz_val])
    have hz0 : z = 0 := by
      have h1 : e (e.symm z) = e 0 := congrArg e hv0
      simpa using h1
    exact hz_ne hz0

/-! ### Section 9: Concrete Cantor-dovetailing Vishik tower -/

private lemma degenerate_isotropic {K : Type} [Field K] {d : ℕ}
    (b : Fin d → K) (hdeg : ¬ ∀ j, b j ≠ 0) :
    ∃ y : Fin d → K, y ≠ 0 ∧ (∑ j : Fin d, b j * y j ^ 2) = 0 := by
  classical
  push_neg at hdeg
  obtain ⟨j₀, hj₀⟩ := hdeg
  refine ⟨Pi.single j₀ 1, ?_, ?_⟩
  · intro h
    have h1 : (Pi.single j₀ (1 : K) : Fin d → K) j₀ = 0 := congrFun h j₀
    simp at h1
  · rw [Finset.sum_eq_single j₀]
    · simp [hj₀]
    · intro j _ hne
      simp [Pi.single_eq_of_ne hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ j₀))

private structure StageData (k : ℕ) where
  K : Type
  instField : Field K
  instNeZero : NeZero (2 : K)
  instCount : Countable K
  fromBase : IterRatFuncOver ℚ (k + 2) →+* K
  hTower : QuadricTower k K fromBase
  enum : ℕ → ℕ → (Fin (k + 3) → K)

private def nextStage (k : ℕ) (n : ℕ) (S : StageData k) :
    Σ' (S' : StageData k) (f : S.K →+* S'.K),
      (∀ x, S'.fromBase x = f (S.fromBase x)) ∧
      (∃ y : Fin (k + 3) → S'.K, y ≠ 0 ∧
        (∑ j : Fin (k + 3), f (S.enum (Nat.unpair n).1 (Nat.unpair n).2 j) * y j ^ 2) = 0) ∧
      (∀ r m j, r ≠ n + 1 → S'.enum r m j = f (S.enum r m j)) ∧
      (Function.Surjective (S'.enum (n + 1))) := by
  classical
  letI : Field S.K := S.instField
  letI : NeZero (2 : S.K) := S.instNeZero
  letI : Countable S.K := S.instCount
  let b : Fin (k + 3) → S.K := S.enum (Nat.unpair n).1 (Nat.unpair n).2
  by_cases hb : ∀ j, b j ≠ 0
  · let K' := QuadricFuncField S.K b hb
    letI hF' : Field K' := instFieldQuadricFuncField S.K b hb
    letI h2' : NeZero (2 : K') := instNeZeroTwoQuadricFuncField S.K b hb
    letI hC' : Countable K' := instCountableQuadricFuncField S.K b hb
    let f : S.K →+* K' := quadricMap S.K b hb
    have hCountFun : Countable (Fin (k + 3) → K') := inferInstance
    let eNew : ℕ → (Fin (k + 3) → K') :=
      Classical.choose (exists_surjective_nat (Fin (k + 3) → K'))
    have heNew : Function.Surjective eNew :=
      Classical.choose_spec (exists_surjective_nat (Fin (k + 3) → K'))
    let S' : StageData k :=
      { K := K'
        instField := hF'
        instNeZero := h2'
        instCount := hC'
        fromBase := f.comp S.fromBase
        hTower := QuadricTower.step S.hTower b hb
        enum := fun r m => if r = n + 1 then eNew m else fun j => f (S.enum r m j) }
    refine ⟨S', f, fun _ => rfl, quadricFuncField_isotropic S.K b hb, ?_, ?_⟩
    · intro r m j hr
      change (if r = n + 1 then eNew m else fun j => f (S.enum r m j)) j = f (S.enum r m j)
      simp [hr]
    · intro v
      obtain ⟨m, hm⟩ := heNew v
      refine ⟨m, ?_⟩
      change (if n + 1 = n + 1 then eNew m else fun j => f (S.enum (n + 1) m j)) = v
      simpa using hm
  · let f : S.K →+* S.K := RingHom.id S.K
    have hCountFun : Countable (Fin (k + 3) → S.K) := inferInstance
    let eNew : ℕ → (Fin (k + 3) → S.K) :=
      Classical.choose (exists_surjective_nat (Fin (k + 3) → S.K))
    have heNew : Function.Surjective eNew :=
      Classical.choose_spec (exists_surjective_nat (Fin (k + 3) → S.K))
    let S' : StageData k :=
      { K := S.K
        instField := S.instField
        instNeZero := S.instNeZero
        instCount := S.instCount
        fromBase := S.fromBase
        hTower := S.hTower
        enum := fun r m => if r = n + 1 then eNew m else fun j => f (S.enum r m j) }
    refine ⟨S', f, fun _ => rfl, degenerate_isotropic b hb, ?_, ?_⟩
    · intro r m j hr
      change (if r = n + 1 then eNew m else fun j => f (S.enum r m j)) j = f (S.enum r m j)
      simp [hr]
    · intro v
      obtain ⟨m, hm⟩ := heNew v
      refine ⟨m, ?_⟩
      change (if n + 1 = n + 1 then eNew m else fun j => f (S.enum (n + 1) m j)) = v
      simpa using hm

theorem isUInvariant_of_quadricTower_anisotropic (k : ℕ)
    (hAniso : ∀ (K : Type) [Field K] [NeZero (2 : K)] (f : IterRatFuncOver ℚ (k + 2) →+* K),
      QuadricTower k K f →
      ∀ x : Fin (k + 2) → K,
        (∑ i : Fin (k + 2), f (iterVar ℚ (k + 2) i) * x i ^ 2) = 0 → x = 0) :
    IsUInvariant (k + 2) := by
  classical
  have hCount0 : Countable (Fin (k + 3) → IterRatFuncOver ℚ (k + 2)) := inferInstance
  let e0 : ℕ → (Fin (k + 3) → IterRatFuncOver ℚ (k + 2)) :=
    Classical.choose (exists_surjective_nat (Fin (k + 3) → IterRatFuncOver ℚ (k + 2)))
  have he0 : Function.Surjective e0 :=
    Classical.choose_spec (exists_surjective_nat (Fin (k + 3) → IterRatFuncOver ℚ (k + 2)))
  let baseStage : StageData k :=
    { K := IterRatFuncOver ℚ (k + 2)
      instField := inferInstance
      instNeZero := inferInstance
      instCount := inferInstance
      fromBase := RingHom.id _
      hTower := QuadricTower.base
      enum := fun _ m => e0 m }
  let tower : ℕ → StageData k := fun n =>
    Nat.rec baseStage (fun m prev => (nextStage k m prev).1) n
  letI hFieldK : ∀ n, Field (tower n).K := fun n => (tower n).instField
  letI hNeZeroK : ∀ n, NeZero (2 : (tower n).K) := fun n => (tower n).instNeZero
  let step : ∀ n, (tower n).K →+* (tower (n + 1)).K := fun n => (nextStage k n (tower n)).2.1
  have hstep_base : ∀ n (x : IterRatFuncOver ℚ (k + 2)),
      (tower (n + 1)).fromBase x = step n ((tower n).fromBase x) :=
    fun n => (nextStage k n (tower n)).2.2.1
  have hstep_kill : ∀ n, ∃ y : Fin (k + 3) → (tower (n + 1)).K, y ≠ 0 ∧
      (∑ j : Fin (k + 3),
        step n ((tower n).enum (Nat.unpair n).1 (Nat.unpair n).2 j) * y j ^ 2) = 0 :=
    fun n => (nextStage k n (tower n)).2.2.2.1
  have hstep_enum : ∀ n r m j, r ≠ n + 1 →
      (tower (n + 1)).enum r m j = step n ((tower n).enum r m j) :=
    fun n => (nextStage k n (tower n)).2.2.2.2.1
  have hstep_surj : ∀ r, Function.Surjective ((tower r).enum r) := by
    intro r
    cases r with
    | zero => exact he0
    | succ n => exact (nextStage k n (tower n)).2.2.2.2.2
  obtain ⟨F, hFieldF, emb, hemb_step, hlift⟩ :=
    exists_direct_limit_field (fun n => (tower n).K) step
  letI : Field F := hFieldF
  have h2F : NeZero (2 : F) := neZero_two_of_ringHom (emb 0)
  have hemb_base : ∀ n (x : IterRatFuncOver ℚ (k + 2)),
      emb n ((tower n).fromBase x) = emb 0 x := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hstep_base n x, hemb_step n, ih]
  have hemb_enum : ∀ {r n : ℕ}, r ≤ n → ∀ m j,
      emb n ((tower n).enum r m j) = emb r ((tower r).enum r m j) := by
    intro r n
    induction n with
    | zero =>
      intro hr m j
      obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr
      rfl
    | succ n ih =>
      intro hr m j
      by_cases hrn : r ≤ n
      · have hne : r ≠ n + 1 := by omega
        rw [hstep_enum n r m j hne, hemb_step n, ih hrn m j]
      · have hr_eq : r = n + 1 := by omega
        subst hr_eq
        rfl
  let aF : Fin (k + 2) → F := fun i => emb 0 (iterVar ℚ (k + 2) i)
  refine ⟨F, hFieldF, h2F, isGreatest_anisotropicDims_of_forms F (k + 2) aF ?_ ?_⟩
  · intro x hx
    obtain ⟨N, w, hw⟩ := hlift (k + 2) x
    have hsum_emb : emb N (∑ i : Fin (k + 2),
        (tower N).fromBase (iterVar ℚ (k + 2) i) * w i ^ 2) = 0 := by
      rw [map_sum]
      have hterm : ∀ i : Fin (k + 2),
          emb N ((tower N).fromBase (iterVar ℚ (k + 2) i) * w i ^ 2) = aF i * x i ^ 2 := by
        intro i
        rw [map_mul, map_pow, hemb_base N, hw i]
      simp only [hterm]
      exact hx
    have hsum_N : (∑ i : Fin (k + 2),
        (tower N).fromBase (iterVar ℚ (k + 2) i) * w i ^ 2) = 0 :=
      (emb N).injective (by rw [hsum_emb, map_zero])
    have hw0 : w = 0 := hAniso (tower N).K (tower N).fromBase (tower N).hTower w hsum_N
    funext i
    rw [hw i, hw0]
    exact map_zero (emb N)
  · intro b
    obtain ⟨r, b₀, hb₀⟩ := hlift (k + 3) b
    obtain ⟨m, hm⟩ := hstep_surj r b₀
    let n : ℕ := Nat.pair r m
    have hrn : r ≤ n := Nat.left_le_pair r m
    have hunp : Nat.unpair n = (r, m) := Nat.unpair_pair r m
    obtain ⟨y, hy0, hy_eq⟩ := hstep_kill n
    refine ⟨fun j => emb (n + 1) (y j), ?_, ?_⟩
    · intro h
      apply hy0
      funext j
      have hj : emb (n + 1) (y j) = 0 := congrFun h j
      exact (emb (n + 1)).injective (by rw [hj, Pi.zero_apply, map_zero])
    · have hpush : emb (n + 1) (∑ j : Fin (k + 3),
          step n ((tower n).enum (Nat.unpair n).1 (Nat.unpair n).2 j) * y j ^ 2) = 0 := by
        rw [hy_eq, map_zero]
      rw [map_sum] at hpush
      have hterm : ∀ j : Fin (k + 3),
          emb (n + 1) (step n ((tower n).enum (Nat.unpair n).1 (Nat.unpair n).2 j) * y j ^ 2) =
            b j * (emb (n + 1) (y j)) ^ 2 := by
        intro j
        rw [map_mul, map_pow, hemb_step n, hunp, hemb_enum hrn m j]
        have hbj : (tower r).enum r m j = b₀ j := congrFun hm j
        rw [hbj, ← hb₀ j]
      simp only [hterm] at hpush
      exact hpush

/-! ### Section 10: Vishik's finite-tower anisotropy theorem (remaining gap) -/

/-- Vishik (2009, *Fields of u-invariant 2^r + 1*, Theorem 4.1 / Corollary 5.2; and
Izhboldin 2001 for r = 3): for every r >= 3, the generic (2^r + 1)-dimensional diagonal
quadratic form over Q(t_0, ..., t_{2^r}) remains anisotropic after any finite tower of
function fields of non-degenerate (2^r + 2)-dimensional quadrics. -/
theorem vishik_generic_anisotropic_in_tower (r : ℕ) (hr : 3 ≤ r)
    (K : Type) [Field K] [NeZero (2 : K)]
    (f : IterRatFuncOver ℚ ((2 ^ r - 1) + 2) →+* K)
    (hT : QuadricTower (2 ^ r - 1) K f) :
    ∀ x : Fin ((2 ^ r - 1) + 2) → K,
      (∑ i : Fin ((2 ^ r - 1) + 2), f (iterVar ℚ ((2 ^ r - 1) + 2) i) * x i ^ 2) = 0 →
      x = 0 := by
  sorry

end

end OMA.VishikTwoPowAddOne

theorem OMA.solution : type_of% @KaplanskyUInvariant.u_invariant_values.variants.two_pow_add_one := by
  intro r hr
  have hk : (2 ^ r - 1) + 2 = 2 ^ r + 1 := by
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    omega
  rw [← hk]
  exact OMA.VishikTwoPowAddOne.isUInvariant_of_quadricTower_anisotropic (2 ^ r - 1)
    (OMA.VishikTwoPowAddOne.vishik_generic_anisotropic_in_tower r hr)
