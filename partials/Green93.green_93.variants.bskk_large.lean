import FormalConjectures.GreensOpenProblems.«93»

-- Problem: Ben Green's Open Problem 93 — bskk large
-- Upstream: formal-conjectures FormalConjectures/GreensOpenProblems/93.lean:139 (declaration Green93.green_93.variants.bskk_large)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial

namespace BSKKLarge

/-- Constant coefficient of `monicPoly a` for positive degree. -/
lemma monicPoly_coeff_zero {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℕ) :
    (Green93.monicPoly a).coeff 0 = (a ⟨0, hn⟩ : ℤ) := by
  unfold Green93.monicPoly
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  have h0 : (0 : ℕ) ≠ n := by omega
  rw [if_neg h0, zero_add]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
    rw [if_neg (Ne.symm this)]
  · simp

/-- Coefficient of `monicPoly a` at any index `i < n`. -/
lemma monicPoly_coeff_lt {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    (Green93.monicPoly a).coeff (i : ℕ) = (a i : ℤ) := by
  unfold Green93.monicPoly
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [if_neg i.isLt.ne, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
    rw [if_neg this]
  · simp

/-- `monicPoly a` is monic of degree `n`. -/
lemma monicPoly_isMonicOfDegree {n : ℕ} (a : Fin n → ℕ) :
    IsMonicOfDegree (Green93.monicPoly a) n := by
  cases n with
  | zero => simp [Green93.monicPoly]
  | succ m =>
    unfold Green93.monicPoly
    apply (isMonicOfDegree_X_pow ℤ (m + 1)).add_right
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) (Nat.lt_succ_self m)
    intro i _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

lemma monicPoly_monic {n : ℕ} (a : Fin n → ℕ) : (Green93.monicPoly a).Monic :=
  (monicPoly_isMonicOfDegree a).monic

lemma monicPoly_natDegree {n : ℕ} (a : Fin n → ℕ) : (Green93.monicPoly a).natDegree = n :=
  (monicPoly_isMonicOfDegree a).natDegree_eq

/-- Evaluation formula for `monicPoly a`. -/
lemma monicPoly_eval {n : ℕ} (a : Fin n → ℕ) (r : ℤ) :
    (Green93.monicPoly a).eval r = r ^ n + ∑ j : Fin n, (a j : ℤ) * r ^ (j : ℕ) := by
  unfold Green93.monicPoly
  simp [eval_add, eval_pow, eval_finsetSum, eval_mul, eval_X]

/-- The conditioning set is nonempty. -/
lemma eligible_nonempty (M n : ℕ) (hM : 1 ≤ M) :
    (Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
      (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0).Nonempty := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨default, ?_⟩
    simp [Green93.monicPoly]; exact Subsingleton.elim _ _
  · refine ⟨fun _ => ⟨1, by omega⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [monicPoly_coeff_zero hn]
    simp

/-- Exact cardinality of the eligible set for `n ≥ 1`. -/
lemma card_eligible (M n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
      (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0).card = M * (M + 1) ^ (n - 1) := by
  classical
  let s : Fin n → Finset (Fin (M + 1)) := fun i =>
    if i = ⟨0, hn⟩ then Finset.univ.erase (0 : Fin (M + 1)) else Finset.univ
  have hEq : (Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
      (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0) = Fintype.piFinset s := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, s]
    rw [monicPoly_coeff_zero hn]
    constructor
    · intro h i
      by_cases hi : i = ⟨0, hn⟩
      · subst hi
        simp only [↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]
        intro h0
        apply h
        simp [h0]
      · simp [hi]
    · intro h
      have h0 := h ⟨0, hn⟩
      simp only [↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true] at h0
      intro hval
      apply h0
      have hvalN : (a ⟨0, hn⟩ : ℕ) = 0 := by exact_mod_cast hval
      exact Fin.ext hvalN
  rw [hEq, Fintype.card_piFinset]
  have hprod : (∏ i : Fin n, (s i).card) =
      (s ⟨0, hn⟩).card * ∏ i ∈ Finset.univ.erase ⟨0, hn⟩, (s i).card := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => (s i).card) (Finset.mem_univ ⟨0, hn⟩)]
  rw [hprod]
  have h0 : (s ⟨0, hn⟩).card = M := by
    simp [s, Finset.card_erase_of_mem]
  have hrest : (∏ i ∈ Finset.univ.erase ⟨0, hn⟩, (s i).card) = (M + 1) ^ (n - 1) := by
    have hconst : ∀ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (s i).card = M + 1 := by
      intro i hi
      have hne : i ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hi).1
      simp [s, hne]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    simp
  rw [h0, hrest]

/-- A reducible monic integer polynomial of positive degree has a monic divisor of degree in `[1, n/2]`. -/
lemma exists_monic_dvd_of_not_irreducible {f : ℤ[X]} (hm : f.Monic) (hn : 1 ≤ f.natDegree)
    (hred : ¬ Irreducible f) :
    ∃ g : ℤ[X], g.Monic ∧ g ∣ f ∧ 1 ≤ g.natDegree ∧ 2 * g.natDegree ≤ f.natDegree := by
  classical
  have hf1 : f ≠ 1 := by
    intro h
    simp [h] at hn
  rw [hm.irreducible_iff_lt_natDegree_lt hf1] at hred
  push Not at hred
  obtain ⟨g, -, hg, hdvd⟩ := hred
  rw [Finset.mem_Ioc] at hg
  have hlc : g.leadingCoeff ∣ (1 : ℤ) := by
    obtain ⟨q, hq⟩ := hdvd
    have hmul : (g * q).leadingCoeff = 1 := by rw [← hq, hm.leadingCoeff]
    rw [leadingCoeff_mul] at hmul
    exact ⟨q.leadingCoeff, hmul.symm⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hlc) with hpos | hneg
  · exact ⟨g, hpos, hdvd, Nat.succ_le_of_lt hg.1, by omega⟩
  · refine ⟨-g, ?_, neg_dvd.mpr hdvd, ?_, ?_⟩
    · rw [Monic, leadingCoeff_neg, hneg, neg_neg]
    · simpa [natDegree_neg] using Nat.succ_le_of_lt hg.1
    · simpa [natDegree_neg] using (by omega : 2 * g.natDegree ≤ f.natDegree)

/-- A monic degree-1 divisor yields an integer root. -/
lemma exists_int_root_of_monic_deg_one {f g : ℤ[X]} (hg : g.Monic) (hdeg : g.natDegree = 1)
    (hdvd : g ∣ f) : ∃ r : ℤ, f.eval r = 0 := by
  have hg_eq : g = X + C (g.coeff 0) := by
    ext k
    rcases k with _ | _ | k
    · simp
    · have h1 : g.coeff 1 = 1 := by
        rw [← hdeg]
        exact hg.leadingCoeff
      rw [coeff_add, coeff_X_one, coeff_C]
      simp [h1]
    · have hk : g.natDegree < k + 2 := by omega
      rw [coeff_eq_zero_of_natDegree_lt hk, coeff_add, coeff_X, coeff_C]
      simp
  refine ⟨-g.coeff 0, ?_⟩
  obtain ⟨q, rfl⟩ := hdvd
  rw [eval_mul, hg_eq]
  simp

/-- Eligible polynomials have no nonnegative integer roots. -/
lemma monicPoly_eval_pos_of_nonneg {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℕ)
    (ha0 : a ⟨0, hn⟩ ≠ 0) {r : ℤ} (hr : 0 ≤ r) :
    0 < (Green93.monicPoly a).eval r := by
  rw [monicPoly_eval]
  have hpow : 0 ≤ r ^ n := pow_nonneg hr n
  have hsum : (a ⟨0, hn⟩ : ℤ) ≤ ∑ j : Fin n, (a j : ℤ) * r ^ (j : ℕ) := by
    have hmem : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), j ≠ ⟨0, hn⟩ →
        0 ≤ (a j : ℤ) * r ^ (j : ℕ) := by
      intro j _ _
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _)
    have hle := Finset.single_le_sum (f := fun j : Fin n => (a j : ℤ) * r ^ (j : ℕ))
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _)) hmem
    simpa using hle
  have ha0pos : (0 : ℤ) < (a ⟨0, hn⟩ : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero ha0
  linarith

/-- Any negative root `-k` of an eligible `monicPoly` divides `a 0`, hence `k ≤ M`. -/
lemma neg_root_le_M {M n k : ℕ} (hn : 1 ≤ n) (a : Fin n → Fin (M + 1))
    (ha0 : (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0)
    (heval : (Green93.monicPoly fun j ↦ (a j : ℕ)).eval (-(k : ℤ)) = 0) :
    k ≤ M := by
  rw [monicPoly_coeff_zero hn] at ha0
  have ha0pos : 0 < (a ⟨0, hn⟩ : ℕ) := by
    have : (a ⟨0, hn⟩ : ℕ) ≠ 0 := fun h => ha0 (by exact_mod_cast h)
    exact Nat.pos_of_ne_zero this
  have hdvdZ : (k : ℤ) ∣ ((a ⟨0, hn⟩ : ℕ) : ℤ) := by
    rw [monicPoly_eval] at heval
    have hsplit : ∑ j : Fin n, ((a j : ℕ) : ℤ) * (-(k : ℤ)) ^ (j : ℕ) =
        ((a ⟨0, hn⟩ : ℕ) : ℤ) +
          ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, ((a j : ℕ) : ℤ) * (-(k : ℤ)) ^ (j : ℕ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hn⟩)]
      simp
    have h1 : (k : ℤ) ∣ (-(k : ℤ)) ^ n := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [pow_succ]
      exact dvd_mul_of_dvd_right (dvd_neg.mpr dvd_rfl) _
    have h2 : (k : ℤ) ∣ ∑ j ∈ Finset.univ.erase ⟨0, hn⟩,
        ((a j : ℕ) : ℤ) * (-(k : ℤ)) ^ (j : ℕ) := by
      apply Finset.dvd_sum
      intro j hj
      have hj0 : 0 < (j : ℕ) := by
        have hne : j ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hj).1
        have : (j : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
        omega
      obtain ⟨m, hm⟩ : ∃ m, (j : ℕ) = m + 1 := ⟨(j : ℕ) - 1, by omega⟩
      rw [hm, pow_succ]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_neg.mpr dvd_rfl) _) _
    have hsum : ((a ⟨0, hn⟩ : ℕ) : ℤ) =
        -((-(k : ℤ)) ^ n + ∑ j ∈ Finset.univ.erase ⟨0, hn⟩,
          ((a j : ℕ) : ℤ) * (-(k : ℤ)) ^ (j : ℕ)) := by
      linarith
    rw [hsum]
    exact dvd_neg.mpr (dvd_add h1 h2)
  have hdvdN : k ∣ (a ⟨0, hn⟩ : ℕ) := Int.ofNat_dvd.mp hdvdZ
  have hle : k ≤ (a ⟨0, hn⟩ : ℕ) := Nat.le_of_dvd ha0pos hdvdN
  exact hle.trans (Nat.le_of_lt_succ (a ⟨0, hn⟩).isLt)

/-- Prefix vectors whose alternating `k`-adic sum is divisible by `k^m`. -/
def prefixGood (M k m : ℕ) : Finset (Fin m → Fin (M + 1)) :=
  Finset.univ.filter fun a =>
    ((k : ℤ) ^ m) ∣ ∑ i : Fin m, ((a i : ℕ) : ℤ) * (-(k : ℤ)) ^ (i : ℕ)

/-- At most `M / k + 1` elements of `Fin (M + 1)` lie in any single residue class mod `k`. -/
lemma card_mod_eq_le (M k r : ℕ) (_hk : 0 < k) :
    ((Finset.univ : Finset (Fin (M + 1))).filter fun x => x.val % k = r).card ≤ M / k + 1 := by
  let f : Fin (M + 1) → Fin (M / k + 1) := fun x =>
    ⟨x.val / k, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ x.isLt))⟩
  have hinj : Set.InjOn f ((Finset.univ : Finset (Fin (M + 1))).filter fun x => x.val % k = r) := by
    intro x hx y hy hxy
    have hxm : x.val % k = r := (Finset.mem_filter.mp hx).2
    have hym : y.val % k = r := (Finset.mem_filter.mp hy).2
    have hdiv : x.val / k = y.val / k := congrArg Fin.val hxy
    apply Fin.ext
    rw [← Nat.div_add_mod x.val k, ← Nat.div_add_mod y.val k, hdiv, hxm, hym]
  calc ((Finset.univ : Finset (Fin (M + 1))).filter fun x => x.val % k = r).card
      ≤ (Finset.univ : Finset (Fin (M / k + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = M / k + 1 := by simp

/-- Each prefix step adds at most `M / k + 1` valid extensions. -/
lemma card_prefixGood_le (M k m : ℕ) (hk : 0 < k) :
    (prefixGood M k m).card ≤ (M / k + 1) ^ m := by
  induction m with
  | zero =>
    calc (prefixGood M k 0).card ≤ (Finset.univ : Finset (Fin 0 → Fin (M + 1))).card :=
          Finset.card_le_univ _
      _ = 1 := by simp
      _ = (M / k + 1) ^ 0 := by simp
  | succ m ih =>
    have hmap : ∀ a ∈ prefixGood M k (m + 1), Fin.init a ∈ prefixGood M k m := by
      intro a ha
      simp only [prefixGood, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [Fin.sum_univ_castSucc] at ha
      have h1 : (k : ℤ) ^ m ∣ (k : ℤ) ^ (m + 1) := pow_dvd_pow (k : ℤ) (Nat.le_succ m)
      have h2 : (k : ℤ) ^ m ∣ ((a (Fin.last m) : ℕ) : ℤ) * (-(k : ℤ)) ^ m := by
        rw [neg_pow]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dvd_rfl _) _
      have h3 : (k : ℤ) ^ m ∣ (∑ i : Fin m, ((a i.castSucc : ℕ) : ℤ) * (-(k : ℤ)) ^ (i : ℕ)) +
          ((a (Fin.last m) : ℕ) : ℤ) * (-(k : ℤ)) ^ m := h1.trans ha
      have h4 := (dvd_add_left h2).mp h3
      simpa [Fin.init] using h4
    have hfiber : ∀ b ∈ prefixGood M k m,
        ((prefixGood M k (m + 1)).filter fun a => Fin.init a = b).card ≤ M / k + 1 := by
      intro b _
      set F := (prefixGood M k (m + 1)).filter fun a => Fin.init a = b
      by_cases hne : F.Nonempty
      · obtain ⟨a₀, ha₀⟩ := hne
        have ha₀_mem : a₀ ∈ prefixGood M k (m + 1) := (Finset.mem_filter.mp ha₀).1
        have ha₀_init : Fin.init a₀ = b := (Finset.mem_filter.mp ha₀).2
        let r : ℕ := (a₀ (Fin.last m)).val % k
        let g : (Fin (m + 1) → Fin (M + 1)) → Fin (M + 1) := fun a => a (Fin.last m)
        have hmaps : ∀ a ∈ F, g a ∈ (Finset.univ : Finset (Fin (M + 1))).filter
            fun x => x.val % k = r := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have ha_mem : a ∈ prefixGood M k (m + 1) := (Finset.mem_filter.mp ha).1
          have ha_init : Fin.init a = b := (Finset.mem_filter.mp ha).2
          have hd1 : (k : ℤ) ^ (m + 1) ∣ ∑ i : Fin (m + 1),
              ((a i : ℕ) : ℤ) * (-(k : ℤ)) ^ (i : ℕ) := (Finset.mem_filter.mp ha_mem).2
          have hd0 : (k : ℤ) ^ (m + 1) ∣ ∑ i : Fin (m + 1),
              ((a₀ i : ℕ) : ℤ) * (-(k : ℤ)) ^ (i : ℕ) := (Finset.mem_filter.mp ha₀_mem).2
          rw [Fin.sum_univ_castSucc] at hd1 hd0
          simp only [Fin.val_castSucc, Fin.val_last] at hd1 hd0
          have hsame : (∑ i : Fin m, ((a i.castSucc : ℕ) : ℤ) * (-(k : ℤ)) ^ (i : ℕ)) =
              ∑ i : Fin m, ((a₀ i.castSucc : ℕ) : ℤ) * (-(k : ℤ)) ^ (i : ℕ) := by
            apply Finset.sum_congr rfl
            intro i _
            have hi : a i.castSucc = a₀ i.castSucc := by
              change Fin.init a i = Fin.init a₀ i
              rw [ha_init, ha₀_init]
            rw [hi]
          have hsub := dvd_sub hd1 hd0
          rw [hsame] at hsub
          have hdiff : ((a (Fin.last m) : ℕ) : ℤ) * (-(k : ℤ)) ^ m -
              ((a₀ (Fin.last m) : ℕ) : ℤ) * (-(k : ℤ)) ^ m =
              (((a (Fin.last m) : ℕ) : ℤ) - ((a₀ (Fin.last m) : ℕ) : ℤ)) * (-(k : ℤ)) ^ m := by
            ring
          have hsub' : (k : ℤ) ^ (m + 1) ∣
              (((a (Fin.last m) : ℕ) : ℤ) - ((a₀ (Fin.last m) : ℕ) : ℤ)) * (-(k : ℤ)) ^ m := by
            simpa [add_sub_add_left_eq_sub, hdiff] using hsub
          rw [pow_succ, neg_pow] at hsub'
          have hsub'' : (k : ℤ) ^ m * (k : ℤ) ∣
              ((((-1 : ℤ) ^ m) * (((a (Fin.last m) : ℕ) : ℤ) - ((a₀ (Fin.last m) : ℕ) : ℤ))) *
                (k : ℤ) ^ m) := by
            convert hsub' using 1
            ring
          have hkm_ne : (k : ℤ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast hk.ne')
          rw [mul_comm ((k : ℤ) ^ m) (k : ℤ)] at hsub''
          have hkdvd : (k : ℤ) ∣
              ((-1 : ℤ) ^ m) * (((a (Fin.last m) : ℕ) : ℤ) - ((a₀ (Fin.last m) : ℕ) : ℤ)) :=
            (mul_dvd_mul_iff_right hkm_ne).mp hsub''
          have hkdvd' : (k : ℤ) ∣
              (((a (Fin.last m) : ℕ) : ℤ) - ((a₀ (Fin.last m) : ℕ) : ℤ)) := by
            have hu : IsUnit ((-1 : ℤ) ^ m) := isUnit_one.neg.pow m
            exact (hu.dvd_mul_left).mp hkdvd
          have hmodZ : (((a (Fin.last m) : ℕ) : ℤ) % (k : ℤ)) =
              (((a₀ (Fin.last m) : ℕ) : ℤ) % (k : ℤ)) :=
            Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hkdvd')
          exact_mod_cast hmodZ
        have hinj : Set.InjOn g F := by
          intro a₁ ha₁ a₂ ha₂ heq
          have hi1 : Fin.init a₁ = b := (Finset.mem_filter.mp ha₁).2
          have hi2 : Fin.init a₂ = b := (Finset.mem_filter.mp ha₂).2
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · exact heq
          · change Fin.init a₁ j = Fin.init a₂ j
            rw [hi1, hi2]
        exact (Finset.card_le_card_of_injOn g hmaps hinj).trans (card_mod_eq_le M k r hk)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp
    calc (prefixGood M k (m + 1)).card
        = ∑ b ∈ prefixGood M k m, ((prefixGood M k (m + 1)).filter fun a => Fin.init a = b).card :=
          Finset.card_eq_sum_card_fiberwise hmap
      _ ≤ ∑ _b ∈ prefixGood M k m, (M / k + 1) := Finset.sum_le_sum hfiber
      _ = (prefixGood M k m).card * (M / k + 1) := by simp
      _ ≤ (M / k + 1) ^ m * (M / k + 1) := Nat.mul_le_mul_right _ ih
      _ = (M / k + 1) ^ (m + 1) := by rw [pow_succ]

/-- Count of coefficient vectors with a fixed root `-k` (`k ≥ 2`). -/
lemma card_eval_neg_le (M n k : ℕ) (hk : 0 < k) :
    ((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
      (Green93.monicPoly fun j => (a j : ℕ)).eval (-(k : ℤ)) = 0).card ≤ (M / k + 1) ^ n := by
  refine (Finset.card_le_card ?_).trans (card_prefixGood_le M k n hk)
  intro a ha
  simp only [prefixGood, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  rw [monicPoly_eval] at ha
  have hsum : (∑ i : Fin n, ((a i : ℕ) : ℤ) * (-(k : ℤ)) ^ (i : ℕ)) = -(-(k : ℤ)) ^ n := by
    linarith
  rw [hsum, neg_pow]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right dvd_rfl _)

/-- Elementary bound `1 / 3 ≤ log (5 / 3)` via `add_one_le_exp (-1/3)`. -/
lemma one_third_le_log_five_thirds : (1 / 3 : ℝ) ≤ Real.log (5 / 3 : ℝ) := by
  have h1 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3 : ℝ) := by
    have := Real.add_one_le_exp (-1 / 3 : ℝ)
    linarith
  have h2 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have hpos : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
    have hinv : Real.exp (-1 / 3 : ℝ) = (Real.exp (1 / 3 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [hinv] at h1
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 2 / 3) hpos] at h1
    linarith
  have h3 : Real.exp (1 / 3 : ℝ) ≤ 5 / 3 := by linarith
  exact (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 5 / 3)).mpr h3

open scoped Classical in
/-- Exponential bound for all negative integer roots `r ≤ -2`. -/
lemma card_roots_le_neg_two_bound {M n : ℕ} (hM : 34 ≤ M) (hn : 288 ≤ n)
    (hlog : (Real.log (M : ℝ)) ^ 3 ≤ n) :
    (((Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
        (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0).filter fun a : Fin n → Fin (M + 1) =>
        ∃ r : ℤ, r ≤ -2 ∧ (Green93.monicPoly fun j => (a j : ℕ)).eval r = 0).card : ℝ) ≤
      (1 / (n : ℝ)) *
        ((Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
          (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0).card : ℝ) := by
  classical
  set E := (Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
    (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0
  have hn1 : 1 ≤ n := by omega
  have hsub : (E.filter fun a =>
      ∃ r : ℤ, r ≤ -2 ∧ (Green93.monicPoly fun j => (a j : ℕ)).eval r = 0) ⊆
      (Finset.Icc 2 M).biUnion fun k =>
        (Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
          (Green93.monicPoly fun j => (a j : ℕ)).eval (-(k : ℤ)) = 0 := by
    intro a ha
    obtain ⟨haE, r, hr, heval⟩ := Finset.mem_filter.mp ha
    have ha0 : (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 := (Finset.mem_filter.mp haE).2
    let k : ℕ := (-r).toNat
    have hrk : r = -(k : ℤ) := by omega
    rw [hrk] at heval
    have hk2 : 2 ≤ k := by omega
    have hkM : k ≤ M := neg_root_le_M hn1 a ha0 heval
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, hkM⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, heval⟩⟩
  have hcardN : ((E.filter fun a =>
      ∃ r : ℤ, r ≤ -2 ∧ (Green93.monicPoly fun j => (a j : ℕ)).eval r = 0).card : ℝ) ≤
      (M : ℝ) * (((3 / 5 : ℝ) * (M + 1 : ℝ)) ^ n) := by
    have h1 : (E.filter fun a =>
        ∃ r : ℤ, r ≤ -2 ∧ (Green93.monicPoly fun j => (a j : ℕ)).eval r = 0).card ≤
        ∑ k ∈ Finset.Icc 2 M,
          ((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
            (Green93.monicPoly fun j => (a j : ℕ)).eval (-(k : ℤ)) = 0).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : (∑ k ∈ Finset.Icc 2 M,
        (((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
          (Green93.monicPoly fun j => (a j : ℕ)).eval (-(k : ℤ)) = 0).card : ℝ)) ≤
        ∑ _k ∈ Finset.Icc 2 M, (((3 / 5 : ℝ) * (M + 1 : ℝ)) ^ n) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have h3 : ((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
          (Green93.monicPoly fun j => (a j : ℕ)).eval (-(k : ℤ)) = 0).card ≤ (M / k + 1) ^ n :=
        card_eval_neg_le M n k (by omega)
      have hdiv : M / k + 1 ≤ M / 2 + 1 := Nat.add_le_add_right (Nat.div_le_div_left hk2 (by omega)) 1
      have h53 : 5 * (M / k + 1) ≤ 3 * (M + 1) := by omega
      have hreal : ((M / k + 1 : ℕ) : ℝ) ≤ (3 / 5 : ℝ) * (M + 1 : ℝ) := by
        have h53' : (5 : ℝ) * ((M / k + 1 : ℕ) : ℝ) ≤ (3 : ℝ) * ((M + 1 : ℕ) : ℝ) := by
          exact_mod_cast h53
        push_cast at h53' ⊢
        linarith
      calc (((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
              (Green93.monicPoly fun j => (a j : ℕ)).eval (-(k : ℤ)) = 0).card : ℝ)
          ≤ (((M / k + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast h3
        _ = ((M / k + 1 : ℕ) : ℝ) ^ n := Nat.cast_pow (M / k + 1) n
        _ ≤ ((3 / 5 : ℝ) * (M + 1 : ℝ)) ^ n :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hreal n
    have hcardIcc : ((Finset.Icc 2 M).card : ℝ) ≤ (M : ℝ) := by
      have : (Finset.Icc 2 M).card ≤ M := by simp
      exact_mod_cast this
    calc ((E.filter fun a =>
            ∃ r : ℤ, r ≤ -2 ∧ (Green93.monicPoly fun j => (a j : ℕ)).eval r = 0).card : ℝ)
        ≤ ∑ k ∈ Finset.Icc 2 M,
            (((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
              (Green93.monicPoly fun j => (a j : ℕ)).eval (-(k : ℤ)) = 0).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ ∑ _k ∈ Finset.Icc 2 M, (((3 / 5 : ℝ) * (M + 1 : ℝ)) ^ n) := h2
      _ = ((Finset.Icc 2 M).card : ℝ) * (((3 / 5 : ℝ) * (M + 1 : ℝ)) ^ n) := by simp
      _ ≤ (M : ℝ) * (((3 / 5 : ℝ) * (M + 1 : ℝ)) ^ n) :=
          mul_le_mul_of_nonneg_right hcardIcc (by positivity)
  have hEcard : (E.card : ℝ) = (M : ℝ) * (M + 1 : ℝ) ^ (n - 1) := by
    have := card_eligible M n hn1
    change E.card = M * (M + 1) ^ (n - 1) at this
    exact_mod_cast this
  have hfactor : (M : ℝ) * (((3 / 5 : ℝ) * (M + 1 : ℝ)) ^ n) =
      ((M + 1 : ℝ) * (3 / 5 : ℝ) ^ n) * (E.card : ℝ) := by
    rw [hEcard, mul_pow]
    have hpow : (M + 1 : ℝ) ^ n = (M + 1 : ℝ) * (M + 1 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
    rw [hpow]
    ring
  have hdecay : (M + 1 : ℝ) * (3 / 5 : ℝ) ^ n ≤ 1 / (n : ℝ) := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have hlog_nonneg : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM1
    have hnR : (288 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_le : Real.log (M : ℝ) ≤ (n : ℝ) / 6 := by
      by_contra hgt
      push Not at hgt
      have hcube : ((n : ℝ) / 6) ^ 3 < (Real.log (M : ℝ)) ^ 3 :=
        pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
      have hn2 : (216 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hge : (n : ℝ) ≤ ((n : ℝ) / 6) ^ 3 := by nlinarith
      linarith
    have hM_le : (M : ℝ) ≤ Real.exp ((n : ℝ) / 6) := by
      rw [← Real.exp_log hMpos]
      exact Real.exp_le_exp.mpr hlog_le
    have hM1_le : (M + 1 : ℝ) ≤ 2 * Real.exp ((n : ℝ) / 6) := by
      have : (1 : ℝ) ≤ Real.exp ((n : ℝ) / 6) := Real.one_le_exp (by positivity)
      linarith
    have h35_le : (3 / 5 : ℝ) ^ n ≤ Real.exp (-(n : ℝ) / 3) := by
      have hbase : (3 / 5 : ℝ) ≤ Real.exp (-1 / 3 : ℝ) := by
        have hlt := one_third_le_log_five_thirds
        have hexp : Real.exp (1 / 3 : ℝ) ≤ 5 / 3 :=
          (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 5 / 3)).mp hlt
        have hinv : Real.exp (-1 / 3 : ℝ) = (Real.exp (1 / 3 : ℝ))⁻¹ := by
          rw [← Real.exp_neg]; ring_nf
        rw [hinv]
        rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 3 / 5) (Real.exp_pos _)]
        linarith
      calc (3 / 5 : ℝ) ^ n ≤ (Real.exp (-1 / 3 : ℝ)) ^ n :=
            pow_le_pow_left₀ (by norm_num) hbase n
        _ = Real.exp ((n : ℝ) * (-1 / 3 : ℝ)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-(n : ℝ) / 3) := by congr 1; ring
    have hexp_sq : (2 : ℝ) * (n : ℝ) ≤ Real.exp ((n : ℝ) / 6) := by
      have hhalf : (1 : ℝ) + (n : ℝ) / 12 ≤ Real.exp ((n : ℝ) / 12) := by
        linarith [Real.add_one_le_exp ((n : ℝ) / 12)]
      have hsq : ((1 : ℝ) + (n : ℝ) / 12) ^ 2 ≤ (Real.exp ((n : ℝ) / 12)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hhalf 2
      have heq : (Real.exp ((n : ℝ) / 12)) ^ 2 = Real.exp ((n : ℝ) / 6) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [heq] at hsq
      nlinarith
    have hprod_exp : 2 * Real.exp ((n : ℝ) / 6) * Real.exp (-(n : ℝ) / 3) =
        2 * (Real.exp ((n : ℝ) / 6))⁻¹ := by
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_neg]
      congr 2
      ring
    calc (M + 1 : ℝ) * (3 / 5 : ℝ) ^ n
        ≤ (2 * Real.exp ((n : ℝ) / 6)) * Real.exp (-(n : ℝ) / 3) :=
          mul_le_mul hM1_le h35_le (by positivity) (by positivity)
      _ = 2 * (Real.exp ((n : ℝ) / 6))⁻¹ := hprod_exp
      _ ≤ 2 * (2 * (n : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hexp_sq) (by norm_num)
      _ = 1 / (n : ℝ) := by field_simp
  calc ((E.filter fun a =>
          ∃ r : ℤ, r ≤ -2 ∧ (Green93.monicPoly fun j => (a j : ℕ)).eval r = 0).card : ℝ)
      ≤ (M : ℝ) * (((3 / 5 : ℝ) * (M + 1 : ℝ)) ^ n) := hcardN
    _ = ((M + 1 : ℝ) * (3 / 5 : ℝ) ^ n) * (E.card : ℝ) := hfactor
    _ ≤ (1 / (n : ℝ)) * (E.card : ℝ) :=
        mul_le_mul_of_nonneg_right hdecay (Nat.cast_nonneg _)

/-- Central binomial inequality `(2m choose m)^2 * (2m + 1) ≤ 4^(2m)`. -/
lemma choose_even_sq_mul_le (m : ℕ) :
    ((2 * m).choose m) ^ 2 * (2 * m + 1) ≤ 4 ^ (2 * m) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
      have h := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
      have heq : 2 * m + 1 - m = m + 1 := by omega
      rw [heq] at h
      exact h
    have hstep1 : (m + 1) * (2 * m + 1).choose m = (2 * m + 1) * (2 * m).choose m := by
      have h := Nat.add_one_mul_choose_eq (2 * m) m
      rw [hsymm] at h
      linarith
    have hstep2 : (2 * m + 2).choose (m + 1) = 2 * (2 * m + 1).choose m := by
      have h := Nat.add_one_mul_choose_eq (2 * m + 1) m
      have h' : (m + 1) * (2 * m + 2).choose (m + 1) = (m + 1) * (2 * (2 * m + 1).choose m) := by
        linarith
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) h'
    have hrel : (m + 1) * (2 * m + 2).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
      rw [hstep2]
      linarith
    have hmul : (m + 1) ^ 2 * (((2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * (m + 1) + 1)) ≤
        (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by
      have h1 : (m + 1) ^ 2 * (((2 * m + 2).choose (m + 1)) ^ 2 * (2 * m + 3)) =
          4 * (2 * m + 1) * (2 * m + 3) * (((2 * m).choose m) ^ 2 * (2 * m + 1)) := by
        have hsq : ((m + 1) * (2 * m + 2).choose (m + 1)) ^ 2 =
            (2 * (2 * m + 1) * (2 * m).choose m) ^ 2 := congrArg (· ^ 2) hrel
        nlinarith
      have h2 : 4 * (2 * m + 1) * (2 * m + 3) ≤ 16 * (m + 1) ^ 2 := by nlinarith
      have h3 : 4 * (2 * m + 1) * (2 * m + 3) * (((2 * m).choose m) ^ 2 * (2 * m + 1)) ≤
          16 * (m + 1) ^ 2 * 4 ^ (2 * m) :=
        Nat.mul_le_mul h2 ih
      have h4 : 16 * (m + 1) ^ 2 * 4 ^ (2 * m) = (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
        norm_num
        ring
      have heq2 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      have heq1 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [heq2, heq1, h1]
      exact h3.trans_eq (by rw [← heq1]; exact h4)
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Central binomial inequality `(k choose (k/2))^2 * (k + 1) ≤ 4^k` for all `k`. -/
lemma choose_middle_sq_mul_le (k : ℕ) :
    (k.choose (k / 2)) ^ 2 * (k + 1) ≤ 4 ^ k := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hdiv : (2 * m) / 2 = m := by omega
    rw [show m + m = 2 * m by omega, hdiv]
    exact choose_even_sq_mul_le m
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hstep2 : (2 * m + 2).choose (m + 1) = 2 * (2 * m + 1).choose m := by
      have h := Nat.add_one_mul_choose_eq (2 * m + 1) m
      have h' : (m + 1) * (2 * m + 2).choose (m + 1) = (m + 1) * (2 * (2 * m + 1).choose m) := by
        linarith
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) h'
    have heven := choose_even_sq_mul_le (m + 1)
    have hmul : 4 * (((2 * m + 1).choose m) ^ 2 * (2 * m + 2)) ≤ 4 * 4 ^ (2 * m + 1) := by
      calc 4 * (((2 * m + 1).choose m) ^ 2 * (2 * m + 2))
          = (2 * (2 * m + 1).choose m) ^ 2 * (2 * m + 2) := by ring
        _ = ((2 * m + 2).choose (m + 1)) ^ 2 * (2 * m + 2) := by rw [← hstep2]
        _ ≤ ((2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * (m + 1) + 1) := by
            have : 2 * m + 2 ≤ 2 * (m + 1) + 1 := by omega
            simpa [show 2 * (m + 1) = 2 * m + 2 by omega] using
              Nat.mul_le_mul_left (((2 * m + 2).choose (m + 1)) ^ 2) this
        _ ≤ 4 ^ (2 * (m + 1)) := heven
        _ = 4 * 4 ^ (2 * m + 1) := by
            rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ']
    exact Nat.le_of_mul_le_mul_left hmul (by norm_num)

/-- Real form: `choose k r * sqrt(k + 1) ≤ 2^k`. -/
lemma choose_mul_sqrt_le (k r : ℕ) :
    (k.choose r : ℝ) * Real.sqrt ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
  have hmid : k.choose r ≤ k.choose (k / 2) := Nat.choose_le_middle r k
  have hsq : ((k.choose (k / 2) : ℝ) * Real.sqrt ((k : ℝ) + 1)) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm k 2, pow_mul]
    have hnat := choose_middle_sq_mul_le k
    have hreal : ((k.choose (k / 2) : ℝ) ^ 2) * ((k : ℝ) + 1) ≤ (4 : ℝ) ^ k := by
      exact_mod_cast hnat
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using hreal
  have hle : (k.choose (k / 2) : ℝ) * Real.sqrt ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
    nlinarith [sq_nonneg ((k.choose (k / 2) : ℝ) * Real.sqrt ((k : ℝ) + 1) - (2 : ℝ) ^ k),
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k,
      mul_nonneg (Nat.cast_nonneg (k.choose (k / 2))) (Real.sqrt_nonneg ((k : ℝ) + 1))]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hmid) (Real.sqrt_nonneg _)).trans hle

/-- Active coordinates in the pair-decomposition of `{0, ..., M}` (`x < 2 * ((M + 1) / 2)`). -/
def activeSet {M m : ℕ} (b : Fin m → Fin (M + 1)) : Finset (Fin m) :=
  Finset.univ.filter fun i => (b i).val < 2 * ((M + 1) / 2)

/-- Count of vectors with fewer than `m / 2` active coordinates is at most `(M + 1)^m / 2^m`. -/
lemma card_few_active_le (M m : ℕ) (hM : 15 ≤ M) :
    2 ^ m * ((Finset.univ : Finset (Fin m → Fin (M + 1))).filter
      fun b => ¬ (m ≤ 2 * (activeSet b).card)).card ≤ (M + 1) ^ m := by
  classical
  set H := (M + 1) / 2
  set Bad := (Finset.univ : Finset (Fin m → Fin (M + 1))).filter
    fun b => ¬ (m ≤ 2 * (activeSet b).card)
  set BigSets := (Finset.univ : Finset (Finset (Fin m))).filter fun S => m ≤ 2 * S.card
  have hmap : ∀ b ∈ Bad, (activeSet b)ᶜ ∈ BigSets := by
    intro b hb
    simp only [Bad, BigSets, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    have hcomp : (activeSet b).card + (activeSet b)ᶜ.card = m := by
      simp [Finset.card_add_card_compl]
    omega
  have hfiber : ∀ S ∈ BigSets,
      (Bad.filter fun b => (activeSet b)ᶜ = S).card ≤ (M + 1) ^ (m - S.card) := by
    intro S _
    let restrict : (Fin m → Fin (M + 1)) → (↥(Sᶜ : Finset (Fin m)) → Fin (M + 1)) :=
      fun b i => b i.1
    have hinj : Set.InjOn restrict (Bad.filter fun b => (activeSet b)ᶜ = S) := by
      intro b₁ hb₁ b₂ hb₂ heq
      have hS1 : (activeSet b₁)ᶜ = S := (Finset.mem_filter.mp hb₁).2
      have hS2 : (activeSet b₂)ᶜ = S := (Finset.mem_filter.mp hb₂).2
      funext i
      by_cases hi : i ∈ S
      · have hi1 : i ∉ activeSet b₁ := by
          rw [← hS1] at hi; exact Finset.mem_compl.mp hi
        have hi2 : i ∉ activeSet b₂ := by
          rw [← hS2] at hi; exact Finset.mem_compl.mp hi
        simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi1 hi2
        have hlt1 : (b₁ i).val < M + 1 := (b₁ i).isLt
        have hlt2 : (b₂ i).val < M + 1 := (b₂ i).isLt
        exact Fin.ext (by omega)
      · have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr hi
        exact congrFun heq ⟨i, hi'⟩
    calc (Bad.filter fun b => (activeSet b)ᶜ = S).card
        ≤ (Finset.univ : Finset (↥(Sᶜ : Finset (Fin m)) → Fin (M + 1))).card :=
          Finset.card_le_card_of_injOn restrict (fun _ _ => Finset.mem_univ _) hinj
      _ = (M + 1) ^ (m - S.card) := by simp
  have h4 : 4 ^ m * Bad.card ≤ 2 ^ m * (M + 1) ^ m := by
    calc 4 ^ m * Bad.card
        = 4 ^ m * ∑ S ∈ BigSets, (Bad.filter fun b => (activeSet b)ᶜ = S).card := by
          rw [Finset.card_eq_sum_card_fiberwise hmap]
      _ = ∑ S ∈ BigSets, 4 ^ m * (Bad.filter fun b => (activeSet b)ᶜ = S).card := by
          rw [Finset.mul_sum]
      _ ≤ ∑ S ∈ BigSets, (M + 1) ^ m := by
          apply Finset.sum_le_sum
          intro S hS
          have hSm : m ≤ 2 * S.card := (Finset.mem_filter.mp hS).2
          have hS_le : S.card ≤ m := by
            have := Finset.card_le_univ S
            simpa using this
          have hpow1 : 4 ^ m ≤ (M + 1) ^ S.card := by
            calc 4 ^ m ≤ 4 ^ (2 * S.card) := Nat.pow_le_pow_right (by norm_num) hSm
              _ = 16 ^ S.card := by rw [pow_mul]; norm_num
              _ ≤ (M + 1) ^ S.card := Nat.pow_le_pow_left (by omega) _
          calc 4 ^ m * (Bad.filter fun b => (activeSet b)ᶜ = S).card
              ≤ (M + 1) ^ S.card * (M + 1) ^ (m - S.card) :=
                Nat.mul_le_mul hpow1 (hfiber S hS)
            _ = (M + 1) ^ (S.card + (m - S.card)) := by rw [← pow_add]
            _ = (M + 1) ^ m := by rw [Nat.add_sub_of_le hS_le]
      _ = BigSets.card * (M + 1) ^ m := by simp
      _ ≤ 2 ^ m * (M + 1) ^ m := by
          apply Nat.mul_le_mul_right
          calc BigSets.card ≤ (Finset.univ : Finset (Finset (Fin m))).card := Finset.card_le_univ _
            _ = 2 ^ m := by simp
  have h4eq : 4 ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
  rw [h4eq, mul_assoc] at h4
  exact Nat.le_of_mul_le_mul_left h4 (by positivity)

/-- Anti-concentration for plain sums of `m` uniform `{0, ..., M}` variables (`M ≥ 15`, `m ≥ 1`). -/
lemma card_sum_eq_le (M m : ℕ) (hM : 15 ≤ M) (hm : 1 ≤ m) (t : ℤ) :
    (((Finset.univ : Finset (Fin m → Fin (M + 1))).filter
      fun b => ∑ i : Fin m, ((b i : ℕ) : ℤ) = t).card : ℝ) ≤
      (3 / Real.sqrt (m : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ m := by
  classical
  set H := (M + 1) / 2
  set T := (Finset.univ : Finset (Fin m → Fin (M + 1))).filter
    fun b => ∑ i : Fin m, ((b i : ℕ) : ℤ) = t
  set Good := T.filter fun b => m ≤ 2 * (activeSet b).card
  set Bad := T.filter fun b => ¬ (m ≤ 2 * (activeSet b).card)
  have hsplit : T.card = Good.card + Bad.card :=
    (Finset.card_filter_add_card_filter_not (s := T)
      (p := fun b => m ≤ 2 * (activeSet b).card)).symm
  let q : (Fin m → Fin (M + 1)) → (Fin m → ℕ) := fun b i => (b i).val / 2
  set Img := Good.image q
  have hGood_le : (Good.card : ℝ) * Real.sqrt ((m : ℝ) / 2) ≤ ((M + 1 : ℕ) : ℝ) ^ m := by
    have hfiber_le : ∀ f ∈ Img,
        ((Good.filter fun b => q b = f).card : ℝ) * Real.sqrt ((m : ℝ) / 2) ≤
          (((Finset.univ : Finset (Fin m → Fin (M + 1))).filter fun b => q b = f).card : ℝ) := by
      intro f hf
      obtain ⟨b₀, hb₀G, rfl⟩ := Finset.mem_image.mp hf
      set A := activeSet b₀
      have hAm : m ≤ 2 * A.card := (Finset.mem_filter.mp hb₀G).2
      have hactive_eq : ∀ b : Fin m → Fin (M + 1), q b = q b₀ → activeSet b = A := by
        intro b hqb
        ext i
        simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and, A]
        have hi : (b i).val / 2 = (b₀ i).val / 2 := congrFun hqb i
        omega
      -- Upper bound on Good fiber: inject into powersetCard r of A
      set s₀ : ℤ := ∑ i : Fin m, (2 * ((b₀ i).val / 2) : ℤ)
      set r : ℕ := (t - s₀).toNat
      have hS_le : (Good.filter fun b => q b = q b₀).card ≤ A.card.choose r := by
        let bits : (Fin m → Fin (M + 1)) → Finset (Fin m) :=
          fun b => A.filter fun i => (b i).val % 2 = 1
        have hmaps : ∀ b ∈ Good.filter fun b => q b = q b₀, bits b ∈ A.powersetCard r := by
          intro b hb
          have hbG : b ∈ Good := (Finset.mem_filter.mp hb).1
          have hqb : q b = q b₀ := (Finset.mem_filter.mp hb).2
          have hbT : ∑ i : Fin m, ((b i : ℕ) : ℤ) = t :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hbG).1).2
          have hAeq : activeSet b = A := hactive_eq b hqb
          have hsum_eq : ∑ i : Fin m, ((b i : ℕ) : ℤ) = s₀ + ((bits b).card : ℤ) := by
            have hterm : ∀ i : Fin m, ((b i : ℕ) : ℤ) =
                (2 * ((b₀ i).val / 2) : ℤ) + (if i ∈ bits b then (1 : ℤ) else 0) := by
              intro i
              have hqi : (b i).val / 2 = (b₀ i).val / 2 := congrFun hqb i
              have hdm : (b i).val = 2 * ((b i).val / 2) + (b i).val % 2 :=
                (Nat.div_add_mod (b i).val 2).symm
              by_cases hi : i ∈ A
              · by_cases hmod : (b i).val % 2 = 1
                · have hmem : i ∈ bits b := Finset.mem_filter.mpr ⟨hi, hmod⟩
                  simp only [hmem, ↓reduceIte]
                  omega
                · have hmod0 : (b i).val % 2 = 0 := by omega
                  have hmem : i ∉ bits b := fun h => hmod (Finset.mem_filter.mp h).2
                  simp only [hmem, ↓reduceIte]
                  omega
              · have hmem : i ∉ bits b := fun h => hi (Finset.mem_filter.mp h).1
                have hi' : i ∉ activeSet b := by rwa [hAeq]
                simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi'
                have hlt : (b i).val < M + 1 := (b i).isLt
                have hmod0 : (b i).val % 2 = 0 := by omega
                simp only [hmem, ↓reduceIte]
                omega
            calc ∑ i : Fin m, ((b i : ℕ) : ℤ)
                = ∑ i : Fin m, ((2 * ((b₀ i).val / 2) : ℤ) +
                    (if i ∈ bits b then (1 : ℤ) else 0)) :=
                  Finset.sum_congr rfl (fun i _ => hterm i)
              _ = s₀ + ∑ i : Fin m, (if i ∈ bits b then (1 : ℤ) else 0) := by
                  rw [Finset.sum_add_distrib]
              _ = s₀ + ((bits b).card : ℤ) := by
                  congr 1
                  simp
          have hcard : (bits b).card = r := by
            have : ((bits b).card : ℤ) = t - s₀ := by linarith
            omega
          exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ A, hcard⟩
        have hinj : Set.InjOn bits (Good.filter fun b => q b = q b₀) := by
          intro b₁ hb₁ b₂ hb₂ heq
          have hq1 : q b₁ = q b₀ := (Finset.mem_filter.mp hb₁).2
          have hq2 : q b₂ = q b₀ := (Finset.mem_filter.mp hb₂).2
          have hA1 : activeSet b₁ = A := hactive_eq b₁ hq1
          have hA2 : activeSet b₂ = A := hactive_eq b₂ hq2
          funext i
          have hdiv : (b₁ i).val / 2 = (b₂ i).val / 2 := by
            change q b₁ i = q b₂ i
            rw [hq1, hq2]
          by_cases hi : i ∈ A
          · have hiff : (b₁ i).val % 2 = 1 ↔ (b₂ i).val % 2 = 1 := by
              have h1 : i ∈ bits b₁ ↔ (b₁ i).val % 2 = 1 := by simp [bits, hi]
              have h2 : i ∈ bits b₂ ↔ (b₂ i).val % 2 = 1 := by simp [bits, hi]
              rw [← h1, ← h2, heq]
            have hmod : (b₁ i).val % 2 = (b₂ i).val % 2 := by omega
            exact Fin.ext (by omega)
          · have hi1 : i ∉ activeSet b₁ := by rwa [hA1]
            have hi2 : i ∉ activeSet b₂ := by rwa [hA2]
            simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi1 hi2
            have hlt1 : (b₁ i).val < M + 1 := (b₁ i).isLt
            have hlt2 : (b₂ i).val < M + 1 := (b₂ i).isLt
            exact Fin.ext (by omega)
        calc (Good.filter fun b => q b = q b₀).card
            ≤ (A.powersetCard r).card := Finset.card_le_card_of_injOn bits hmaps hinj
          _ = A.card.choose r := Finset.card_powersetCard r A
      -- Lower bound on full fiber: inject A.powerset into full fiber
      have hF_ge : 2 ^ A.card ≤
          ((Finset.univ : Finset (Fin m → Fin (M + 1))).filter fun b => q b = q b₀).card := by
        let φ : Finset (Fin m) → (Fin m → Fin (M + 1)) := fun S i =>
          if hi : i ∈ A then
            ⟨2 * ((b₀ i).val / 2) + (if i ∈ S then 1 else 0), by
              have hlt : (b₀ i).val < 2 * ((M + 1) / 2) := (Finset.mem_filter.mp hi).2
              split_ifs <;> omega⟩
          else b₀ i
        have hmaps : ∀ S ∈ A.powerset,
            φ S ∈ (Finset.univ : Finset (Fin m → Fin (M + 1))).filter fun b => q b = q b₀ := by
          intro S _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          funext i
          simp only [q, φ]
          by_cases hi : i ∈ A
          · simp only [hi, ↓reduceDIte]
            split_ifs <;> omega
          · simp [hi]
        have hinj : Set.InjOn φ A.powerset := by
          intro S₁ hS₁ S₂ hS₂ heq
          have hsub1 : S₁ ⊆ A := Finset.mem_powerset.mp hS₁
          have hsub2 : S₂ ⊆ A := Finset.mem_powerset.mp hS₂
          ext i
          by_cases hi : i ∈ A
          · have hi_eq := congrArg Fin.val (congrFun heq i)
            simp only [φ, hi, ↓reduceDIte] at hi_eq
            by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂
            · exact ⟨fun _ => h2, fun _ => h1⟩
            · simp only [h1, h2, ↓reduceIte] at hi_eq; omega
            · simp only [h1, h2, ↓reduceIte] at hi_eq; omega
            · exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
          · exact ⟨fun h => (hi (hsub1 h)).elim, fun h => (hi (hsub2 h)).elim⟩
        calc 2 ^ A.card = A.powerset.card := (Finset.card_powerset A).symm
          _ ≤ ((Finset.univ : Finset (Fin m → Fin (M + 1))).filter fun b => q b = q b₀).card :=
            Finset.card_le_card_of_injOn φ hmaps hinj
      have hsqrt_le : Real.sqrt ((m : ℝ) / 2) ≤ Real.sqrt ((A.card : ℝ) + 1) := by
        apply Real.sqrt_le_sqrt
        have hAmR : (m : ℝ) ≤ 2 * (A.card : ℝ) := by exact_mod_cast hAm
        linarith
      calc ((Good.filter fun b => q b = q b₀).card : ℝ) * Real.sqrt ((m : ℝ) / 2)
          ≤ (A.card.choose r : ℝ) * Real.sqrt ((A.card : ℝ) + 1) :=
            mul_le_mul (by exact_mod_cast hS_le) hsqrt_le (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
        _ ≤ (2 : ℝ) ^ A.card := choose_mul_sqrt_le A.card r
        _ ≤ (((Finset.univ : Finset (Fin m → Fin (M + 1))).filter
              fun b => q b = q b₀).card : ℝ) := by exact_mod_cast hF_ge
    have hsum_F : ∑ f ∈ Img,
        ((Finset.univ : Finset (Fin m → Fin (M + 1))).filter fun b => q b = f).card ≤
        (M + 1) ^ m := by
      have hdisj : Set.PairwiseDisjoint (Img : Set (Fin m → ℕ))
          (fun f => (Finset.univ : Finset (Fin m → Fin (M + 1))).filter fun b => q b = f) := by
        intro f₁ _ f₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro b hb1 hb2
        exact hne ((Finset.mem_filter.mp hb1).2.symm.trans (Finset.mem_filter.mp hb2).2)
      rw [← Finset.card_biUnion hdisj]
      calc (Img.biUnion fun f =>
              (Finset.univ : Finset (Fin m → Fin (M + 1))).filter fun b => q b = f).card
          ≤ (Finset.univ : Finset (Fin m → Fin (M + 1))).card := Finset.card_le_univ _
        _ = (M + 1) ^ m := by simp
    calc (Good.card : ℝ) * Real.sqrt ((m : ℝ) / 2)
        = (∑ f ∈ Img, ((Good.filter fun b => q b = f).card : ℝ)) * Real.sqrt ((m : ℝ) / 2) := by
          have hfib : Good.card = ∑ f ∈ Img, (Good.filter fun b => q b = f).card :=
            Finset.card_eq_sum_card_fiberwise (fun b hb => Finset.mem_image_of_mem q hb)
          rw [hfib, Nat.cast_sum]
      _ = ∑ f ∈ Img, ((Good.filter fun b => q b = f).card : ℝ) * Real.sqrt ((m : ℝ) / 2) := by
          rw [Finset.sum_mul]
      _ ≤ ∑ f ∈ Img,
            (((Finset.univ : Finset (Fin m → Fin (M + 1))).filter fun b => q b = f).card : ℝ) :=
          Finset.sum_le_sum hfiber_le
      _ ≤ ((M + 1 : ℕ) : ℝ) ^ m := by exact_mod_cast hsum_F
  have hBad_le : (Bad.card : ℝ) * Real.sqrt ((m : ℝ) / 2) ≤ ((M + 1 : ℕ) : ℝ) ^ m := by
    have hBad_sub : Bad.card ≤ ((Finset.univ : Finset (Fin m → Fin (M + 1))).filter
        fun b => ¬ (m ≤ 2 * (activeSet b).card)).card := by
      apply Finset.card_le_card
      intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
    have hBadN : 2 ^ m * Bad.card ≤ (M + 1) ^ m :=
      (Nat.mul_le_mul_left (2 ^ m) hBad_sub).trans (card_few_active_le M m hM)
    have hsqrt_pow : Real.sqrt ((m : ℝ) / 2) ≤ (2 : ℝ) ^ m := by
      have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ m := by
        exact_mod_cast Nat.lt_two_pow_self.le
      have hsq : (m : ℝ) / 2 ≤ ((2 : ℝ) ^ m) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        nlinarith
      calc Real.sqrt ((m : ℝ) / 2) ≤ Real.sqrt (((2 : ℝ) ^ m) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (2 : ℝ) ^ m := Real.sqrt_sq (by positivity)
    calc (Bad.card : ℝ) * Real.sqrt ((m : ℝ) / 2)
        ≤ (Bad.card : ℝ) * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hsqrt_pow (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ m * (Bad.card : ℝ) := by ring
      _ ≤ ((M + 1 : ℕ) : ℝ) ^ m := by exact_mod_cast hBadN
  have hT : (T.card : ℝ) * Real.sqrt ((m : ℝ) / 2) ≤ 2 * ((M + 1 : ℕ) : ℝ) ^ m := by
    have hsplitR : (T.card : ℝ) = (Good.card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast hsplit
    rw [hsplitR, add_mul]
    linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  have h2sqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
    have hsq : (2 * Real.sqrt 2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [sq_nonneg (2 * Real.sqrt 2 - 3), Real.sqrt_nonneg 2]
  have hdiv : (T.card : ℝ) ≤ (2 / Real.sqrt ((m : ℝ) / 2)) * ((M + 1 : ℕ) : ℝ) ^ m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos]
    exact hT
  have hratio : 2 / Real.sqrt ((m : ℝ) / 2) ≤ 3 / Real.sqrt (m : ℝ) := by
    rw [Real.sqrt_div (by positivity), div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right h2sqrt2 (Real.sqrt_nonneg _)
  exact hdiv.trans (mul_le_mul_of_nonneg_right hratio (by positivity))

/-- Anti-concentration bound for the root `r = -1`. -/
lemma card_root_neg_one_bound {M n : ℕ} (hM : 34 ≤ M) (hn : 3 ≤ n) :
    (((Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
        (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0).filter fun a =>
        (Green93.monicPoly fun j => (a j : ℕ)).eval (-1) = 0).card : ℝ) ≤
      (4 / Real.sqrt (n : ℝ)) *
        ((Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
          (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0).card : ℝ) := by
  classical
  set E := (Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
    (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0
  set S := E.filter fun a => (Green93.monicPoly fun j => (a j : ℕ)).eval (-1) = 0
  have hn1 : 1 ≤ n := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  -- Fiber over a 0 ∈ Finset.univ.erase 0
  have hmap : ∀ a ∈ S, a 0 ∈ (Finset.univ : Finset (Fin (M + 1))).erase 0 := by
    intro a ha
    have ha0 : (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    rw [monicPoly_coeff_zero hn1] at ha0
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h0
    apply ha0
    change ((a 0 : ℕ) : ℤ) = 0
    simp [h0]
  have hfiber : ∀ c ∈ (Finset.univ : Finset (Fin (M + 1))).erase 0,
      ((S.filter fun a => a 0 = c).card : ℝ) ≤
        (3 / Real.sqrt (m : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ m := by
    intro c _
    -- Flip odd-indexed coordinates of tail so alternating sum becomes plain sum
    let flip : (Fin (m + 1) → Fin (M + 1)) → (Fin m → Fin (M + 1)) := fun a i =>
      if (i.val + 1) % 2 = 0 then a i.succ else ⟨M - (a i.succ).val, by omega⟩
    let oddCount : ℤ := ∑ i : Fin m, if (i.val + 1) % 2 = 0 then (0 : ℤ) else (M : ℤ)
    let t : ℤ := oddCount - (-1 : ℤ) ^ (m + 1) - (c.val : ℤ)
    have hmaps : ∀ a ∈ S.filter fun a => a 0 = c,
        flip a ∈ (Finset.univ : Finset (Fin m → Fin (M + 1))).filter
          fun b => ∑ i : Fin m, ((b i : ℕ) : ℤ) = t := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have haS : a ∈ S := (Finset.mem_filter.mp ha).1
      have ha0 : a 0 = c := (Finset.mem_filter.mp ha).2
      have heval : (Green93.monicPoly fun j => (a j : ℕ)).eval (-1) = 0 :=
        (Finset.mem_filter.mp haS).2
      rw [monicPoly_eval, Fin.sum_univ_succ] at heval
      simp only [Fin.val_zero, pow_zero, mul_one, ha0] at heval
      have hterm : ∀ i : Fin m,
          ((flip a i : ℕ) : ℤ) =
            (if (i.val + 1) % 2 = 0 then (0 : ℤ) else (M : ℤ)) +
              ((a i.succ : ℕ) : ℤ) * (-1 : ℤ) ^ (i.succ : ℕ) := by
        intro i
        simp only [flip, Fin.val_succ]
        by_cases hev : (i.val + 1) % 2 = 0
        · have hpow : (-1 : ℤ) ^ (i.val + 1) = 1 := by
            obtain ⟨q, hq⟩ : ∃ q, i.val + 1 = 2 * q := ⟨(i.val + 1) / 2, by omega⟩
            rw [hq, pow_mul]; norm_num
          simp [hev, hpow]
        · have hpow : (-1 : ℤ) ^ (i.val + 1) = -1 := by
            obtain ⟨q, hq⟩ : ∃ q, i.val + 1 = 2 * q + 1 := ⟨(i.val + 1) / 2, by omega⟩
            rw [hq, pow_succ, pow_mul]; norm_num
          have hle : (a i.succ).val ≤ M := Nat.le_of_lt_succ (a i.succ).isLt
          simp only [hev, ↓reduceIte, hpow, mul_neg_one]
          omega
      calc ∑ i : Fin m, ((flip a i : ℕ) : ℤ)
          = ∑ i : Fin m, ((if (i.val + 1) % 2 = 0 then (0 : ℤ) else (M : ℤ)) +
              ((a i.succ : ℕ) : ℤ) * (-1 : ℤ) ^ (i.succ : ℕ)) :=
            Finset.sum_congr rfl (fun i _ => hterm i)
        _ = oddCount + ∑ i : Fin m, ((a i.succ : ℕ) : ℤ) * (-1 : ℤ) ^ (i.succ : ℕ) := by
            rw [Finset.sum_add_distrib]
        _ = t := by linarith
    have hinj : Set.InjOn flip (S.filter fun a => a 0 = c) := by
      intro a₁ ha₁ a₂ ha₂ heq
      have h01 : a₁ 0 = c := (Finset.mem_filter.mp ha₁).2
      have h02 : a₂ 0 = c := (Finset.mem_filter.mp ha₂).2
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [h01, h02]
      · have hi := congrArg Fin.val (congrFun heq i)
        simp only [flip] at hi
        split_ifs at hi
        · exact Fin.ext hi
        · simp only at hi
          have h1 : (a₁ i.succ).val ≤ M := Nat.le_of_lt_succ (a₁ i.succ).isLt
          have h2 : (a₂ i.succ).val ≤ M := Nat.le_of_lt_succ (a₂ i.succ).isLt
          exact Fin.ext (by omega)
    have hcard : (S.filter fun a => a 0 = c).card ≤
        ((Finset.univ : Finset (Fin m → Fin (M + 1))).filter
          fun b => ∑ i : Fin m, ((b i : ℕ) : ℤ) = t).card :=
      Finset.card_le_card_of_injOn flip hmaps hinj
    exact (Nat.cast_le.mpr hcard).trans (card_sum_eq_le M m (by omega) hm1 t)
  have hS : (S.card : ℝ) ≤ (M : ℝ) * ((3 / Real.sqrt (m : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ m) := by
    have hfib : S.card = ∑ c ∈ (Finset.univ : Finset (Fin (M + 1))).erase 0,
        (S.filter fun a => a 0 = c).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    calc (S.card : ℝ)
        = ∑ c ∈ (Finset.univ : Finset (Fin (M + 1))).erase 0,
            ((S.filter fun a => a 0 = c).card : ℝ) := by rw [hfib, Nat.cast_sum]
      _ ≤ ∑ _c ∈ (Finset.univ : Finset (Fin (M + 1))).erase 0,
            ((3 / Real.sqrt (m : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ m) :=
          Finset.sum_le_sum hfiber
      _ = (((Finset.univ : Finset (Fin (M + 1))).erase 0).card : ℝ) *
            ((3 / Real.sqrt (m : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ m) := by simp
      _ = (M : ℝ) * ((3 / Real.sqrt (m : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ m) := by
          simp [Finset.card_erase_of_mem]
  have hEcard : (E.card : ℝ) = (M : ℝ) * ((M + 1 : ℕ) : ℝ) ^ m := by
    have := card_eligible M (m + 1) hn1
    change E.card = M * (M + 1) ^ m at this
    exact_mod_cast this
  have hratio : 3 / Real.sqrt (m : ℝ) ≤ 4 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
    have hsq : (3 * Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 ≤ (4 * Real.sqrt (m : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast
      nlinarith
    nlinarith [sq_nonneg (3 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 4 * Real.sqrt (m : ℝ)),
      Real.sqrt_nonneg ((m + 1 : ℕ) : ℝ), Real.sqrt_nonneg (m : ℝ)]
  calc (S.card : ℝ)
      ≤ (M : ℝ) * ((3 / Real.sqrt (m : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ m) := hS
    _ = (3 / Real.sqrt (m : ℝ)) * (E.card : ℝ) := by rw [hEcard]; ring
    _ ≤ (4 / Real.sqrt ((m + 1 : ℕ) : ℝ)) * (E.card : ℝ) :=
        mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)

open scoped Classical in
/-- Combined bound for all eligible polynomials having a monic degree-1 divisor. -/
lemma card_deg_one_divisor_bound {M n : ℕ} (hM : 34 ≤ M) (hn : 288 ≤ n)
    (hlog : (Real.log (M : ℝ)) ^ 3 ≤ n) :
    (((Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
        (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0).filter fun a : Fin n → Fin (M + 1) =>
        ∃ g : ℤ[X], g.Monic ∧ g ∣ Green93.monicPoly (fun j => (a j : ℕ)) ∧
          g.natDegree = 1).card : ℝ) ≤
      (5 / Real.sqrt (n : ℝ)) *
        ((Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
          (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0).card : ℝ) := by
  classical
  set E := (Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
    (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0
  set D1 := E.filter fun a =>
    ∃ g : ℤ[X], g.Monic ∧ g ∣ Green93.monicPoly (fun j => (a j : ℕ)) ∧ g.natDegree = 1
  set Rneg1 := E.filter fun a => (Green93.monicPoly fun j => (a j : ℕ)).eval (-1) = 0
  set Rneg2 := E.filter fun a =>
    ∃ r : ℤ, r ≤ -2 ∧ (Green93.monicPoly fun j => (a j : ℕ)).eval r = 0
  have hn1 : 1 ≤ n := by omega
  have hsub : D1 ⊆ Rneg1 ∪ Rneg2 := by
    intro a ha
    obtain ⟨haE, g, hgM, hdvd, hdeg⟩ := Finset.mem_filter.mp ha
    obtain ⟨r, hr⟩ := exists_int_root_of_monic_deg_one hgM hdeg hdvd
    have ha0 : (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 := (Finset.mem_filter.mp haE).2
    have ha0' : (a ⟨0, hn1⟩ : ℕ) ≠ 0 := by
      rw [monicPoly_coeff_zero hn1] at ha0
      exact fun h => ha0 (by exact_mod_cast h)
    by_cases hnonneg : 0 ≤ r
    · exact absurd hr (monicPoly_eval_pos_of_nonneg hn1 (fun j => (a j : ℕ)) ha0' hnonneg).ne'
    · by_cases hm1 : r = -1
      · subst hm1
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haE, hr⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haE, r, by omega, hr⟩)
  have hcard : (D1.card : ℝ) ≤ (Rneg1.card : ℝ) + (Rneg2.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le Rneg1 Rneg2)
  have h1 := card_root_neg_one_bound (M := M) (n := n) hM (by omega)
  have h2 := card_roots_le_neg_two_bound (M := M) (n := n) hM hn hlog
  have hinv_le : 1 / (n : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ n)] using this
    exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) hsq
  have hE0 : (0 : ℝ) ≤ (E.card : ℝ) := Nat.cast_nonneg _
  have h1' : (Rneg1.card : ℝ) ≤ (4 / Real.sqrt (n : ℝ)) * (E.card : ℝ) := by
    convert h1 using 3
  have h2_aligned : (Rneg2.card : ℝ) ≤ (1 / (n : ℝ)) * (E.card : ℝ) := by
    convert h2 using 3
  have h2' : (Rneg2.card : ℝ) ≤ (1 / Real.sqrt (n : ℝ)) * (E.card : ℝ) :=
    h2_aligned.trans (mul_le_mul_of_nonneg_right hinv_le hE0)
  have hsum5 : (4 / Real.sqrt (n : ℝ)) * (E.card : ℝ) + (1 / Real.sqrt (n : ℝ)) * (E.card : ℝ) =
      (5 / Real.sqrt (n : ℝ)) * (E.card : ℝ) := by ring
  linarith

/-- For any fixed monic `g` of degree `d ≤ n`, at most `(M + 1)^(n - d)` vectors satisfy `g ∣ monicPoly a`. -/
lemma card_dvd_fixed_monic_le {M n : ℕ} {g : ℤ[X]} (hg : g.Monic) (hd : g.natDegree ≤ n) :
    ((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
      g ∣ Green93.monicPoly (fun j => (a j : ℕ))).card ≤ (M + 1) ^ (n - g.natDegree) := by
  classical
  let top : (Fin n → Fin (M + 1)) → (Fin (n - g.natDegree) → Fin (M + 1)) :=
    fun a i => a ⟨i.val + g.natDegree, by omega⟩
  have hinj : Set.InjOn top ((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
      g ∣ Green93.monicPoly (fun j => (a j : ℕ))) := by
    intro a₁ ha₁ a₂ ha₂ heq
    have hd1 : g ∣ Green93.monicPoly (fun j => (a₁ j : ℕ)) := (Finset.mem_filter.mp ha₁).2
    have hd2 : g ∣ Green93.monicPoly (fun j => (a₂ j : ℕ)) := (Finset.mem_filter.mp ha₂).2
    have hdiff_dvd : g ∣ Green93.monicPoly (fun j => (a₁ j : ℕ)) -
        Green93.monicPoly (fun j => (a₂ j : ℕ)) := dvd_sub hd1 hd2
    have hcoeff_zero : ∀ k, g.natDegree ≤ k →
        (Green93.monicPoly (fun j => (a₁ j : ℕ)) -
          Green93.monicPoly (fun j => (a₂ j : ℕ))).coeff k = 0 := by
      intro k hk
      rw [coeff_sub]
      by_cases hkn : k < n
      · rw [show k = (⟨k, hkn⟩ : Fin n).val from rfl, monicPoly_coeff_lt, monicPoly_coeff_lt]
        have htop : a₁ ⟨k, hkn⟩ = a₂ ⟨k, hkn⟩ := by
          have := congrFun heq ⟨k - g.natDegree, by omega⟩
          simpa [top, Nat.sub_add_cancel hk] using this
        rw [htop, sub_self]
      · by_cases heqn : k = n
        · subst heqn
          have hm1 := monicPoly_monic (fun j => (a₁ j : ℕ))
          have hd1' := monicPoly_natDegree (fun j => (a₁ j : ℕ))
          have hm2 := monicPoly_monic (fun j => (a₂ j : ℕ))
          have hd2' := monicPoly_natDegree (fun j => (a₂ j : ℕ))
          rw [← hd1', hm1.leadingCoeff, hd1', ← hd2', hm2.leadingCoeff, sub_self]
        · have hgt : n < k := by omega
          rw [coeff_eq_zero_of_natDegree_lt (by rw [monicPoly_natDegree]; exact hgt),
            coeff_eq_zero_of_natDegree_lt (by rw [monicPoly_natDegree]; exact hgt), sub_self]
    have hdiff_zero : Green93.monicPoly (fun j => (a₁ j : ℕ)) -
        Green93.monicPoly (fun j => (a₂ j : ℕ)) = 0 := by
      by_contra hne
      obtain ⟨q, hq⟩ := hdiff_dvd
      have hqne : q ≠ 0 := by
        intro hq0
        rw [hq0, mul_zero] at hq
        exact hne hq
      have hdeg_ge : g.natDegree ≤ (Green93.monicPoly (fun j => (a₁ j : ℕ)) -
          Green93.monicPoly (fun j => (a₂ j : ℕ))).natDegree := by
        rw [hq, hg.natDegree_mul' hqne]
        omega
      have hlc0 := hcoeff_zero _ hdeg_ge
      exact leadingCoeff_ne_zero.mpr hne hlc0
    funext j
    have hj := congrArg (fun p : ℤ[X] => p.coeff j.val) (sub_eq_zero.mp hdiff_zero)
    rw [monicPoly_coeff_lt, monicPoly_coeff_lt] at hj
    have hjN : (a₁ j : ℕ) = (a₂ j : ℕ) := by exact_mod_cast hj
    exact Fin.ext hjN
  calc ((Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
          g ∣ Green93.monicPoly (fun j => (a j : ℕ))).card
      ≤ (Finset.univ : Finset (Fin (n - g.natDegree) → Fin (M + 1))).card :=
        Finset.card_le_card_of_injOn top (fun _ _ => Finset.mem_univ _) hinj
    _ = (M + 1) ^ (n - g.natDegree) := by simp

/-- For `k ≥ 3` and `2 * k ≤ n`, the fraction of eligible polynomials divisible by `cyclotomic k ℤ`
is at most `18 * k / n`. -/
lemma card_cyclotomic_dvd_le {M n k : ℕ} (hM : 15 ≤ M) (hk : 3 ≤ k) (hkn : 2 * k ≤ n) :
    (((Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
        (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0).filter fun a : Fin n → Fin (M + 1) =>
        Polynomial.cyclotomic k ℤ ∣ Green93.monicPoly (fun j => (a j : ℕ))).card : ℝ) ≤
      (18 * (k : ℝ) / (n : ℝ)) *
        ((Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
          (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0).card : ℝ) := by
  classical
  have hn1 : 1 ≤ n := by omega
  set E := (Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
    (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0
  set Ck := E.filter fun a => Polynomial.cyclotomic k ℤ ∣ Green93.monicPoly (fun j => (a j : ℕ))
  set B0 : Finset (Fin n) := Finset.univ.filter fun j => j.val ≠ 0 ∧ j.val % k = 0
  set B1 : Finset (Fin n) := Finset.univ.filter fun j => j.val % k = 1
  set Rest : Finset (Fin n) := (B0 ∪ B1)ᶜ
  have hdisj : Disjoint B0 B1 := by
    rw [Finset.disjoint_left]
    intro j hj0 hj1
    have h0 := (Finset.mem_filter.mp hj0).2.2
    have h1 := (Finset.mem_filter.mp hj1).2
    omega
  have h0Rest : (⟨0, hn1⟩ : Fin n) ∈ Rest := by
    simp only [Rest, B0, B1, Finset.mem_compl, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    omega
  have hcard_sum : B0.card + B1.card + Rest.card = n := by
    have h1 : (B0 ∪ B1).card + Rest.card = n := by
      simpa [Rest] using Finset.card_add_card_compl (B0 ∪ B1)
    rw [Finset.card_union_of_disjoint hdisj] at h1
    exact h1
  have hB0_ge : (n - 1) / k ≤ B0.card := by
    let f : Fin ((n - 1) / k) → Fin n := fun q =>
      ⟨(q.val + 1) * k, by
        have hq : q.val + 1 ≤ (n - 1) / k := q.isLt
        have hmul : (q.val + 1) * k ≤ ((n - 1) / k) * k := Nat.mul_le_mul_right k hq
        have hle : ((n - 1) / k) * k ≤ n - 1 := Nat.div_mul_le_self (n - 1) k
        omega⟩
    have hmaps : ∀ q ∈ (Finset.univ : Finset (Fin ((n - 1) / k))), f q ∈ B0 := by
      intro q _
      simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and, f]
      exact ⟨by positivity, Nat.mul_mod_left _ _⟩
    have hinj : Set.InjOn f (Finset.univ : Finset (Fin ((n - 1) / k))) := by
      intro q₁ _ q₂ _ heq
      have hval : (q₁.val + 1) * k = (q₂.val + 1) * k := congrArg Fin.val heq
      have hq : q₁.val + 1 = q₂.val + 1 := Nat.eq_of_mul_eq_mul_right (by omega) hval
      exact Fin.ext (by omega)
    simpa using Finset.card_le_card_of_injOn f hmaps hinj
  have hB1_ge : (n - 1) / k ≤ B1.card := by
    let f : Fin ((n - 1) / k) → Fin n := fun q =>
      ⟨q.val * k + 1, by
        have hq : q.val + 1 ≤ (n - 1) / k := q.isLt
        have hmul : (q.val + 1) * k ≤ ((n - 1) / k) * k := Nat.mul_le_mul_right k hq
        have hle : ((n - 1) / k) * k ≤ n - 1 := Nat.div_mul_le_self (n - 1) k
        have hlt : q.val * k + 1 < (q.val + 1) * k := by
          rw [add_mul, one_mul]; omega
        omega⟩
    have hmaps : ∀ q ∈ (Finset.univ : Finset (Fin ((n - 1) / k))), f q ∈ B1 := by
      intro q _
      simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and, f]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hinj : Set.InjOn f (Finset.univ : Finset (Fin ((n - 1) / k))) := by
      intro q₁ _ q₂ _ heq
      have hval : q₁.val * k + 1 = q₂.val * k + 1 := congrArg Fin.val heq
      have hq : q₁.val = q₂.val := Nat.eq_of_mul_eq_mul_right (by omega) (by omega)
      exact Fin.ext hq
    simpa using Finset.card_le_card_of_injOn f hmaps hinj
  have hdiv_pos : 1 ≤ (n - 1) / k := by
    have : k ≤ n - 1 := by omega
    exact Nat.div_pos this (by omega)
  have hB0_pos : 1 ≤ B0.card := hdiv_pos.trans hB0_ge
  have hB1_pos : 1 ≤ B1.card := hdiv_pos.trans hB1_ge
  have h2k_div : n ≤ 2 * k * ((n - 1) / k) := by
    have hdm := Nat.div_add_mod (n - 1) k
    have hmod : (n - 1) % k < k := Nat.mod_lt (n - 1) (by omega)
    omega
  -- Project onto Rest coordinates
  let proj : (Fin n → Fin (M + 1)) → (↥Rest → Fin (M + 1)) := fun a j => a j.1
  set RestElig := (Finset.univ : Finset (↥Rest → Fin (M + 1))).filter
    fun y => y ⟨⟨0, hn1⟩, h0Rest⟩ ≠ 0
  have hmap : ∀ a ∈ Ck, proj a ∈ RestElig := by
    intro a ha
    have ha0 : (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    rw [monicPoly_coeff_zero hn1] at ha0
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro h0
    apply ha0
    have : (a ⟨0, hn1⟩ : ℕ) = 0 := congrArg Fin.val h0
    exact_mod_cast this
  -- Exact cardinality of RestElig
  have hRestElig_card : RestElig.card = M * (M + 1) ^ (Rest.card - 1) := by
    let idx0 : ↥Rest := ⟨⟨0, hn1⟩, h0Rest⟩
    let s : ↥Rest → Finset (Fin (M + 1)) := fun i =>
      if i = idx0 then Finset.univ.erase (0 : Fin (M + 1)) else Finset.univ
    have hEq : RestElig = Fintype.piFinset s := by
      ext y
      simp only [RestElig, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, s]
      constructor
      · intro h i
        by_cases hi : i = idx0
        · subst hi
          simp [Finset.mem_erase, h]
        · simp [hi]
      · intro h
        have h0 := h idx0
        simp only [↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true] at h0
        exact h0
    rw [hEq, Fintype.card_piFinset]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => (s i).card) (Finset.mem_univ idx0)]
    have h0 : (s idx0).card = M := by simp [s, Finset.card_erase_of_mem]
    have hrest : (∏ i ∈ Finset.univ.erase idx0, (s i).card) = (M + 1) ^ (Rest.card - 1) := by
      have hconst : ∀ i ∈ Finset.univ.erase idx0, (s i).card = M + 1 := by
        intro i hi
        have hne : i ≠ idx0 := (Finset.mem_erase.mp hi).1
        simp [s, hne]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      simp
    rw [h0, hrest]
  -- Fiber bound: on each fiber y, both block sums over B0 and B1 are uniquely determined
  have htot : 2 ≤ (Polynomial.cyclotomic k ℤ).natDegree := by
    rw [Polynomial.natDegree_cyclotomic]
    have hev := Nat.even_totient (by omega : 2 < k)
    have hpos := Nat.totient_pos.mpr (by omega : 0 < k)
    obtain ⟨t, ht⟩ := hev
    omega
  have hfiber : ∀ y ∈ RestElig,
      ((Ck.filter fun a => proj a = y).card : ℝ) ≤
        (9 / (Real.sqrt (B0.card : ℝ) * Real.sqrt (B1.card : ℝ))) *
          ((M + 1 : ℕ) : ℝ) ^ (B0.card + B1.card) := by
    intro y _
    set F := Ck.filter fun a => proj a = y
    by_cases hne : F.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      have ha₀_dvd : Polynomial.cyclotomic k ℤ ∣ Green93.monicPoly (fun j => (a₀ j : ℕ)) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp ha₀).1).2
      have ha₀_proj : proj a₀ = y := (Finset.mem_filter.mp ha₀).2
      set t0 : ℤ := ∑ j ∈ B0, ((a₀ j : ℕ) : ℤ)
      set t1 : ℤ := ∑ j ∈ B1, ((a₀ j : ℕ) : ℤ)
      have hsums_fixed : ∀ a ∈ F,
          (∑ j ∈ B0, ((a j : ℕ) : ℤ) = t0) ∧ (∑ j ∈ B1, ((a j : ℕ) : ℤ) = t1) := by
        intro a ha
        have ha_dvd : Polynomial.cyclotomic k ℤ ∣ Green93.monicPoly (fun j => (a j : ℕ)) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        have ha_proj : proj a = y := (Finset.mem_filter.mp ha).2
        have hdiff_dvd : Polynomial.cyclotomic k ℤ ∣
            Green93.monicPoly (fun j => (a j : ℕ)) - Green93.monicPoly (fun j => (a₀ j : ℕ)) :=
          dvd_sub ha_dvd ha₀_dvd
        have hdiff_eq : Green93.monicPoly (fun j => (a j : ℕ)) -
            Green93.monicPoly (fun j => (a₀ j : ℕ)) =
            (∑ j ∈ B0, C (((a j : ℕ) : ℤ) - ((a₀ j : ℕ) : ℤ)) * X ^ (j : ℕ)) +
              (∑ j ∈ B1, C (((a j : ℕ) : ℤ) - ((a₀ j : ℕ) : ℤ)) * X ^ (j : ℕ)) := by
          unfold Green93.monicPoly
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          have hsub_term : ∀ j : Fin n,
              C ((a j : ℕ) : ℤ) * X ^ (j : ℕ) - C ((a₀ j : ℕ) : ℤ) * X ^ (j : ℕ) =
                C (((a j : ℕ) : ℤ) - ((a₀ j : ℕ) : ℤ)) * X ^ (j : ℕ) := by
            intro j; rw [map_sub, sub_mul]
          rw [Finset.sum_congr rfl (fun j _ => hsub_term j)]
          rw [← Finset.sum_union_compl_eq_sum (B0 ∪ B1)]
          have hrest_zero : ∑ j ∈ (B0 ∪ B1)ᶜ,
              C (((a j : ℕ) : ℤ) - ((a₀ j : ℕ) : ℤ)) * X ^ (j : ℕ) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            have hjeq : a j = a₀ j := by
              have h1 := congrFun ha_proj ⟨j, hj⟩
              have h2 := congrFun ha₀_proj ⟨j, hj⟩
              exact h1.trans h2.symm
            simp [hjeq]
          rw [hrest_zero, add_zero, Finset.sum_union hdisj]
        set d0 : ℤ := (∑ j ∈ B0, ((a j : ℕ) : ℤ)) - t0
        set d1 : ℤ := (∑ j ∈ B1, ((a j : ℕ) : ℤ)) - t1
        have hcong0 : (X ^ k - 1 : ℤ[X]) ∣
            (∑ j ∈ B0, C (((a j : ℕ) : ℤ) - ((a₀ j : ℕ) : ℤ)) * X ^ (j : ℕ)) - C d0 := by
          have hd0_eq : C d0 = ∑ j ∈ B0, C (((a j : ℕ) : ℤ) - ((a₀ j : ℕ) : ℤ)) := by
            simp only [d0, t0, ← Finset.sum_sub_distrib, map_sum]
          rw [hd0_eq, ← Finset.sum_sub_distrib]
          apply Finset.dvd_sum
          intro j hj
          have hmod0 : j.val % k = 0 := (Finset.mem_filter.mp hj).2.2
          have hjk : j.val = k * (j.val / k) := by omega
          have hfac : C (((a j : ℕ) : ℤ) - ((a₀ j : ℕ) : ℤ)) * X ^ (j : ℕ) -
              C (((a j : ℕ) : ℤ) - ((a₀ j : ℕ) : ℤ)) =
              C (((a j : ℕ) : ℤ) - ((a₀ j : ℕ) : ℤ)) * ((X ^ k) ^ (j.val / k) - 1 ^ (j.val / k)) := by
            rw [one_pow, ← pow_mul, ← hjk]; ring
          rw [hfac]
          exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (X ^ k : ℤ[X]) 1 (j.val / k)) _
        have hcong1 : (X ^ k - 1 : ℤ[X]) ∣
            (∑ j ∈ B1, C (((a j : ℕ) : ℤ) - ((a₀ j : ℕ) : ℤ)) * X ^ (j : ℕ)) - C d1 * X := by
          have hd1_eq : C d1 * X = ∑ j ∈ B1, C (((a j : ℕ) : ℤ) - ((a₀ j : ℕ) : ℤ)) * X := by
            simp only [d1, t1, ← Finset.sum_sub_distrib, map_sum, Finset.sum_mul]
          rw [hd1_eq, ← Finset.sum_sub_distrib]
          apply Finset.dvd_sum
          intro j hj
          have hmod1 : j.val % k = 1 := (Finset.mem_filter.mp hj).2
          have hjk : j.val = k * (j.val / k) + 1 := by omega
          have hfac : C (((a j : ℕ) : ℤ) - ((a₀ j : ℕ) : ℤ)) * X ^ (j : ℕ) -
              C (((a j : ℕ) : ℤ) - ((a₀ j : ℕ) : ℤ)) * X =
              (C (((a j : ℕ) : ℤ) - ((a₀ j : ℕ) : ℤ)) * X) *
                ((X ^ k) ^ (j.val / k) - 1 ^ (j.val / k)) := by
            rw [one_pow, ← pow_mul, hjk, pow_succ]; ring
          rw [hfac]
          exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (X ^ k : ℤ[X]) 1 (j.val / k)) _
        have hcong : Polynomial.cyclotomic k ℤ ∣
            (Green93.monicPoly (fun j => (a j : ℕ)) - Green93.monicPoly (fun j => (a₀ j : ℕ))) -
              (C d0 + C d1 * X) := by
          rw [hdiff_eq]
          have hrearr :
              ((∑ j ∈ B0, C (((a j : ℕ) : ℤ) - ((a₀ j : ℕ) : ℤ)) * X ^ (j : ℕ)) +
                (∑ j ∈ B1, C (((a j : ℕ) : ℤ) - ((a₀ j : ℕ) : ℤ)) * X ^ (j : ℕ))) -
                (C d0 + C d1 * X) =
              ((∑ j ∈ B0, C (((a j : ℕ) : ℤ) - ((a₀ j : ℕ) : ℤ)) * X ^ (j : ℕ)) - C d0) +
                ((∑ j ∈ B1, C (((a j : ℕ) : ℤ) - ((a₀ j : ℕ) : ℤ)) * X ^ (j : ℕ)) - C d1 * X) := by
            ring
          rw [hrearr]
          exact (Polynomial.cyclotomic.dvd_X_pow_sub_one k ℤ).trans (dvd_add hcong0 hcong1)
        have hlin_dvd : Polynomial.cyclotomic k ℤ ∣ C d0 + C d1 * X := by
          have := dvd_sub hdiff_dvd hcong
          simpa using this
        have hlin_zero : C d0 + C d1 * X = 0 := by
          by_contra hne_lin
          obtain ⟨q, hq⟩ := hlin_dvd
          have hqne : q ≠ 0 := by
            intro hq0; rw [hq0, mul_zero] at hq; exact hne_lin hq
          have hdeg_ge : (Polynomial.cyclotomic k ℤ).natDegree ≤ (C d0 + C d1 * X).natDegree := by
            rw [hq, (Polynomial.cyclotomic.monic k ℤ).natDegree_mul' hqne]
            omega
          have hdeg_le : (C d0 + C d1 * X).natDegree ≤ 1 := by
            calc (C d0 + C d1 * X).natDegree
                ≤ max (C d0).natDegree (C d1 * X).natDegree := natDegree_add_le _ _
              _ ≤ 1 := max_le (by simp) ((natDegree_mul_le).trans (by simp))
          omega
        have hc0 : d0 = 0 := by
          have := congrArg (fun p : ℤ[X] => p.coeff 0) hlin_zero
          simpa [coeff_X] using this
        have hc1 : d1 = 0 := by
          have := congrArg (fun p : ℤ[X] => p.coeff 1) hlin_zero
          rw [coeff_add, coeff_C, coeff_C_mul, coeff_X_one] at this
          simpa using this
        exact ⟨sub_eq_zero.mp hc0, sub_eq_zero.mp hc1⟩
      -- Inject F into product of two fixed-sum sets
      let e0 : Fin B0.card ≃ ↥B0 := (Fintype.equivFinOfCardEq (Fintype.card_coe B0)).symm
      let e1 : Fin B1.card ≃ ↥B1 := (Fintype.equivFinOfCardEq (Fintype.card_coe B1)).symm
      let S0 := (Finset.univ : Finset (Fin B0.card → Fin (M + 1))).filter
        fun b => ∑ i : Fin B0.card, ((b i : ℕ) : ℤ) = t0
      let S1 := (Finset.univ : Finset (Fin B1.card → Fin (M + 1))).filter
        fun b => ∑ i : Fin B1.card, ((b i : ℕ) : ℤ) = t1
      let pair : (Fin n → Fin (M + 1)) →
          (Fin B0.card → Fin (M + 1)) × (Fin B1.card → Fin (M + 1)) :=
        fun a => (fun i => a (e0 i).1, fun i => a (e1 i).1)
      have hmaps : ∀ a ∈ F, pair a ∈ S0 ×ˢ S1 := by
        intro a ha
        obtain ⟨hs0, hs1⟩ := hsums_fixed a ha
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · rw [Equiv.sum_comp e0 (fun j : ↥B0 => ((a j.1 : ℕ) : ℤ))]
          simpa [Finset.sum_coe_sort] using hs0
        · rw [Equiv.sum_comp e1 (fun j : ↥B1 => ((a j.1 : ℕ) : ℤ))]
          simpa [Finset.sum_coe_sort] using hs1
      have hinj : Set.InjOn pair F := by
        intro a₁ ha₁ a₂ ha₂ heq
        have hp1 : proj a₁ = y := (Finset.mem_filter.mp ha₁).2
        have hp2 : proj a₂ = y := (Finset.mem_filter.mp ha₂).2
        have hpair0 := congrArg Prod.fst heq
        have hpair1 := congrArg Prod.snd heq
        funext j
        by_cases hj0 : j ∈ B0
        · have := congrFun hpair0 (e0.symm ⟨j, hj0⟩)
          simpa [pair] using this
        · by_cases hj1 : j ∈ B1
          · have := congrFun hpair1 (e1.symm ⟨j, hj1⟩)
            simpa [pair] using this
          · have hjR : j ∈ Rest := by
              simp only [Rest, Finset.mem_compl, Finset.mem_union]
              tauto
            have h1 := congrFun hp1 ⟨j, hjR⟩
            have h2 := congrFun hp2 ⟨j, hjR⟩
            exact h1.trans h2.symm
      have hFcard : F.card ≤ S0.card * S1.card := by
        calc F.card ≤ (S0 ×ˢ S1).card := Finset.card_le_card_of_injOn pair hmaps hinj
          _ = S0.card * S1.card := Finset.card_product S0 S1
      have hS0 := card_sum_eq_le M B0.card hM hB0_pos t0
      have hS1 := card_sum_eq_le M B1.card hM hB1_pos t1
      calc (F.card : ℝ)
          ≤ (S0.card : ℝ) * (S1.card : ℝ) := by exact_mod_cast hFcard
        _ ≤ ((3 / Real.sqrt (B0.card : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ B0.card) *
              ((3 / Real.sqrt (B1.card : ℝ)) * ((M + 1 : ℕ) : ℝ) ^ B1.card) :=
            mul_le_mul hS0 hS1 (Nat.cast_nonneg _) (by positivity)
        _ = (9 / (Real.sqrt (B0.card : ℝ) * Real.sqrt (B1.card : ℝ))) *
              ((M + 1 : ℕ) : ℝ) ^ (B0.card + B1.card) := by
            rw [pow_add]; ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
      positivity
  -- Combine fibers and compare to E.card
  have hsqrt_bound :
      9 / (Real.sqrt (B0.card : ℝ) * Real.sqrt (B1.card : ℝ)) ≤ 18 * (k : ℝ) / (n : ℝ) := by
    have hd_pos : (0 : ℝ) < (((n - 1) / k : ℕ) : ℝ) := by exact_mod_cast hdiv_pos
    have hB0R : (((n - 1) / k : ℕ) : ℝ) ≤ (B0.card : ℝ) := by exact_mod_cast hB0_ge
    have hB1R : (((n - 1) / k : ℕ) : ℝ) ≤ (B1.card : ℝ) := by exact_mod_cast hB1_ge
    have hprod_ge : (((n - 1) / k : ℕ) : ℝ) ≤
        Real.sqrt (B0.card : ℝ) * Real.sqrt (B1.card : ℝ) := by
      calc (((n - 1) / k : ℕ) : ℝ)
          = Real.sqrt (((n - 1) / k : ℕ) : ℝ) * Real.sqrt (((n - 1) / k : ℕ) : ℝ) :=
            (Real.mul_self_sqrt hd_pos.le).symm
        _ ≤ Real.sqrt (B0.card : ℝ) * Real.sqrt (B1.card : ℝ) :=
            mul_le_mul (Real.sqrt_le_sqrt hB0R) (Real.sqrt_le_sqrt hB1R)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h2kR : (n : ℝ) ≤ 2 * (k : ℝ) * (((n - 1) / k : ℕ) : ℝ) := by exact_mod_cast h2k_div
    have hprod_pos : 0 < Real.sqrt (B0.card : ℝ) * Real.sqrt (B1.card : ℝ) := by positivity
    rw [div_le_div_iff₀ hprod_pos (by positivity : (0 : ℝ) < (n : ℝ))]
    nlinarith
  have hCk_le : (Ck.card : ℝ) ≤
      (RestElig.card : ℝ) *
        ((9 / (Real.sqrt (B0.card : ℝ) * Real.sqrt (B1.card : ℝ))) *
          ((M + 1 : ℕ) : ℝ) ^ (B0.card + B1.card)) := by
    have hfib : Ck.card = ∑ y ∈ RestElig, (Ck.filter fun a => proj a = y).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    calc (Ck.card : ℝ)
        = ∑ y ∈ RestElig, ((Ck.filter fun a => proj a = y).card : ℝ) := by rw [hfib, Nat.cast_sum]
      _ ≤ ∑ _y ∈ RestElig,
            ((9 / (Real.sqrt (B0.card : ℝ) * Real.sqrt (B1.card : ℝ))) *
              ((M + 1 : ℕ) : ℝ) ^ (B0.card + B1.card)) :=
          Finset.sum_le_sum hfiber
      _ = (RestElig.card : ℝ) *
            ((9 / (Real.sqrt (B0.card : ℝ) * Real.sqrt (B1.card : ℝ))) *
              ((M + 1 : ℕ) : ℝ) ^ (B0.card + B1.card)) := by simp
  have hEcard : (E.card : ℝ) = (M : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (n - 1) := by
    have := card_eligible M n hn1
    change E.card = M * (M + 1) ^ (n - 1) at this
    exact_mod_cast this
  have hRest_pos : 1 ≤ Rest.card := Finset.card_pos.mpr ⟨⟨0, hn1⟩, h0Rest⟩
  have hprod_eq : (RestElig.card : ℝ) * ((M + 1 : ℕ) : ℝ) ^ (B0.card + B1.card) = (E.card : ℝ) := by
    rw [hEcard, hRestElig_card]
    push_cast
    rw [mul_assoc, ← pow_add]
    congr 2
    omega
  calc (Ck.card : ℝ)
      ≤ (RestElig.card : ℝ) *
          ((9 / (Real.sqrt (B0.card : ℝ) * Real.sqrt (B1.card : ℝ))) *
            ((M + 1 : ℕ) : ℝ) ^ (B0.card + B1.card)) := hCk_le
    _ = (9 / (Real.sqrt (B0.card : ℝ) * Real.sqrt (B1.card : ℝ))) * (E.card : ℝ) := by
        rw [← hprod_eq]; ring
    _ ≤ (18 * (k : ℝ) / (n : ℝ)) * (E.card : ℝ) :=
        mul_le_mul_of_nonneg_right hsqrt_bound (Nat.cast_nonneg _)

open scoped Classical in
/-- Union bound for all cyclotomic divisors `cyclotomic k ℤ` with `3 ≤ k` and `k ^ 4 ≤ n`. -/
lemma card_small_cyclotomic_bound {M n : ℕ} (hM : 34 ≤ M) (hn : 16 ≤ n) :
    (((Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
        (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0).filter fun a : Fin n → Fin (M + 1) =>
        ∃ k : ℕ, 3 ≤ k ∧ k ^ 4 ≤ n ∧
          Polynomial.cyclotomic k ℤ ∣ Green93.monicPoly (fun j => (a j : ℕ))).card : ℝ) ≤
      (18 / Real.sqrt (n : ℝ)) *
        ((Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
          (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0).card : ℝ) := by
  set E := (Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
    (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0
  set K := Nat.sqrt (Nat.sqrt n)
  have hK4 : K ^ 4 ≤ n := by
    have h1 : K * K ≤ Nat.sqrt n := Nat.sqrt_le (Nat.sqrt n)
    have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h3 : (K * K) * (K * K) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul h1 h1
    have h4 : K ^ 4 = (K * K) * (K * K) := by ring
    omega
  have hsub : (E.filter fun a =>
      ∃ k : ℕ, 3 ≤ k ∧ k ^ 4 ≤ n ∧
        Polynomial.cyclotomic k ℤ ∣ Green93.monicPoly (fun j => (a j : ℕ))) ⊆
      (Finset.Icc 3 K).biUnion fun k =>
        E.filter fun a => Polynomial.cyclotomic k ℤ ∣ Green93.monicPoly (fun j => (a j : ℕ)) := by
    intro a ha
    obtain ⟨haE, k, hk3, hk4, hdvd⟩ := Finset.mem_filter.mp ha
    have hk2 : k * k ≤ Nat.sqrt n := by
      rw [Nat.le_sqrt]
      have : (k * k) * (k * k) = k ^ 4 := by ring
      omega
    have hkK : k ≤ K := Nat.le_sqrt.mpr hk2
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk3, hkK⟩,
      Finset.mem_filter.mpr ⟨haE, hdvd⟩⟩
  have hcard1 : (E.filter fun a =>
      ∃ k : ℕ, 3 ≤ k ∧ k ^ 4 ≤ n ∧
        Polynomial.cyclotomic k ℤ ∣ Green93.monicPoly (fun j => (a j : ℕ))).card ≤
      ∑ k ∈ Finset.Icc 3 K,
        (E.filter fun a =>
          Polynomial.cyclotomic k ℤ ∣ Green93.monicPoly (fun j => (a j : ℕ))).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum_le : (∑ k ∈ Finset.Icc 3 K,
      ((E.filter fun a =>
        Polynomial.cyclotomic k ℤ ∣ Green93.monicPoly (fun j => (a j : ℕ))).card : ℝ)) ≤
      ∑ k ∈ Finset.Icc 3 K, ((18 * (k : ℝ) / (n : ℝ)) * (E.card : ℝ)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hk4 : k ^ 4 ≤ n := (Nat.pow_le_pow_left hkK 4).trans hK4
    have h2k : 2 * k ≤ n := by
      have hge : 2 * k ≤ k ^ 4 := by
        have hk2 : 9 ≤ k ^ 2 := by nlinarith
        nlinarith
      omega
    exact card_cyclotomic_dvd_le (by omega) hk3 h2k
  have hsumK : (∑ k ∈ Finset.Icc 3 K, (k : ℝ)) ≤ (K : ℝ) ^ 2 := by
    calc (∑ k ∈ Finset.Icc 3 K, (k : ℝ))
        ≤ ∑ _k ∈ Finset.Icc 3 K, (K : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          exact_mod_cast (Finset.mem_Icc.mp hk).2
      _ = ((Finset.Icc 3 K).card : ℝ) * (K : ℝ) := by simp
      _ ≤ (K : ℝ) * (K : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          have : (Finset.Icc 3 K).card ≤ K := by simp; omega
          exact_mod_cast this
      _ = (K : ℝ) ^ 2 := by ring
  have hK2_le_sqrt : (K : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) := by
    have hsq : ((K : ℝ) ^ 2) ^ 2 ≤ (n : ℝ) := by
      have : ((K : ℝ) ^ 2) ^ 2 = ((K ^ 4 : ℕ) : ℝ) := by push_cast; ring
      rw [this]
      exact_mod_cast hK4
    calc (K : ℝ) ^ 2 = Real.sqrt (((K : ℝ) ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hsq
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcoeff_le : (∑ k ∈ Finset.Icc 3 K, (18 * (k : ℝ) / (n : ℝ))) ≤ 18 / Real.sqrt (n : ℝ) := by
    have hfac : (∑ k ∈ Finset.Icc 3 K, (18 * (k : ℝ) / (n : ℝ))) =
        (18 / (n : ℝ)) * ∑ k ∈ Finset.Icc 3 K, (k : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _; ring
    rw [hfac]
    calc (18 / (n : ℝ)) * ∑ k ∈ Finset.Icc 3 K, (k : ℝ)
        ≤ (18 / (n : ℝ)) * (K : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsumK (by positivity)
      _ ≤ (18 / (n : ℝ)) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_left hK2_le_sqrt (by positivity)
      _ = 18 / Real.sqrt (n : ℝ) := by
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnpos.le
          have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
          field_simp
          linarith
  calc ((E.filter fun a =>
          ∃ k : ℕ, 3 ≤ k ∧ k ^ 4 ≤ n ∧
            Polynomial.cyclotomic k ℤ ∣ Green93.monicPoly (fun j => (a j : ℕ))).card : ℝ)
      ≤ ∑ k ∈ Finset.Icc 3 K,
          ((E.filter fun a =>
            Polynomial.cyclotomic k ℤ ∣ Green93.monicPoly (fun j => (a j : ℕ))).card : ℝ) := by
        exact_mod_cast hcard1
    _ ≤ ∑ k ∈ Finset.Icc 3 K, ((18 * (k : ℝ) / (n : ℝ)) * (E.card : ℝ)) := hsum_le
    _ = (∑ k ∈ Finset.Icc 3 K, (18 * (k : ℝ) / (n : ℝ))) * (E.card : ℝ) := by
        rw [Finset.sum_mul]
    _ ≤ (18 / Real.sqrt (n : ℝ)) * (E.card : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff_le (Nat.cast_nonneg _)

open scoped Classical in
/-- Remaining BSKK23 Theorem 1(a) core for divisors of degree `2 ≤ d ≤ n / 2` that are not
small cyclotomic polynomials `cyclotomic k ℤ` (`3 ≤ k`, `k ^ 4 ≤ n`). -/
lemma core_deg_ge_two :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ M n : ℕ, 34 ≤ M → n₀ ≤ n → (Real.log (M : ℝ)) ^ 3 ≤ n →
      (((Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
        (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0).filter fun a : Fin n → Fin (M + 1) ↦
          ∃ g : ℤ[X], g.Monic ∧ g ∣ Green93.monicPoly (fun j ↦ (a j : ℕ)) ∧
            2 ≤ g.natDegree ∧ 2 * g.natDegree ≤ n ∧
            ∀ k : ℕ, 3 ≤ k → k ^ 4 ≤ n → g ≠ Polynomial.cyclotomic k ℤ).card : ℝ) ≤
      ((n : ℝ) ^ (-c) / 2) * ((Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
        (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0).card : ℝ) := by
  sorry

open scoped Classical in
/-- The genuine BSKK23 Theorem 1(a) content: reducible eligible polynomials form a
fraction at most `n^(-c)`, reduced to non-small-cyclotomic divisors of degree `2 ≤ d ≤ n / 2`. -/
lemma core :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ M n : ℕ, 34 ≤ M → n₀ ≤ n → (Real.log (M : ℝ)) ^ 3 ≤ n →
      (((Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
        (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0).filter fun a : Fin n → Fin (M + 1) ↦
          ¬ Irreducible (Green93.monicPoly fun j ↦ (a j : ℕ))).card : ℝ) ≤
      (n : ℝ) ^ (-c) * ((Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
        (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0).card : ℝ) := by
  obtain ⟨c₂, hc₂, n₂, h₂⟩ := core_deg_ge_two
  refine ⟨min c₂ (1 / 4), lt_min hc₂ (by norm_num), max 4477456 n₂, fun M n hM hn hlog => ?_⟩
  set E := (Finset.univ : Finset (Fin n → Fin (M + 1))).filter fun a =>
    (Green93.monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0
  set Bad := E.filter fun a => ¬ Irreducible (Green93.monicPoly fun j => (a j : ℕ))
  set D1 := E.filter fun a =>
    ∃ g : ℤ[X], g.Monic ∧ g ∣ Green93.monicPoly (fun j => (a j : ℕ)) ∧ g.natDegree = 1
  set Cyc := E.filter fun a =>
    ∃ k : ℕ, 3 ≤ k ∧ k ^ 4 ≤ n ∧
      Polynomial.cyclotomic k ℤ ∣ Green93.monicPoly (fun j => (a j : ℕ))
  set D2 := E.filter fun a =>
    ∃ g : ℤ[X], g.Monic ∧ g ∣ Green93.monicPoly (fun j => (a j : ℕ)) ∧
      2 ≤ g.natDegree ∧ 2 * g.natDegree ≤ n ∧
      ∀ k : ℕ, 3 ≤ k → k ^ 4 ≤ n → g ≠ Polynomial.cyclotomic k ℤ
  have hnBig : 4477456 ≤ n := (le_max_left 4477456 n₂).trans hn
  have hn2 : n₂ ≤ n := (le_max_right 4477456 n₂).trans hn
  have hsub : Bad ⊆ (D1 ∪ Cyc) ∪ D2 := by
    intro a ha
    obtain ⟨haE, hred⟩ := Finset.mem_filter.mp ha
    have hm : (Green93.monicPoly fun j => (a j : ℕ)).Monic := monicPoly_monic _
    have hd : (Green93.monicPoly fun j => (a j : ℕ)).natDegree = n := monicPoly_natDegree _
    obtain ⟨g, hgM, hdvd, hge1, hhalf⟩ :=
      exists_monic_dvd_of_not_irreducible hm (by omega) hred
    rw [hd] at hhalf
    by_cases h1 : g.natDegree = 1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haE, g, hgM, hdvd, h1⟩))
    · by_cases hcyc : ∃ k : ℕ, 3 ≤ k ∧ k ^ 4 ≤ n ∧ g = Polynomial.cyclotomic k ℤ
      · obtain ⟨k, hk3, hk4, rfl⟩ := hcyc
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haE, k, hk3, hk4, hdvd⟩))
      · push Not at hcyc
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haE, g, hgM, hdvd, by omega, hhalf, hcyc⟩)
  have hbad : (Bad.card : ℝ) ≤ (D1.card : ℝ) + (Cyc.card : ℝ) + (D2.card : ℝ) := by
    have h1 : Bad.card ≤ (D1 ∪ Cyc).card + D2.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le (D1 ∪ Cyc) D2)
    have h2 : (D1 ∪ Cyc).card ≤ D1.card + Cyc.card := Finset.card_union_le D1 Cyc
    exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
  have hd1 := card_deg_one_divisor_bound (M := M) (n := n) hM (by omega) hlog
  have hcyc := card_small_cyclotomic_bound (M := M) (n := n) hM (by omega)
  have hd2 := h₂ M n hM hn2 hlog
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnBigR : (4477456 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnBig
  have h23_le : 23 / Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) / 2 := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsqrt_eq : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (n : ℝ)
    have hq : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hnpos]; norm_num
    have h46 : (46 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h46pow : (46 : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) := by norm_num; linarith
      calc (46 : ℝ) = ((46 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h46pow (by norm_num)
    have hrpow_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hnpos _
    have hneg : (n : ℝ) ^ (-(1 / 4 : ℝ)) = ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := Real.rpow_neg hnpos.le _
    rw [hsqrt_eq, hneg, ← hq]
    have hkey : 23 / ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤
        ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      field_simp
      linarith
    exact hkey
  have hpow1 : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (n : ℝ) ^ (-min c₂ (1 / 4)) :=
    Real.rpow_le_rpow_of_exponent_le hnR (neg_le_neg (min_le_right c₂ (1 / 4)))
  have hpow2 : (n : ℝ) ^ (-c₂) ≤ (n : ℝ) ^ (-min c₂ (1 / 4)) :=
    Real.rpow_le_rpow_of_exponent_le hnR (neg_le_neg (min_le_left c₂ (1 / 4)))
  have hE0 : (0 : ℝ) ≤ (E.card : ℝ) := Nat.cast_nonneg _
  have hd1_aligned : (D1.card : ℝ) ≤ (5 / Real.sqrt (n : ℝ)) * (E.card : ℝ) := by
    convert hd1 using 3
  have hcyc_aligned : (Cyc.card : ℝ) ≤ (18 / Real.sqrt (n : ℝ)) * (E.card : ℝ) := by
    convert hcyc using 3
  have hsum23 : (5 / Real.sqrt (n : ℝ)) * (E.card : ℝ) + (18 / Real.sqrt (n : ℝ)) * (E.card : ℝ) =
      (23 / Real.sqrt (n : ℝ)) * (E.card : ℝ) := by ring
  have hd1_cyc : (D1.card : ℝ) + (Cyc.card : ℝ) ≤ ((n : ℝ) ^ (-min c₂ (1 / 4)) / 2) * (E.card : ℝ) := by
    have hcomb : (D1.card : ℝ) + (Cyc.card : ℝ) ≤ (23 / Real.sqrt (n : ℝ)) * (E.card : ℝ) := by
      linarith
    exact hcomb.trans (mul_le_mul_of_nonneg_right
      (h23_le.trans (div_le_div_of_nonneg_right hpow1 (by norm_num))) hE0)
  have hd2_aligned : (D2.card : ℝ) ≤ ((n : ℝ) ^ (-c₂) / 2) * (E.card : ℝ) := by
    convert hd2 using 3
  have hd2' : (D2.card : ℝ) ≤ ((n : ℝ) ^ (-min c₂ (1 / 4)) / 2) * (E.card : ℝ) :=
    hd2_aligned.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hpow2 (by norm_num)) hE0)
  linarith

end BSKKLarge

theorem OMA.solution : type_of% @Green93.green_93.variants.bskk_large := by
  classical
  obtain ⟨c, hc, n₀, h⟩ := BSKKLarge.core
  refine ⟨c, hc, n₀, fun M n hM hn hlog => ?_⟩
  have hb := h M n hM hn hlog
  set E := (Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
      (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0) with hE
  have hEpos : (0 : ℝ) < E.card := by
    exact_mod_cast (BSKKLarge.eligible_nonempty M n (by omega)).card_pos
  have hsplit := Finset.card_filter_add_card_filter_not (s := E)
    (p := fun a ↦ Irreducible (Green93.monicPoly fun j ↦ (a j : ℕ)))
  have hI : (Finset.univ.filter fun a : Fin n → Fin (M + 1) ↦
      (Green93.monicPoly fun j ↦ (a j : ℕ)).coeff 0 ≠ 0 ∧
        Irreducible (Green93.monicPoly fun j ↦ (a j : ℕ))) =
      E.filter (fun a ↦ Irreducible (Green93.monicPoly fun j ↦ (a j : ℕ))) := by
    rw [hE, Finset.filter_filter]
  unfold Green93.irreducibleProb
  rw [hI, ← hE, le_div_iff₀ hEpos]
  have hcast : ((E.filter fun a ↦ Irreducible (Green93.monicPoly fun j ↦ (a j : ℕ))).card : ℝ)
      + ((E.filter fun a ↦ ¬ Irreducible (Green93.monicPoly fun j ↦ (a j : ℕ))).card : ℝ)
      = E.card := by exact_mod_cast hsplit
  have hb' : ((E.filter fun a ↦ ¬ Irreducible (Green93.monicPoly fun j ↦ (a j : ℕ))).card : ℝ)
      ≤ (n : ℝ) ^ (-c) * (E.card : ℝ) := by
    convert hb using 4
  nlinarith
