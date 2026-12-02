import OMAStatements.S_mo_219587

-- Problem: mo-219587 (https://mathoverflow.net/questions/219587)
-- Credit: @mucoucah; mathematical argument from https://mathoverflow.net/a/300761 by Luca Ghidelli

/-!
Proof plan (following the MathOverflow answer of Luca Ghidelli).

* Upper bound: `gamma N α` is at most the largest number of divisors of an integer below `N`,
  and the divisor bound (Wigert) gives `d(m) ≤ exp ((9/5) log N / log log N)` for `m ≤ N ^ 2`.
* Lower bound: take `M = k#` (the product of the primes up to `k`) and `n = M * ⌈M ^ (α - 1)⌉`.
  Then `M ^ α ≤ n ≤ 2 * M ^ α`, so every divisor `d ≠ 1` of `M` is a divisor of `n` lying in
  `[2, 2 + n ^ (1 / α)]`. Hence `beta n α ≥ 2 ^ π(k) - 1`. With `k` about
  `log N / (2 α log 4)` one has `n < N`, and the Chebyshev bound `π(k) ≥ (k log 2 - log (k+1)) / log k`
  (in Mathlib) gives `2 ^ π(k) - 1 ≥ N ^ (c / log log N)`.
-/

namespace OMA.P219587

open OMA.S_mo_219587

/-- `sigmaA` is bounded by the divisor count. -/
theorem sigmaA_le (a : ℝ) (N : ℕ) (α : ℝ) : sigmaA a N α ≤ (Nat.divisors N).card :=
  Finset.card_filter_le _ _

/-- The set in `beta` is bounded above. -/
theorem bddAbove_set (N : ℕ) (α : ℝ) :
    BddAbove {k : ℕ | ∃ a : ℝ, 1 < a ∧ a < (N : ℝ) - (N : ℝ) ^ (1 / α) ∧ k = sigmaA a N α} := by
  refine ⟨(Nat.divisors N).card, ?_⟩
  rintro k ⟨a, -, -, rfl⟩
  exact sigmaA_le a N α

/-- Every admissible `a` gives a lower bound for `beta`. -/
theorem le_beta (a : ℝ) (N : ℕ) (α : ℝ) (h1 : 1 < a) (h2 : a < (N : ℝ) - (N : ℝ) ^ (1 / α)) :
    sigmaA a N α ≤ beta N α :=
  le_csSup (bddAbove_set N α) ⟨a, h1, h2, rfl⟩

/-- `beta` is at most the number of divisors. -/
theorem beta_le (N : ℕ) (α : ℝ) : beta N α ≤ (Nat.divisors N).card := by
  unfold beta
  by_cases hne : {k : ℕ | ∃ a : ℝ, 1 < a ∧ a < (N : ℝ) - (N : ℝ) ^ (1 / α) ∧
      k = sigmaA a N α}.Nonempty
  · refine csSup_le hne ?_
    rintro k ⟨a, -, -, rfl⟩
    exact sigmaA_le a N α
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- `gamma` dominates `beta` of each smaller `n`. -/
theorem beta_le_gamma (n N : ℕ) (α : ℝ) (h : n < N) : beta n α ≤ gamma N α :=
  Finset.le_sup (f := fun n => beta n α) (Finset.mem_range.mpr h)

/-- `gamma N α` is bounded by any bound for the divisor counts below `N`. -/
theorem gamma_le_of_div (N : ℕ) (α : ℝ) (X : ℝ) (hX : 0 ≤ X)
    (h : ∀ m : ℕ, 0 < m → m < N → ((Nat.divisors m).card : ℝ) ≤ X) :
    (gamma N α : ℝ) ≤ X := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa [gamma] using hX
  obtain ⟨n, hn, hEq⟩ := Finset.exists_mem_eq_sup (Finset.range N)
    ⟨0, Finset.mem_range.mpr hN⟩ (fun n => beta n α)
  have hg : gamma N α = beta n α := hEq
  rw [hg]
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have h0 : beta 0 α = 0 := by
      have := beta_le 0 α
      simpa using this
    rw [h0]
    simpa using hX
  · have h1 : ((beta n α : ℕ) : ℝ) ≤ ((Nat.divisors n).card : ℝ) := by
      exact_mod_cast beta_le n α
    exact le_trans h1 (h n hn0 (Finset.mem_range.mp hn))

section Wigert

open Real Finset Filter
open scoped Classical Topology

/-- Divisor bound (Wigert): eventually every `0 < m ≤ N ^ 2` has at most
`exp ((9/5) log N / log log N)` divisors. Adapted from the merged Left to Solve proof of
`Erdos299.erdos_299.variants.density` (namespace `Wigert299`). -/
lemma divisor_bound : ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ N^2 →
    (m.divisors.card:ℝ) ≤ exp ((9/5:ℝ)*log N/log (log N)) := by
  let B (N:ℕ) := log (N:ℝ)
  let W (N:ℕ) := log (B N)
  have bt : Tendsto B atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have l := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/10)).tendsto_div_nhds_zero.comp bt
  filter_upwards [l.eventually_lt_const (by norm_num : (0:ℝ)<1/10),
    bt.eventually_gt_atTop 10,(tendsto_log_atTop.comp bt).eventually_gt_atTop 1,
    eventually_gt_atTop 1] with N small hb hw hn
  intro m mp mN
  have bp : 0<B N := by linarith
  have wp : 0<W N := by exact hw.trans' zero_lt_one
  have nr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  let Y := (B N)^(9/10:ℝ)
  let S := m.primeFactors.filter fun p : ℕ => (p:ℝ)≤Y
  let T := m.primeFactors \ S
  let k (p : ℕ) := m.factorization p
  let f (p : ℕ) := log ((k p:ℝ)+1)
  let g (p : ℕ) := (k p:ℝ)*log p
  have gsum : ∑ p∈m.primeFactors,g p ≤ 2*B N := by
    have cast : (m:ℝ)=∏ p∈m.primeFactors,(p:ℝ)^(k p) := by exact_mod_cast Nat.prod_primeFactors_pow_factorization mp.ne'
    have eq : log (m:ℝ)=∑ p∈m.primeFactors,g p := by
      conv_lhs => rw [cast]
      rw [log_prod (s:=m.primeFactors) (f:=fun p : ℕ => (p:ℝ)^(k p)) (fun p hp => (pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos : (0:ℝ)<p) _).ne')]
      simp only [g,log_pow]
    rw [←eq]
    have e := log_le_log (by exact_mod_cast mp : 0<(m:ℝ)) (by exact_mod_cast mN : (m:ℝ)≤(N:ℝ)^2)
    simpa [log_pow,B] using e
  have gn (p : ℕ) (hp : p∈m.primeFactors) : 0≤g p := mul_nonneg (Nat.cast_nonneg _) (log_nonneg
    (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
  have l2 : 1/2≤log (2:ℝ) := by linarith [Real.log_two_gt_d9]
  have smallp (p : ℕ) (hp : p∈S) : f p≤2*W N := by
    have pr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have lp : log 2≤log (p:ℝ) := log_le_log (by norm_num) (by exact_mod_cast pr.two_le)
    have bound := (single_le_sum gn (mem_filter.mp hp).1).trans gsum
    have kk := mul_le_mul_of_nonneg_left (l2.trans lp) (Nat.cast_nonneg (k p) : (0:ℝ)≤k p)
    change (k p:ℝ)*log p≤2*B N at bound
    have pwr : (k p:ℝ)+1≤(B N)^2 := by nlinarith [sq_nonneg (B N-5)]
    have est := log_le_log (by positivity : 0<(k p:ℝ)+1) pwr
    simpa [f,log_pow,W] using est
  have largep (p : ℕ) (hp : p∈T) : f p*W N≤(4/5:ℝ)*g p := by
    obtain ⟨pm,ns⟩ := mem_sdiff.mp hp
    have yp : Y < (p:ℝ) := lt_of_not_ge (fun le => ns (mem_filter.mpr ⟨pm,le⟩))
    have lp := log_lt_log (rpow_pos_of_pos bp (9/10:ℝ)) yp
    rw [log_rpow bp] at lp
    change (9/10:ℝ)*W N < log p at lp
    have ke : k p+1≤2^k p := Nat.lt_two_pow_self
    have le := log_le_log (by positivity : 0<(k p:ℝ)+1) (by exact_mod_cast ke : (k p:ℝ)+1≤(2:ℝ)^k p)
    rw [log_pow] at le
    have l2' : log 2≤(7/10:ℝ) := by linarith [Real.log_two_lt_d9]
    have c := mul_le_mul_of_nonneg_left l2' (Nat.cast_nonneg (k p) : (0:ℝ)≤k p)
    have d := mul_le_mul_of_nonneg_left lp.le (Nat.cast_nonneg (k p) : (0:ℝ)≤k p)
    have e := mul_le_mul_of_nonneg_right (le.trans c) wp.le
    dsimp [f,g]
    nlinarith only [d,e,mul_nonneg (Nat.cast_nonneg (k p) : (0:ℝ)≤k p) wp.le]
  have sc : (S.card:ℝ) ≤ Y := by
    have sub : S⊆Icc 1 ⌊Y⌋₊ := by
      intro p hp
      obtain ⟨pm,le⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors pm).one_le,Nat.le_floor le⟩
    have e : S.card≤⌊Y⌋₊ := by simpa using card_le_card sub
    exact (show (S.card:ℝ)≤⌊Y⌋₊ by exact_mod_cast e).trans (Nat.floor_le (rpow_pos_of_pos bp _).le)
  have upperS : (∑ p∈S, f p)*W N ≤ (1/5:ℝ)*B N := by
    have h := sum_le_sum smallp
    simp only [sum_const,nsmul_eq_mul] at h
    have m := mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right sc (by positivity))) wp.le
    change (log (B N))^(2:ℝ)/(B N)^(1/10:ℝ)<1/10 at small
    rw [rpow_two,div_lt_iff₀ (rpow_pos_of_pos bp _)] at small
    change W N^2<_ at small
    have rc := mul_lt_mul_of_pos_right small (rpow_pos_of_pos bp (9/10:ℝ))
    have eq : (B N)^(1/10:ℝ)*Y=B N := by rw [←rpow_add bp]; norm_num
    change W N^2*Y < 1/10*(B N)^(1/10:ℝ)*Y at rc
    rw [mul_assoc,eq] at rc
    nlinarith only [rc,m]
  have upperT : (∑ p∈T,f p)*W N≤(4/5:ℝ)*(2*B N) := by
    rw [sum_mul]
    apply (sum_le_sum largep).trans
    rw [←mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (sum_le_sum_of_subset_of_nonneg (sdiff_subset : T⊆m.primeFactors) (fun p hp _ => gn p hp)).trans gsum
  have sp := sum_sdiff (f:=f) (show S⊆m.primeFactors from filter_subset _ _)
  change (∑ p∈T,f p)+(∑ p∈S,f p)=_ at sp
  have coeff : (∑ p∈m.primeFactors, f p) ≤ (9/5:ℝ)*B N/W N := by
    rw [le_div_iff₀ wp,←sp,add_mul]
    linarith
  have card : (m.divisors.card:ℝ)=∏ p∈m.primeFactors, ((k p:ℝ)+1) := by exact_mod_cast Nat.card_divisors mp.ne'
  have e : 0<(m.divisors.card:ℝ) := by rw [card]; positivity
  apply (log_le_iff_le_exp e).mp
  rw [card,log_prod (fun p _ => by positivity)]
  exact coeff

end Wigert

/-- The primorial `k#` has at least `2 ^ π(k)` divisors. -/
theorem two_pow_le_card_divisors_primorial (k : ℕ) :
    2 ^ (Nat.primeCounting k) ≤ (Nat.divisors (primorial k)).card := by
  rw [Nat.card_divisors (primorial_ne_zero k), primeFactors_primorial,
    ← Nat.primesLE_card_eq_primeCounting]
  apply Finset.pow_card_le_prod
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
  have hdvd : p ∣ primorial k := hpp.dvd_primorial_iff.mpr (Nat.le_of_mem_primesLE hp)
  have hpos : 0 < (primorial k).factorization p :=
    hpp.factorization_pos_of_dvd (primorial_ne_zero k) hdvd
  omega

/-- The construction of the answer: for `M ≥ 3` the number `n = M * ⌈M ^ (α - 1)⌉` satisfies
`n ≤ 2 * M ^ α` and has all divisors `d ≠ 1` of `M` in the window `[2, 2 + n ^ (1 / α)]`. -/
theorem exists_many (α : ℝ) (hα : 2 ≤ α) (M : ℕ) (hM : 3 ≤ M) :
    ∃ n : ℕ, (n : ℝ) ≤ 2 * (M : ℝ) ^ α ∧ (Nat.divisors M).card - 1 ≤ beta n α := by
  have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < (M : ℝ) := by linarith
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
  have hMne : M ≠ 0 := by omega
  have hα0 : (0 : ℝ) < α := by linarith
  have hpow1 : (1 : ℝ) ≤ (M : ℝ) ^ (α - 1) := Real.one_le_rpow hM1 (by linarith)
  have hsplit : (M : ℝ) * (M : ℝ) ^ (α - 1) = (M : ℝ) ^ α := by
    rw [Real.rpow_sub_one hM0.ne']
    field_simp
  have hMle : (M : ℝ) ≤ (M : ℝ) ^ α := by
    have h := Real.rpow_le_rpow_of_exponent_le hM1 (show (1 : ℝ) ≤ α by linarith)
    simpa using h
  have hsq : (M : ℝ) ^ (2 : ℕ) ≤ (M : ℝ) ^ α := by
    have h := Real.rpow_le_rpow_of_exponent_le hM1 hα
    rw [Real.rpow_two] at h
    exact h
  set m : ℕ := ⌈(M : ℝ) ^ (α - 1)⌉₊ with hm
  have hm_ge : (M : ℝ) ^ (α - 1) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_le : (m : ℝ) ≤ (M : ℝ) ^ (α - 1) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this
  have hcast : ((M * m : ℕ) : ℝ) = (M : ℝ) * (m : ℝ) := by push_cast; ring
  have hn_ge : (M : ℝ) ^ α ≤ ((M * m : ℕ) : ℝ) := by
    rw [hcast, ← hsplit]
    exact mul_le_mul_of_nonneg_left hm_ge hM0.le
  refine ⟨M * m, ?_, ?_⟩
  · rw [hcast]
    have h1 : (M : ℝ) * (m : ℝ) ≤ (M : ℝ) * ((M : ℝ) ^ (α - 1) + 1) :=
      mul_le_mul_of_nonneg_left hm_le hM0.le
    have h2 : (M : ℝ) * ((M : ℝ) ^ (α - 1) + 1) = (M : ℝ) ^ α + (M : ℝ) := by
      rw [mul_add, hsplit, mul_one]
    linarith
  · set n : ℕ := M * m with hn
    have hn9 : (9 : ℝ) ≤ (n : ℝ) := by
      have : (9 : ℝ) ≤ (M : ℝ) ^ (2 : ℕ) := by nlinarith
      linarith
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
    -- `M ≤ n ^ (1 / α)`
    have hroot : (M : ℝ) ≤ (n : ℝ) ^ (1 / α) := by
      have h := Real.rpow_le_rpow (by positivity) hn_ge (show (0 : ℝ) ≤ 1 / α by positivity)
      rw [← Real.rpow_mul hM0.le, mul_one_div_cancel hα0.ne', Real.rpow_one] at h
      exact h
    -- `n ^ (1 / α) ≤ √n`
    have hsqrt : (n : ℝ) ^ (1 / α) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      apply Real.rpow_le_rpow_of_exponent_le hn1
      rw [div_le_div_iff₀ hα0 (by norm_num)]
      linarith
    have hs3 : (3 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [show (3 : ℝ) = Real.sqrt 9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hn9
    have hss : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0
    have hadm : (2 : ℝ) < (n : ℝ) - (n : ℝ) ^ (1 / α) := by nlinarith
    have hb := le_beta 2 n α (by norm_num) hadm
    refine le_trans ?_ hb
    have hsub : (Nat.divisors M).erase 1 ⊆
        (Nat.divisors n).filter
          (fun d : ℕ => (2 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 + (n : ℝ) ^ (1 / α)) := by
      intro d hd
      rw [Finset.mem_erase, Nat.mem_divisors] at hd
      obtain ⟨hd1, hdM, -⟩ := hd
      have hd0 : d ≠ 0 := by
        rintro rfl
        exact hMne (Nat.eq_zero_of_zero_dvd hdM)
      have hd2 : 2 ≤ d := by omega
      have hdle : d ≤ M := Nat.le_of_dvd (by omega) hdM
      rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨Dvd.dvd.mul_right hdM m, ?_⟩, ?_, ?_⟩
      · exact Nat.mul_ne_zero hMne hm_pos.ne'
      · exact_mod_cast hd2
      · have : (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast hdle
        linarith
    have hone : 1 ∈ Nat.divisors M := Nat.one_mem_divisors.mpr hMne
    calc (Nat.divisors M).card - 1 = ((Nat.divisors M).erase 1).card :=
          (Finset.card_erase_of_mem hone).symm
      _ ≤ _ := Finset.card_le_card hsub

open Real Filter in
/-- Lower bound: eventually `N ^ (c / log log N) ≤ gamma N α` with `c = log 2 / (8 α)`. -/
theorem lower_main (α : ℝ) (hα : 2 ≤ α) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ ((log 2 / (8 * α)) / log (log (N : ℝ))) ≤ (gamma N α : ℝ) := by
  have hα0 : (0 : ℝ) < α := by linarith
  have hlogt : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hε : (0 : ℝ) < 1 / (32 * α) := by positivity
  have h1 := hlogt.eventually (isLittleO_log_id_atTop.bound hε)
  have h2 := hlogt.eventually (eventually_ge_atTop (8 * α * log 4))
  filter_upwards [h1, h2, eventually_gt_atTop 0] with N hN1 hN2 hN0
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  set L : ℝ := log (N : ℝ) with hL
  have hl2a : (0.6931471803 : ℝ) < log 2 := Real.log_two_gt_d9
  have hl2b : log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hl2 : (0 : ℝ) < log 2 := by linarith
  have hl4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hl4pos : (0 : ℝ) < log 4 := by rw [hl4]; linarith
  -- `L` is large
  have hLbig : 8 * α * log 4 ≤ L := hN2
  have hL22 : (22 : ℝ) ≤ L := by
    have : 8 * 2 * log 4 ≤ 8 * α * log 4 := by
      apply mul_le_mul_of_nonneg_right _ hl4pos.le
      linarith
    linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hlogL : log L ≤ L / (32 * α) := by
    have h := hN1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos hL0] at h
    have h' := le_trans (le_abs_self _) h
    calc log L ≤ 1 / (32 * α) * L := h'
      _ = L / (32 * α) := by ring
  have hlogL0 : (0 : ℝ) < log L := Real.log_pos (by linarith)
  have hlog2L : log 2 ≤ log L := Real.log_le_log (by norm_num) (by linarith)
  -- the parameter `k`
  have hden : (0 : ℝ) < 2 * α * log 4 := by positivity
  set k : ℕ := ⌊L / (2 * α * log 4)⌋₊ with hk
  have hk_le : (k : ℝ) ≤ L / (2 * α * log 4) := Nat.floor_le (by positivity)
  have hk_gt : L / (2 * α * log 4) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_mul : (k : ℝ) * (2 * α * log 4) ≤ L := by
    rwa [le_div_iff₀ hden] at hk_le
  have hk_mul' : L < ((k : ℝ) + 1) * (2 * α * log 4) := by
    rwa [div_lt_iff₀ hden] at hk_gt
  have hk3r : (3 : ℝ) < (k : ℝ) := by
    by_contra hcon
    have hcon := not_lt.mp hcon
    have : ((k : ℝ) + 1) * (2 * α * log 4) ≤ 4 * (2 * α * log 4) :=
      mul_le_mul_of_nonneg_right (by linarith) hden.le
    linarith
  have hk3 : 3 < k := by exact_mod_cast hk3r
  have hkL : (k : ℝ) ≤ L := by
    have h1 : (1 : ℝ) ≤ 2 * α * log 4 := by
      rw [hl4]
      nlinarith
    have : (k : ℝ) * 1 ≤ (k : ℝ) * (2 * α * log 4) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  -- the number `M = k#`
  have hM3 : 3 ≤ primorial k := le_trans (by omega) (le_primorial_self (n := k))
  have hM4 : primorial k ≤ 4 ^ k := primorial_le_four_pow k
  obtain ⟨n, hn_le, hn_beta⟩ := exists_many α hα (primorial k) hM3
  -- `n < N`
  have hnN : n < N := by
    have hMr : ((primorial k : ℕ) : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast hM4
    have h4k : (4 : ℝ) ^ k = exp ((k : ℝ) * log 4) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hpow : ((primorial k : ℕ) : ℝ) ^ α ≤ exp (L / 2) := by
      calc ((primorial k : ℕ) : ℝ) ^ α ≤ ((4 : ℝ) ^ k) ^ α :=
            Real.rpow_le_rpow (by positivity) hMr hα0.le
        _ = exp ((k : ℝ) * log 4 * α) := by
            rw [h4k, ← Real.exp_mul]
        _ ≤ exp (L / 2) := by
            apply Real.exp_le_exp.mpr
            nlinarith
    have hN_eq : (N : ℝ) = exp (L / 2) * exp (L / 2) := by
      rw [← Real.exp_add, add_halves, hL, Real.exp_log hNr]
    have h2lt : (2 : ℝ) < exp (L / 2) := by
      calc (2 : ℝ) = exp (log 2) := (Real.exp_log (by norm_num)).symm
        _ < exp (L / 2) := Real.exp_lt_exp.mpr (by linarith)
    have hlt : (n : ℝ) < (N : ℝ) := by
      rw [hN_eq]
      have hpos : (0 : ℝ) < exp (L / 2) := Real.exp_pos _
      nlinarith
    exact_mod_cast hlt
  have hγ : beta n α ≤ gamma N α := beta_le_gamma n N α hnN
  have hdiv := two_pow_le_card_divisors_primorial k
  -- Chebyshev lower bound for `π(k)`
  have hπ : ((k : ℝ) * log 2 - log ((k : ℝ) + 1)) / log (k : ℝ) ≤ (Nat.primeCounting k : ℝ) :=
    Chebyshev.pi_ge k
  have hlogk0 : (0 : ℝ) < log (k : ℝ) := Real.log_pos (by linarith)
  have hlogk_le : log (k : ℝ) ≤ log L := Real.log_le_log (by linarith) hkL
  have hlogk1 : log ((k : ℝ) + 1) ≤ 2 * log L := by
    have h : (k : ℝ) + 1 ≤ L ^ 2 := by nlinarith
    have h' := Real.log_le_log (by linarith) h
    rwa [Real.log_pow] at h'
  -- the numerator is at least `5 L / (32 α)`
  have hquart : L / (4 * α) < ((k : ℝ) + 1) * log 2 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [hl4] at hk_mul'
    nlinarith
  have hA : 5 * L / (32 * α) ≤ (k : ℝ) * log 2 - log ((k : ℝ) + 1) := by
    have e1 : L / (4 * α) = 8 * (L / (32 * α)) := by field_simp; ring
    have e2 : 5 * L / (32 * α) = 5 * (L / (32 * α)) := by ring
    rw [e2]
    linarith
  have hA0 : (0 : ℝ) < 5 * L / (32 * α) := by positivity
  have hπ' : 5 * L / (32 * α) / log L ≤ (Nat.primeCounting k : ℝ) := by
    refine le_trans ?_ hπ
    calc 5 * L / (32 * α) / log L ≤ 5 * L / (32 * α) / log (k : ℝ) :=
          div_le_div_of_nonneg_left hA0.le hlogk0 hlogk_le
      _ ≤ ((k : ℝ) * log 2 - log ((k : ℝ) + 1)) / log (k : ℝ) :=
          div_le_div_of_nonneg_right hA hlogk0.le
  -- `π(k) ≥ 1 + L / (8 α log L)`
  have hone : (1 : ℝ) ≤ L / (32 * α) / log L := by
    rw [le_div_iff₀ hlogL0]
    linarith
  have hπ'' : L / (8 * α) / log L + 1 ≤ (Nat.primeCounting k : ℝ) := by
    refine le_trans ?_ hπ'
    have e1 : L / (8 * α) / log L = 4 * (L / (32 * α) / log L) := by field_simp; ring
    have e2 : 5 * L / (32 * α) / log L = 5 * (L / (32 * α) / log L) := by ring
    rw [e1, e2]
    linarith
  have hposq : (0 : ℝ) < L / (8 * α) / log L := by positivity
  have hπ1 : 1 ≤ Nat.primeCounting k := by
    have : (1 : ℝ) ≤ (Nat.primeCounting k : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨j, hj⟩ : ∃ j : ℕ, Nat.primeCounting k = j + 1 := ⟨Nat.primeCounting k - 1, by omega⟩
  have hjr : L / (8 * α) / log L ≤ (j : ℝ) := by
    have : (Nat.primeCounting k : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hj
    linarith
  -- `2 ^ j ≤ gamma N α`
  have hnat : 2 ^ j ≤ gamma N α := by
    have h1 : 2 ^ j ≤ 2 ^ (j + 1) - 1 := by
      have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      have hp : 0 < 2 ^ j := by positivity
      omega
    rw [hj] at hdiv
    have h2 : 2 ^ (j + 1) - 1 ≤ (Nat.divisors (primorial k)).card - 1 := Nat.sub_le_sub_right hdiv 1
    exact le_trans h1 (le_trans h2 (le_trans hn_beta hγ))
  have hreal : (2 : ℝ) ^ j ≤ (gamma N α : ℝ) := by exact_mod_cast hnat
  refine le_trans ?_ hreal
  rw [Real.rpow_def_of_pos hNr]
  have h2j : (2 : ℝ) ^ j = exp ((j : ℝ) * log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h2j]
  apply Real.exp_le_exp.mpr
  have e : log (N : ℝ) * (log 2 / (8 * α) / log (log (N : ℝ))) = L / (8 * α) / log L * log 2 := by
    rw [← hL]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right hjr hl2.le

open Real Filter in
/-- Upper bound: eventually `gamma N α ≤ N ^ ((9/5) / log log N)`. -/
theorem upper_main (α : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      (gamma N α : ℝ) ≤ (N : ℝ) ^ ((9 / 5 : ℝ) / log (log (N : ℝ))) := by
  filter_upwards [divisor_bound, eventually_gt_atTop 0] with N hN hN0
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  rw [Real.rpow_def_of_pos hNr]
  have e : log (N : ℝ) * ((9 / 5 : ℝ) / log (log (N : ℝ)))
      = (9 / 5 : ℝ) * log (N : ℝ) / log (log (N : ℝ)) := by ring
  rw [e]
  apply gamma_le_of_div N α _ (Real.exp_pos _).le
  intro m hm0 hmN
  apply hN m hm0
  calc m ≤ N := hmN.le
    _ = N ^ 1 := (pow_one N).symm
    _ ≤ N ^ 2 := Nat.pow_le_pow_right hN0 (by norm_num)

end OMA.P219587

theorem OMA.solution : type_of% @OMA.S_mo_219587.main := by
  intro α hα
  have hα0 : (0 : ℝ) < α := by linarith
  refine ⟨Real.log 2 / (8 * α), 9 / 5, ?_, by norm_num, ?_⟩
  · have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  · obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      ((OMA.P219587.lower_main α hα).and (OMA.P219587.upper_main α))
    exact ⟨N₁, fun N hN => hN₁ N hN⟩
