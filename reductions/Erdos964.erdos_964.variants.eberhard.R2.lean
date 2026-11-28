import FormalConjectures.ErdosProblems.«964»

-- Reduction Erdos964.erdos_964.variants.eberhard.R2 of Erdős Problem 964 — eberhard
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Eberhard, arXiv:2505.00727. Compared with R1 / R1.H1.R1, the CRT normalization, the
removal of the prime threshold T (sieving out primes up to T by a CRT substitution) and the
pigeonhole choice of the winning pair are all proved here. What remains is the bare
Goldston-Graham-Pintz-Yildirim statement (H1: for an admissible triple of linear forms, at
arbitrarily large z some two of the three values are products of two distinct primes) and
Eberhard's elementary choice of coefficients (H2). -/

namespace OMA.R_Erdos964_erdos_964_variants_eberhard_R2

open Finset
open scoped ArithmeticFunction.sigma

lemma linear_residue (a m t u : ℕ) (hm : 0 < m) (ha : a.Coprime m) :
    ∃ x : ℕ, a*x+t ≡ u [MOD m] := by
  letI : NeZero m := ⟨hm.ne'⟩
  let w : ZMod m := (a : ZMod m)⁻¹ * ((u:ZMod m)-t)
  refine ⟨w.val,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  dsimp [w]
  rw [← mul_assoc,ZMod.coe_mul_inv_eq_one a ha,one_mul]
  ring

lemma difference {p a b x : ℕ} (hp : p.Prime)
    (h₁ : p ∣ a*x+1) (h₂ : p ∣ b*x+1) : a ≡ b [MOD p] := by
  letI : Fact p.Prime := ⟨hp⟩
  have h1 := (ZMod.natCast_eq_zero_iff _ _).2 h₁
  have h2 := (ZMod.natCast_eq_zero_iff _ _).2 h₂
  push_cast at h1 h2
  have hn : (x:ZMod p) ≠ 0 := fun e => by simp [e] at h1
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  apply mul_right_cancel₀ hn
  linear_combination h1 - h2

theorem normalize :
  ∀ A r : Fin 3 → ℕ, ((∀ i, 0 < A i ∧ 0 < r i ∧ (r i).Coprime (A i)) ∧ StrictMono A ∧
     (∀ i j, i ≠ j → (r i).Coprime (r j) ∧
       (r i).Coprime (if A i > A j then A i - A j else A j - A i))) →
    ∃ M x : ℕ, ∃ a b : Fin 3 → ℕ, 0 < M ∧
      (∀ i, 0 < a i ∧ 0 < b i) ∧
      (∀ i j, i ≠ j → a i * b j ≠ a j * b i) ∧
      (∀ p : ℕ, p.Prime → ∃ z : ℕ, ∀ i, ¬p ∣ a i*z+b i) ∧
      ∀ i z, A i*(M*z+x)+1 = r i*(a i*z+b i) := by
  classical
  intro A r h
  choose residues hr using fun i => linear_residue (A i) (r i^2) 1 (r i)
    (by have := (h.1 i).2.1; positivity) ((h.1 i).2.2.symm.pow_right 2)
  let sol := Nat.chineseRemainderOfFinset residues (fun i => r i ^ 2) univ
    (fun i _ => pow_ne_zero _ (h.1 i).2.1.ne')
    (fun i _ j _ hij => (((h.2.2 i j hij).1.pow_left 2).pow_right 2))
  let x : ℕ := sol.val
  have hx (i) : A i*x+1 ≡ r i [MOD r i^2] :=
    (((sol.prop i (mem_univ _)).mul_left (A i)).add_right 1).trans (hr i)
  let M := ∏ i, r i^2
  have hM : 0 < M := prod_pos fun i _ => pow_pos (h.1 i).2.1 _
  have hdM (i) : r i ∣ M :=
    (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (dvd_prod_of_mem _ (mem_univ i))
  let a := fun i => A i*M / r i
  let b := fun i => (A i*x+1)/r i
  have ha (i) : r i * a i = A i*M :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right (hdM i) _)
  have hb (i) : r i * b i = A i*x+1 :=
    Nat.mul_div_cancel' (((hx i).dvd_iff (dvd_pow_self _ (by decide : 2 ≠ 0))).mpr dvd_rfl)
  have hid (i : Fin 3) (z : ℕ) : A i*(M*z+x)+1 = r i*(a i*z+b i) := by
    calc
      _ = (A i*M)*z+(A i*x+1) := by ring
      _ = _ := by rw [← ha,← hb]; ring
  refine ⟨M,x,a,b,hM,?_,?_,?_,hid⟩
  · intro i
    constructor
    · by_contra! he
      have hz : a i = 0 := by omega
      have e := ha i
      rw [hz,Nat.mul_zero] at e
      exact (Nat.mul_pos (h.1 i).1 hM).ne' e.symm
    · by_contra! he
      have hz : b i = 0 := by omega
      have e := hb i
      rw [hz,Nat.mul_zero] at e
      omega
  · intro i j hij he
    have e : (r i*a i)*(r j*b j) = (r j*a j)*(r i*b i) := by
      calc
        _ = r i*r j*(a i*b j) := by ring
        _ = _ := by rw [he]; ring
    rw [ha,ha,hb,hb] at e
    have eq : A i*M = A j*M := by nlinarith only [e]
    exact hij (h.2.1.injective (Nat.eq_of_mul_eq_mul_right hM eq))
  · intro p hp
    by_cases pm : p ∣ M
    · obtain ⟨j,_,hj⟩ := (hp.prime.dvd_finsetProd_iff _).mp pm
      have pr : p ∣ r j := hp.dvd_of_dvd_pow hj
      refine ⟨0,fun i => ?_⟩
      simp only [mul_zero,zero_add]
      intro pi
      by_cases ij : j=i
      · subst i
        have hb1 : b j ≡ 1 [MOD r j] := by
          apply Nat.ModEq.mul_left_cancel' (h.1 j).2.1.ne'
          simpa only [ha,hb,pow_two,mul_one] using (hx j)
        exact hp.not_dvd_one ((hb1.dvd_iff pr).mp pi)
      · have di : p ∣ A i*x+1 := hb i ▸ dvd_mul_of_dvd_right pi (r i)
        have dj : p ∣ A j*x+1 := hb j ▸ dvd_mul_of_dvd_left pr (b j)
        have eq := difference hp dj di
        apply hp.ne_one (Nat.eq_one_of_dvd_coprimes (h.2.2 j i ij).2 pr ?_)
        split
        · exact eq.symm.dvd'
        · exact eq.dvd'
    · obtain ⟨z,hz⟩ := linear_residue M p x 0 hp.pos (hp.coprime_iff_not_dvd.mpr pm).symm
      refine ⟨z,fun i pi => ?_⟩
      have d : p ∣ A i*(M*z+x)+1 := hid i z ▸ dvd_mul_of_dvd_right pi (r i)
      have one : A i*(M*z+x)+1 ≡ 1 [MOD p] := by
        simpa using (hz.mul_left (A i)).add_right 1
      exact hp.not_dvd_one ((one.dvd_iff dvd_rfl).mp d)

lemma prime_coprime_of_lt {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (h : m < p) :
    m.Coprime p :=
  Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => absurd (Nat.le_of_dvd hm hd)
    (not_le.2 h))

lemma card_mul_E2 {m p s : ℕ} (hm : 0 < m) (hp : p.Prime) (hs : s.Prime)
    (hps : p ≠ s) (hmp : m < p) (hms : m < s) :
    (m * (p * s)).divisors.card = 4 * m.divisors.card := by
  have h1 : m.Coprime (p * s) :=
    Nat.Coprime.mul_right (prime_coprime_of_lt hm hp hmp) (prime_coprime_of_lt hm hs hms)
  have h2 : p.Coprime s := (Nat.coprime_primes hp hs).2 hps
  rw [Nat.Coprime.card_divisors_mul h1, Nat.Coprime.card_divisors_mul h2,
    Nat.Prime.divisors hp, Nat.Prime.divisors hs]
  rw [Finset.card_pair hp.one_lt.ne, Finset.card_pair hs.one_lt.ne]
  ring

theorem of_sieve_coeffs (hS : (∀ A r : Fin 3 → ℕ, ((∀ i, 0 < A i ∧ 0 < r i ∧ (r i).Coprime (A i)) ∧ StrictMono A ∧
     (∀ i j, i ≠ j → (r i).Coprime (r j) ∧
       (r i).Coprime (if A i > A j then A i - A j else A j - A i))) →
    ∀ T : ℕ, ∃ i j : Fin 3, i < j ∧
      {x : ℕ | ∀ l ∈ ({i, j} : Finset (Fin 3)), ∃ p s : ℕ,
        p.Prime ∧ s.Prime ∧ p ≠ s ∧ T < p ∧ T < s ∧ A l * x + 1 = r l * (p * s)}.Infinite)) (hC : (∀ q : ℚ, 0 < q → ∃ A r : Fin 3 → ℕ, ∃ U V : Fin 3 → Fin 3 → ℕ, ((∀ i, 0 < A i ∧ 0 < r i ∧ (r i).Coprime (A i)) ∧ StrictMono A ∧
     (∀ i j, i ≠ j → (r i).Coprime (r j) ∧
       (r i).Coprime (if A i > A j then A i - A j else A j - A i))) ∧
    ∀ i j, i < j → 0 < U i j ∧ 0 < V i j ∧
      (∀ x : ℕ, U i j * (A i * x + 1) = V i j * (A j * x + 1) + 1) ∧
      (((U i j * r i).divisors.card : ℚ) / (V i j * r j).divisors.card) = q)) :
    type_of% @Erdos964.erdos_964.variants.eberhard := by
  classical
  intro q hq
  obtain ⟨A, r, U, V, hadm, hcoef⟩ := hC q hq
  let T : ℕ := ∑ i : Fin 3, ∑ j : Fin 3, (U i j * r i + V i j * r j)
  have hT : ∀ i j, U i j * r i ≤ T ∧ V i j * r j ≤ T := by
    intro i j
    have hi : (∑ j' : Fin 3, (U i j' * r i + V i j' * r j')) ≤ T :=
      Finset.single_le_sum (f := fun i => ∑ j : Fin 3, (U i j * r i + V i j * r j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hj : U i j * r i + V i j * r j ≤ ∑ j' : Fin 3, (U i j' * r i + V i j' * r j') :=
      Finset.single_le_sum (f := fun j => U i j * r i + V i j * r j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  obtain ⟨i, j, hij, hinf⟩ := hS A r hadm T
  obtain ⟨hU, hV, hrel, hq'⟩ := hcoef i j hij
  have hAj := (hadm.1 j).1
  have hri := (hadm.1 i).2.1
  have hrj := (hadm.1 j).2.1
  let f : ℕ → ℕ := fun x => V i j * (A j * x + 1)
  have hf : Function.Injective f := by
    intro x y h
    have := Nat.eq_of_mul_eq_mul_left hV h
    exact Nat.eq_of_mul_eq_mul_left hAj (by omega)
  refine (hinf.image hf.injOn).mono ?_
  rintro n ⟨x, hx, rfl⟩
  obtain ⟨p, s, hp, hs, hps, hTp, hTs, hi⟩ := hx i (by simp)
  obtain ⟨P, S, hP, hS', hPS, hTP, hTS, hj⟩ := hx j (by simp)
  have e1 : f x + 1 = U i j * r i * (p * s) := by
    simp only [f]; rw [← hrel, hi]; ring
  have e0 : f x = V i j * r j * (P * S) := by
    simp only [f]; rw [hj]; ring
  have hu0 : 0 < U i j * r i := Nat.mul_pos hU hri
  have hv0 : 0 < V i j * r j := Nat.mul_pos hV hrj
  refine ⟨Nat.mul_pos hV (Nat.succ_pos _), ?_⟩
  have hqR : (((U i j * r i).divisors.card : ℝ) / (V i j * r j).divisors.card) = (q : ℝ) := by
    rw [← hq']; push_cast; rfl
  have hc1 := card_mul_E2 hu0 hp hs hps (lt_of_le_of_lt (hT i j).1 hTp) (lt_of_le_of_lt (hT i j).1 hTs)
  have hc0 := card_mul_E2 hv0 hP hS' hPS (lt_of_le_of_lt (hT i j).2 hTP) (lt_of_le_of_lt (hT i j).2 hTS)
  rw [Erdos964.tauRatio, ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply,
    e1, e0, hc1, hc0, ← hqR]
  have hpos : (0 : ℝ) < ((V i j * r j).divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 hv0.ne'⟩
  push_cast
  field_simp


lemma thresh (hw : (∀ a b : Fin 3 → ℕ, (∀ i, 0 < a i ∧ 0 < b i) →
    (∀ i j, i ≠ j → a i * b j ≠ a j * b i) →
    (∀ p : ℕ, p.Prime → ∃ z : ℕ, ∀ i, ¬p ∣ a i * z + b i) →
    ∀ N : ℕ, ∃ z : ℕ, N ≤ z ∧ ∃ i j : Fin 3, i ≠ j ∧ ∃ p s P S : ℕ,
      p.Prime ∧ s.Prime ∧ p ≠ s ∧ P.Prime ∧ S.Prime ∧ P ≠ S ∧
      a i * z + b i = p * s ∧ a j * z + b j = P * S)) : (∀ a b : Fin 3 → ℕ, (∀ i, 0 < a i ∧ 0 < b i) →
    (∀ i j, i ≠ j → a i * b j ≠ a j * b i) →
    (∀ p : ℕ, p.Prime → ∃ z : ℕ, ∀ i, ¬p ∣ a i * z + b i) →
    ∀ T : ℕ, ∃ i j : Fin 3, i < j ∧
      {z : ℕ | ∀ l ∈ ({i, j} : Finset (Fin 3)), ∃ p s : ℕ,
        p.Prime ∧ s.Prime ∧ p ≠ s ∧ T < p ∧ T < s ∧ a l * z + b l = p * s}.Infinite) := by
  classical
  intro a b hpos hdist hadm T
  have hex : ∀ p : ℕ, ∃ z : ℕ, ¬p.Prime ∨ ∀ i, ¬p ∣ a i * z + b i := fun p => by
    by_cases hp : p.Prime
    · obtain ⟨z, hz⟩ := hadm p hp
      exact ⟨z, Or.inr hz⟩
    · exact ⟨0, Or.inl hp⟩
  choose zp hzp0 using hex
  have hzp : ∀ p, p.Prime → ∀ i, ¬p ∣ a i * zp p + b i := fun p hp =>
    (hzp0 p).resolve_left (not_not.2 hp)
  let Ps : Finset ℕ := (Finset.range (T + 1)).filter Nat.Prime
  let P : ℕ := ∏ p ∈ Ps, p
  have hP : 0 < P := Finset.prod_pos (fun p hp => (Finset.mem_filter.1 hp).2.pos)
  let sol := Nat.chineseRemainderOfFinset (fun p => zp p) id Ps
    (fun p hp => (Finset.mem_filter.1 hp).2.ne_zero)
    (fun p hp q hq hpq => (Nat.coprime_primes (Finset.mem_filter.1 hp).2
      (Finset.mem_filter.1 hq).2).2 hpq)
  let z0 : ℕ := sol.val
  have hz0 : ∀ p ∈ Ps, z0 ≡ zp p [MOD p] := fun p hp => sol.prop p hp
  have hb' : ∀ p ∈ Ps, ∀ i, ¬p ∣ a i * z0 + b i := by
    intro p hp i hd
    apply hzp p (Finset.mem_filter.1 hp).2 i
    have e : a i * z0 + b i ≡ a i * zp p + b i [MOD p] := ((hz0 p hp).mul_left _).add_right _
    exact (e.dvd_iff dvd_rfl).1 hd
  have hsmall : ∀ p, p.Prime → p ≤ T → p ∈ Ps := fun p hp hT =>
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩
  have hPdvd : ∀ p, p.Prime → p ∣ P → p ∈ Ps := by
    intro p hp hd
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).1 hd
    have := (Nat.prime_dvd_prime_iff_eq hp (Finset.mem_filter.1 hq).2).1 hpq
    subst this
    exact hq
  let a' : Fin 3 → ℕ := fun i => a i * P
  let b' : Fin 3 → ℕ := fun i => a i * z0 + b i
  have key : ∀ i w, a' i * w + b' i = a i * (P * w + z0) + b i := by
    intro i w; simp only [a', b']; ring
  have hpos' : ∀ i, 0 < a' i ∧ 0 < b' i := fun i =>
    ⟨Nat.mul_pos (hpos i).1 hP, by have := (hpos i).2; simp only [b']; omega⟩
  have hdist' : ∀ i j, i ≠ j → a' i * b' j ≠ a' j * b' i := by
    intro i j hij he
    apply hdist i j hij
    apply Nat.eq_of_mul_eq_mul_left hP
    simp only [a', b'] at he
    zify at he ⊢
    linear_combination he
  have hadm' : ∀ p : ℕ, p.Prime → ∃ z : ℕ, ∀ i, ¬p ∣ a' i * z + b' i := by
    intro p hp
    by_cases hpP : p ∣ P
    · refine ⟨0, fun i => ?_⟩
      simp only [mul_zero, zero_add]
      exact hb' p (hPdvd p hp hpP) i
    · obtain ⟨w, hw⟩ := linear_residue P p z0 (zp p) hp.pos
        ((hp.coprime_iff_not_dvd.2 hpP).symm)
      refine ⟨w, fun i hd => hzp p hp i ?_⟩
      rw [key] at hd
      exact (((hw.mul_left (a i)).add_right (b i)).dvd_iff dvd_rfl).1 hd
  have hlarge : ∀ i w q, q.Prime → q ∣ a' i * w + b' i → T < q := by
    intro i w q hq hd
    by_contra hle
    push Not at hle
    have hqP : q ∣ P := Finset.dvd_prod_of_mem _ (hsmall q hq hle)
    have h1 : q ∣ a' i * w := Dvd.dvd.mul_right (Dvd.dvd.mul_left hqP (a i)) w
    exact hb' q (hsmall q hq hle) i ((Nat.dvd_add_right h1).1 hd)
  have hfac : ∀ i w p s, p.Prime → s.Prime → a' i * w + b' i = p * s → T < p ∧ T < s :=
    fun i w p s hp hs he => ⟨hlarge i w p hp (he ▸ dvd_mul_right p s),
      hlarge i w s hs (he ▸ dvd_mul_left s p)⟩
  let S : Fin 3 → Fin 3 → Set ℕ := fun i j => {w | ∀ l ∈ ({i, j} : Finset (Fin 3)), ∃ p s : ℕ,
    p.Prime ∧ s.Prime ∧ p ≠ s ∧ T < p ∧ T < s ∧ a' l * w + b' l = p * s}
  have hcover : ∀ N, ∃ w, N ≤ w ∧ ∃ i j, i < j ∧ w ∈ S i j := by
    intro N
    obtain ⟨w, hNw, i, j, hij, p, s, P1, S1, hp, hs, hps, hP1, hS1, hPS, e1, e2⟩ :=
      hw a' b' hpos' hdist' hadm' N
    obtain ⟨t1, t2⟩ := hfac i w p s hp hs e1
    obtain ⟨t3, t4⟩ := hfac j w P1 S1 hP1 hS1 e2
    refine ⟨w, hNw, ?_⟩
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨i, j, h, fun l hl => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact ⟨p, s, hp, hs, hps, t1, t2, e1⟩
      · exact ⟨P1, S1, hP1, hS1, hPS, t3, t4, e2⟩
    · refine ⟨j, i, h, fun l hl => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact ⟨P1, S1, hP1, hS1, hPS, t3, t4, e2⟩
      · exact ⟨p, s, hp, hs, hps, t1, t2, e1⟩
  have hpig : ∃ i j, i < j ∧ (S i j).Infinite := by
    by_contra hcon
    push Not at hcon
    have hfin : (⋃ i, ⋃ j, ⋃ (_ : i < j), S i j).Finite :=
      Set.finite_iUnion fun i => Set.finite_iUnion fun j => Set.finite_iUnion fun h => hcon i j h
    obtain ⟨N, hN⟩ := hfin.bddAbove
    obtain ⟨w, hw, i, j, hij, hm⟩ := hcover (N + 1)
    have := hN (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hij, hm⟩⟩⟩)
    omega
  obtain ⟨i, j, hij, hinf⟩ := hpig
  refine ⟨i, j, hij, ?_⟩
  have hf : Function.Injective (fun w : ℕ => P * w + z0) := fun x y h =>
    Nat.eq_of_mul_eq_mul_left hP (Nat.add_right_cancel h)
  refine (hinf.image hf.injOn).mono ?_
  rintro z ⟨w, hw, rfl⟩ l hl
  obtain ⟨p, s, h1, h2, h3, h4, h5, h6⟩ := hw l hl
  exact ⟨p, s, h1, h2, h3, h4, h5, (key l w).symm.trans h6⟩

lemma sieve_of (hw : (∀ a b : Fin 3 → ℕ, (∀ i, 0 < a i ∧ 0 < b i) →
    (∀ i j, i ≠ j → a i * b j ≠ a j * b i) →
    (∀ p : ℕ, p.Prime → ∃ z : ℕ, ∀ i, ¬p ∣ a i * z + b i) →
    ∀ N : ℕ, ∃ z : ℕ, N ≤ z ∧ ∃ i j : Fin 3, i ≠ j ∧ ∃ p s P S : ℕ,
      p.Prime ∧ s.Prime ∧ p ≠ s ∧ P.Prime ∧ S.Prime ∧ P ≠ S ∧
      a i * z + b i = p * s ∧ a j * z + b j = P * S)) : (∀ A r : Fin 3 → ℕ, ((∀ i, 0 < A i ∧ 0 < r i ∧ (r i).Coprime (A i)) ∧ StrictMono A ∧
     (∀ i j, i ≠ j → (r i).Coprime (r j) ∧
       (r i).Coprime (if A i > A j then A i - A j else A j - A i))) →
    ∀ T : ℕ, ∃ i j : Fin 3, i < j ∧
      {x : ℕ | ∀ l ∈ ({i, j} : Finset (Fin 3)), ∃ p s : ℕ,
        p.Prime ∧ s.Prime ∧ p ≠ s ∧ T < p ∧ T < s ∧ A l * x + 1 = r l * (p * s)}.Infinite) := by
  intro A r h T
  obtain ⟨M,x,a,b,hM,hpos,hdist,hadm,hid⟩ := normalize A r h
  obtain ⟨i,j,hij,hInf⟩ := thresh hw a b hpos hdist hadm T
  refine ⟨i,j,hij,?_⟩
  let f (z : ℕ) := M*z+x
  have hf : Function.Injective f := fun z w he =>
    Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel he)
  apply (hInf.image hf.injOn).mono
  rintro y ⟨z,hz,rfl⟩ l hl
  obtain ⟨p,s,hp,hs,hps,hT,hT',he⟩ := hz l hl
  exact ⟨p,s,hp,hs,hps,hT,hT',(hid l z).trans (congrArg (r l * ·) he)⟩

/-- Goldston-Graham-Pintz-Yildirim (2009), bare form: for three admissible linear forms with
distinct roots, at arbitrarily large `z` two of the three values are products of two distinct
primes. -/
def H1 : Prop :=
  ∀ a b : Fin 3 → ℕ, (∀ i, 0 < a i ∧ 0 < b i) →
    (∀ i j, i ≠ j → a i * b j ≠ a j * b i) →
    (∀ p : ℕ, p.Prime → ∃ z : ℕ, ∀ i, ¬p ∣ a i * z + b i) →
    ∀ N : ℕ, ∃ z : ℕ, N ≤ z ∧ ∃ i j : Fin 3, i ≠ j ∧ ∃ p s P S : ℕ,
      p.Prime ∧ s.Prime ∧ p ≠ s ∧ P.Prime ∧ S.Prime ∧ P ≠ S ∧
      a i * z + b i = p * s ∧ a j * z + b j = P * S

/-- Eberhard's choice of coefficients. -/
def H2 : Prop :=
  ∀ q : ℚ, 0 < q → ∃ A r : Fin 3 → ℕ, ∃ U V : Fin 3 → Fin 3 → ℕ, ((∀ i, 0 < A i ∧ 0 < r i ∧ (r i).Coprime (A i)) ∧ StrictMono A ∧
     (∀ i j, i ≠ j → (r i).Coprime (r j) ∧
       (r i).Coprime (if A i > A j then A i - A j else A j - A i))) ∧
    ∀ i j, i < j → 0 < U i j ∧ 0 < V i j ∧
      (∀ x : ℕ, U i j * (A i * x + 1) = V i j * (A j * x + 1) + 1) ∧
      (((U i j * r i).divisors.card : ℚ) / (V i j * r j).divisors.card) = q

theorem main : H1 → H2 → type_of% @Erdos964.erdos_964.variants.eberhard := fun h1 h2 =>
  of_sieve_coeffs (sieve_of h1) h2

end OMA.R_Erdos964_erdos_964_variants_eberhard_R2
