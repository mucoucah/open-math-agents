import FormalConjectures.ErdosProblems.«824»
import Mathlib

-- Problem: Erdős Problem 824 — pollack pomerance
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/824.lean:82 (declaration Erdos824.erdos_824.variants.pollack_pomerance)
-- Credit: Combinatorial cancellation, smooth-value encoding, and power-of-two scale selection
-- adapted and sharpened from Steve Digital PR #6019 (reductions/Erdos824.erdos_824.variants.pollack_pomerance.R1.lean)
-- and PR #6740 (proofs/Erdos824.erdos_824.variants.pollack_pomerance.R1.H2.lean).

open Filter Finset Erdos824
open scoped ArithmeticFunction.sigma

namespace OMA.PollackPomerance

private lemma pow_le_three_pow_mul_factorial (s : ℕ) : s ^ s ≤ 3 ^ s * s.factorial := by
  induction s with
  | zero => simp
  | succ s ih =>
    by_cases hs : s = 0
    · subst hs; decide
    · have hpow : (s + 1) ^ s ≤ 3 * s ^ s := by
        have hbin : (s + 1) ^ s = ∑ k ∈ range (s + 1), s.choose k * s ^ (s - k) := by
          rw [add_comm, add_pow]
          apply sum_congr rfl
          intro k _
          rw [one_pow, one_mul, mul_comm]
        have hterm : ∀ k ∈ range (s + 1), s.choose k * s ^ (s - k) * k.factorial ≤ s ^ s := by
          intro k hk
          have hks : k ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have h1 : s.choose k * k.factorial = s.descFactorial k := by
            rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
          have h2 : s.descFactorial k ≤ s ^ k := Nat.descFactorial_le_pow s k
          calc s.choose k * s ^ (s - k) * k.factorial
              = (s.choose k * k.factorial) * s ^ (s - k) := by ring
            _ = s.descFactorial k * s ^ (s - k) := by rw [h1]
            _ ≤ s ^ k * s ^ (s - k) := Nat.mul_le_mul_right _ h2
            _ = s ^ (k + (s - k)) := (pow_add s k (s - k)).symm
            _ = s ^ s := by rw [Nat.add_sub_of_le hks]
        have hrec : ∀ k : ℕ, k ≠ 0 → 2 ^ (k - 1) ≤ k.factorial := by
          intro k hk
          induction k with
          | zero => contradiction
          | succ m ihm =>
            cases m with
            | zero => simp
            | succ m =>
              rw [Nat.factorial_succ]
              have h2 : 2 ≤ m + 2 := by omega
              have h3 : 2 ^ m ≤ (m + 1).factorial := ihm (by omega)
              calc 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
                _ ≤ (m + 2) * (m + 1).factorial := Nat.mul_le_mul h2 h3
        have h2pow : 2 ^ s * (s + 1) ^ s ≤ 3 * 2 ^ s * s ^ s := by
          rw [hbin, mul_sum]
          have hle : ∑ k ∈ range (s + 1), 2 ^ s * (s.choose k * s ^ (s - k)) ≤
              ∑ k ∈ range (s + 1), (if k = 0 then 2 ^ s else 2 ^ (s + 1 - k)) * s ^ s := by
            apply sum_le_sum
            intro k hk
            have hks : k ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hk)
            by_cases hk0 : k = 0
            · subst hk0; simp
            · simp only [hk0, ↓reduceIte]
              have hfac := hrec k hk0
              have hsplit : 2 ^ s = 2 ^ (s + 1 - k) * 2 ^ (k - 1) := by
                rw [← pow_add]; congr 1; omega
              have ht := hterm k hk
              calc 2 ^ s * (s.choose k * s ^ (s - k))
                  = 2 ^ (s + 1 - k) * (2 ^ (k - 1) * (s.choose k * s ^ (s - k))) := by
                      rw [hsplit]; ring
                _ ≤ 2 ^ (s + 1 - k) * (k.factorial * (s.choose k * s ^ (s - k))) :=
                      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hfac)
                _ = 2 ^ (s + 1 - k) * (s.choose k * s ^ (s - k) * k.factorial) := by ring
                _ ≤ 2 ^ (s + 1 - k) * s ^ s := Nat.mul_le_mul_left _ ht
          refine hle.trans ?_
          rw [← sum_mul]
          apply Nat.mul_le_mul_right
          have hgeo : ∑ k ∈ range (s + 1), (if k = 0 then 2 ^ s else 2 ^ (s + 1 - k)) ≤
              3 * 2 ^ s := by
            rw [Finset.sum_range_succ']
            simp only [↓reduceIte, Nat.succ_ne_zero]
            have hsub : ∑ k ∈ range s, 2 ^ (s + 1 - (k + 1)) ≤ 2 * 2 ^ s := by
              have h1 : ∑ k ∈ range s, 2 ^ (s - k) < 2 ^ (s + 1) := by
                have hrev : ∑ k ∈ range s, 2 ^ (s - k) ≤ ∑ j ∈ range (s + 1), 2 ^ j := by
                  have hbij : ∑ k ∈ range s, 2 ^ (s - k) = ∑ j ∈ Icc 1 s, 2 ^ j := by
                    apply Finset.sum_bij (fun k _ => s - k)
                    · intro k hk; rw [mem_range] at hk; rw [mem_Icc]; omega
                    · intro a ha b hb hab; rw [mem_range] at ha hb; omega
                    · intro j hj; rw [mem_Icc] at hj
                      exact ⟨s - j, mem_range.mpr (by omega), by omega⟩
                    · intro _ _; rfl
                  rw [hbij]
                  apply sum_le_sum_of_subset
                  intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
                have hgeom : ∑ j ∈ range (s + 1), 2 ^ j = 2 ^ (s + 1) - 1 := by
                  induction s with
                  | zero => decide
                  | succ m ihm =>
                    rw [sum_range_succ, ihm, pow_succ]
                    have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
                    omega
                rw [hgeom] at hrev
                have : 1 ≤ 2 ^ (s + 1) := Nat.one_le_pow _ _ (by decide)
                omega
              have heq : ∑ k ∈ range s, 2 ^ (s + 1 - (k + 1)) = ∑ k ∈ range s, 2 ^ (s - k) := by
                apply sum_congr rfl; intro k _; congr 1; omega
              rw [heq]
              rw [pow_succ'] at h1
              omega
            omega
          exact hgeo
        exact Nat.le_of_mul_le_mul_left (by simpa [mul_assoc] using h2pow) (Nat.two_pow_pos s)
      calc (s + 1) ^ (s + 1) = (s + 1) * (s + 1) ^ s := by rw [pow_succ']
        _ ≤ (s + 1) * (3 * s ^ s) := Nat.mul_le_mul_left _ hpow
        _ ≤ (s + 1) * (3 * (3 ^ s * s.factorial)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
        _ = 3 ^ (s + 1) * (s + 1).factorial := by
            rw [pow_succ', Nat.factorial_succ]; ring

private lemma choose_le_pow_of_le (n s B : ℕ) (hs : 0 < s) (hB : 3 * n ≤ B * s) :
    n.choose s ≤ B ^ s := by
  have h1 : s ^ s * n.choose s ≤ (3 * n) ^ s := by
    calc s ^ s * n.choose s
        ≤ (3 ^ s * s.factorial) * n.choose s :=
          Nat.mul_le_mul_right _ (pow_le_three_pow_mul_factorial s)
      _ = 3 ^ s * (s.factorial * n.choose s) := by ring
      _ = 3 ^ s * n.descFactorial s := by rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ 3 ^ s * n ^ s := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n s)
      _ = (3 * n) ^ s := (mul_pow 3 n s).symm
  have h2 : (3 * n) ^ s ≤ B ^ s * s ^ s := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hB s
  exact Nat.le_of_mul_le_mul_left (by simpa [mul_comm] using h1.trans h2) (Nat.pow_pos hs)

private lemma choose_mono_half {n j s : ℕ} (hjs : j ≤ s) (h2s : 2 * s ≤ n) :
    n.choose j ≤ n.choose s := by
  induction hjs with
  | refl => exact le_rfl
  | @step m hjm ih =>
    have hm : 2 * m + 1 ≤ n := by omega
    have hstep : n.choose m ≤ n.choose (m + 1) := by
      have hrec := Nat.choose_succ_right_eq n m
      have hle : m + 1 ≤ n - m := by omega
      have hmul : n.choose m * (m + 1) ≤ n.choose (m + 1) * (m + 1) := by
        rw [← hrec]
        exact Nat.mul_le_mul_left _ hle
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos m)
    exact ih.trans hstep

private lemma small_sets_sharp (P : Finset ℕ) (s B : ℕ) (hs : 0 < s) (h2s : 2 * s ≤ P.card)
    (hB : 3 * P.card ≤ B * s) :
    (P.powerset.filter (fun S => S.card ≤ s)).card ≤ (s + 1) * B ^ s := by
  have hsub : P.powerset.filter (fun S => S.card ≤ s) ⊆
      (range (s + 1)).biUnion (fun j => P.powersetCard j) := by
    intro S hS
    obtain ⟨hSP, hSc⟩ := mem_filter.mp hS
    exact mem_biUnion.mpr ⟨S.card, mem_range.mpr (Nat.lt_succ_of_le hSc),
      mem_powersetCard.mpr ⟨mem_powerset.mp hSP, rfl⟩⟩
  calc (P.powerset.filter (fun S => S.card ≤ s)).card
      ≤ ((range (s + 1)).biUnion (fun j => P.powersetCard j)).card := card_le_card hsub
    _ ≤ ∑ j ∈ range (s + 1), (P.powersetCard j).card := card_biUnion_le
    _ = ∑ j ∈ range (s + 1), P.card.choose j := by
        apply sum_congr rfl; intro j _; exact card_powersetCard j P
    _ ≤ ∑ _j ∈ range (s + 1), B ^ s := by
        apply sum_le_sum; intro j hj
        exact (choose_mono_half (Nat.lt_succ_iff.mp (mem_range.mp hj)) h2s).trans
          (choose_le_pow_of_le P.card s B hs hB)
    _ = (s + 1) * B ^ s := by simp

private lemma primes_of_product {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have h := hS p (mem_insert_self ..)
    have hr : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (mem_insert_of_mem hq)
    rw [prod_insert hp, Nat.primeFactors_mul h.ne_zero
      (Finset.prod_ne_zero_iff.mpr (fun q hq => (hr q hq).ne_zero)), ih hr, h.primeFactors]
    simp

private lemma cancel_count_sharp (x k d B1 B2 : ℕ) (P : Finset ℕ) (F : Finset (Finset ℕ)) (s : ℕ)
    (hdk : d < k) (hd : 0 < d) (h2k : 2 * k ≤ P.card)
    (hB1 : 3 * P.card ≤ B1 * (k - d)) (hB2 : 3 * P.card ≤ B2 * d)
    (hP : ∀ p ∈ P, Nat.Prime p) (hF : F ⊆ P.powersetCard k)
    (hs : ∀ S ∈ F, σ 1 (∏ p ∈ S, p) = s) (hx : ∀ S ∈ F, (∏ p ∈ S, p) < x) :
    F.card ^ 2 ≤ F.card * 2 ^ k * (k - d + 1) * B1 ^ (k - d) +
      (2 * h x + 1) * (d + 1) * B2 ^ d := by
  classical
  let val (S : Finset ℕ) := ∏ p ∈ S, p
  let small (t : ℕ) := P.powerset.filter (fun S => S.card ≤ t)
  let pairs := F ×ˢ F
  let bad := pairs.filter (fun z => d < (z.1 ∩ z.2).card)
  let good := pairs.filter (fun z => (z.1 ∩ z.2).card ≤ d)
  have struc (S : Finset ℕ) (h : S ∈ F) := mem_powersetCard.mp (hF h)
  have primes {S : Finset ℕ} (h : S ⊆ P) : ∀ p ∈ S, Nat.Prime p := fun p hp => hP _ (h hp)
  have pos {S : Finset ℕ} (h : S ⊆ P) : 0 < val S := Finset.prod_pos (fun p hp => (hP _ (h hp)).pos)
  have vsplit (A B : Finset ℕ) : val (A \ B) * val (A ∩ B) = val A := by
    dsimp only [val]
    rw [← prod_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  have cop {S T : Finset ℕ} (hS : S ⊆ P) (hT : T ⊆ P) (hdis : Disjoint S T) :
      (val S).Coprime (val T) := by
    exact Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (hP _ (hS hp)) (hP _ (hT hq))).mpr
        (fun e => Finset.disjoint_left.mp hdis hp (e ▸ hq))
  have valinj {S T : Finset ℕ} (hS : S ⊆ P) (hT : T ⊆ P) (he : val S = val T) : S = T := by
    exact (primes_of_product (primes hS)).symm.trans
      ((congrArg Nat.primeFactors he).trans (primes_of_product (primes hT)))
  have hbad : bad.card ≤ F.card * 2 ^ k * (k - d + 1) * B1 ^ (k - d) := by
    let C := F.sigma (fun S => S.powerset ×ˢ small (k - d))
    have hb : bad.card ≤ C.card := by
      apply card_le_card_of_injOn
        (fun z : Finset ℕ × Finset ℕ =>
          (⟨z.1, z.1 ∩ z.2, z.2 \ z.1⟩ : Σ _ : Finset ℕ, Finset ℕ × Finset ℕ))
      · rintro ⟨S, T⟩ hz
        obtain ⟨h, hI⟩ := mem_filter.mp hz
        obtain ⟨hS, hT⟩ := mem_product.mp h
        have hsize := card_sdiff_add_card_inter T S
        rw [inter_comm T S] at hsize
        have hTcard := (struc T hT).2
        change d < (S ∩ T).card at hI
        exact mem_sigma.mpr ⟨hS, mem_product.mpr ⟨mem_powerset.mpr inter_subset_left,
          mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans (struc T hT).1),
            by change (T \ S).card ≤ k - d; omega⟩⟩⟩
      · rintro ⟨S, T⟩ _ ⟨U, V⟩ _ he
        have hS := congrArg Sigma.fst he
        have hdata := congrArg (fun w : Σ _ : Finset ℕ, Finset ℕ × Finset ℕ => w.2) he
        change S = U at hS
        subst U
        obtain ⟨h1, h2⟩ := Prod.mk.inj hdata
        have hT : T = V := by
          calc T = (T \ S) ∪ (S ∩ T) := by rw [inter_comm S T, sdiff_union_inter]
            _ = (V \ S) ∪ (S ∩ V) := by rw [h1, h2]
            _ = V := by rw [inter_comm S V, sdiff_union_inter]
        rw [hT]
    have hcard : C.card = F.card * 2 ^ k * (small (k - d)).card := by
      dsimp only [C]
      rw [card_sigma]
      calc _ = ∑ _S ∈ F, 2 ^ k * (small (k - d)).card := by
            apply sum_congr rfl; intro S hS
            rw [card_product, card_powerset, (struc S hS).2]
        _ = _ := by simp [mul_assoc]
    rw [hcard] at hb
    have hs1 := small_sets_sharp P (k - d) B1 (by omega) (by omega) hB1
    calc bad.card ≤ F.card * 2 ^ k * (small (k - d)).card := hb
      _ ≤ F.card * 2 ^ k * ((k - d + 1) * B1 ^ (k - d)) := Nat.mul_le_mul_left _ hs1
      _ = F.card * 2 ^ k * (k - d + 1) * B1 ^ (k - d) := by ring
  let out := ((Ico 1 x) ×ˢ (Ico 1 x)).filter (fun z : ℕ × ℕ =>
    z.1 < z.2 ∧ z.1.Coprime z.2 ∧ σ 1 z.1 = σ 1 z.2)
  let allPairs := (out ∪ out.image Prod.swap) ∪ {(1, 1)}
  have htotal : allPairs.card ≤ 2 * h x + 1 := by
    have ha := card_union_le (out ∪ out.image Prod.swap) ({(1, 1)} : Finset (ℕ × ℕ))
    have hb := card_union_le out (out.image Prod.swap)
    have hc : (out.image Prod.swap).card ≤ out.card := card_image_le
    have he : out.card = h x := rfl
    simp only [card_singleton] at ha
    dsimp only [allPairs]
    omega
  have hg : good.card ≤ (2 * h x + 1) * (d + 1) * B2 ^ d := by
    have hg' : good.card ≤ (allPairs ×ˢ small d).card := by
      apply card_le_card_of_injOn (fun z : Finset ℕ × Finset ℕ =>
        ((val (z.1 \ z.2), val (z.2 \ z.1)), z.1 ∩ z.2))
      · rintro ⟨S, T⟩ hz
        obtain ⟨h, hI⟩ := mem_filter.mp hz
        obtain ⟨hS, hT⟩ := mem_product.mp h
        have hsP := (struc S hS).1
        have htP := (struc T hT).1
        have hU : S \ T ⊆ P := sdiff_subset.trans hsP
        have hV : T \ S ⊆ P := sdiff_subset.trans htP
        have hD : S ∩ T ⊆ P := inter_subset_left.trans hsP
        have hc := cop hU hV (by
          rw [Finset.disjoint_left]; intro a ha hb; exact (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1)
        have hU' := cop hU hD (disjoint_sdiff_inter _ _)
        have hV' := cop hV hD (by rw [inter_comm]; exact disjoint_sdiff_inter _ _)
        have htv : val (T \ S) * val (S ∩ T) = val T := by rw [inter_comm]; exact vsplit T S
        have he : σ 1 (val (S \ T)) = σ 1 (val (T \ S)) := by
          apply Nat.eq_of_mul_eq_mul_right (ArithmeticFunction.sigma_pos 1 _ (pos hD).ne')
          rw [← ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hU',
            ← ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hV', vsplit S T, htv]
          exact (hs S hS).trans (hs T hT).symm
        have ub : val (S \ T) ∈ Ico 1 x := mem_Ico.mpr ⟨pos hU,
          (Nat.le_mul_of_pos_right _ (pos hD)).trans_lt (by rw [vsplit]; exact hx S hS)⟩
        have vb : val (T \ S) ∈ Ico 1 x := mem_Ico.mpr ⟨pos hV,
          (Nat.le_mul_of_pos_right _ (pos hD)).trans_lt (by rw [htv]; exact hx T hT)⟩
        refine mem_product.mpr ⟨?_, mem_filter.mpr ⟨mem_powerset.mpr hD, hI⟩⟩
        rcases lt_trichotomy (val (S \ T)) (val (T \ S)) with hlt | eq | hgt
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨ub, vb⟩, hlt, hc, he⟩))
        · have hone : val (T \ S) = 1 := by simpa [eq] using hc
          exact mem_union_right _ (mem_singleton.mpr (Prod.ext (eq.trans hone) hone))
        · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
            ⟨(val (T \ S), val (S \ T)),
              mem_filter.mpr ⟨mem_product.mpr ⟨vb, ub⟩, hgt, hc.symm, he.symm⟩, rfl⟩))
      · rintro ⟨S, T⟩ hz ⟨U, V⟩ hw eq
        have h1 := mem_product.mp (mem_filter.mp hz).1
        have h2 := mem_product.mp (mem_filter.mp hw).1
        obtain ⟨hv, hd'⟩ := Prod.mk.inj eq
        obtain ⟨ha, hb⟩ := Prod.mk.inj hv
        have hs' := valinj (sdiff_subset.trans (struc S h1.1).1) (sdiff_subset.trans (struc U h2.1).1) ha
        have ht' := valinj (sdiff_subset.trans (struc T h1.2).1) (sdiff_subset.trans (struc V h2.2).1) hb
        apply Prod.ext
        · calc S = (S \ T) ∪ (S ∩ T) := (sdiff_union_inter _ _).symm
            _ = (U \ V) ∪ (U ∩ V) := by rw [hs', hd']
            _ = U := sdiff_union_inter _ _
        · calc T = (T \ S) ∪ (S ∩ T) := by rw [inter_comm S T, sdiff_union_inter]
            _ = (V \ U) ∪ (U ∩ V) := by rw [ht', hd']
            _ = V := by rw [inter_comm U V, sdiff_union_inter]
    rw [card_product] at hg'
    have hs2 := small_sets_sharp P d B2 hd (by omega) hB2
    calc good.card ≤ allPairs.card * (small d).card := hg'
      _ ≤ (2 * h x + 1) * ((d + 1) * B2 ^ d) := Nat.mul_le_mul htotal hs2
      _ = (2 * h x + 1) * (d + 1) * B2 ^ d := by ring
  have cover : pairs ⊆ bad ∪ good := by
    intro z hz
    by_cases hI : d < (z.1 ∩ z.2).card
    · exact mem_union_left _ (mem_filter.mpr ⟨hz, hI⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz, by omega⟩)
  have hcard := (card_le_card cover).trans (card_union_le bad good)
  change (F ×ˢ F).card ≤ _ at hcard
  rw [card_product, ← sq] at hcard
  exact hcard.trans (Nat.add_le_add hbad hg)

private lemma smooth_values (N b : ℕ) :
    ((Icc 1 N).filter (fun u => ∀ q ∈ u.primeFactors, q ≤ b)).card ≤
      (Nat.log 2 N + 2) ^ (b + 1) := by
  classical
  let L := Nat.log 2 N + 2
  have hL : 0 < L := by dsimp [L]; omega
  let code (u : ℕ) (i : Fin (b + 1)) : Fin L := ⟨u.factorization i % L, Nat.mod_lt _ hL⟩
  have bound (u p : ℕ) (hu : u ≤ N) : u.factorization p < L := by
    by_cases pp : p.Prime
    · have he : u ≤ p ^ (Nat.log 2 N + 1) :=
        hu.trans ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans
          (Nat.pow_le_pow_left pp.two_le _))
      have hf := Nat.factorization_le_of_le_pow he
      dsimp only [L]
      omega
    · rwa [Nat.factorization_eq_zero_of_not_prime u pp]
  let V := (Icc 1 N).filter (fun u => ∀ q ∈ u.primeFactors, q ≤ b)
  have hc : V.card ≤ (univ : Finset (Fin (b + 1) → Fin L)).card := by
    apply card_le_card_of_injOn code (fun _ _ => mem_univ _)
    intro u hu v hv eq
    obtain ⟨hu, huf⟩ := mem_filter.mp hu
    obtain ⟨hv, hvf⟩ := mem_filter.mp hv
    obtain ⟨hu0, huN⟩ := mem_Icc.mp hu
    obtain ⟨hv0, hvN⟩ := mem_Icc.mp hv
    apply Nat.eq_of_factorization_eq (by omega) (by omega)
    intro p
    by_cases hpb : p ≤ b
    · let i : Fin (b + 1) := ⟨p, by omega⟩
      have hh := congrArg Fin.val (congrFun eq i)
      change u.factorization p % L = v.factorization p % L at hh
      simpa only [Nat.mod_eq_of_lt (bound u p huN), Nat.mod_eq_of_lt (bound v p hvN)] using hh
    · have hpu : p ∉ u.factorization.support := fun hm => hpb (huf p hm)
      have hpv : p ∉ v.factorization.support := fun hm => hpb (hvf p hm)
      rw [Finsupp.notMem_support_iff.mp hpu, Finsupp.notMem_support_iff.mp hpv]
  simpa [V, L] using hc

private lemma choose_blocks (n k b : ℕ) (h : (b + 1) * k ≤ n) : b ^ k ≤ n.choose k := by
  apply Nat.le_of_mul_le_mul_left (c := k.factorial) _ (Nat.factorial_pos _)
  calc k.factorial * b ^ k ≤ k ^ k * b ^ k := Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
    _ = (k * b) ^ k := (mul_pow _ _ _).symm
    _ ≤ (n + 1 - k) ^ k := Nat.pow_le_pow_left (by rw [add_mul, one_mul, mul_comm b k] at h; omega) _
    _ ≤ n.descFactorial k := Nat.pow_sub_le_descFactorial _ _
    _ = _ := Nat.descFactorial_eq_factorial_mul_choose _ _

private lemma plenty_big {t : ℕ} (h : 100 ≤ t) : 10 ^ 20 * (t + 1) ≤ 2 ^ t := by
  induction t, h using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ]
    omega

private lemma numeric_half (K x l t d : ℕ) (ht : 1000000 ≤ t) (hK : K ≤ t)
    (hx : 2 ^ l ≤ x) (hx' : x < 2 ^ (l + 1))
    (hl : 2 ^ (499991 * t) ≤ l) (hl' : l < 2 ^ (499991 * (t + 1)))
    (hd : (50000000000 * t) * d ≤ l - 1) (hd' : l - 1 < (50000000000 * t) * (d + 1)) :
    let y := 2 ^ (10 * t)
    let k := 50000 * d
    0 < d ∧ (y ^ 100000) ^ k < x ∧
    ∀ n : ℕ, n ≤ y ^ 100000 → y ^ 999999 ≤ n ^ 10 →
      2 * k ≤ n ∧ ∃ B1 B2 M : ℕ,
        3 * n ≤ B1 * (k - d) ∧
        3 * n ≤ B2 * d ∧
        (Nat.log 2 (x ^ 2) + 2) ^ (y ^ 49999 + 1) * M ≤ n.choose k ∧
        2 * (2 ^ k * (k - d + 1) * B1 ^ (k - d)) < M ∧
        2 * ((2 * K * x + 1) * (d + 1) * B2 ^ d) < M ^ 2 := by
  have mono {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
  have strict {a b : ℕ} (h : a < b) : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) h
  have ll : 0 < l := (Nat.two_pow_pos _).trans_le hl
  have ht100 : 100 ≤ t := by omega
  have hYpow : (2 ^ (10 * t)) ^ 49999 = 2 ^ (499990 * t) := by rw [← pow_mul]; congr 1; ring
  have hXpow : (2 ^ (10 * t)) ^ 100000 = 2 ^ (1000000 * t) := by rw [← pow_mul]; congr 1; ring
  have ht499 : 2 ^ (499991 * t) = 2 ^ (499990 * t) * 2 ^ t := by
    rw [← pow_add, show 499990 * t + t = 499991 * t by omega]
  have huge := Nat.mul_le_mul_left (2 ^ (499990 * t)) (plenty_big ht100)
  rw [← ht499] at huge
  have hbpos : 0 < 2 ^ (499990 * t) := by positivity
  have hdlow : 1000000 * (2 ^ (499990 * t) + 1) ≤ d := by
    by_contra! bad
    have h1 := Nat.mul_le_mul_left (50000000000 * t)
      (show d + 1 ≤ 1000000 * (2 ^ (499990 * t) + 1) by omega)
    have aux := Nat.mul_le_mul_left t (show 1 ≤ 2 ^ (499990 * t) by omega)
    nlinarith only [hd', h1, hl, huge, Nat.sub_add_cancel ll, aux, hbpos]
  have hdpos : 0 < d := by omega
  have hkl : 50000 * d ≤ l := by
    have hm := Nat.mul_le_mul_right d (show 50000 ≤ 50000000000 * t by omega)
    omega
  have hupper : l < 2 ^ (499991 * t + 499991) := by
    simpa only [Nat.mul_add, Nat.mul_one] using hl'
  have hlog : Nat.log 2 (x ^ 2) ≤ 2 * (l + 1) := by
    have b := Nat.pow_le_pow_left hx'.le 2
    have h := Nat.log_mono_right (b := 2) b
    rw [← pow_mul, Nat.log_pow (by decide)] at h
    omega
  have hbase : Nat.log 2 (x ^ 2) + 2 ≤ 2 ^ (499992 * t) := by
    have hm := mono (show 499991 * t + 499991 + 2 ≤ 499992 * t by omega)
    rw [pow_add] at hm
    norm_num only [Nat.reducePow] at hm
    omega
  dsimp only
  refine ⟨hdpos, ?_, ?_⟩
  · rw [hXpow, ← pow_mul]
    exact (strict (by nlinarith only [hd, Nat.sub_add_cancel ll])).trans_le hx
  intro n hnu hnl
  rw [hXpow] at hnu
  have hnlo : 2 ^ (999999 * t) ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
    convert hnl using 1 <;> rw [← pow_mul, ← pow_mul] <;> congr 1 <;> ring
  have h2k : 2 * (50000 * d) ≤ n := by
    calc 2 * (50000 * d) ≤ 2 * l := Nat.mul_le_mul_left 2 hkl
      _ ≤ 2 * 2 ^ (499991 * t + 499991) := Nat.mul_le_mul_left 2 hupper.le
      _ = 2 ^ (499991 * t + 499992) := by rw [← pow_succ']
      _ ≤ 2 ^ (999999 * t) := mono (by omega)
      _ ≤ n := hnlo
  refine ⟨h2k, 2 ^ (500011 * t), 2 ^ (500011 * t), 2 ^ (500006 * t * (50000 * d)), ?_, ?_, ?_, ?_, ?_⟩
  · calc 3 * n ≤ 4 * 2 ^ (1000000 * t) := by omega
      _ = 2 ^ (1000000 * t + 2) := by rw [pow_add]; norm_num; ring
      _ ≤ 2 ^ (500011 * t + 499990 * t) := mono (by omega)
      _ = 2 ^ (500011 * t) * 2 ^ (499990 * t) := pow_add ..
      _ ≤ 2 ^ (500011 * t) * (50000 * d - d) := Nat.mul_le_mul_left _ (by omega)
  · calc 3 * n ≤ 4 * 2 ^ (1000000 * t) := by omega
      _ = 2 ^ (1000000 * t + 2) := by rw [pow_add]; norm_num; ring
      _ ≤ 2 ^ (500011 * t + 499990 * t) := mono (by omega)
      _ = 2 ^ (500011 * t) * 2 ^ (499990 * t) := pow_add ..
      _ ≤ 2 ^ (500011 * t) * d := Nat.mul_le_mul_left _ (by omega)
  · have hbk : (2 ^ (500007 * t) + 1) * (50000 * d) ≤ n := by
      have h1 : 2 ^ (500007 * t) + 1 ≤ 2 ^ (500007 * t + 1) := by
        rw [pow_succ]; have := Nat.two_pow_pos (500007 * t); omega
      calc _ ≤ 2 ^ (500007 * t + 1) * 2 ^ (499991 * t + 499991) :=
            Nat.mul_le_mul h1 (hkl.trans hupper.le)
        _ = 2 ^ (500007 * t + 1 + (499991 * t + 499991)) := (pow_add ..).symm
        _ ≤ _ := (mono (by omega)).trans hnlo
    have choose := choose_blocks n (50000 * d) (2 ^ (500007 * t)) hbk
    rw [← pow_mul] at choose
    rw [hYpow]
    calc (Nat.log 2 (x ^ 2) + 2) ^ (2 ^ (499990 * t) + 1) * 2 ^ (500006 * t * (50000 * d))
        ≤ (2 ^ (499992 * t)) ^ (2 ^ (499990 * t) + 1) * 2 ^ (500006 * t * (50000 * d)) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase _)
      _ = 2 ^ (499992 * t * (2 ^ (499990 * t) + 1) + 500006 * t * (50000 * d)) := by
          rw [← pow_mul, ← pow_add]
      _ ≤ _ := (mono (by
          have h1 := Nat.mul_le_mul_left t hdlow
          nlinarith only [h1])).trans choose
  · have hkd : 50000 * d - d + 1 ≤ 2 ^ (50000 * d) := by
      have hlt : 50000 * d < 2 ^ (50000 * d) := Nat.lt_pow_self (by decide)
      omega
    have hsub : 50000 * d - d = 49999 * d := by omega
    calc 2 * (2 ^ (50000 * d) * (50000 * d - d + 1) * (2 ^ (500011 * t)) ^ (50000 * d - d))
        ≤ 2 * (2 ^ (50000 * d) * 2 ^ (50000 * d) * (2 ^ (500011 * t)) ^ (49999 * d)) := by
          rw [hsub] at *
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hkd))
      _ = 2 ^ (1 + 50000 * d + 50000 * d + 500011 * t * (49999 * d)) := by
          rw [← pow_mul, ← pow_add, ← pow_add, ← pow_succ']
          ring_nf
      _ < 2 ^ (500006 * t * (50000 * d)) := strict (by
          have h1 := Nat.mul_le_mul_right d ht
          nlinarith only [h1, hdpos])
  · have kbound : K ≤ 2 ^ t := hK.trans (Nat.lt_pow_self (by decide)).le
    have hh : 2 * K * x + 1 ≤ 2 ^ (t + l + 3) := by
      have hh := Nat.mul_le_mul kbound hx'.le
      rw [← pow_add] at hh
      have eq : 2 ^ (t + l + 3) = 2 ^ (t + (l + 1)) * 4 := by
        rw [show t + l + 3 = t + (l + 1) + 2 by omega, pow_add]; norm_num
      rw [eq]
      have hpos := Nat.two_pow_pos (t + (l + 1))
      nlinarith only [hh, hpos]
    have hd1 : d + 1 ≤ 2 ^ d := Nat.succ_le_of_lt (Nat.lt_pow_self (by decide))
    have ht2 : t < 2 ^ (499990 * t) :=
      (Nat.lt_pow_self (by decide : 1 < 2)).trans_le (mono (by omega))
    calc 2 * ((2 * K * x + 1) * (d + 1) * (2 ^ (500011 * t)) ^ d)
        ≤ 2 * (2 ^ (t + l + 3) * 2 ^ d * (2 ^ (500011 * t)) ^ d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hh hd1))
      _ = 2 ^ (1 + (t + l + 3) + d + 500011 * t * d) := by
          rw [← pow_mul, ← pow_add, ← pow_add, ← pow_succ']
          ring_nf
      _ < 2 ^ (500006 * t * (50000 * d) * 2) := strict (by
          have hlback := Nat.sub_add_cancel ll
          have h1 := Nat.mul_le_mul_left t hdlow
          nlinarith only [hd', hlback, ht2, hdlow, h1, ht, hdpos])
      _ = (2 ^ (500006 * t * (50000 * d))) ^ 2 := by rw [pow_mul]

/-- Smooth shifted-prime supply with smoothness exponent 49999/100000 < 1/2. -/
def SmoothShiftedSupply : Prop :=
  ∀ᶠ y : ℕ in atTop, ∃ P : Finset ℕ, y ^ 999999 ≤ P.card ^ 10 ∧
    ∀ p ∈ P, p.Prime ∧ p ≤ y ^ 100000 ∧ ∀ q ∈ (p + 1).primeFactors, q ≤ y ^ 49999

private lemma pollack_pomerance_of_supply (supply : SmoothShiftedSupply) :
    Tendsto (fun x : ℕ => (h x : ℝ) / (x : ℝ)) atTop atTop := by
  classical
  obtain ⟨Y, hY⟩ := eventually_atTop.1 supply
  apply tendsto_atTop.2
  intro b
  obtain ⟨K, hK⟩ := exists_nat_ge b
  let T := max 1000000 (max K Y)
  filter_upwards [eventually_ge_atTop ((2 : ℕ) ^ (2 ^ (499991 * T))), eventually_ge_atTop 2]
    with x hx hx2
  let l := Nat.log 2 x
  let t := Nat.log 2 l / 499991
  let d := (l - 1) / (50000000000 * t)
  have hx0 : x ≠ 0 := by omega
  have hlT : 2 ^ (499991 * T) ≤ l := (Nat.le_log_iff_pow_le (by decide) hx0).mpr hx
  have hl0 : l ≠ 0 := (lt_of_lt_of_le (by positivity) hlT).ne'
  have hlt : 499991 * T ≤ Nat.log 2 l := (Nat.le_log_iff_pow_le (by decide) hl0).mpr hlT
  have htT : T ≤ t := by dsimp only [t]; omega
  have ht : 1000000 ≤ t := (le_max_left ..).trans htT
  have hK' : K ≤ t := (le_max_left K Y).trans ((le_max_right ..).trans htT)
  have hY' : Y ≤ t := (le_max_right K Y).trans ((le_max_right ..).trans htT)
  have htlo : 499991 * t ≤ Nat.log 2 l := by dsimp only [t]; omega
  have hthi : Nat.log 2 l + 1 ≤ 499991 * (t + 1) := by dsimp only [t]; omega
  have hd : (50000000000 * t) * d ≤ l - 1 := by
    simpa [d, mul_comm] using Nat.div_mul_le_self (l - 1) (50000000000 * t)
  have hd' : l - 1 < (50000000000 * t) * (d + 1) := by
    rw [Nat.mul_comm (50000000000 * t)]
    apply (Nat.div_lt_iff_lt_mul (show 0 < 50000000000 * t by omega)).mp
    exact Nat.lt_succ_self d
  obtain ⟨hdpos, hxsize, hC⟩ := numeric_half K x l t d ht hK'
    (Nat.pow_log_le_self 2 hx0)
    (Nat.lt_pow_succ_log_self (by decide) x)
    ((Nat.le_log_iff_pow_le (by decide) hl0).mp htlo)
    ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) l).trans_le
      (Nat.pow_le_pow_right (by decide) hthi)) hd hd'
  let y := 2 ^ (10 * t)
  have hyY : Y ≤ y := hY'.trans ((Nat.lt_pow_self (by decide : 1 < 2)).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨P, hsupply, hP⟩ := hY y hyY
  have hp : ∀ p ∈ P, Nat.Prime p := fun p h => (hP p h).1
  have hN : P.card ≤ y ^ 100000 := by
    have hi : P ⊆ Icc 1 (y ^ 100000) := fun p h => mem_Icc.mpr ⟨(hp p h).pos, (hP p h).2.1⟩
    simpa using card_le_card hi
  obtain ⟨h2k, B1, B2, M, hB1, hB2, hM, hbig1, hbig2⟩ := hC P.card hN hsupply
  let k := 50000 * d
  let Tset := P.powersetCard k
  let V := (Icc 1 (x ^ 2)).filter (fun u => ∀ q ∈ u.primeFactors, q ≤ y ^ 49999)
  have hbound := smooth_values (x ^ 2) (y ^ 49999)
  let g (S : Finset ℕ) := σ 1 (∏ p ∈ S, p)
  have size (S : Finset ℕ) (hS : S ∈ Tset) : (∏ p ∈ S, p) < x := by
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hS
    refine lt_of_le_of_lt (Finset.prod_le_prod' (g := fun _ : ℕ => y ^ 100000)
      (fun p h => (hP p (hsub h)).2.1)) ?_
    simpa [hcard] using hxsize
  have maps (S : Finset ℕ) (hS : S ∈ Tset) : g S ∈ V := by
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hS
    have hsig : g S = ∏ p ∈ S, (p + 1) := by
      dsimp only [g]
      rw [ArithmeticFunction.isMultiplicative_sigma.map_prod_of_prime S (fun p h => hp p (hsub h))]
      apply prod_congr rfl
      intro p h
      simpa [Finset.sum_range_succ, add_comm] using
        (ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (hp p (hsub h)))
    rw [hsig]
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Finset.prod_pos (fun p _ => Nat.succ_pos p), ?_⟩, ?_⟩
    · calc (∏ p ∈ S, (p + 1)) ≤ ∏ p ∈ S, p ^ 2 := Finset.prod_le_prod' (fun p h => by
            have hh := (hp p (hsub h)).two_le
            nlinarith [Nat.mul_le_mul_left p hh])
        _ = (∏ p ∈ S, p) ^ 2 := Finset.prod_pow _ _ _
        _ ≤ x ^ 2 := Nat.pow_le_pow_left (size S hS).le _
    · intro q hq
      obtain ⟨p, hpS, hdvd⟩ := (Nat.prime_of_mem_primeFactors hq).prime.dvd_finsetProd_iff
        (fun p : ℕ => p + 1) |>.mp (Nat.dvd_of_mem_primeFactors hq)
      exact (hP p (hsub hpS)).2.2 q (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hq, hdvd, Nat.succ_ne_zero _⟩)
  have hV : V.Nonempty := ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.succ_le_of_lt
    (pow_pos (show 0 < x by omega) 2)⟩, by simp⟩⟩
  have hm : V.card * M ≤ Tset.card := by
    rw [show Tset.card = P.card.choose k from card_powersetCard _ _]
    exact (Nat.mul_le_mul_right M hbound).trans hM
  obtain ⟨s, _, hfib⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to maps hV hm
  let F := Tset.filter (fun S => g S = s)
  have hF : M ≤ F.card := hfib
  have hh := cancel_count_sharp x k d B1 B2 P F s (by dsimp [k]; omega) hdpos h2k hB1 hB2 hp
    (Finset.filter_subset _ _) (fun S h => (mem_filter.mp h).2) (fun S h => size S (mem_filter.mp h).1)
  have hlarge : K * x < h x := by
    by_contra! ha
    have h1 : 2 * (2 ^ k * (k - d + 1) * B1 ^ (k - d)) < F.card := hbig1.trans_le hF
    have h2 : 2 * ((2 * h x + 1) * (d + 1) * B2 ^ d) < F.card ^ 2 := by
      have hmul := Nat.mul_le_mul_right ((d + 1) * B2 ^ d)
        (show 2 * h x + 1 ≤ 2 * K * x + 1 by
          simpa only [mul_assoc] using Nat.add_le_add_right (Nat.mul_le_mul_left 2 ha) 1)
      have hsq : M ^ 2 ≤ F.card ^ 2 := Nat.pow_le_pow_left hF 2
      have hmul' : (2 * h x + 1) * (d + 1) * B2 ^ d ≤ (2 * K * x + 1) * (d + 1) * B2 ^ d := by
        simpa only [mul_assoc] using hmul
      nlinarith only [hmul', hbig2, hsq]
    have hfpos : 0 < F.card := by omega
    have h3 := Nat.mul_lt_mul_of_pos_left h1 hfpos
    have h4 : F.card * (2 * (2 ^ k * (k - d + 1) * B1 ^ (k - d))) =
        2 * (F.card * 2 ^ k * (k - d + 1) * B1 ^ (k - d)) := by ring
    rw [h4] at h3
    nlinarith only [hh, h2, h3]
  exact hK.trans ((le_div_iff₀ (by exact_mod_cast (show 0 < x by omega))).mpr
    (by exact_mod_cast hlarge.le))

private lemma smooth_shifted_supply : SmoothShiftedSupply := by
  sorry

end OMA.PollackPomerance

theorem OMA.solution : type_of% @Erdos824.erdos_824.variants.pollack_pomerance := by
  exact OMA.PollackPomerance.pollack_pomerance_of_supply OMA.PollackPomerance.smooth_shifted_supply
