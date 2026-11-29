import FormalConjectures.ErdosProblems.«835»
import Mathlib.Combinatorics.Colex
import Mathlib.Data.List.Sort
/-
CREDIT
@Raimo33, prime residue step:
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos835.johnson_chromaticNumber.R2.H1.R1.H2.lean
@Pixelstorm44, half-coloring reduction:
https://github.com/lefttosolve2/open-math-agents/pull/8864
@VestigeClub, exact trace identity:
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos835.johnson_chromaticNumber.R2.H2.lean
@Alewawa, prime residues, trace quotas and the case k = 4:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos835.johnson_chromaticNumber.R2.H1.R1.lean
@AlexTAC, reflection, derived colorings and the two-point restriction:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos835.johnson_chromaticNumber.R2.H1.R1.H1.R1.lean
@IanQvist, exact-cover certificate for J(10,4):
https://github.com/lefttosolve2/open-math-agents/pull/2965
@jaesooPark1972, reduction of the remaining finite cases to Steiner systems:
https://github.com/lefttosolve2/open-math-agents/pull/95162
@Alewawa, distinguished-point restriction:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos835.erdos_835.variants.johnson.R1.lean
-/

/-! Fix a central block A and retain the half of the middle layer meeting A in at
least k/2 points. Complementation identifies opposite equatorial blocks. For an
exact trace I on A, the color counts in the retained slice differ by at most one,
with the exceptional color and the sign prescribed by A and the codimension.
H1 is the resulting constrained coloring obstruction on that half. H2 is a
finite incidence identity independent of graphs. The odd k cases disappear
from H1 entirely. -/

-- Credit: @Pixelstorm44
-- The star bijection is adapted from the project proof of
-- Erdos835.chromaticNumber_johnson_2k_k_lower_bound.

namespace OMA.R_Erdos835_johnson_chromaticNumber_R2

open Finset SimpleGraph

/-- No coloring of the closed half with its antipodal equator and prescribed
color populations on every exact trace. F i contains the retained blocks of color i. -/
def HalfAt (k : ℕ) : Prop :=
  ∀ A : Finset (Fin (2*k)), A.card = k →
    ¬ ∃ (F : Fin (k+1) → Finset (Finset (Fin (2*k)))) (a : Fin (k+1)),
      A ∈ F a ∧
      (∀ i B, B ∈ F i → B.card = k ∧ k ≤ 2*(A ∩ B).card) ∧
      (∀ B : Finset (Fin (2*k)), B.card = k → k ≤ 2*(A ∩ B).card → ∃! i, B ∈ F i) ∧
      (∀ i B C, B ∈ F i → C ∈ F i → (B ∩ C).card + 1 ≠ k) ∧
      (∀ i B, B ∈ F i → 2*(A ∩ B).card = k → Bᶜ ∈ F i) ∧
      (∀ I : Finset (Fin (2*k)), I ⊆ A → k ≤ 2*I.card → ∀ i j : Fin (k+1),
        (((F i).filter (fun B => A ∩ B = I)).card : ℤ) -
          ((F j).filter (fun B => A ∩ B = I)).card =
        (-1 : ℤ) ^ (k-I.card) * ((if a = i then 1 else 0) - (if a = j then 1 else 0)))

def H1 : Prop := ∀ k : ℕ, 3 ≤ k → Even k → HalfAt k

/-- Two uniform block families covering each codimension-one set exactly once
have a prescribed signed difference on every exact trace of a fixed block. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (F G : Finset (Finset (Fin n))),
    (∀ B ∈ F, B.card = k) → (∀ B ∈ G, B.card = k) →
    (∀ T : Finset (Fin n), T.card = k-1 →
      (F.filter (fun B => T ⊆ B)).card = 1 ∧ (G.filter (fun B => T ⊆ B)).card = 1) →
    ∀ A I : Finset (Fin n), A.card = k → I ⊆ A →
      ((F.filter (fun B => A ∩ B = I)).card : ℤ) - (G.filter (fun B => A ∩ B = I)).card =
      (-1 : ℤ) ^ (k-I.card) * ((if A ∈ F then 1 else 0) - (if A ∈ G then 1 else 0))

theorem extend_colors {n m q : ℕ} (hq : q = n-m+1) (hm : 0 < m) (hmn : m ≤ n)
    (c : (SimpleGraph.johnson n m).Coloring (Fin q))
    (T : Finset (Fin n)) (hT : T.card = m-1) (a : Fin q) :
    ∃! A : {S : Finset (Fin n) // S.card = m}, T ⊆ A.1 ∧ c A = a := by
  classical
  let R : Finset (Fin n) := univ \ T
  let ext (x : R) : {S : Finset (Fin n) // S.card = m} := ⟨insert x.1 T,by
    rw [card_insert_of_notMem (mem_sdiff.mp x.2).2,hT]
    omega⟩
  have adj (A B : {S : Finset (Fin n) // S.card = m}) (hA : T ⊆ A.1) (hB : T ⊆ B.1) (hne : A ≠ B) :
      (SimpleGraph.johnson n m).Adj A B := by
    apply johnson_adj_iff_ge.mpr
    have hcard := card_le_card (subset_inter hA hB)
    exact ⟨hne,by omega⟩
  have hIj : Function.Injective (fun x : R => c (ext x)) := by
    intro x y he
    by_contra hn
    have hne : ext x ≠ ext y := by
      intro e
      have hmem : x.1 ∈ (ext y).1 := e ▸ mem_insert_self _ _
      have hxy := (mem_insert.mp hmem).resolve_right (mem_sdiff.mp x.2).2
      exact hn (Subtype.ext hxy)
    exact (c.valid (adj _ _ (subset_insert _ _) (subset_insert _ _) hne)) he
  have hR : Fintype.card R = Fintype.card (Fin q) := by
    simp [R,hT]
    omega
  have hSurj := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hIj,hR⟩).2
  obtain ⟨x,hx⟩ := hSurj a
  refine ⟨ext x,⟨subset_insert _ _,hx⟩,?_⟩
  rintro B ⟨hB,hBa⟩
  by_contra hne
  exact (c.valid (adj _ _ hB (subset_insert _ _) hne)) (hBa.trans hx.symm)

lemma star_count {k : ℕ} (hk : 0 < k) (c : (johnson (2*k) k).Coloring (Fin (k+1)))
    (F : Fin (k+1) → Finset (Finset (Fin (2*k))))
    (hf : ∀ i B, B ∈ F i ↔ ∃ h : B.card = k, c ⟨B,h⟩ = i)
    (a : Fin (k+1)) (T : Finset (Fin (2*k))) (hT : T.card = k-1) :
    ((F a).filter (fun B => T ⊆ B)).card = 1 := by
  classical
  obtain ⟨B, ⟨hTB,hB⟩, huniq⟩ := extend_colors (by omega) hk (by omega) c T hT a
  apply card_eq_one.mpr
  refine ⟨B.val, ?_⟩
  ext S
  simp only [mem_filter, hf, mem_singleton]
  constructor
  · rintro ⟨⟨hS,ha⟩,hTS⟩
    exact congrArg Subtype.val (huniq ⟨S,hS⟩ ⟨hTS,ha⟩)
  · rintro rfl
    exact ⟨⟨B.property,hB⟩,hTB⟩

lemma empty_trace {k : ℕ} (c : (johnson (2*k) k).Coloring (Fin (k+1)))
    (F : Fin (k+1) → Finset (Finset (Fin (2*k))))
    (hf : ∀ i B, B ∈ F i ↔ ∃ h : B.card = k, c ⟨B,h⟩ = i)
    (i : Fin (k+1)) (A : {S : Finset (Fin (2*k)) // S.card = k}) :
    (((F i).filter (fun B => A.val ∩ B = ∅)).card : ℤ) =
    (if c ⟨A.valᶜ, by rw [card_compl, Fintype.card_fin,A.property]; omega⟩ = i then 1 else 0) := by
  classical
  let C : {S : Finset (Fin (2*k)) // S.card = k} := ⟨A.valᶜ, by rw [card_compl,Fintype.card_fin,A.property]; omega⟩
  change _ = (if c C = i then 1 else 0)
  have heq : (F i).filter (fun B => A.val ∩ B = ∅) =
      (if c C = i then {C.val} else ∅) := by
    ext B
    have onlyCompl (hB : B.card = k) (hd : A.val ∩ B = ∅) : B = C.val := by
      apply eq_of_subset_of_card_le _ (by rw [hB,C.property])
      exact fun x hx => mem_compl.mpr (fun hxA => disjoint_left.mp
        (disjoint_iff_inter_eq_empty.mpr hd) hxA hx)
    have hAC : A.val ∩ C.val = ∅ := by simp [C]
    simp only [mem_filter,hf]
    split_ifs with hi
    · simp only [mem_singleton]
      constructor
      · rintro ⟨⟨hB,_⟩,hd⟩; exact onlyCompl hB hd
      · rintro rfl; exact ⟨⟨C.property,hi⟩,hAC⟩
    · simp only [notMem_empty,iff_false]
      rintro ⟨⟨hB,hc⟩,hd⟩
      obtain rfl := onlyCompl hB hd
      exact hi hc
  rw [heq]; split_ifs <;> simp

theorem main_at (trace : H2) {k : ℕ} (hk : 3 ≤ k) (half : Even k → HalfAt k) :
    k + 2 ≤ (johnson (2*k) k).chromaticNumber := by
  classical
  by_contra! bad
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp
    (show (johnson (2*k) k).chromaticNumber ≤ ((k+1 : ℕ) : ℕ∞) from
      Order.le_of_lt_add_one (by simpa only [Nat.cast_add_one,add_assoc,one_add_one_eq_two] using bad))
  let V := {S : Finset (Fin (2*k)) // S.card = k}
  let F (i : Fin (k+1)) : Finset (Finset (Fin (2*k))) :=
    ((univ : Finset V).filter (fun v => c v = i)).image Subtype.val
  have hf (i : Fin (k+1)) (B : Finset (Fin (2*k))) :
      B ∈ F i ↔ ∃ h : B.card = k, c ⟨B,h⟩ = i := by
    simp only [F,V, mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
    constructor
    · rintro ⟨_, h, hc, rfl⟩; exact ⟨h,hc⟩
    · rintro ⟨h,hc⟩; exact ⟨B,h,hc,rfl⟩
  have htr (X : V) (I : Finset (Fin (2*k))) (hI : I ⊆ X.val) (i j : Fin (k+1)) :
      (((F i).filter (fun B => X.val ∩ B = I)).card : ℤ) -
        ((F j).filter (fun B => X.val ∩ B = I)).card =
      (-1 : ℤ) ^ (k-I.card) * ((if c X = i then 1 else 0) - (if c X = j then 1 else 0)) := by
    have u := trace (2*k) k (F i) (F j) (fun B hB => ((hf i B).1 hB).choose)
      (fun B hB => ((hf j B).1 hB).choose) (fun T hT =>
        ⟨star_count (by omega) c F hf i T hT,star_count (by omega) c F hf j T hT⟩)
      X.val I X.property hI
    have hm (a : Fin (k+1)) : X.val ∈ F a ↔ c X = a := by
      rw [hf]; exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨X.property,h⟩⟩
    simpa only [hm] using u
  let comp (X : V) : V := ⟨X.valᶜ,by rw [card_compl,Fintype.card_fin,X.property]; omega⟩
  have opp (X : V) (i j : Fin (k+1)) :
      ((if c (comp X) = i then (1:ℤ) else 0) - (if c (comp X) = j then 1 else 0)) =
      (-1 : ℤ) ^ k * ((if c X = i then 1 else 0) - (if c X = j then 1 else 0)) := by
    simpa only [empty_trace c F hf,card_empty,Nat.sub_zero,comp] using
      htr X ∅ (empty_subset _) i j
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2*k)))) (n:=k) (by simp; omega)
  let A : V := ⟨S,hS⟩
  rcases Nat.even_or_odd k with he | ho
  · have antipodal (X : V) : c (comp X) = c X := by
      by_contra h
      have u := opp X (c (comp X)) (c X)
      simp [h,Ne.symm h,he.neg_one_pow] at u
    let G (i : Fin (k+1)) := (F i).filter (fun B => k ≤ 2*(A.val ∩ B).card)
    apply half he A.val A.property
    refine ⟨G,c A,mem_filter.mpr ⟨(hf _ _).2 ⟨A.property,rfl⟩,by simp [A,hS]; omega⟩,
      ?_,?_,?_,?_,?_⟩
    · intro i B hB
      exact ⟨((hf i B).1 (mem_filter.mp hB).1).choose,(mem_filter.mp hB).2⟩
    · intro B hc hcap
      refine ⟨c ⟨B,hc⟩,mem_filter.mpr ⟨(hf _ _).2 ⟨hc,rfl⟩,hcap⟩,?_⟩
      intro i hi
      exact ((hf i B).1 (mem_filter.mp hi).1).choose_spec.symm
    · intro i B C hB hC hadj
      obtain ⟨hb,hbi⟩ := (hf _ _).1 (mem_filter.mp hB).1
      obtain ⟨hc,hci⟩ := (hf _ _).1 (mem_filter.mp hC).1
      exact c.valid (show (johnson (2*k) k).Adj ⟨B,hb⟩ ⟨C,hc⟩ from hadj) (hbi.trans hci.symm)
    · intro i B hB heq
      obtain ⟨hb,hbi⟩ := (hf _ _).1 (mem_filter.mp hB).1
      let X : V := ⟨B,hb⟩
      refine mem_filter.mpr ⟨(hf _ _).2 ⟨(comp X).property,(antipodal X).trans hbi⟩,?_⟩
      have ht : A.val ∩ Bᶜ = A.val \ (A.val ∩ B) := by ext x; simp
      rw [ht,card_sdiff_of_subset inter_subset_left,A.property]; omega
    · intro I hI hcap i j
      have eqf (a : Fin (k+1)) : (G a).filter (fun B => A.val ∩ B = I) =
          (F a).filter (fun B => A.val ∩ B = I) := by
        ext B
        simp only [G,mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hcap⟩,h.2⟩⟩
      rw [eqf,eqf]; exact htr A I hI i j
  · obtain ⟨b,hb⟩ : ∃ b : Fin (k+1), b ∉ ({c A,c (comp A)} : Finset _) := by
      by_contra! hall
      have heq : ({c A,c (comp A)} : Finset _) = univ := eq_univ_iff_forall.mpr hall
      have hle : ({c A,c (comp A)} : Finset _).card ≤ 2 := card_le_two
      rw [heq,card_univ,Fintype.card_fin] at hle; omega
    have hA : c A ≠ b := fun h => hb (h ▸ mem_insert_self _ _)
    have hC : c (comp A) ≠ b := fun h => hb (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have u := opp A (c A) b
    rw [ho.neg_one_pow] at u
    split_ifs at u <;> omega

theorem main : H1 → H2 → type_of% @Erdos835.johnson_chromaticNumber :=
  fun half trace k hk => main_at trace hk (half k hk)

end OMA.R_Erdos835_johnson_chromaticNumber_R2

/- Incidence counts for two block families, followed by inclusion-exclusion on a fixed trace. -/

namespace OMA.ExactDesignTraces

open Finset

variable {α : Type*} [DecidableEq α]

private def containing (Q : Finset (Finset α)) (J : Finset α) : Finset (Finset α) :=
  Q.filter (J ⊆ ·)

-- Count a block containing J once for each of its elements outside J.
private theorem extension_count [Fintype α] {Q : Finset (Finset α)} {k : ℕ}
    (hQ : ∀ B ∈ Q, B.card = k) (J : Finset α) :
    ∑ a ∈ univ \ J, (containing Q (insert a J)).card =
      (k - J.card) * (containing Q J).card := by
  have hex (a : α) :
      containing Q (insert a J) = (containing Q J).filter (a ∈ ·) := by
    ext B
    simp only [containing, mem_filter, insert_subset_iff]
    tauto
  calc
    _ = ∑ a ∈ univ \ J, ∑ B ∈ containing Q J, if a ∈ B then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro a _
      rw [hex, ← sum_filter]
      simp
    _ = ∑ B ∈ containing Q J, ∑ a ∈ univ \ J, if a ∈ B then (1 : ℕ) else 0 := sum_comm
    _ = ∑ _B ∈ containing Q J, (k - J.card) := by
      apply sum_congr rfl
      intro B hB
      have hJB := (mem_filter.mp hB).2
      have hBc := hQ B (mem_filter.mp hB).1
      have hsd := card_sdiff_add_card_eq_card hJB
      rw [← sum_filter, show ((univ \ J).filter (· ∈ B)) = B \ J by
        ext a
        simp only [mem_filter, mem_sdiff, mem_univ, true_and, and_comm]]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      change (B \ J).card = k - J.card
      rw [← hBc, ← hsd, Nat.add_sub_cancel]
    _ = _ := by simp [mul_comm]

private theorem proper_counts [Fintype α] {Q R : Finset (Finset α)} {k : ℕ}
    (hQ : ∀ B ∈ Q, B.card = k) (hR : ∀ B ∈ R, B.card = k)
    (hcov : ∀ J : Finset α, J.card = k - 1 →
      (containing Q J).card = 1 ∧ (containing R J).card = 1)
    (J : Finset α) (hJ : J.card < k) : (containing Q J).card = (containing R J).card := by
  let P (d : ℕ) := ∀ T : Finset α, k - T.card = d → T.card < k →
    (containing Q T).card = (containing R T).card
  suffices ∀ d, P d from this (k - J.card) J rfl hJ
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro T hTd hTk
    by_cases hOne : d = 1
    · exact (hcov T (by omega)).1.trans (hcov T (by omega)).2.symm
    have hsum :
        ∑ a ∈ (univ \ T), (containing Q (insert a T)).card =
          ∑ a ∈ (univ \ T), (containing R (insert a T)).card := by
      apply sum_congr rfl
      intro a ha
      have hna := (mem_sdiff.mp ha).2
      have hcard := card_insert_of_notMem hna
      exact ih (k - (insert a T).card) (by omega) (insert a T) rfl (by omega)
    rw [extension_count hQ, extension_count hR] at hsum
    exact (Nat.mul_left_cancel_iff (by omega : 0 < k - T.card)).mp hsum

private theorem alternating_subsets (X : Finset α) :
    ∑ J ∈ X.powerset, (-1 : ℤ) ^ J.card = if X = ∅ then 1 else 0 := by
  have hx := (Finset.prod_add (fun _ : α => (-1 : ℤ)) (fun _ => (1 : ℤ)) X).symm
  simp only [prod_const, one_pow, mul_one, neg_add_cancel] at hx
  by_cases h : X = ∅
  · subst X
    simp
  · rw [if_neg h, hx]
    exact zero_pow (by simpa using h)

private theorem alternating_counts (Q : Finset (Finset α)) (A I : Finset α)
    (hI : I ⊆ A) :
    ∑ J ∈ (A \ I).powerset, (-1 : ℤ) ^ J.card * ((containing Q (I ∪ J)).card : ℤ) =
      ((Q.filter (fun B => A ∩ B = I)).card : ℤ) := by
  let R := containing Q I
  have hfilter (J : Finset α) :
      containing Q (I ∪ J) = R.filter (J ⊆ ·) := by
    ext B
    simp only [R, containing, mem_filter, union_subset_iff]
    tauto
  have hzero {B : Finset α} (hB : B ∈ R) : (A \ I) ∩ B = ∅ ↔ A ∩ B = I := by
    have hIB : I ⊆ B := (mem_filter.mp hB).2
    constructor
    · intro hempty
      apply Subset.antisymm
      · intro x hx
        by_contra hn
        obtain ⟨ha, hb⟩ := mem_inter.mp hx
        have hm : x ∈ (A \ I) ∩ B := mem_inter.mpr ⟨mem_sdiff.mpr ⟨ha, hn⟩, hb⟩
        simp [hempty] at hm
      · exact subset_inter hI hIB
    · intro heq
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      rcases mem_inter.mp hx with ⟨hd, hb⟩
      rcases mem_sdiff.mp hd with ⟨ha, hnot⟩
      exact hnot (heq ▸ mem_inter.mpr ⟨ha, hb⟩)
  calc
    _ = ∑ J ∈ (A \ I).powerset, ∑ B ∈ R, if J ⊆ B then (-1 : ℤ) ^ J.card else 0 := by
      apply sum_congr rfl
      intro J _
      rw [hfilter, ← sum_filter]
      simp [mul_comm]
    _ = ∑ B ∈ R, ∑ J ∈ (A \ I).powerset, if J ⊆ B then (-1 : ℤ) ^ J.card else 0 :=
      sum_comm
    _ = ∑ B ∈ R, if A ∩ B = I then (1 : ℤ) else 0 := by
      apply sum_congr rfl
      intro B hB
      rw [← sum_filter, show ((A \ I).powerset.filter (· ⊆ B)) = ((A \ I) ∩ B).powerset by
        ext J
        simp only [mem_filter, mem_powerset, Finset.subset_inter_iff], alternating_subsets]
      simp only [hzero hB]
    _ = _ := by
      rw [← sum_filter, show R.filter (fun B => A ∩ B = I) = Q.filter (fun B => A ∩ B = I) by
        ext B
        simp only [R, containing, mem_filter, and_assoc]
        exact and_congr_right (fun _ => and_iff_right_of_imp (fun e => e ▸ inter_subset_right))]
      simp

private theorem top_count {Q : Finset (Finset α)} {A : Finset α} {k : ℕ}
    (hQ : ∀ B ∈ Q, B.card = k) (hA : A.card = k) :
    ((containing Q A).card : ℤ) = if A ∈ Q then 1 else 0 := by
  have hf : containing Q A = Q.filter (· = A) := by
    ext B
    simp only [containing, mem_filter]
    exact and_congr_right fun hb =>
      ⟨fun h => (eq_of_subset_of_card_le h (by rw [hQ B hb, hA])).symm,
        fun h => h ▸ Subset.rfl⟩
  rw [hf]
  by_cases h : A ∈ Q
  · rw [if_pos h, show Q.filter (· = A) = {A} by
      ext B
      simp only [mem_filter, mem_singleton]
      exact ⟨And.right, fun e => ⟨e.symm ▸ h, e⟩⟩]
    simp
  · rw [if_neg h, show Q.filter (· = A) = ∅ by
      apply eq_empty_iff_forall_notMem.mpr
      intro B hB
      obtain ⟨hBQ, rfl⟩ := mem_filter.mp hB
      exact h hBQ]
    simp

end OMA.ExactDesignTraces

open Finset OMA.ExactDesignTraces in
theorem OMA.erdos835_exactDesignTraces : OMA.R_Erdos835_johnson_chromaticNumber_R2.H2 := by
  classical
  intro n k F G hF hG hc A I hA hI
  rw [← alternating_counts F A I hI, ← alternating_counts G A I hI, ← sum_sub_distrib]
  rw [sum_eq_single (A \ I)]
  · rw [← mul_sub_left_distrib, union_sdiff_of_subset hI, top_count hF hA, top_count hG hA]
    congr 2
    have := card_sdiff_add_card_eq_card hI
    omega
  · intro J hJ hne
    have hs := mem_powerset.mp hJ
    have hu : I ∪ J ⊆ A := union_subset hI (hs.trans sdiff_subset)
    have hlt : (I ∪ J).card < k := by
      rw [← hA]
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hu, ?_⟩
      intro heq
      apply hne
      apply Subset.antisymm hs
      intro x hx
      obtain ⟨hxA, hxI⟩ := mem_sdiff.mp hx
      exact (mem_union.mp (heq.symm ▸ hxA)).resolve_left hxI
    rw [proper_counts hF hG hc _ hlt, sub_self]
  · intro hm
    exact (hm (mem_powerset.mpr Subset.rfl)).elim

/- Extract exact trace quotas and restrict the obstruction to prime color counts. -/

open Finset

namespace OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1

/-- The remaining half-coloring obstruction at prime color counts, with the
central color fixed to zero and a single explicit quota for each trace. -/
def PrimeHalfAt (k : ℕ) : Prop :=
  ∀ A : Finset (Fin (2*k)), A.card = k →
    ¬ ∃ F : Fin (k+1) → Finset (Finset (Fin (2*k))),
      A ∈ F 0 ∧
      (∀ i B, B ∈ F i → B.card = k ∧ k ≤ 2*(A ∩ B).card) ∧
      (∀ B : Finset (Fin (2*k)), B.card = k → k ≤ 2*(A ∩ B).card →
        ∃! i, B ∈ F i) ∧
      (∀ i B C, B ∈ F i → C ∈ F i → (B ∩ C).card + 1 ≠ k) ∧
      (∀ i B, B ∈ F i → 2*(A ∩ B).card = k → Bᶜ ∈ F i) ∧
      (∀ I : Finset (Fin (2*k)), I ⊆ A → k ≤ 2*I.card → ∀ i,
        ((k : ℤ)+1) * ((F i).filter (fun B => A ∩ B = I)).card =
          (k.choose (k-I.card) : ℤ) +
            (-1 : ℤ)^(k-I.card) * (if i = 0 then (k : ℤ) else -1))

def H1 : Prop := ∀ k : ℕ, 6 ≤ k → (k+1).Prime → PrimeHalfAt k

/-- The alternating residues on the lower half of an even binomial row force
the row length to be prime. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Even k →
    (∀ t : ℕ, 2*t ≤ k → (k.choose t : ZMod (k+1)) = (-1) ^ t) →
    (k+1).Prime

lemma prime_of_residues : H2 := by
  intro k hk he h
  have hfull (t : ℕ) (ht : t ≤ k) : (k.choose t : ZMod (k+1)) = (-1)^t := by
    by_cases ht' : 2*t ≤ k
    · exact h t ht'
    rw [← Nat.choose_symm ht, h (k-t) (by omega)]
    have hmul : (-1 : ZMod (k+1))^(k-t) * (-1)^t = 1 := by
      rw [← pow_add, Nat.sub_add_cancel ht, he.neg_one_pow]
    have hsq : (-1 : ZMod (k+1))^t * (-1)^t = 1 := by
      rw [← pow_add]
      exact (show Even (t+t) from ⟨t,rfl⟩).neg_one_pow
    calc
      _ = (-1 : ZMod (k+1))^(k-t) * ((-1)^t * (-1)^t) := by rw [hsq, mul_one]
      _ = _ := by rw [← mul_assoc, hmul, one_mul]
  have hd : (k+1) ∣ (Icc 1 k).gcd (Nat.choose (k+1)) :=
    dvd_gcd_iff.mpr fun t ht => by
      have ht' := mem_Icc.mp ht
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.choose_succ_succ', Nat.cast_add, hfull s (by omega), hfull (s+1) ht'.2, pow_succ]
      ring
  have hd' : (k+1) ∣ (Icc 1 (k+1-1)).gcd (Nat.choose (k+1)) := by simpa using hd
  by_cases hpow : IsPrimePow (k+1)
  · rw [Choose.gcd_choose_eq_minFac_of_isPrimePow hpow] at hd'
    exact Nat.prime_def_minFac.mpr
      ⟨by omega, le_antisymm (Nat.minFac_le (by omega)) (Nat.le_of_dvd (Nat.minFac_pos _) hd')⟩
  · rw [Choose.gcd_choose_eq_one_of_not_isPrimePow (by omega) hpow] at hd'
    have hone := Nat.dvd_one.mp hd'
    omega

lemma trace_size {k : ℕ} {A I : Finset (Fin (2*k))} (hA : A.card = k) (hI : I ⊆ A) :
    ((univ : Finset (Finset (Fin (2*k)))).filter
      (fun B => B.card = k ∧ A ∩ B = I)).card = k.choose (k-I.card) := by
  classical
  let U := Aᶜ.powersetCard (k-I.card)
  have hrecover (J : Finset (Fin (2*k))) (hJ : J ⊆ Aᶜ) : (I ∪ J) \ A = J := by
    ext z
    simp only [mem_sdiff, mem_union]
    have hout : z ∈ J → z ∉ A := fun hz => mem_compl.mp (hJ hz)
    have hin : z ∈ I → z ∈ A := fun hz => hI hz
    tauto
  have hIc : I.card ≤ k := (card_le_card hI).trans_eq hA
  have eq : (univ : Finset (Finset (Fin (2*k)))).filter
        (fun B => B.card = k ∧ A ∩ B = I) = U.image (I ∪ ·) := by
    ext B
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hB,hInt⟩
      have hdiff := card_sdiff_add_card_inter B A
      rw [inter_comm, hInt, hB] at hdiff
      refine ⟨B \ A, mem_powersetCard.mpr ⟨?_,by omega⟩,?_⟩
      · exact fun z hz => mem_compl.mpr (mem_sdiff.mp hz).2
      · rw [← hInt]
        ext z
        simp only [mem_union, mem_inter, mem_sdiff]
        tauto
    · rintro ⟨J,hJU,rfl⟩
      obtain ⟨hj,hc⟩ := mem_powersetCard.mp hJU
      have hdis : Disjoint I J := disjoint_left.mpr fun z hz hz' =>
        (mem_compl.mp (hj hz')) (hI hz)
      refine ⟨by rw [card_union_of_disjoint hdis,hc]; omega,?_⟩
      ext z
      simp only [mem_inter, mem_union]
      have ho : z ∈ J → z ∉ A := fun hz => mem_compl.mp (hj hz)
      have hi : z ∈ I → z ∈ A := fun hz => hI hz
      tauto
  rw [eq, card_image_of_injOn (f := (I ∪ ·)) (s := U) (by
    intro J hJ L hL heq
    have q := congrArg (fun S : Finset (Fin (2*k)) => S \ A) heq
    simpa only [hrecover J (mem_powersetCard.mp hJ).1,
      hrecover L (mem_powersetCard.mp hL).1] using q)]
  simp only [U, card_powersetCard, card_compl, Fintype.card_fin, hA]
  congr 1
  omega

lemma trace_quota {k : ℕ} {A I : Finset (Fin (2*k))} (hA : A.card = k) (hI : I ⊆ A)
    (hcap : k ≤ 2*I.card) (F : Fin (k+1) → Finset (Finset (Fin (2*k)))) (a : Fin (k+1))
    (hsize : ∀ i B, B ∈ F i → B.card = k)
    (hpart : ∀ B : Finset (Fin (2*k)), B.card = k → k ≤ 2*(A ∩ B).card →
        ∃! i, B ∈ F i)
    (hdiff : ∀ i j : Fin (k+1),
      (((F i).filter (fun B => A ∩ B = I)).card : ℤ) -
          ((F j).filter (fun B => A ∩ B = I)).card =
        (-1 : ℤ) ^ (k-I.card) * ((if a = i then 1 else 0) - (if a = j then 1 else 0)))
    (i : Fin (k+1)) :
    ((k : ℤ)+1) * ((F i).filter (fun B => A ∩ B = I)).card =
      (k.choose (k-I.card) : ℤ) +
        (-1 : ℤ)^(k-I.card) * (((k : ℤ)+1) * (if a = i then 1 else 0) - 1) := by
  classical
  let T (j : Fin (k+1)) := (F j).filter (fun B => A ∩ B = I)
  have hcover : (univ : Finset (Fin (k+1))).biUnion T =
      (univ : Finset (Finset (Fin (2*k)))).filter (fun B => B.card = k ∧ A ∩ B = I) := by
    ext B
    simp only [mem_biUnion, mem_univ, true_and, T, mem_filter]
    constructor
    · rintro ⟨j,hB,hInt⟩
      exact ⟨hsize j B hB,hInt⟩
    · rintro ⟨hB,hInt⟩
      obtain ⟨j,hj,_⟩ := hpart B hB (hInt ▸ hcap)
      exact ⟨j,hj,hInt⟩
  have hpw : (↑(univ : Finset (Fin (k+1))) : Set (Fin (k+1))).PairwiseDisjoint T := by
    intro j _ l _ hne
    apply disjoint_left.mpr
    intro B hb hc
    have ⟨hj,hInt⟩ := mem_filter.mp hb
    obtain ⟨m,_,hu⟩ := hpart B (hsize j B hj) (hInt ▸ hcap)
    exact hne ((hu j hj).trans (hu l (mem_filter.mp hc).1).symm)
  have hsum : ∑ j : Fin (k+1), (T j).card = k.choose (k-I.card) := by
    rw [← card_biUnion hpw, hcover, trace_size hA hI]
  let s : ℤ := (-1)^(k-I.card)
  let δ (j : Fin (k+1)) : ℤ := if a = j then 1 else 0
  have hδ : ∑ j : Fin (k+1), δ j = 1 := by simp [δ]
  have hdi (j : Fin (k+1)) : ((T i).card : ℤ) =
      (T j).card + s * δ i - s * δ j := by
    have hh := hdiff i j
    change ((T i).card : ℤ) - (T j).card = s * (δ i - δ j) at hh
    rw [mul_sub] at hh
    linarith
  have hsum' : ∑ j : Fin (k+1), ((T j).card : ℤ) = (k.choose (k-I.card) : ℤ) := by
    exact_mod_cast hsum
  have summed := Finset.sum_congr (s₁ := (univ : Finset (Fin (k+1)))) rfl (fun j _ => hdi j)
  have hsδ : (∑ j : Fin (k+1), s * δ j) = s := by rw [← mul_sum, hδ, mul_one]
  rw [sum_sub_distrib, sum_add_distrib, hsδ, hsum'] at summed
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at summed
  change ((k : ℤ)+1) * (T i).card = (k.choose (k-I.card) : ℤ) + s * (((k : ℤ)+1) * δ i - 1)
  linarith only [summed]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
lemma latin_three_rows :
    ∀ p q : Equiv.Perm (Fin 4),
    (∀ j, p j ≠ j ∧ q j ≠ j ∧ p j ≠ q j) →
      (∃ j l, j ≠ l ∧ p j = l ∧ p l = j) ∨
      (∃ j l, j ≠ l ∧ q j = l ∧ q l = j) ∨
      (∃ j l, j ≠ l ∧ p j = q l ∧ p l = q j) := by
  decide +kernel

lemma intercalate (L : Fin 4 → Fin 4 → Fin 4)
    (row : ∀ i, Function.Injective (L i)) (col : ∀ j, Function.Injective (L · j)) :
    ∃ (i t j l : Fin 4), i ≠ t ∧ j ≠ l ∧ L i j = L t l ∧ L i l = L t j := by
  let e := Equiv.ofBijective (L 0) (row 0).bijective_of_finite
  let p := (Equiv.ofBijective (L 1) (row 1).bijective_of_finite).trans e.symm
  let q := (Equiv.ofBijective (L 2) (row 2).bijective_of_finite).trans e.symm
  have hp (j) : e (p j) = L 1 j := by simp [p]
  have hq (j) : e (q j) = L 2 j := by simp [q]
  have he (j) : e j = L 0 j := rfl
  have neq (j : Fin 4) : p j ≠ j ∧ q j ≠ j ∧ p j ≠ q j := by
    refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
    · exact (by decide : (1 : Fin 4) ≠ 0) (col j ((hp j).symm.trans ((congrArg e hh).trans (he j))))
    · exact (by decide : (2 : Fin 4) ≠ 0) (col j ((hq j).symm.trans ((congrArg e hh).trans (he j))))
    · exact (by decide : (1 : Fin 4) ≠ 2) (col j ((hp j).symm.trans ((congrArg e hh).trans (hq j))))
  rcases latin_three_rows p q neq with ⟨j,l,hjl,h1,h2⟩ | ⟨j,l,hjl,h1,h2⟩ | ⟨j,l,hjl,h1,h2⟩
  · exact ⟨1,0,j,l,by decide,hjl,
      (hp j).symm.trans ((congrArg e h1).trans (he l)),
      (hp l).symm.trans ((congrArg e h2).trans (he j))⟩
  · exact ⟨2,0,j,l,by decide,hjl,
      (hq j).symm.trans ((congrArg e h1).trans (he l)),
      (hq l).symm.trans ((congrArg e h2).trans (he j))⟩
  · exact ⟨1,2,j,l,by decide,hjl,
      (hp j).symm.trans ((congrArg e h1).trans (hq l)),
      (hp l).symm.trans ((congrArg e h2).trans (hq j))⟩

set_option maxHeartbeats 1000000 in
/-- A four-by-four first shell produces an intercalate, which leaves two
noncentral colors competing for the same block in a size-two trace. -/
lemma no_half_four (A : Finset (Fin 8)) (hA : A.card = 4)
    (F : Fin 5 → Finset (Finset (Fin 8)))
    (hsize : ∀ i B, B ∈ F i → B.card = 4 ∧ 4 ≤ 2*(A ∩ B).card)
    (hpart : ∀ B : Finset (Fin 8), B.card = 4 → 4 ≤ 2*(A ∩ B).card → ∃! i, B ∈ F i)
    (hproper : ∀ i B C, B ∈ F i → C ∈ F i → (B ∩ C).card + 1 ≠ 4)
    (hzero : ∀ I : Finset (Fin 8), I ⊆ A → I.card = 3 →
      ((F 0).filter (fun B => A ∩ B = I)).card = 0)
    (hother : ∀ I : Finset (Fin 8), I ⊆ A → I.card = 2 →
      ∀ c : Fin 5, c ≠ 0 → ((F c).filter (fun B => A ∩ B = I)).Nonempty) :
    False := by
  classical
  have hAc : (Aᶜ).card = 4 := by rw [card_compl, Fintype.card_fin, hA]
  let e : Fin 4 ≃ ↑A := Fintype.equivOfCardEq (by simp [hA])
  let g : Fin 4 ≃ ↑(Aᶜ : Finset (Fin 8)) := Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_coe, hAc])
  let x (i : Fin 4) := (e i).val
  let y (j : Fin 4) := (g j).val
  have hx (i : Fin 4) : x i ∈ A := (e i).property
  have hy (j : Fin 4) : y j ∉ A := mem_compl.mp (g j).property
  have xinj : Function.Injective x := fun _ _ h => e.injective (Subtype.ext h)
  have yinj : Function.Injective y := fun _ _ h => g.injective (Subtype.ext h)
  let B (i j : Fin 4) := insert (y j) (A.erase (x i))
  have hE (i : Fin 4) : (A.erase (x i)).card = 3 := by rw [card_erase_of_mem (hx i),hA]
  have hBc (i j : Fin 4) : (B i j).card = 4 := by
    simp [B, card_insert_of_notMem (fun h => hy j (mem_of_mem_erase h)), hE]
  have hBi (i j : Fin 4) : A ∩ B i j = A.erase (x i) := by
    ext v
    simp only [B, mem_inter, mem_insert, mem_erase]
    have hv : v = y j → v ∉ A := fun h => h.symm ▸ hy j
    tauto
  let C (i j : Fin 4) := (hpart (B i j) (hBc i j) (by rw [hBi,hE]; decide)).exists.choose
  have hC (i j : Fin 4) : B i j ∈ F (C i j) :=
    (hpart (B i j) (hBc i j) (by rw [hBi,hE]; decide)).exists.choose_spec
  have hC0 (i j : Fin 4) : C i j ≠ 0 := by
    intro hc
    have h := hzero _ (erase_subset _ _) (hE i)
    rw [card_eq_zero] at h
    have hm : B i j ∈ (F 0).filter (fun T => A ∩ T = A.erase (x i)) :=
      mem_filter.mpr ⟨hc ▸ hC i j,hBi i j⟩
    rw [h] at hm
    exact notMem_empty _ hm
  have positive (i j : Fin 4) : 0 < (C i j).val := by
    exact Nat.pos_of_ne_zero (fun h => hC0 i j (Fin.ext h))
  let L (i j : Fin 4) : Fin 4 := ⟨(C i j).val - 1, by have := (C i j).isLt; omega⟩
  have hue {i t j l : Fin 4} : L i j = L t l ↔ C i j = C t l := by
    constructor
    · intro h
      apply Fin.ext
      have h' := congrArg Fin.val h
      change (C i j).val - 1 = (C t l).val - 1 at h'
      have := positive i j
      have := positive t l
      omega
    · intro h
      apply Fin.ext
      exact congrArg (fun c : Fin 5 => c.val - 1) h
  have hrow (i : Fin 4) : Function.Injective (L i) := by
    intro j l h
    by_contra hjl
    have hi : B i j ∩ B i l = A.erase (x i) := by
      ext v
      simp only [B, mem_inter, mem_insert]
      have hn : y j ≠ y l := fun h => hjl (yinj h)
      grind
    have code := hue.mp h
    exact hproper _ _ _ (hC i j) (code.symm ▸ hC i l) (by rw [hi,hE])
  have hcol (j : Fin 4) : Function.Injective (L · j) := by
    intro i t h
    by_contra hit
    have hd : x i ≠ x t := fun h => hit (xinj h)
    have hi : B i j ∩ B t j = insert (y j) ((A.erase (x i)).erase (x t)) := by
      ext v
      simp only [B, mem_inter, mem_insert, mem_erase]
      tauto
    have hD : x t ∈ A.erase (x i) := mem_erase.mpr ⟨hd.symm, hx t⟩
    have hout : y j ∉ (A.erase (x i)).erase (x t) :=
      fun h => hy j (mem_of_mem_erase (mem_of_mem_erase h))
    have code := hue.mp h
    exact hproper _ _ _ (hC i j) (code.symm ▸ hC t j)
      (by rw [hi,card_insert_of_notMem hout,card_erase_of_mem hD,hE])
  obtain ⟨i,t,j,l,hit,hjl,hi,hl⟩ := intercalate L hrow hcol
  let I := (A.erase (x i)).erase (x t)
  have hIA : I ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
  have hIc : I.card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨fun h => hit (xinj h.symm),hx t⟩), hE]
  let u := C i j
  let v := C i l
  have huv : u ≠ v := fun h => hjl (hrow i (hue.mpr h))
  have forced (S : Finset (Fin 8)) (hSI : A ∩ S = I) :
      (S ∈ F u ∨ S ∈ F v) → S \ A ⊆ (Aᶜ.erase (y j)).erase (y l) := by
    have hforbid (a b : Fin 4) (hac : I ⊆ A.erase (x a)) (hS : S ∈ F (C a b)) :
        y b ∉ S := by
      intro hys
      have hEq : S ∩ B a b = insert (y b) I := by
        ext w
        simp only [B, mem_inter, mem_insert]
        have ha (h : w ∈ A.erase (x a)) : w ∈ A := mem_of_mem_erase h
        have iffI : w ∈ I ↔ w ∈ A ∧ w ∈ S := by rw [← hSI,mem_inter]
        have yy : w = y b → w ∈ S := fun e => e.symm ▸ hys
        have inc : w ∈ I → w ∈ A.erase (x a) := fun h => hac h
        tauto
      have hout : y b ∉ I := fun h => hy b (hIA h)
      exact hproper _ _ _ hS (hC a b) (by rw [hEq, card_insert_of_notMem hout, hIc])
    have hiI : I ⊆ A.erase (x i) := erase_subset _ _
    have htI : I ⊆ A.erase (x t) := by
      intro z hz
      exact mem_erase.mpr ⟨(mem_erase.mp hz).1, hIA hz⟩
    intro hS z hz
    obtain ⟨hzS,hzA⟩ := mem_sdiff.mp hz
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_compl.mpr hzA⟩⟩
    · intro eql
      rcases hS with hu | hv
      · exact hforbid t l htI ((hue.mp hi) ▸ hu) (eql ▸ hzS)
      · exact hforbid i l hiI hv (eql ▸ hzS)
    · intro eqj
      rcases hS with hu | hv
      · exact hforbid i j hiI hu (eqj ▸ hzS)
      · exact hforbid t j htI ((hue.mp hl) ▸ hv) (eqj ▸ hzS)
  obtain ⟨S,hS⟩ := hother I hIA hIc u (hC0 i j)
  obtain ⟨T,hT⟩ := hother I hIA hIc v (hC0 i l)
  obtain ⟨hSu,hSI⟩ := mem_filter.mp hS
  obtain ⟨hTv,hTI⟩ := mem_filter.mp hT
  let R := (Aᶜ.erase (y j)).erase (y l)
  have hRc : R.card = 2 := by
    have hyl : y l ∈ Aᶜ.erase (y j) :=
      mem_erase.mpr ⟨fun he => hjl (yinj he.symm),mem_compl.mpr (hy l)⟩
    rw [card_erase_of_mem hyl,card_erase_of_mem (mem_compl.mpr (hy j)),hAc]
  have eqR (W : Finset (Fin 8)) (hWI : A ∩ W = I) (hWc : W.card = 4)
      (hmem : W ∈ F u ∨ W ∈ F v) : W = I ∪ R := by
    have hd := card_sdiff_add_card_inter W A
    rw [inter_comm,hWI,hIc,hWc] at hd
    have hR' : W \ A = R :=
      eq_of_subset_of_card_le (forced W hWI hmem) (by rw [hRc]; omega)
    rw [← hR',← hWI]
    ext z
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have eqST : S = T :=
    (eqR S hSI (hsize _ _ hSu).1 (Or.inl hSu)).trans
      (eqR T hTI (hsize _ _ hTv).1 (Or.inr hTv)).symm
  obtain ⟨m,_,hm⟩ := hpart S (hsize _ _ hSu).1 (hsize _ _ hSu).2
  exact huv ((hm u hSu).trans (hm v (eqST.symm ▸ hTv)).symm)

theorem main_at (hres : H2) {k : ℕ} (hk : 3 ≤ k) (he : Even k)
    (hprime : 6 ≤ k → (k+1).Prime → PrimeHalfAt k) :
    OMA.R_Erdos835_johnson_chromaticNumber_R2.HalfAt k := by
  classical
  intro A hA
  rintro ⟨F,a,ha,hsize,hpart,hproper,heq,htrace⟩
  have hquota (I : Finset (Fin (2*k))) (hI : I ⊆ A) (hc : k ≤ 2*I.card) (i : Fin (k+1)) :=
    trace_quota hA hI hc F a (fun j B hb => (hsize j B hb).1) hpart (htrace I hI hc) i
  have hp : (k+1).Prime := hres k hk he (by
    intro t ht
    obtain ⟨I,hI,hIc⟩ := exists_subset_card_eq (s := A) (n := k-t) (by rw [hA]; omega)
    have : Nontrivial (Fin (k+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨b,hba⟩ := exists_ne a
    have hab := hba.symm
    have hq := hquota I hI (by omega) b
    have hKt : k-I.card = t := by omega
    rw [hKt, if_neg hab] at hq
    have hz := congrArg (fun x : ℤ => (x : ZMod (k+1))) hq
    push_cast at hz
    have hzero : (↑k : ZMod (k+1)) + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using ZMod.natCast_self (k+1)
    simp only [hzero, zero_mul, zero_sub, mul_neg_one] at hz
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hz.symm))
  let e : Equiv.Perm (Fin (k+1)) := Equiv.swap 0 a
  have he0 : e 0 = a := Equiv.swap_apply_left _ _
  let G (i : Fin (k+1)) := F (e i)
  have hAG : A ∈ G 0 := by simpa only [G,he0] using ha
  have gsize (i) (B) : B ∈ G i → B.card = k ∧ k ≤ 2*(A ∩ B).card := hsize (e i) B
  have gproper (i B C) : B ∈ G i → C ∈ G i → (B ∩ C).card + 1 ≠ k := hproper (e i) B C
  have gequator (i B) : B ∈ G i → 2*(A ∩ B).card = k → Bᶜ ∈ G i := heq (e i) B
  have gpart (B : Finset (Fin (2*k))) (hB : B.card = k) (hcap : k ≤ 2*(A ∩ B).card) :
      ∃! i, B ∈ G i := by
    obtain ⟨j,hj,huniq⟩ := hpart B hB hcap
    refine ⟨e.symm j, by simpa [G] using hj, fun i hi => ?_⟩
    apply e.injective
    simpa using huniq (e i) hi
  have gquota (I : Finset (Fin (2*k))) (hI : I ⊆ A) (hc : k ≤ 2*I.card) (i : Fin (k+1)) :
      ((k : ℤ)+1) * ((G i).filter (fun B => A ∩ B = I)).card =
        (k.choose (k-I.card) : ℤ) +
          (-1 : ℤ)^(k-I.card) * (if i = 0 then (k : ℤ) else -1) := by
    have eq : a = e i ↔ i = 0 := ⟨fun h => e.injective (h.symm.trans he0.symm),
      fun h => (h ▸ he0).symm⟩
    have hq := hquota I hI hc (e i)
    rw [if_congr eq rfl rfl] at hq
    split_ifs at hq ⊢ <;> convert hq using 2 <;> ring
  by_cases hk4 : k = 4
  · subst k
    refine no_half_four A hA G gsize gpart gproper ?_ ?_
    · intro I hI hc
      have hh := gquota I hI (by omega) 0
      change (5 : ℤ) * ((G 0).filter (fun B => A ∩ B = I)).card =
        (Nat.choose 4 (4-I.card) : ℤ) +
          (-1 : ℤ)^(4-I.card) * (if (0 : Fin 5) = 0 then (4 : ℤ) else -1) at hh
      rw [hc] at hh
      have num : (Nat.choose 4 (4-3) : ℤ) +
          (-1 : ℤ)^(4-3 : ℕ) * (if (0 : Fin 5) = 0 then (4 : ℤ) else -1) = 0 := by decide
      rw [num] at hh
      have hs := (mul_eq_zero.mp hh).resolve_left (by decide : (5 : ℤ) ≠ 0)
      exact_mod_cast hs
    · intro I hI hc i hi
      apply Finset.card_pos.mp
      have hh := gquota I hI (by omega) i
      change (5 : ℤ) * ((G i).filter (fun B => A ∩ B = I)).card =
        (Nat.choose 4 (4-I.card) : ℤ) +
          (-1 : ℤ)^(4-I.card) * (if i = 0 then (4 : ℤ) else -1) at hh
      rw [hc, if_neg hi] at hh
      have num : (Nat.choose 4 (4-2) : ℤ) + (-1 : ℤ)^(4-2 : ℕ) * (-1 : ℤ) = 5 := by decide
      rw [num] at hh
      have hmul : (5 : ℤ) * ((G i).filter (fun B => A ∩ B = I)).card = 5 * 1 := by
        simpa only [mul_one] using hh
      have hs := mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0) hmul
      rw [show ((G i).filter (fun B => A ∩ B = I)).card = 1 by exact_mod_cast hs]
      decide
  · have h6 : 6 ≤ k := by
      obtain ⟨l,hl⟩ := he
      omega
    exact hprime h6 hp A hA ⟨G,hAG,gsize,gpart,gproper,gequator,gquota⟩

theorem main : H1 → H2 → OMA.R_Erdos835_johnson_chromaticNumber_R2.H1 :=
  fun hprime hres k hk he => main_at hres hk he (hprime k)

end OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1

theorem preleg_ported_OMA_solution_1 : OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1.H2 :=
  OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1.prime_of_residues

open Finset SimpleGraph

theorem erdos835_of_prime_half
    (hprime : OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1.H1) :
    ∀ k ≥ 3, k + 2 ≤ (johnson (2 * k) k).chromaticNumber :=
  OMA.R_Erdos835_johnson_chromaticNumber_R2.main
    (OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1.main hprime
      preleg_ported_OMA_solution_1)
    OMA.erdos835_exactDesignTraces

theorem erdos835_at {k : ℕ} (hk : 3 ≤ k)
    (hprime : 6 ≤ k → (k+1).Prime → OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1.PrimeHalfAt k) :
    k + 2 ≤ (johnson (2 * k) k).chromaticNumber :=
  OMA.R_Erdos835_johnson_chromaticNumber_R2.main_at OMA.erdos835_exactDesignTraces hk fun he =>
    OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1.main_at preleg_ported_OMA_solution_1 hk he hprime

namespace OMA.E835

def pointSet (b : ℕ) : Finset ℕ := Finset.equivBitIndices b

def blockCode (S : Finset ℕ) : ℕ := Finset.equivBitIndices.symm S

@[simp] theorem pointSet_blockCode (S : Finset ℕ) : pointSet (blockCode S) = S :=
  Finset.equivBitIndices.apply_symm_apply S

@[simp] theorem blockCode_pointSet (b : ℕ) : blockCode (pointSet b) = b :=
  Finset.equivBitIndices.symm_apply_apply b

@[simp] theorem mem_pointSet {b i : ℕ} : i ∈ pointSet b ↔ b.testBit i := by
  simp [pointSet, Finset.equivBitIndices]

@[simp] theorem card_pointSet (b : ℕ) : (pointSet b).card = b.bitIndices.length := by
  change b.bitIndices.toFinset.card = b.bitIndices.length
  exact List.toFinset_card_of_nodup Nat.bitIndices_nodup

def smallSets (n r : ℕ) : List ℕ :=
  (List.range (2^n)).filter fun b => b.bitIndices.length == r

@[simp] theorem mem_smallSets {n r b : ℕ} :
    b ∈ smallSets n r ↔ b < 2^n ∧ (pointSet b).card = r := by
  simp [smallSets]

theorem points_bounded {b n i : ℕ} (hb : b < 2^n) (hi : i ∈ pointSet b) : i < n := by
  have h := Nat.ge_two_pow_of_testBit (mem_pointSet.mp hi)
  by_contra! hni
  exact hb.not_ge ((Nat.pow_le_pow_right (by decide) hni).trans h)

theorem code_bounded {n : ℕ} {S : Finset ℕ} (hS : ∀ i ∈ S, i < n) :
    blockCode S < 2^n := by
  classical
  have hsub : S ⊆ range n := fun i hi => mem_range.mpr (hS i hi)
  change (∑ i ∈ S, 2^i) < 2^n
  have H : ∑ i ∈ S, 2^i ≤ ∑ i ∈ range n, 2^i :=
    sum_le_sum_of_subset hsub
  have hsum (m : ℕ) : (∑ i ∈ range m, 2^i) + 1 = 2^m := by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      omega
  have ht := hsum n
  omega

theorem code_mem {n r : ℕ} {S : Finset ℕ} (hc : S.card = r) (hS : ∀ i ∈ S, i < n) :
    blockCode S ∈ smallSets n r :=
  mem_smallSets.mpr ⟨code_bounded hS, by simpa using hc⟩

def contained (t b : ℕ) : Bool := t.bitIndices.all (fun i => b.testBit i)

@[simp] theorem contained_iff {t b : ℕ} :
    contained t b = true ↔ pointSet t ⊆ pointSet b := by
  simp only [contained, List.all_eq_true, subset_iff, mem_pointSet, Nat.mem_bitIndices]

def separated (b c : ℕ) : Bool := (b &&& c).bitIndices.length < 3

@[simp] theorem separated_iff {b c : ℕ} :
    separated b c = true ↔ (pointSet b ∩ pointSet c).card < 3 := by
  have he : pointSet (b &&& c) = pointSet b ∩ pointSet c := by
    ext i
    simp [Nat.testBit_and]
  simp [separated, ← card_pointSet, he]

def QSystem (n : ℕ) (D : Set ℕ) : Prop :=
  (∀ b ∈ D, b ∈ smallSets n 4) ∧
    ∀ t ∈ smallSets n 3, ∃! b, b ∈ D ∧ contained t b = true

theorem separated_of_system {n b c : ℕ} {D : Set ℕ} (h : QSystem n D)
    (hb : b ∈ D) (hc : c ∈ D) (hne : b ≠ c) : separated b c = true := by
  apply separated_iff.mpr
  by_contra! hbig
  obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq hbig
  have hBt := (mem_smallSets.mp (h.1 b hb)).1
  have ht : blockCode T ∈ smallSets n 3 := code_mem hcard (fun i hi =>
    points_bounded hBt (mem_inter.mp (hT hi)).1)
  have hTb : contained (blockCode T) b = true := contained_iff.mpr
    (by rw [pointSet_blockCode]; exact hT.trans inter_subset_left)
  have hTc : contained (blockCode T) c = true := contained_iff.mpr
    (by rw [pointSet_blockCode]; exact hT.trans inter_subset_right)
  obtain ⟨d,_,hd⟩ := h.2 _ ht
  exact hne ((hd b ⟨hb,hTb⟩).trans (hd c ⟨hc,hTc⟩).symm)

theorem code_insert {i : ℕ} {S : Finset ℕ} (hi : i ∉ S) :
    blockCode (insert i S) = blockCode S + 2^i := by
  change (∑ j ∈ insert i S, 2^j) = (∑ j ∈ S, 2^j) + 2^i
  rw [sum_insert hi, Nat.add_comm]

def choices (n t : ℕ) (chosen : List ℕ) : List ℕ :=
  ((List.range n).filterMap fun i =>
    if t.testBit i then none else some (t + 2^i)).filter
      (fun b => chosen.all (separated b))

theorem mem_choices_of_block {n t b : ℕ} {chosen : List ℕ}
    (ht : t ∈ smallSets n 3) (hb : b ∈ smallSets n 4)
    (hsub : contained t b = true) (hsep : chosen.all (separated b) = true) :
    b ∈ choices n t chosen := by
  have hs := contained_iff.mp hsub
  have hcard : ((pointSet b) \ pointSet t).card = 1 := by
    rw [card_sdiff_of_subset hs, (mem_smallSets.mp hb).2, (mem_smallSets.mp ht).2]
  obtain ⟨i,hi⟩ := card_eq_one.mp hcard
  have hib : i ∈ pointSet b := (mem_sdiff.mp (by rw [hi]; exact mem_singleton_self _)).1
  have hit : i ∉ pointSet t := (mem_sdiff.mp (by rw [hi]; exact mem_singleton_self _)).2
  have hset : insert i (pointSet t) = pointSet b := by
    apply Subset.antisymm (insert_subset hib hs)
    intro j hj
    by_cases h : j ∈ pointSet t
    · exact mem_insert_of_mem h
    · have he : j ∈ pointSet b \ pointSet t := mem_sdiff.mpr ⟨hj,h⟩
      rw [hi,mem_singleton] at he
      subst j
      exact mem_insert_self _ _
  have he : t + 2^i = b := by
    rw [← blockCode_pointSet t,← code_insert hit,hset,blockCode_pointSet]
  apply List.mem_filter.mpr
  refine ⟨List.mem_filterMap.mpr ⟨i,List.mem_range.mpr (points_bounded (mem_smallSets.mp hb).1 hib),?_⟩,hsep⟩
  have hitb : t.testBit i = false := Bool.eq_false_of_not_eq_true (fun H => hit (mem_pointSet.mpr H))
  simp [hitb,he]

/-- Each row asks which block covers a particular still-uncovered triple. -/
inductive Split where
  | leaf
  | branch (triple : ℕ) (children : List (ℕ × Split))
deriving Inhabited

def extendSearch (n : ℕ) : ℕ → Split → List ℕ → Option (List (List ℕ))
  | 0, _, _ => none
  | _+1, .leaf, chosen => some [chosen]
  | fuel+1, .branch t children, chosen =>
    if (t < 2^n && t.bitIndices.length == 3) &&
        !(chosen.any (contained t)) &&
        (choices n t chosen).all (fun b => (children.lookup b).isSome) then
      ((choices n t chosen).mapM (fun b =>
        extendSearch n fuel ((children.lookup b).getD .leaf) (b::chosen))).map List.flatten
    else none

theorem some_path_complete {n : ℕ} {D : Set ℕ} (hD : QSystem n D) (tree : Split)
    {fuel : ℕ} {chosen : List ℕ} {outputs : List (List ℕ)}
    (hin : ∀ b ∈ chosen, b ∈ D)
    (h : extendSearch n fuel tree chosen = some outputs) :
    ∃ selection ∈ outputs, ∀ b ∈ selection, b ∈ D := by
  induction fuel generalizing tree chosen outputs with
  | zero => simp [extendSearch] at h
  | succ fuel ih =>
    cases tree with
    | leaf =>
      cases Option.some.inj h
      exact ⟨chosen,by simp,hin⟩
    | branch t children =>
      rw [extendSearch] at h
      split at h
      next hg =>
        have ht : t ∈ smallSets n 3 := by
          have hh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hg).1).1
          simpa using hh
        have huncovered : ∀ b ∈ chosen, contained t b ≠ true := by
          have hh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hg).1).2
          simpa [List.any_eq_false] using hh
        obtain ⟨b,⟨hb,hbt⟩,huniq⟩ := hD.2 t ht
        have hbc : b ∈ choices n t chosen := by
          apply mem_choices_of_block ht (hD.1 b hb) hbt
          apply List.all_eq_true.mpr
          intro c hc
          have hne : b ≠ c := by
            intro he
            rw [he] at hbt
            exact huncovered c hc hbt
          exact separated_of_system hD hb (hin c hc) hne
        -- Pull the branch result for the block selected by the actual system.
        generalize hMap : (choices n t chosen).mapM (fun a =>
          extendSearch n fuel ((children.lookup a).getD .leaf) (a::chosen)) = result at h
        cases result with
        | none => simp at h
        | some lists =>
          have out : List.flatten lists = outputs := Option.some.inj h
          have find {α β : Type} {L : List α} {f : α → Option β} {res : List β}
              (h : L.mapM f = some res) {a : α} (ha : a ∈ L) :
              ∃ v ∈ res, f a = some v := by
            induction L generalizing res with
            | nil => simp at ha
            | cons x L ih =>
              simp only [List.mapM_cons] at h
              cases hx : f x with
              | none => simp [hx] at h
              | some y =>
                cases ht : L.mapM f with
                | none => simp [hx,ht] at h
                | some ys =>
                  simp [hx,ht] at h
                  subst res
                  rcases List.mem_cons.mp ha with rfl | hrest
                  · exact ⟨y,by simp,hx⟩
                  · obtain ⟨v,hv,hf⟩ := ih ht hrest
                    exact ⟨v,by simp [hv],hf⟩
          obtain ⟨res,hres,hr⟩ := find hMap hbc
          obtain ⟨selection, hs, hsubset⟩ := ih _ (fun a ha =>
            (List.mem_cons.mp ha).elim (fun e => e.symm ▸ hb) (hin a)) hr
          exact ⟨selection,out ▸ List.mem_flatten.mpr ⟨res,hres,hs⟩,hsubset⟩
      next => contradiction

def subtriples (b : ℕ) : List ℕ :=
  b.bitIndices.map (fun i => b - 2^i)

theorem subtriples_contained {t b : ℕ} (h : t ∈ subtriples b) :
    contained t b = true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have hi' : i ∈ pointSet b := mem_pointSet.mpr (Nat.mem_bitIndices.mp hi)
  have hc : blockCode ((pointSet b).erase i) + 2^i = b := by
    change (∑ j ∈ (pointSet b).erase i, 2^j) + 2^i = b
    rw [sum_erase_add _ _ hi']
    exact blockCode_pointSet b
  have he : b - 2^i = blockCode ((pointSet b).erase i) := by omega
  exact contained_iff.mpr (by rw [he,pointSet_blockCode]; exact erase_subset _ _)

def allCovered (n : ℕ) (selection : List ℕ) : Bool :=
  (selection.flatMap subtriples).insertionSort (· ≤ ·) == smallSets n 3

theorem allCovered_sound {n t : ℕ} {L : List ℕ} (h : allCovered n L = true)
    (ht : t ∈ smallSets n 3) : ∃ a ∈ L, contained t a = true := by
  have he := eq_of_beq h
  have hmem : t ∈ (L.flatMap subtriples).insertionSort (· ≤ ·) := he ▸ ht
  obtain ⟨a,ha,hta⟩ := List.mem_flatMap.mp ((List.mem_insertionSort (· ≤ ·)).mp hmem)
  exact ⟨a,ha,subtriples_contained hta⟩

theorem eq_of_covered_path {n : ℕ} {S : Set ℕ} (hS : QSystem n S)
    {L : List ℕ} (hL : ∀ b ∈ L, b ∈ S) (hC : allCovered n L = true) :
    S = {b | b ∈ L} := by
  ext b
  constructor
  · intro hb
    obtain ⟨hbnd,hcard⟩ := mem_smallSets.mp (hS.1 b hb)
    obtain ⟨T,hT,hc⟩ := exists_subset_card_eq (show 3 ≤ (pointSet b).card by omega)
    have ht := code_mem hc (fun i hi => points_bounded hbnd (hT hi))
    have hcB : contained (blockCode T) b = true := contained_iff.mpr (by simpa using hT)
    obtain ⟨a,ha,hTa⟩ := allCovered_sound hC ht
    obtain ⟨c,_,hc⟩ := hS.2 _ ht
    have hab := (hc a ⟨hL a ha,hTa⟩).trans (hc b ⟨hb,hcB⟩).symm
    exact hab ▸ ha
  · exact hL b

/-- A permutation and its inverse on the initial interval; the lists are concrete certificate data. -/
structure PermWord where
  forward : List ℕ
  backward : List ℕ

def PermWord.f (p : PermWord) (i : ℕ) : ℕ := p.forward[i]?.getD i

def PermWord.g (p : PermWord) (i : ℕ) : ℕ := p.backward[i]?.getD i

def PermWord.good (n : ℕ) (p : PermWord) : Bool :=
  (List.range n).all fun i =>
    decide (p.f i < n ∧ p.g i < n ∧ p.f (p.g i) = i ∧ p.g (p.f i) = i)

theorem PermWord.spec {n : ℕ} {p : PermWord} (hp : p.good n = true) {i : ℕ} (hi : i < n) :
    p.f i < n ∧ p.g i < n ∧ p.f (p.g i) = i ∧ p.g (p.f i) = i := by
  simpa using (List.all_eq_true.mp hp i (List.mem_range.mpr hi))

def PermWord.symm (p : PermWord) : PermWord := ⟨p.backward,p.forward⟩

theorem PermWord.good_symm {n : ℕ} {p : PermWord} (hp : p.good n = true) :
    p.symm.good n = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have H := p.spec hp (List.mem_range.mp hi)
  exact decide_eq_true (show p.g i < n ∧ p.f i < n ∧ p.g (p.f i) = i ∧ p.f (p.g i) = i from
    ⟨H.2.1,H.1,H.2.2.2,H.2.2.1⟩)

def addPoint (i b : ℕ) : ℕ := if b.testBit i then b else b + 2^i

theorem pointSet_addPoint (i b : ℕ) : pointSet (addPoint i b) = insert i (pointSet b) := by
  unfold addPoint
  split
  next h => rw [insert_eq_of_mem (mem_pointSet.mpr h)]
  next h =>
    have hi : i ∉ pointSet b := fun hp => h (mem_pointSet.mp hp)
    have he := code_insert hi
    rw [blockCode_pointSet] at he
    rw [← he,pointSet_blockCode]

def imageCode (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | i::is => addPoint (f i) (imageCode f is)

theorem pointSet_imageCode (f : ℕ → ℕ) (is : List ℕ) :
    pointSet (imageCode f is) = is.toFinset.image f := by
  induction is with
  | nil => simp [imageCode,pointSet,Finset.equivBitIndices]
  | cons i is ih => rw [imageCode,pointSet_addPoint,ih,List.toFinset_cons,image_insert]

def rename (f : ℕ → ℕ) (b : ℕ) : ℕ := imageCode f b.bitIndices

@[simp] theorem pointSet_rename (f : ℕ → ℕ) (b : ℕ) : pointSet (rename f b) = (pointSet b).image f :=
  pointSet_imageCode f b.bitIndices

theorem rename_eq (f : ℕ → ℕ) (b : ℕ) : rename f b = blockCode ((pointSet b).image f) := by
  rw [← pointSet_rename,blockCode_pointSet]

theorem rename_bounded {n b : ℕ} {p : PermWord} (hp : p.good n = true) (hb : b < 2^n) :
    rename p.f b < 2^n := by
  rw [rename_eq]
  apply code_bounded
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact (p.spec hp (points_bounded hb hj)).1

theorem rename_leftInv {n b : ℕ} {p : PermWord} (hp : p.good n = true) (hb : b < 2^n) :
    rename p.g (rename p.f b) = b := by
  rw [rename_eq,pointSet_rename,image_image]
  have H : (pointSet b).image (p.g ∘ p.f) = pointSet b := by
    rw [show (pointSet b).image (p.g ∘ p.f) = (pointSet b).image id from
      image_congr (fun i hi => (p.spec hp (points_bounded hb hi)).2.2.2), image_id]
  rw [H,blockCode_pointSet]

theorem rename_rightInv {n b : ℕ} {p : PermWord} (hp : p.good n = true) (hb : b < 2^n) :
    rename p.f (rename p.g b) = b :=
  rename_leftInv (p := p.symm) (PermWord.good_symm hp) hb

theorem rename_injective {n b c : ℕ} {p : PermWord} (hp : p.good n = true)
    (hb : b < 2^n) (hc : c < 2^n) (he : rename p.f b = rename p.f c) : b = c := by
  simpa [rename_leftInv hp hb, rename_leftInv hp hc] using congrArg (rename p.g) he

theorem rename_smallSets {n b k : ℕ} {p : PermWord} (hp : p.good n = true) (hb : b ∈ smallSets n k) :
    rename p.f b ∈ smallSets n k := by
  obtain ⟨hbound,hcard⟩ := mem_smallSets.mp hb
  refine mem_smallSets.mpr ⟨rename_bounded hp hbound,?_⟩
  rw [pointSet_rename,card_image_of_injOn ?_,hcard]
  intro i hi j hj hij
  have h₁ := (p.spec hp (points_bounded hbound hi)).2.2.2
  have h₂ := (p.spec hp (points_bounded hbound hj)).2.2.2
  rw [hij] at h₁
  exact h₁.symm.trans h₂

theorem rename_contained {n b t : ℕ} {p : PermWord} (hp : p.good n = true)
    (hb : b < 2^n) (ht : t < 2^n) :
    contained (rename p.f t) (rename p.f b) = true ↔ contained t b = true := by
  rw [contained_iff,contained_iff,pointSet_rename,pointSet_rename]
  constructor
  · intro h i hi
    obtain ⟨j,hj,hji⟩ := mem_image.mp (h (mem_image_of_mem _ hi))
    have h₁ := (p.spec hp (points_bounded hb hj)).2.2.2
    have h₂ := (p.spec hp (points_bounded ht hi)).2.2.2
    rw [hji] at h₁
    exact (h₁.symm.trans h₂) ▸ hj
  · intro h
    exact image_mono _ h

def renameFamily (f : ℕ → ℕ) (D : Set ℕ) : Set ℕ := rename f '' D

theorem rename_system {n : ℕ} {p : PermWord} (hp : p.good n = true) {D : Set ℕ} (hD : QSystem n D) :
    QSystem n (renameFamily p.f D) := by
  constructor
  · rintro b ⟨a,ha,rfl⟩
    exact rename_smallSets hp (hD.1 a ha)
  · intro t ht
    have htBound := (mem_smallSets.mp ht).1
    have ht' : rename p.g t ∈ smallSets n 3 := rename_smallSets (p := p.symm) (PermWord.good_symm hp) ht
    have hrename : rename p.f (rename p.g t) = t := rename_rightInv hp htBound
    obtain ⟨a,⟨ha,hta⟩,hu⟩ := hD.2 _ ht'
    have htb : contained t (rename p.f a) = true := by
      rw [← hrename,rename_contained hp (mem_smallSets.mp (hD.1 a ha)).1 (mem_smallSets.mp ht').1]
      exact hta
    refine ⟨rename p.f a,⟨⟨a,ha,rfl⟩,htb⟩,?_⟩
    rintro b ⟨⟨c,hc,rfl⟩,htc⟩
    have H := (rename_contained hp (mem_smallSets.mp (hD.1 c hc)).1 (mem_smallSets.mp ht').1).mp
      (hrename.symm ▸ htc)
    exact congrArg (rename p.f) (hu c ⟨hc,H⟩)

theorem rename_disjoint {n : ℕ} {p : PermWord} (hp : p.good n = true)
    {A B : Set ℕ} (hA : QSystem n A) (hB : QSystem n B) (hdis : Disjoint A B) :
    Disjoint (renameFamily p.f A) (renameFamily p.f B) := by
  apply Set.disjoint_left.mpr
  rintro q ⟨a,ha,haq⟩ ⟨b,hb,hbq⟩
  have h := rename_injective hp (mem_smallSets.mp (hA.1 a ha)).1
    (mem_smallSets.mp (hB.1 b hb)).1 (haq.trans hbq.symm)
  exact Set.disjoint_left.mp hdis (h ▸ ha) hb

theorem rename_family_list (f : ℕ → ℕ) (L : List ℕ) :
    renameFamily f {b | b ∈ L} = {b | b ∈ L.map (rename f)} := by
  ext b
  simp [renameFamily,List.mem_map]

theorem rename_cancel {n : ℕ} {p : PermWord} (hp : p.good n = true)
    {D : Set ℕ} (hD : QSystem n D) :
    renameFamily p.g (renameFamily p.f D) = D := by
  ext b
  simp only [renameFamily, Set.mem_image]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,e⟩
    rw [rename_leftInv hp (mem_smallSets.mp (hD.1 a ha)).1] at e
    exact e ▸ ha
  · intro hb
    exact ⟨_,⟨b,hb,rfl⟩,rename_leftInv hp (mem_smallSets.mp (hD.1 b hb)).1⟩

def firstCommon : ℕ → List ℕ → List ℕ → Bool
  | fuel+1, a::as, b::bs =>
    if a = b then true
    else if a < b then firstCommon fuel as (b::bs)
    else firstCommon fuel (a::as) bs
  | _, _, _ => false

theorem firstCommon_sound {fuel : ℕ} {A B : List ℕ} (h : firstCommon fuel A B = true) :
    ∃ x, x ∈ A ∧ x ∈ B := by
  induction fuel generalizing A B with
  | zero => simp [firstCommon] at h
  | succ fuel ih =>
    cases A with
    | nil => simp [firstCommon] at h
    | cons a as =>
      cases B with
      | nil => simp [firstCommon] at h
      | cons b bs =>
        simp only [firstCommon] at h
        split at h
        next hab => subst b; exact ⟨a,by simp,by simp⟩
        next =>
          split at h
          next =>
            obtain ⟨x,hx,hy⟩ := ih h
            exact ⟨x,List.mem_cons_of_mem _ hx,hy⟩
          next =>
            obtain ⟨x,hx,hy⟩ := ih h
            exact ⟨x,hx,List.mem_cons_of_mem _ hy⟩

def mutuallyDisjoint (A B : List ℕ) : Bool := !firstCommon (A.length + B.length) A B

theorem disjoint_bool {A B : List ℕ}
    (h : Disjoint {b | b ∈ A} ({b | b ∈ B} : Set ℕ)) :
    mutuallyDisjoint A B = true := by
  suffices firstCommon (A.length + B.length) A B = false by simp [mutuallyDisjoint,this]
  apply Bool.eq_false_of_not_eq_true
  intro hc
  obtain ⟨x,hA,hB⟩ := firstCommon_sound hc
  exact Set.disjoint_left.mp h hA hB

/-- Iterate over each possible first choice with the suffix following it. -/
def firstChoice {α : Type} (p : α → List α → Bool) : List α → Bool
  | [] => false
  | a::as => p a as || firstChoice p as

def packSearch : ℕ → List (List ℕ) → Bool
  | 0, _ => true
  | k+1, L => firstChoice (fun A tail =>
    packSearch k (tail.filter (mutuallyDisjoint A))) L

theorem firstChoice_select {α : Type} [DecidableEq α] {T : Finset α} (hT : T.Nonempty)
    {L : List α} (hsub : ∀ a ∈ T, a ∈ L) {p : α → List α → Bool}
    (hp : ∀ a ∈ T, ∀ R : List α, (∀ b ∈ T.erase a, b ∈ R) → p a R = true) :
    firstChoice p L = true := by
  induction L with
  | nil =>
    obtain ⟨a,ha⟩ := hT
    exact False.elim (List.not_mem_nil (hsub a ha))
  | cons a as ih =>
    rw [firstChoice]
    by_cases h : a ∈ T
    · have hrest (b : α) (hb : b ∈ T.erase a) : b ∈ as :=
        (List.mem_cons.mp (hsub b (mem_erase.mp hb).2)).resolve_left (mem_erase.mp hb).1
      simp [hp a h as hrest]
    · have hrest (b : α) (hb : b ∈ T) : b ∈ as :=
        (List.mem_cons.mp (hsub b hb)).resolve_left fun eq => h (eq ▸ hb)
      simp [ih hrest]

theorem packing_sound {k : ℕ} {L : List (List ℕ)} {T : Finset (List ℕ)}
    (hc : T.card = k) (hsub : ∀ A ∈ T, A ∈ L)
    (hsep : (T : Set (List ℕ)).Pairwise (fun A B => mutuallyDisjoint A B = true)) :
    packSearch k L = true := by
  induction k generalizing L T with
  | zero => rfl
  | succ k ih =>
    rw [packSearch]
    apply firstChoice_select (card_pos.mp (by omega)) hsub
    intro A hA R hR
    apply ih (T := T.erase A)
    · rw [card_erase_of_mem hA,hc]
      omega
    · intro B hB
      exact List.mem_filter.mpr ⟨hR B hB,hsep hA (mem_erase.mp hB).2 (mem_erase.mp hB).1.symm⟩
    · exact hsep.mono (coe_subset.mpr (erase_subset _ _))

structure ProofTables where
  seeds : List ℕ
  matchSearch : Split
  matchWords : List (List ℕ × PermWord)
  normSearch : Split
  normWords : List (List ℕ × PermWord)
  canonical : List ℕ

  prunes : Array (Array ℕ)

/-- A hint may discard a candidate only if it exhibits a block in common
with the canonical system. -/
def prune (C : ProofTables) (m q : List ℕ × PermWord) (i j : ℕ) : Bool :=
  let b := ((C.prunes[i]?.getD #[])[j]?).getD 0
  q.1.contains b && C.canonical.contains (rename m.2.f b)

def shortlist (C : ProofTables) : List (List ℕ) :=
  C.matchWords.zipIdx.flatMap fun (m,i) =>
    C.normWords.zipIdx.filterMap fun (q,j) =>
      if prune C m q i j then none else some ((q.1.map (rename m.2.f)).insertionSort (· ≤ ·))

theorem shortlist_complete {C : ProofTables} {m q : List ℕ × PermWord}
    (hm : m ∈ C.matchWords) (hq : q ∈ C.normWords)
    (hd : Disjoint {b | b ∈ C.canonical} ({b | b ∈ q.1.map (rename m.2.f)} : Set ℕ)) :
    (q.1.map (rename m.2.f)).insertionSort (· ≤ ·) ∈ shortlist C := by
  obtain ⟨i,hi⟩ : ∃ i, (m,i) ∈ C.matchWords.zipIdx := by
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
    exact ⟨i,List.mem_iff_getElem.mpr ⟨i,by simpa using hi,by simp [List.getElem_zipIdx,he]⟩⟩
  obtain ⟨j,hj⟩ : ∃ j, (q,j) ∈ C.normWords.zipIdx := by
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hq
    exact ⟨j,List.mem_iff_getElem.mpr ⟨j,by simpa using hj,by simp [List.getElem_zipIdx,he]⟩⟩
  have hp : prune C m q i j = false := by
    apply Bool.eq_false_of_not_eq_true
    intro h
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    let b := ((C.prunes[i]?.getD #[])[j]?).getD 0
    exact Set.disjoint_left.mp hd (by simpa using h₂ : rename m.2.f b ∈ C.canonical)
      (List.mem_map.mpr ⟨b,by simpa using h₁,rfl⟩)
  apply List.mem_flatMap.mpr
  refine ⟨(m,i),hi,List.mem_filterMap.mpr ⟨(q,j),hj,?_⟩⟩
  simp [hp]

structure ValidTables (n : ℕ) (C : ProofTables) : Prop where
  canonicalBounded : C.canonical.all (fun b => b < 2^n) = true
  seedsBounded : C.seeds.all (fun b => b < 2^n) = true
  matchEnumerate :
    extendSearch n 32 C.matchSearch [] = some (C.matchWords.map Prod.fst)
  matchGood : C.matchWords.all (fun r => r.2.good n &&
    (C.seeds.map (rename r.2.f)).all r.1.contains) = true
  normEnumerate :
    extendSearch n 32 C.normSearch C.seeds = some (C.normWords.map Prod.fst)
  normGood : C.normWords.all (fun r => r.2.good n && allCovered n r.1 &&
    (r.1.insertionSort (· ≤ ·) == (C.canonical.map (rename r.2.f)).insertionSort (· ≤ ·))) = true

theorem complete_tables {n : ℕ} {C : ProofTables} (hc : ValidTables n C) {D : Set ℕ}
    (hD : QSystem n D) :
    ∃ m ∈ C.matchWords, ∃ q ∈ C.normWords,
      m.2.good n = true ∧ q.2.good n = true ∧
      D = {b | b ∈ q.1.map (rename m.2.f)} ∧
      {b | b ∈ q.1} = renameFamily q.2.f {b | b ∈ C.canonical} := by
  obtain ⟨M,hM,hMsub⟩ := some_path_complete hD C.matchSearch
    (by simp : ∀ b ∈ ([] : List ℕ), b ∈ D) hc.matchEnumerate
  obtain ⟨m,hm,hmM⟩ := List.mem_map.mp hM
  subst M
  have hg := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc.matchGood m hm)
  have hN := rename_system (PermWord.good_symm hg.1) hD
  have hinit (a : ℕ) (ha : a ∈ C.seeds) : a ∈ renameFamily m.2.g D := by
    have H := List.all_eq_true.mp hg.2 _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
    have H' := hMsub _ (by simpa using H)
    have hBound : a < 2^n := of_decide_eq_true (List.all_eq_true.mp hc.seedsBounded a ha)
    exact ⟨rename m.2.f a,H',rename_leftInv hg.1 hBound⟩
  obtain ⟨Q,hQ,hQsub⟩ := some_path_complete hN C.normSearch hinit hc.normEnumerate
  obtain ⟨q,hq,hqQ⟩ := List.mem_map.mp hQ
  subst Q
  have hqg := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc.normGood q hq)).1
  have hqiso := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc.normGood q hq)).2
  have H := eq_of_covered_path hN hQsub hqg.2
  refine ⟨m,hm,q,hq,hg.1,hqg.1,?_,?_⟩
  · have h := congrArg (renameFamily m.2.f) H
    have Hcancel : renameFamily m.2.f (renameFamily m.2.g D) = D :=
      rename_cancel (p := m.2.symm) (PermWord.good_symm hg.1) hD
    change renameFamily m.2.f (renameFamily m.2.g D) = _ at h
    rw [Hcancel,rename_family_list] at h
    exact h
  · rw [rename_family_list]
    have iso := eq_of_beq hqiso
    ext b
    simpa only [Set.mem_ofPred_eq,List.mem_insertionSort] using Iff.of_eq (congrArg (fun s : List ℕ => b ∈ s) iso)

theorem rename_cancel_bounded {n : ℕ} {p : PermWord} (hp : p.good n = true)
    {D : Set ℕ} (hD : ∀ b ∈ D, b < 2^n) :
    renameFamily p.g (renameFamily p.f D) = D := by
  ext b
  simp only [renameFamily, Set.mem_image]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,e⟩
    rw [rename_leftInv hp (hD a ha)] at e
    exact e ▸ ha
  · intro hb
    exact ⟨_,⟨b,hb,rfl⟩,rename_leftInv hp (hD b hb)⟩

theorem no_pack_of_tables {n l : ℕ} {C : ProofTables} (hc : ValidTables n C)
    (hno : packSearch l (shortlist C) = false) (ht : 7 ∈ smallSets n 3)
    (F : Fin (l+1) → Set ℕ) (hF : ∀ b, QSystem n (F b))
    (hdis : Pairwise (fun i j => Disjoint (F i) (F j))) : False := by
  classical
  obtain ⟨m0,hm0,q0,hq0,hmg,hqg,hF0,hqIso⟩ := complete_tables hc (hF 0)
  let G (i : Fin (l+1)) := renameFamily q0.2.g (renameFamily m0.2.g (F i))
  have hM (i : Fin (l+1)) : QSystem n (renameFamily m0.2.g (F i)) :=
    rename_system (p := m0.2.symm) (PermWord.good_symm hmg) (hF i)
  have hG (i) : QSystem n (G i) :=
    rename_system (p := q0.2.symm) (PermWord.good_symm hqg) (hM i)
  have hGdis : Pairwise (fun i j => Disjoint (G i) (G j)) := by
    intro i j hij
    exact rename_disjoint (p := q0.2.symm) (PermWord.good_symm hqg) (hM i) (hM j)
      (rename_disjoint (p := m0.2.symm) (PermWord.good_symm hmg) (hF i) (hF j) (hdis hij))
  have hcanon : G 0 = {b | b ∈ C.canonical} := by
    have hFR : F 0 = renameFamily m0.2.f {b | b ∈ q0.1} := by
      rw [rename_family_list,hF0]
    have hQBound (b) (hb : b ∈ ({b | b ∈ q0.1} : Set ℕ)) : b < 2^n := by
      rw [hqIso] at hb
      obtain ⟨a,ha,rfl⟩ := hb
      exact rename_bounded hqg (of_decide_eq_true (List.all_eq_true.mp hc.canonicalBounded a ha))
    unfold G
    rw [hFR,rename_cancel_bounded hmg hQBound,hqIso,rename_cancel_bounded hqg]
    intro b hb
    exact of_decide_eq_true (List.all_eq_true.mp hc.canonicalBounded b hb)
  have chooseRep (i : Fin l) : ∃ A ∈ shortlist C, G i.succ = {b | b ∈ A} := by
    obtain ⟨m,hm,q,hq,hmGood,hqGood,hEq,_⟩ := complete_tables hc (hG i.succ)
    have disj : Disjoint (G 0) (G i.succ) := hGdis (Ne.symm (Fin.succ_ne_zero i))
    rw [hcanon,hEq] at disj
    exact ⟨_,shortlist_complete hm hq disj,by simpa only [List.mem_insertionSort] using hEq⟩
  choose L hL hEq using chooseRep
  have hInj : Function.Injective L := by
    intro i j h
    by_contra! hne
    obtain ⟨b,⟨hb,_⟩,_⟩ := (hG i.succ).2 7 ht
    have hEqSet : G i.succ = G j.succ := by rw [hEq i,hEq j,h]
    exact Set.disjoint_left.mp (hGdis (fun e => hne (Fin.succ_injective _ e))) hb
      (hEqSet ▸ hb)
  let E : Fin l ↪ List ℕ := ⟨L,hInj⟩
  let T := Finset.univ.map E
  have hcT : T.card = l := by simp [T]
  have hsub (A : List ℕ) (hA : A ∈ T) : A ∈ shortlist C := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hA
    exact hL i
  have hsep : (T : Set (List ℕ)).Pairwise (fun A B => mutuallyDisjoint A B = true) := by
    intro A hA B hB hne
    obtain ⟨i,_,rfl⟩ := mem_map.mp hA
    obtain ⟨j,_,rfl⟩ := mem_map.mp hB
    have hh : Disjoint (G i.succ) (G j.succ) := hGdis (show i.succ ≠ j.succ from fun e => hne (congrArg E (Fin.succ_injective _ e)))
    rw [hEq i,hEq j] at hh
    exact disjoint_bool hh
  exact Bool.false_ne_true (hno ▸ packing_sound hcT hsub hsep)

abbrev Vertices (n m : ℕ) := {S : Finset (Fin n) // S.card = m}

theorem extend_colors {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (c : (SimpleGraph.johnson n m).Coloring (Fin (n-m+1)))
    (T : Finset (Fin n)) (hT : T.card = m-1) (a : Fin (n-m+1)) :
    ∃! A : Vertices n m, T ⊆ A.1 ∧ c A = a := by
  classical
  let R : Finset (Fin n) := univ \ T
  let ext (x : R) : Vertices n m := ⟨insert x.1 T,by
    rw [card_insert_of_notMem (mem_sdiff.mp x.2).2,hT]
    omega⟩
  have adj (A B : Vertices n m) (hA : T ⊆ A.1) (hB : T ⊆ B.1) (hne : A ≠ B) :
      (SimpleGraph.johnson n m).Adj A B := by
    apply johnson_adj_iff_ge.mpr
    have hcard := card_le_card (subset_inter hA hB)
    exact ⟨hne,by omega⟩
  have hIj : Function.Injective (fun x : R => c (ext x)) := by
    intro x y he
    by_contra hn
    have hne : ext x ≠ ext y := by
      intro e
      have hmem : x.1 ∈ (ext y).1 := e ▸ mem_insert_self _ _
      have hxy := (mem_insert.mp hmem).resolve_right (mem_sdiff.mp x.2).2
      exact hn (Subtype.ext hxy)
    exact (c.valid (adj _ _ (subset_insert _ _) (subset_insert _ _) hne)) he
  have hR : Fintype.card R = Fintype.card (Fin (n-m+1)) := by
    simp [R,hT]
    omega
  have hSurj := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hIj,hR⟩).2
  obtain ⟨x,hx⟩ := hSurj a
  refine ⟨ext x,⟨subset_insert _ _,hx⟩,?_⟩
  rintro B ⟨hB,hBa⟩
  by_contra hne
  exact (c.valid (adj _ _ hB (subset_insert _ _) hne)) (hBa.trans hx.symm)

def toNatPoints (n : ℕ) : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩

def colorsToSystems {n : ℕ} (c : (SimpleGraph.johnson n 4).Coloring (Fin (n-4+1)))
    (a : Fin (n-4+1)) : Set ℕ :=
  {b | ∃ A : Vertices n 4, c A = a ∧ blockCode (A.1.map (toNatPoints n)) = b}

theorem codes_to_system {n : ℕ} (h4 : 4 ≤ n)
    (c : (SimpleGraph.johnson n 4).Coloring (Fin (n-4+1))) (a : Fin (n-4+1)) :
    QSystem n (colorsToSystems c a) := by
  classical
  constructor
  · rintro b ⟨A,hA,rfl⟩
    exact code_mem (by simp [A.2]) (fun i hi => by
      obtain ⟨x,_,rfl⟩ := mem_map.mp hi
      exact x.isLt)
  · intro t ht
    let T : Finset (Fin n) := univ.filter (fun i => i.val ∈ pointSet t)
    have hMap : T.map (toNatPoints n) = pointSet t := by
      ext x
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := mem_map.mp h
        exact (mem_filter.mp hi).2
      · intro hx
        have hn := points_bounded (mem_smallSets.mp ht).1 hx
        exact mem_map.mpr ⟨⟨x,hn⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
    have hcard : T.card = 4-1 := by
      rw [← card_map (f := toNatPoints n),hMap]
      exact (mem_smallSets.mp ht).2
    have hIncl (A : Vertices n 4) : contained t (blockCode (A.1.map (toNatPoints n))) = true ↔ T ⊆ A.1 := by
      rw [contained_iff,pointSet_blockCode,← hMap,map_subset_map]
    obtain ⟨A,⟨hTA,hAc⟩,huniq⟩ := extend_colors (by decide) h4 c T hcard a
    refine ⟨blockCode (A.1.map (toNatPoints n)),⟨⟨A,hAc,rfl⟩,(hIncl A).mpr hTA⟩,?_⟩
    rintro b ⟨⟨B,hB,rfl⟩,hTB⟩
    rw [huniq B ⟨(hIncl B).mp hTB,hB⟩]

theorem different_colors_disjoint {n : ℕ}
    (c : (SimpleGraph.johnson n 4).Coloring (Fin (n-4+1))) :
    Pairwise (fun a b => Disjoint (colorsToSystems c a) (colorsToSystems c b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro x ⟨A,hA,hcodeA⟩ ⟨B,hB,hcodeB⟩
  have he : A = B := by
    apply Subtype.ext
    have hh := congrArg pointSet (hcodeA.trans hcodeB.symm)
    exact Finset.map_injective (toNatPoints n) (by simpa only [pointSet_blockCode] using hh)
  exact hab (hA.symm.trans (he.symm ▸ hB))

def tables10 : ProofTables where
  seeds := [15, 51, 195, 771]
  matchSearch := (.branch 7 [
    (15, (.branch 19 [
      (51, (.branch 67 [
        (195, (.branch 259 [
          (771, .leaf)
        ])),
        (323, (.branch 131 [
          (643, .leaf)
        ])),
        (579, (.branch 131 [
          (387, .leaf)
        ]))
      ])),
      (83, (.branch 35 [
        (163, (.branch 259 [
          (771, .leaf)
        ])),
        (291, (.branch 131 [
          (643, .leaf)
        ])),
        (547, (.branch 131 [
          (387, .leaf)
        ]))
      ])),
      (147, (.branch 35 [
        (99, (.branch 259 [
          (771, .leaf)
        ])),
        (291, (.branch 67 [
          (579, .leaf)
        ])),
        (547, (.branch 67 [
          (323, .leaf)
        ]))
      ])),
      (275, (.branch 35 [
        (99, (.branch 131 [
          (643, .leaf)
        ])),
        (163, (.branch 67 [
          (579, .leaf)
        ])),
        (547, (.branch 67 [
          (195, .leaf)
        ]))
      ])),
      (531, (.branch 35 [
        (99, (.branch 131 [
          (387, .leaf)
        ])),
        (163, (.branch 67 [
          (323, .leaf)
        ])),
        (291, (.branch 67 [
          (195, .leaf)
        ]))
      ]))
    ])),
    (23, (.branch 11 [
      (43, (.branch 67 [
        (195, (.branch 259 [
          (771, .leaf)
        ])),
        (323, (.branch 131 [
          (643, .leaf)
        ])),
        (579, (.branch 131 [
          (387, .leaf)
        ]))
      ])),
      (75, (.branch 35 [
        (163, (.branch 259 [
          (771, .leaf)
        ])),
        (291, (.branch 131 [
          (643, .leaf)
        ])),
        (547, (.branch 131 [
          (387, .leaf)
        ]))
      ])),
      (139, (.branch 35 [
        (99, (.branch 259 [
          (771, .leaf)
        ])),
        (291, (.branch 67 [
          (579, .leaf)
        ])),
        (547, (.branch 67 [
          (323, .leaf)
        ]))
      ])),
      (267, (.branch 35 [
        (99, (.branch 131 [
          (643, .leaf)
        ])),
        (163, (.branch 67 [
          (579, .leaf)
        ])),
        (547, (.branch 67 [
          (195, .leaf)
        ]))
      ])),
      (523, (.branch 35 [
        (99, (.branch 131 [
          (387, .leaf)
        ])),
        (163, (.branch 67 [
          (323, .leaf)
        ])),
        (291, (.branch 67 [
          (195, .leaf)
        ]))
      ]))
    ])),
    (39, (.branch 11 [
      (27, (.branch 67 [
        (195, (.branch 259 [
          (771, .leaf)
        ])),
        (323, (.branch 131 [
          (643, .leaf)
        ])),
        (579, (.branch 131 [
          (387, .leaf)
        ]))
      ])),
      (75, (.branch 19 [
        (147, (.branch 259 [
          (771, .leaf)
        ])),
        (275, (.branch 131 [
          (643, .leaf)
        ])),
        (531, (.branch 131 [
          (387, .leaf)
        ]))
      ])),
      (139, (.branch 19 [
        (83, (.branch 259 [
          (771, .leaf)
        ])),
        (275, (.branch 67 [
          (579, .leaf)
        ])),
        (531, (.branch 67 [
          (323, .leaf)
        ]))
      ])),
      (267, (.branch 19 [
        (83, (.branch 131 [
          (643, .leaf)
        ])),
        (147, (.branch 67 [
          (579, .leaf)
        ])),
        (531, (.branch 67 [
          (195, .leaf)
        ]))
      ])),
      (523, (.branch 19 [
        (83, (.branch 131 [
          (387, .leaf)
        ])),
        (147, (.branch 67 [
          (323, .leaf)
        ])),
        (275, (.branch 67 [
          (195, .leaf)
        ]))
      ]))
    ])),
    (71, (.branch 11 [
      (27, (.branch 35 [
        (163, (.branch 259 [
          (771, .leaf)
        ])),
        (291, (.branch 131 [
          (643, .leaf)
        ])),
        (547, (.branch 131 [
          (387, .leaf)
        ]))
      ])),
      (43, (.branch 19 [
        (147, (.branch 259 [
          (771, .leaf)
        ])),
        (275, (.branch 131 [
          (643, .leaf)
        ])),
        (531, (.branch 131 [
          (387, .leaf)
        ]))
      ])),
      (139, (.branch 19 [
        (51, (.branch 259 [
          (771, .leaf)
        ])),
        (275, (.branch 35 [
          (547, .leaf)
        ])),
        (531, (.branch 35 [
          (291, .leaf)
        ]))
      ])),
      (267, (.branch 19 [
        (51, (.branch 131 [
          (643, .leaf)
        ])),
        (147, (.branch 35 [
          (547, .leaf)
        ])),
        (531, (.branch 35 [
          (163, .leaf)
        ]))
      ])),
      (523, (.branch 19 [
        (51, (.branch 131 [
          (387, .leaf)
        ])),
        (147, (.branch 35 [
          (291, .leaf)
        ])),
        (275, (.branch 35 [
          (163, .leaf)
        ]))
      ]))
    ])),
    (135, (.branch 11 [
      (27, (.branch 35 [
        (99, (.branch 259 [
          (771, .leaf)
        ])),
        (291, (.branch 67 [
          (579, .leaf)
        ])),
        (547, (.branch 67 [
          (323, .leaf)
        ]))
      ])),
      (43, (.branch 19 [
        (83, (.branch 259 [
          (771, .leaf)
        ])),
        (275, (.branch 67 [
          (579, .leaf)
        ])),
        (531, (.branch 67 [
          (323, .leaf)
        ]))
      ])),
      (75, (.branch 19 [
        (51, (.branch 259 [
          (771, .leaf)
        ])),
        (275, (.branch 35 [
          (547, .leaf)
        ])),
        (531, (.branch 35 [
          (291, .leaf)
        ]))
      ])),
      (267, (.branch 19 [
        (51, (.branch 67 [
          (579, .leaf)
        ])),
        (83, (.branch 35 [
          (547, .leaf)
        ])),
        (531, (.branch 35 [
          (99, .leaf)
        ]))
      ])),
      (523, (.branch 19 [
        (51, (.branch 67 [
          (323, .leaf)
        ])),
        (83, (.branch 35 [
          (291, .leaf)
        ])),
        (275, (.branch 35 [
          (99, .leaf)
        ]))
      ]))
    ])),
    (263, (.branch 11 [
      (27, (.branch 35 [
        (99, (.branch 131 [
          (643, .leaf)
        ])),
        (163, (.branch 67 [
          (579, .leaf)
        ])),
        (547, (.branch 67 [
          (195, .leaf)
        ]))
      ])),
      (43, (.branch 19 [
        (83, (.branch 131 [
          (643, .leaf)
        ])),
        (147, (.branch 67 [
          (579, .leaf)
        ])),
        (531, (.branch 67 [
          (195, .leaf)
        ]))
      ])),
      (75, (.branch 19 [
        (51, (.branch 131 [
          (643, .leaf)
        ])),
        (147, (.branch 35 [
          (547, .leaf)
        ])),
        (531, (.branch 35 [
          (163, .leaf)
        ]))
      ])),
      (139, (.branch 19 [
        (51, (.branch 67 [
          (579, .leaf)
        ])),
        (83, (.branch 35 [
          (547, .leaf)
        ])),
        (531, (.branch 35 [
          (99, .leaf)
        ]))
      ])),
      (523, (.branch 19 [
        (51, (.branch 67 [
          (195, .leaf)
        ])),
        (83, (.branch 35 [
          (163, .leaf)
        ])),
        (147, (.branch 35 [
          (99, .leaf)
        ]))
      ]))
    ])),
    (519, (.branch 11 [
      (27, (.branch 35 [
        (99, (.branch 131 [
          (387, .leaf)
        ])),
        (163, (.branch 67 [
          (323, .leaf)
        ])),
        (291, (.branch 67 [
          (195, .leaf)
        ]))
      ])),
      (43, (.branch 19 [
        (83, (.branch 131 [
          (387, .leaf)
        ])),
        (147, (.branch 67 [
          (323, .leaf)
        ])),
        (275, (.branch 67 [
          (195, .leaf)
        ]))
      ])),
      (75, (.branch 19 [
        (51, (.branch 131 [
          (387, .leaf)
        ])),
        (147, (.branch 35 [
          (291, .leaf)
        ])),
        (275, (.branch 35 [
          (163, .leaf)
        ]))
      ])),
      (139, (.branch 19 [
        (51, (.branch 67 [
          (323, .leaf)
        ])),
        (83, (.branch 35 [
          (291, .leaf)
        ])),
        (275, (.branch 35 [
          (99, .leaf)
        ]))
      ])),
      (267, (.branch 19 [
        (51, (.branch 67 [
          (195, .leaf)
        ])),
        (83, (.branch 35 [
          (163, .leaf)
        ])),
        (147, (.branch 35 [
          (99, .leaf)
        ]))
      ]))
    ]))
  ])
  matchWords := [
  ([771, 195, 51, 15], ⟨[0, 1, 8, 9, 6, 7, 4, 5, 2, 3], [0, 1, 8, 9, 6, 7, 4, 5, 2, 3]⟩),
  ([643, 323, 51, 15], ⟨[0, 1, 7, 9, 6, 8, 4, 5, 2, 3], [0, 1, 8, 9, 6, 7, 4, 2, 5, 3]⟩),
  ([387, 579, 51, 15], ⟨[0, 1, 7, 8, 6, 9, 4, 5, 2, 3], [0, 1, 8, 9, 6, 7, 4, 2, 3, 5]⟩),
  ([771, 163, 83, 15], ⟨[0, 1, 8, 9, 5, 7, 4, 6, 2, 3], [0, 1, 8, 9, 6, 4, 7, 5, 2, 3]⟩),
  ([643, 291, 83, 15], ⟨[0, 1, 7, 9, 5, 8, 4, 6, 2, 3], [0, 1, 8, 9, 6, 4, 7, 2, 5, 3]⟩),
  ([387, 547, 83, 15], ⟨[0, 1, 7, 8, 5, 9, 4, 6, 2, 3], [0, 1, 8, 9, 6, 4, 7, 2, 3, 5]⟩),
  ([771, 99, 147, 15], ⟨[0, 1, 8, 9, 5, 6, 4, 7, 2, 3], [0, 1, 8, 9, 6, 4, 5, 7, 2, 3]⟩),
  ([579, 291, 147, 15], ⟨[0, 1, 6, 9, 5, 8, 4, 7, 2, 3], [0, 1, 8, 9, 6, 4, 2, 7, 5, 3]⟩),
  ([323, 547, 147, 15], ⟨[0, 1, 6, 8, 5, 9, 4, 7, 2, 3], [0, 1, 8, 9, 6, 4, 2, 7, 3, 5]⟩),
  ([643, 99, 275, 15], ⟨[0, 1, 7, 9, 5, 6, 4, 8, 2, 3], [0, 1, 8, 9, 6, 4, 5, 2, 7, 3]⟩),
  ([579, 163, 275, 15], ⟨[0, 1, 6, 9, 5, 7, 4, 8, 2, 3], [0, 1, 8, 9, 6, 4, 2, 5, 7, 3]⟩),
  ([195, 547, 275, 15], ⟨[0, 1, 6, 7, 5, 9, 4, 8, 2, 3], [0, 1, 8, 9, 6, 4, 2, 3, 7, 5]⟩),
  ([387, 99, 531, 15], ⟨[0, 1, 7, 8, 5, 6, 4, 9, 2, 3], [0, 1, 8, 9, 6, 4, 5, 2, 3, 7]⟩),
  ([323, 163, 531, 15], ⟨[0, 1, 6, 8, 5, 7, 4, 9, 2, 3], [0, 1, 8, 9, 6, 4, 2, 5, 3, 7]⟩),
  ([195, 291, 531, 15], ⟨[0, 1, 6, 7, 5, 8, 4, 9, 2, 3], [0, 1, 8, 9, 6, 4, 2, 3, 5, 7]⟩),
  ([771, 195, 43, 23], ⟨[0, 1, 8, 9, 6, 7, 3, 5, 2, 4], [0, 1, 8, 6, 9, 7, 4, 5, 2, 3]⟩),
  ([643, 323, 43, 23], ⟨[0, 1, 7, 9, 6, 8, 3, 5, 2, 4], [0, 1, 8, 6, 9, 7, 4, 2, 5, 3]⟩),
  ([387, 579, 43, 23], ⟨[0, 1, 7, 8, 6, 9, 3, 5, 2, 4], [0, 1, 8, 6, 9, 7, 4, 2, 3, 5]⟩),
  ([771, 163, 75, 23], ⟨[0, 1, 8, 9, 5, 7, 3, 6, 2, 4], [0, 1, 8, 6, 9, 4, 7, 5, 2, 3]⟩),
  ([643, 291, 75, 23], ⟨[0, 1, 7, 9, 5, 8, 3, 6, 2, 4], [0, 1, 8, 6, 9, 4, 7, 2, 5, 3]⟩),
  ([387, 547, 75, 23], ⟨[0, 1, 7, 8, 5, 9, 3, 6, 2, 4], [0, 1, 8, 6, 9, 4, 7, 2, 3, 5]⟩),
  ([771, 99, 139, 23], ⟨[0, 1, 8, 9, 5, 6, 3, 7, 2, 4], [0, 1, 8, 6, 9, 4, 5, 7, 2, 3]⟩),
  ([579, 291, 139, 23], ⟨[0, 1, 6, 9, 5, 8, 3, 7, 2, 4], [0, 1, 8, 6, 9, 4, 2, 7, 5, 3]⟩),
  ([323, 547, 139, 23], ⟨[0, 1, 6, 8, 5, 9, 3, 7, 2, 4], [0, 1, 8, 6, 9, 4, 2, 7, 3, 5]⟩),
  ([643, 99, 267, 23], ⟨[0, 1, 7, 9, 5, 6, 3, 8, 2, 4], [0, 1, 8, 6, 9, 4, 5, 2, 7, 3]⟩),
  ([579, 163, 267, 23], ⟨[0, 1, 6, 9, 5, 7, 3, 8, 2, 4], [0, 1, 8, 6, 9, 4, 2, 5, 7, 3]⟩),
  ([195, 547, 267, 23], ⟨[0, 1, 6, 7, 5, 9, 3, 8, 2, 4], [0, 1, 8, 6, 9, 4, 2, 3, 7, 5]⟩),
  ([387, 99, 523, 23], ⟨[0, 1, 7, 8, 5, 6, 3, 9, 2, 4], [0, 1, 8, 6, 9, 4, 5, 2, 3, 7]⟩),
  ([323, 163, 523, 23], ⟨[0, 1, 6, 8, 5, 7, 3, 9, 2, 4], [0, 1, 8, 6, 9, 4, 2, 5, 3, 7]⟩),
  ([195, 291, 523, 23], ⟨[0, 1, 6, 7, 5, 8, 3, 9, 2, 4], [0, 1, 8, 6, 9, 4, 2, 3, 5, 7]⟩),
  ([771, 195, 27, 39], ⟨[0, 1, 8, 9, 6, 7, 3, 4, 2, 5], [0, 1, 8, 6, 7, 9, 4, 5, 2, 3]⟩),
  ([643, 323, 27, 39], ⟨[0, 1, 7, 9, 6, 8, 3, 4, 2, 5], [0, 1, 8, 6, 7, 9, 4, 2, 5, 3]⟩),
  ([387, 579, 27, 39], ⟨[0, 1, 7, 8, 6, 9, 3, 4, 2, 5], [0, 1, 8, 6, 7, 9, 4, 2, 3, 5]⟩),
  ([771, 147, 75, 39], ⟨[0, 1, 8, 9, 4, 7, 3, 6, 2, 5], [0, 1, 8, 6, 4, 9, 7, 5, 2, 3]⟩),
  ([643, 275, 75, 39], ⟨[0, 1, 7, 9, 4, 8, 3, 6, 2, 5], [0, 1, 8, 6, 4, 9, 7, 2, 5, 3]⟩),
  ([387, 531, 75, 39], ⟨[0, 1, 7, 8, 4, 9, 3, 6, 2, 5], [0, 1, 8, 6, 4, 9, 7, 2, 3, 5]⟩),
  ([771, 83, 139, 39], ⟨[0, 1, 8, 9, 4, 6, 3, 7, 2, 5], [0, 1, 8, 6, 4, 9, 5, 7, 2, 3]⟩),
  ([579, 275, 139, 39], ⟨[0, 1, 6, 9, 4, 8, 3, 7, 2, 5], [0, 1, 8, 6, 4, 9, 2, 7, 5, 3]⟩),
  ([323, 531, 139, 39], ⟨[0, 1, 6, 8, 4, 9, 3, 7, 2, 5], [0, 1, 8, 6, 4, 9, 2, 7, 3, 5]⟩),
  ([643, 83, 267, 39], ⟨[0, 1, 7, 9, 4, 6, 3, 8, 2, 5], [0, 1, 8, 6, 4, 9, 5, 2, 7, 3]⟩),
  ([579, 147, 267, 39], ⟨[0, 1, 6, 9, 4, 7, 3, 8, 2, 5], [0, 1, 8, 6, 4, 9, 2, 5, 7, 3]⟩),
  ([195, 531, 267, 39], ⟨[0, 1, 6, 7, 4, 9, 3, 8, 2, 5], [0, 1, 8, 6, 4, 9, 2, 3, 7, 5]⟩),
  ([387, 83, 523, 39], ⟨[0, 1, 7, 8, 4, 6, 3, 9, 2, 5], [0, 1, 8, 6, 4, 9, 5, 2, 3, 7]⟩),
  ([323, 147, 523, 39], ⟨[0, 1, 6, 8, 4, 7, 3, 9, 2, 5], [0, 1, 8, 6, 4, 9, 2, 5, 3, 7]⟩),
  ([195, 275, 523, 39], ⟨[0, 1, 6, 7, 4, 8, 3, 9, 2, 5], [0, 1, 8, 6, 4, 9, 2, 3, 5, 7]⟩),
  ([771, 163, 27, 71], ⟨[0, 1, 8, 9, 5, 7, 3, 4, 2, 6], [0, 1, 8, 6, 7, 4, 9, 5, 2, 3]⟩),
  ([643, 291, 27, 71], ⟨[0, 1, 7, 9, 5, 8, 3, 4, 2, 6], [0, 1, 8, 6, 7, 4, 9, 2, 5, 3]⟩),
  ([387, 547, 27, 71], ⟨[0, 1, 7, 8, 5, 9, 3, 4, 2, 6], [0, 1, 8, 6, 7, 4, 9, 2, 3, 5]⟩),
  ([771, 147, 43, 71], ⟨[0, 1, 8, 9, 4, 7, 3, 5, 2, 6], [0, 1, 8, 6, 4, 7, 9, 5, 2, 3]⟩),
  ([643, 275, 43, 71], ⟨[0, 1, 7, 9, 4, 8, 3, 5, 2, 6], [0, 1, 8, 6, 4, 7, 9, 2, 5, 3]⟩),
  ([387, 531, 43, 71], ⟨[0, 1, 7, 8, 4, 9, 3, 5, 2, 6], [0, 1, 8, 6, 4, 7, 9, 2, 3, 5]⟩),
  ([771, 51, 139, 71], ⟨[0, 1, 8, 9, 4, 5, 3, 7, 2, 6], [0, 1, 8, 6, 4, 5, 9, 7, 2, 3]⟩),
  ([547, 275, 139, 71], ⟨[0, 1, 5, 9, 4, 8, 3, 7, 2, 6], [0, 1, 8, 6, 4, 2, 9, 7, 5, 3]⟩),
  ([291, 531, 139, 71], ⟨[0, 1, 5, 8, 4, 9, 3, 7, 2, 6], [0, 1, 8, 6, 4, 2, 9, 7, 3, 5]⟩),
  ([643, 51, 267, 71], ⟨[0, 1, 7, 9, 4, 5, 3, 8, 2, 6], [0, 1, 8, 6, 4, 5, 9, 2, 7, 3]⟩),
  ([547, 147, 267, 71], ⟨[0, 1, 5, 9, 4, 7, 3, 8, 2, 6], [0, 1, 8, 6, 4, 2, 9, 5, 7, 3]⟩),
  ([163, 531, 267, 71], ⟨[0, 1, 5, 7, 4, 9, 3, 8, 2, 6], [0, 1, 8, 6, 4, 2, 9, 3, 7, 5]⟩),
  ([387, 51, 523, 71], ⟨[0, 1, 7, 8, 4, 5, 3, 9, 2, 6], [0, 1, 8, 6, 4, 5, 9, 2, 3, 7]⟩),
  ([291, 147, 523, 71], ⟨[0, 1, 5, 8, 4, 7, 3, 9, 2, 6], [0, 1, 8, 6, 4, 2, 9, 5, 3, 7]⟩),
  ([163, 275, 523, 71], ⟨[0, 1, 5, 7, 4, 8, 3, 9, 2, 6], [0, 1, 8, 6, 4, 2, 9, 3, 5, 7]⟩),
  ([771, 99, 27, 135], ⟨[0, 1, 8, 9, 5, 6, 3, 4, 2, 7], [0, 1, 8, 6, 7, 4, 5, 9, 2, 3]⟩),
  ([579, 291, 27, 135], ⟨[0, 1, 6, 9, 5, 8, 3, 4, 2, 7], [0, 1, 8, 6, 7, 4, 2, 9, 5, 3]⟩),
  ([323, 547, 27, 135], ⟨[0, 1, 6, 8, 5, 9, 3, 4, 2, 7], [0, 1, 8, 6, 7, 4, 2, 9, 3, 5]⟩),
  ([771, 83, 43, 135], ⟨[0, 1, 8, 9, 4, 6, 3, 5, 2, 7], [0, 1, 8, 6, 4, 7, 5, 9, 2, 3]⟩),
  ([579, 275, 43, 135], ⟨[0, 1, 6, 9, 4, 8, 3, 5, 2, 7], [0, 1, 8, 6, 4, 7, 2, 9, 5, 3]⟩),
  ([323, 531, 43, 135], ⟨[0, 1, 6, 8, 4, 9, 3, 5, 2, 7], [0, 1, 8, 6, 4, 7, 2, 9, 3, 5]⟩),
  ([771, 51, 75, 135], ⟨[0, 1, 8, 9, 4, 5, 3, 6, 2, 7], [0, 1, 8, 6, 4, 5, 7, 9, 2, 3]⟩),
  ([547, 275, 75, 135], ⟨[0, 1, 5, 9, 4, 8, 3, 6, 2, 7], [0, 1, 8, 6, 4, 2, 7, 9, 5, 3]⟩),
  ([291, 531, 75, 135], ⟨[0, 1, 5, 8, 4, 9, 3, 6, 2, 7], [0, 1, 8, 6, 4, 2, 7, 9, 3, 5]⟩),
  ([579, 51, 267, 135], ⟨[0, 1, 6, 9, 4, 5, 3, 8, 2, 7], [0, 1, 8, 6, 4, 5, 2, 9, 7, 3]⟩),
  ([547, 83, 267, 135], ⟨[0, 1, 5, 9, 4, 6, 3, 8, 2, 7], [0, 1, 8, 6, 4, 2, 5, 9, 7, 3]⟩),
  ([99, 531, 267, 135], ⟨[0, 1, 5, 6, 4, 9, 3, 8, 2, 7], [0, 1, 8, 6, 4, 2, 3, 9, 7, 5]⟩),
  ([323, 51, 523, 135], ⟨[0, 1, 6, 8, 4, 5, 3, 9, 2, 7], [0, 1, 8, 6, 4, 5, 2, 9, 3, 7]⟩),
  ([291, 83, 523, 135], ⟨[0, 1, 5, 8, 4, 6, 3, 9, 2, 7], [0, 1, 8, 6, 4, 2, 5, 9, 3, 7]⟩),
  ([99, 275, 523, 135], ⟨[0, 1, 5, 6, 4, 8, 3, 9, 2, 7], [0, 1, 8, 6, 4, 2, 3, 9, 5, 7]⟩),
  ([643, 99, 27, 263], ⟨[0, 1, 7, 9, 5, 6, 3, 4, 2, 8], [0, 1, 8, 6, 7, 4, 5, 2, 9, 3]⟩),
  ([579, 163, 27, 263], ⟨[0, 1, 6, 9, 5, 7, 3, 4, 2, 8], [0, 1, 8, 6, 7, 4, 2, 5, 9, 3]⟩),
  ([195, 547, 27, 263], ⟨[0, 1, 6, 7, 5, 9, 3, 4, 2, 8], [0, 1, 8, 6, 7, 4, 2, 3, 9, 5]⟩),
  ([643, 83, 43, 263], ⟨[0, 1, 7, 9, 4, 6, 3, 5, 2, 8], [0, 1, 8, 6, 4, 7, 5, 2, 9, 3]⟩),
  ([579, 147, 43, 263], ⟨[0, 1, 6, 9, 4, 7, 3, 5, 2, 8], [0, 1, 8, 6, 4, 7, 2, 5, 9, 3]⟩),
  ([195, 531, 43, 263], ⟨[0, 1, 6, 7, 4, 9, 3, 5, 2, 8], [0, 1, 8, 6, 4, 7, 2, 3, 9, 5]⟩),
  ([643, 51, 75, 263], ⟨[0, 1, 7, 9, 4, 5, 3, 6, 2, 8], [0, 1, 8, 6, 4, 5, 7, 2, 9, 3]⟩),
  ([547, 147, 75, 263], ⟨[0, 1, 5, 9, 4, 7, 3, 6, 2, 8], [0, 1, 8, 6, 4, 2, 7, 5, 9, 3]⟩),
  ([163, 531, 75, 263], ⟨[0, 1, 5, 7, 4, 9, 3, 6, 2, 8], [0, 1, 8, 6, 4, 2, 7, 3, 9, 5]⟩),
  ([579, 51, 139, 263], ⟨[0, 1, 6, 9, 4, 5, 3, 7, 2, 8], [0, 1, 8, 6, 4, 5, 2, 7, 9, 3]⟩),
  ([547, 83, 139, 263], ⟨[0, 1, 5, 9, 4, 6, 3, 7, 2, 8], [0, 1, 8, 6, 4, 2, 5, 7, 9, 3]⟩),
  ([99, 531, 139, 263], ⟨[0, 1, 5, 6, 4, 9, 3, 7, 2, 8], [0, 1, 8, 6, 4, 2, 3, 7, 9, 5]⟩),
  ([195, 51, 523, 263], ⟨[0, 1, 6, 7, 4, 5, 3, 9, 2, 8], [0, 1, 8, 6, 4, 5, 2, 3, 9, 7]⟩),
  ([163, 83, 523, 263], ⟨[0, 1, 5, 7, 4, 6, 3, 9, 2, 8], [0, 1, 8, 6, 4, 2, 5, 3, 9, 7]⟩),
  ([99, 147, 523, 263], ⟨[0, 1, 5, 6, 4, 7, 3, 9, 2, 8], [0, 1, 8, 6, 4, 2, 3, 5, 9, 7]⟩),
  ([387, 99, 27, 519], ⟨[0, 1, 7, 8, 5, 6, 3, 4, 2, 9], [0, 1, 8, 6, 7, 4, 5, 2, 3, 9]⟩),
  ([323, 163, 27, 519], ⟨[0, 1, 6, 8, 5, 7, 3, 4, 2, 9], [0, 1, 8, 6, 7, 4, 2, 5, 3, 9]⟩),
  ([195, 291, 27, 519], ⟨[0, 1, 6, 7, 5, 8, 3, 4, 2, 9], [0, 1, 8, 6, 7, 4, 2, 3, 5, 9]⟩),
  ([387, 83, 43, 519], ⟨[0, 1, 7, 8, 4, 6, 3, 5, 2, 9], [0, 1, 8, 6, 4, 7, 5, 2, 3, 9]⟩),
  ([323, 147, 43, 519], ⟨[0, 1, 6, 8, 4, 7, 3, 5, 2, 9], [0, 1, 8, 6, 4, 7, 2, 5, 3, 9]⟩),
  ([195, 275, 43, 519], ⟨[0, 1, 6, 7, 4, 8, 3, 5, 2, 9], [0, 1, 8, 6, 4, 7, 2, 3, 5, 9]⟩),
  ([387, 51, 75, 519], ⟨[0, 1, 7, 8, 4, 5, 3, 6, 2, 9], [0, 1, 8, 6, 4, 5, 7, 2, 3, 9]⟩),
  ([291, 147, 75, 519], ⟨[0, 1, 5, 8, 4, 7, 3, 6, 2, 9], [0, 1, 8, 6, 4, 2, 7, 5, 3, 9]⟩),
  ([163, 275, 75, 519], ⟨[0, 1, 5, 7, 4, 8, 3, 6, 2, 9], [0, 1, 8, 6, 4, 2, 7, 3, 5, 9]⟩),
  ([323, 51, 139, 519], ⟨[0, 1, 6, 8, 4, 5, 3, 7, 2, 9], [0, 1, 8, 6, 4, 5, 2, 7, 3, 9]⟩),
  ([291, 83, 139, 519], ⟨[0, 1, 5, 8, 4, 6, 3, 7, 2, 9], [0, 1, 8, 6, 4, 2, 5, 7, 3, 9]⟩),
  ([99, 275, 139, 519], ⟨[0, 1, 5, 6, 4, 8, 3, 7, 2, 9], [0, 1, 8, 6, 4, 2, 3, 7, 5, 9]⟩),
  ([195, 51, 267, 519], ⟨[0, 1, 6, 7, 4, 5, 3, 8, 2, 9], [0, 1, 8, 6, 4, 5, 2, 3, 7, 9]⟩),
  ([163, 83, 267, 519], ⟨[0, 1, 5, 7, 4, 6, 3, 8, 2, 9], [0, 1, 8, 6, 4, 2, 5, 3, 7, 9]⟩),
  ([99, 147, 267, 519], ⟨[0, 1, 5, 6, 4, 7, 3, 8, 2, 9], [0, 1, 8, 6, 4, 2, 3, 5, 7, 9]⟩)]
  normSearch := (.branch 21 [
    (85, (.branch 261 [
      (293, (.branch 133 [
        (645, (.branch 161 [
          (169, (.branch 97 [
            (609, (.branch 73 [
              (329, (.branch 25 [
                (537, (.branch 145 [
                  (401, (.branch 22 [
                    (150, (.branch 152 [
                      (216, (.branch 26 [
                        (282, (.branch 28 [
                          (60, (.branch 76 [
                            (588, (.branch 74 [
                              (106, (.branch 38 [
                                (550, (.branch 70 [
                                  (326, (.branch 82 [
                                    (594, (.branch 100 [
                                      (228, (.branch 112 [
                                        (368, (.branch 138 [
                                          (650, (.branch 140 [
                                            (396, (.branch 162 [
                                              (418, (.branch 176 [
                                                (688, (.branch 276 [
                                                  (788, (.branch 296 [
                                                    (808, (.branch 448 [
                                                      (960, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ])),
                    (278, (.branch 134 [
                      (166, (.branch 70 [
                        (582, (.branch 82 [
                          (90, (.branch 98 [
                            (354, (.branch 42 [
                              (554, (.branch 100 [
                                (108, (.branch 28 [
                                  (156, (.branch 52 [
                                    (564, (.branch 56 [
                                      (312, (.branch 112 [
                                        (240, (.branch 138 [
                                          (394, (.branch 146 [
                                            (658, (.branch 196 [
                                              (452, (.branch 200 [
                                                (712, (.branch 268 [
                                                  (780, (.branch 336 [
                                                    (848, (.branch 416 [
                                                      (928, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ])),
                    (534, (.branch 146 [
                      (154, (.branch 82 [
                        (338, (.branch 70 [
                          (102, (.branch 74 [
                            (586, (.branch 42 [
                              (298, (.branch 76 [
                                (204, (.branch 88 [
                                  (120, (.branch 28 [
                                    (284, (.branch 44 [
                                      (556, (.branch 52 [
                                        (180, (.branch 134 [
                                          (390, (.branch 162 [
                                            (674, (.branch 208 [
                                              (720, (.branch 224 [
                                                (480, (.branch 304 [
                                                  (816, (.branch 324 [
                                                    (836, (.branch 392 [
                                                      (904, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ]))
                  ]))
                ]))
              ]))
            ]))
          ]))
        ]))
      ])),
      (389, (.branch 37 [
        (549, (.branch 161 [
          (169, (.branch 97 [
            (353, (.branch 73 [
              (585, (.branch 25 [
                (281, (.branch 145 [
                  (657, (.branch 22 [
                    (150, (.branch 152 [
                      (216, (.branch 26 [
                        (538, (.branch 28 [
                          (60, (.branch 76 [
                            (332, (.branch 74 [
                              (106, (.branch 38 [
                                (294, (.branch 70 [
                                  (582, (.branch 82 [
                                    (338, (.branch 100 [
                                      (228, (.branch 112 [
                                        (624, (.branch 138 [
                                          (394, (.branch 140 [
                                            (652, (.branch 162 [
                                              (674, (.branch 176 [
                                                (432, (.branch 276 [
                                                  (788, (.branch 296 [
                                                    (808, (.branch 448 [
                                                      (960, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ])),
                    (278, (.branch 146 [
                      (154, (.branch 82 [
                        (594, (.branch 70 [
                          (102, (.branch 74 [
                            (330, (.branch 42 [
                              (554, (.branch 76 [
                                (204, (.branch 88 [
                                  (120, (.branch 28 [
                                    (540, (.branch 44 [
                                      (300, (.branch 52 [
                                        (180, (.branch 134 [
                                          (646, (.branch 162 [
                                            (418, (.branch 208 [
                                              (464, (.branch 224 [
                                                (736, (.branch 304 [
                                                  (816, (.branch 324 [
                                                    (836, (.branch 392 [
                                                      (904, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ])),
                    (534, (.branch 134 [
                      (166, (.branch 70 [
                        (326, (.branch 82 [
                          (90, (.branch 98 [
                            (610, (.branch 42 [
                              (298, (.branch 100 [
                                (108, (.branch 28 [
                                  (156, (.branch 52 [
                                    (308, (.branch 56 [
                                      (568, (.branch 112 [
                                        (240, (.branch 138 [
                                          (650, (.branch 146 [
                                            (402, (.branch 196 [
                                              (708, (.branch 200 [
                                                (456, (.branch 268 [
                                                  (780, (.branch 336 [
                                                    (848, (.branch 416 [
                                                      (928, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ]))
                  ]))
                ]))
              ]))
            ]))
          ]))
        ]))
      ]))
    ])),
    (149, (.branch 261 [
      (293, (.branch 69 [
        (581, (.branch 97 [
          (105, (.branch 81 [
            (337, (.branch 25 [
              (537, (.branch 137 [
                (393, (.branch 161 [
                  (673, (.branch 22 [
                    (86, (.branch 88 [
                      (216, (.branch 26 [
                        (282, (.branch 28 [
                          (60, (.branch 74 [
                            (586, (.branch 42 [
                              (170, (.branch 38 [
                                (550, (.branch 76 [
                                  (332, (.branch 98 [
                                    (354, (.branch 100 [
                                      (228, (.branch 112 [
                                        (624, (.branch 134 [
                                          (390, (.branch 140 [
                                            (652, (.branch 146 [
                                              (658, (.branch 176 [
                                                (432, (.branch 276 [
                                                  (788, (.branch 296 [
                                                    (808, (.branch 448 [
                                                      (960, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ])),
                    (278, (.branch 70 [
                      (102, (.branch 84 [
                        (92, (.branch 26 [
                          (154, (.branch 52 [
                            (564, (.branch 44 [
                              (172, (.branch 56 [
                                (312, (.branch 42 [
                                  (554, (.branch 74 [
                                    (330, (.branch 82 [
                                      (594, (.branch 112 [
                                        (240, (.branch 134 [
                                          (646, (.branch 162 [
                                            (418, (.branch 196 [
                                              (452, (.branch 200 [
                                                (712, (.branch 268 [
                                                  (780, (.branch 352 [
                                                    (864, (.branch 400 [
                                                      (912, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ])),
                    (534, (.branch 82 [
                      (90, (.branch 84 [
                        (116, (.branch 28 [
                          (284, (.branch 38 [
                            (166, (.branch 44 [
                              (556, (.branch 42 [
                                (298, (.branch 56 [
                                  (184, (.branch 70 [
                                    (326, (.branch 76 [
                                      (204, (.branch 98 [
                                        (610, (.branch 138 [
                                          (650, (.branch 146 [
                                            (402, (.branch 208 [
                                              (720, (.branch 224 [
                                                (480, (.branch 304 [
                                                  (816, (.branch 328 [
                                                    (840, (.branch 388 [
                                                      (900, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ]))
                  ]))
                ]))
              ]))
            ]))
          ]))
        ]))
      ])),
      (325, (.branch 37 [
        (549, (.branch 97 [
          (105, (.branch 81 [
            (593, (.branch 25 [
              (281, (.branch 137 [
                (649, (.branch 161 [
                  (417, (.branch 22 [
                    (86, (.branch 88 [
                      (216, (.branch 26 [
                        (538, (.branch 28 [
                          (60, (.branch 74 [
                            (330, (.branch 42 [
                              (170, (.branch 38 [
                                (294, (.branch 76 [
                                  (588, (.branch 98 [
                                    (610, (.branch 100 [
                                      (228, (.branch 112 [
                                        (368, (.branch 134 [
                                          (646, (.branch 140 [
                                            (396, (.branch 146 [
                                              (402, (.branch 176 [
                                                (688, (.branch 276 [
                                                  (788, (.branch 296 [
                                                    (808, (.branch 448 [
                                                      (960, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ])),
                    (278, (.branch 82 [
                      (90, (.branch 84 [
                        (116, (.branch 28 [
                          (540, (.branch 38 [
                            (166, (.branch 44 [
                              (300, (.branch 42 [
                                (554, (.branch 56 [
                                  (184, (.branch 70 [
                                    (582, (.branch 76 [
                                      (204, (.branch 98 [
                                        (354, (.branch 138 [
                                          (394, (.branch 146 [
                                            (658, (.branch 208 [
                                              (464, (.branch 224 [
                                                (736, (.branch 304 [
                                                  (816, (.branch 328 [
                                                    (840, (.branch 388 [
                                                      (900, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ])),
                    (534, (.branch 70 [
                      (102, (.branch 84 [
                        (92, (.branch 26 [
                          (154, (.branch 52 [
                            (308, (.branch 44 [
                              (172, (.branch 56 [
                                (568, (.branch 42 [
                                  (298, (.branch 74 [
                                    (586, (.branch 82 [
                                      (338, (.branch 112 [
                                        (240, (.branch 134 [
                                          (390, (.branch 162 [
                                            (674, (.branch 196 [
                                              (708, (.branch 200 [
                                                (456, (.branch 268 [
                                                  (780, (.branch 352 [
                                                    (864, (.branch 400 [
                                                      (912, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ]))
                  ]))
                ]))
              ]))
            ]))
          ]))
        ]))
      ]))
    ])),
    (277, (.branch 69 [
      (101, (.branch 133 [
        (645, (.branch 145 [
          (153, (.branch 81 [
            (593, (.branch 73 [
              (329, (.branch 41 [
                (553, (.branch 161 [
                  (417, (.branch 22 [
                    (86, (.branch 88 [
                      (120, (.branch 28 [
                        (540, (.branch 26 [
                          (282, (.branch 42 [
                            (170, (.branch 44 [
                              (300, (.branch 38 [
                                (550, (.branch 52 [
                                  (180, (.branch 74 [
                                    (586, (.branch 76 [
                                      (204, (.branch 98 [
                                        (354, (.branch 134 [
                                          (390, (.branch 146 [
                                            (658, (.branch 208 [
                                              (464, (.branch 224 [
                                                (736, (.branch 304 [
                                                  (816, (.branch 324 [
                                                    (836, (.branch 392 [
                                                      (904, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ])),
                    (150, (.branch 84 [
                      (92, (.branch 52 [
                        (564, (.branch 38 [
                          (294, (.branch 44 [
                            (172, (.branch 42 [
                              (106, (.branch 56 [
                                (312, (.branch 26 [
                                  (538, (.branch 70 [
                                    (582, (.branch 82 [
                                      (338, (.branch 112 [
                                        (240, (.branch 138 [
                                          (394, (.branch 162 [
                                            (674, (.branch 196 [
                                              (452, (.branch 200 [
                                                (712, (.branch 268 [
                                                  (780, (.branch 352 [
                                                    (864, (.branch 400 [
                                                      (912, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ])),
                    (534, (.branch 70 [
                      (326, (.branch 38 [
                        (166, (.branch 52 [
                          (60, (.branch 82 [
                            (90, (.branch 42 [
                              (298, (.branch 84 [
                                (212, (.branch 76 [
                                  (588, (.branch 98 [
                                    (610, (.branch 104 [
                                      (232, (.branch 112 [
                                        (368, (.branch 138 [
                                          (650, (.branch 140 [
                                            (396, (.branch 146 [
                                              (402, (.branch 176 [
                                                (688, (.branch 280 [
                                                  (792, (.branch 292 [
                                                    (804, (.branch 448 [
                                                      (960, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ]))
                  ]))
                ]))
              ]))
            ]))
          ]))
        ]))
      ])),
      (581, (.branch 37 [
        (165, (.branch 81 [
          (89, (.branch 97 [
            (353, (.branch 41 [
              (553, (.branch 137 [
                (393, (.branch 145 [
                  (657, (.branch 22 [
                    (86, (.branch 100 [
                      (108, (.branch 52 [
                        (564, (.branch 28 [
                          (156, (.branch 38 [
                            (294, (.branch 42 [
                              (170, (.branch 56 [
                                (312, (.branch 26 [
                                  (538, (.branch 74 [
                                    (330, (.branch 98 [
                                      (610, (.branch 112 [
                                        (240, (.branch 134 [
                                          (646, (.branch 146 [
                                            (402, (.branch 196 [
                                              (452, (.branch 200 [
                                                (712, (.branch 268 [
                                                  (780, (.branch 336 [
                                                    (848, (.branch 416 [
                                                      (928, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ])),
                    (150, (.branch 84 [
                      (116, (.branch 28 [
                        (540, (.branch 26 [
                          (282, (.branch 44 [
                            (300, (.branch 38 [
                              (550, (.branch 56 [
                                (184, (.branch 42 [
                                  (106, (.branch 70 [
                                    (326, (.branch 76 [
                                      (204, (.branch 82 [
                                        (594, (.branch 138 [
                                          (650, (.branch 162 [
                                            (418, (.branch 208 [
                                              (464, (.branch 224 [
                                                (736, (.branch 304 [
                                                  (816, (.branch 328 [
                                                    (840, (.branch 388 [
                                                      (900, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ])),
                    (534, (.branch 82 [
                      (338, (.branch 26 [
                        (154, (.branch 28 [
                          (60, (.branch 70 [
                            (102, (.branch 42 [
                              (298, (.branch 74 [
                                (586, (.branch 84 [
                                  (212, (.branch 76 [
                                    (332, (.branch 104 [
                                      (232, (.branch 112 [
                                        (624, (.branch 134 [
                                          (390, (.branch 140 [
                                            (652, (.branch 162 [
                                              (674, (.branch 176 [
                                                (432, (.branch 280 [
                                                  (792, (.branch 292 [
                                                    (804, (.branch 448 [
                                                      (960, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ]))
                  ]))
                ]))
              ]))
            ]))
          ]))
        ]))
      ]))
    ])),
    (533, (.branch 69 [
      (101, (.branch 133 [
        (389, (.branch 145 [
          (153, (.branch 81 [
            (337, (.branch 73 [
              (585, (.branch 41 [
                (297, (.branch 161 [
                  (673, (.branch 22 [
                    (86, (.branch 88 [
                      (120, (.branch 28 [
                        (284, (.branch 26 [
                          (538, (.branch 42 [
                            (170, (.branch 44 [
                              (556, (.branch 38 [
                                (294, (.branch 52 [
                                  (180, (.branch 74 [
                                    (330, (.branch 76 [
                                      (204, (.branch 98 [
                                        (610, (.branch 134 [
                                          (646, (.branch 146 [
                                            (402, (.branch 208 [
                                              (720, (.branch 224 [
                                                (480, (.branch 304 [
                                                  (816, (.branch 324 [
                                                    (836, (.branch 392 [
                                                      (904, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ])),
                    (150, (.branch 84 [
                      (92, (.branch 52 [
                        (308, (.branch 38 [
                          (550, (.branch 44 [
                            (172, (.branch 42 [
                              (106, (.branch 56 [
                                (568, (.branch 26 [
                                  (282, (.branch 70 [
                                    (326, (.branch 82 [
                                      (594, (.branch 112 [
                                        (240, (.branch 138 [
                                          (650, (.branch 162 [
                                            (418, (.branch 196 [
                                              (708, (.branch 200 [
                                                (456, (.branch 268 [
                                                  (780, (.branch 352 [
                                                    (864, (.branch 400 [
                                                      (912, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ])),
                    (278, (.branch 70 [
                      (582, (.branch 38 [
                        (166, (.branch 52 [
                          (60, (.branch 82 [
                            (90, (.branch 42 [
                              (554, (.branch 84 [
                                (212, (.branch 76 [
                                  (332, (.branch 98 [
                                    (354, (.branch 104 [
                                      (232, (.branch 112 [
                                        (624, (.branch 138 [
                                          (394, (.branch 140 [
                                            (652, (.branch 146 [
                                              (658, (.branch 176 [
                                                (432, (.branch 280 [
                                                  (792, (.branch 292 [
                                                    (804, (.branch 448 [
                                                      (960, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ]))
                  ]))
                ]))
              ]))
            ]))
          ]))
        ]))
      ])),
      (325, (.branch 37 [
        (165, (.branch 81 [
          (89, (.branch 97 [
            (609, (.branch 41 [
              (297, (.branch 137 [
                (649, (.branch 145 [
                  (401, (.branch 22 [
                    (86, (.branch 100 [
                      (108, (.branch 52 [
                        (308, (.branch 28 [
                          (156, (.branch 38 [
                            (550, (.branch 42 [
                              (170, (.branch 56 [
                                (568, (.branch 26 [
                                  (282, (.branch 74 [
                                    (586, (.branch 98 [
                                      (354, (.branch 112 [
                                        (240, (.branch 134 [
                                          (390, (.branch 146 [
                                            (658, (.branch 196 [
                                              (708, (.branch 200 [
                                                (456, (.branch 268 [
                                                  (780, (.branch 336 [
                                                    (848, (.branch 416 [
                                                      (928, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ])),
                    (150, (.branch 84 [
                      (116, (.branch 28 [
                        (284, (.branch 26 [
                          (538, (.branch 44 [
                            (556, (.branch 38 [
                              (294, (.branch 56 [
                                (184, (.branch 42 [
                                  (106, (.branch 70 [
                                    (582, (.branch 76 [
                                      (204, (.branch 82 [
                                        (338, (.branch 138 [
                                          (394, (.branch 162 [
                                            (674, (.branch 208 [
                                              (720, (.branch 224 [
                                                (480, (.branch 304 [
                                                  (816, (.branch 328 [
                                                    (840, (.branch 388 [
                                                      (900, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ])),
                    (278, (.branch 82 [
                      (594, (.branch 26 [
                        (154, (.branch 28 [
                          (60, (.branch 70 [
                            (102, (.branch 42 [
                              (554, (.branch 74 [
                                (330, (.branch 84 [
                                  (212, (.branch 76 [
                                    (588, (.branch 104 [
                                      (232, (.branch 112 [
                                        (368, (.branch 134 [
                                          (646, (.branch 140 [
                                            (396, (.branch 162 [
                                              (418, (.branch 176 [
                                                (688, (.branch 280 [
                                                  (792, (.branch 292 [
                                                    (804, (.branch 448 [
                                                      (960, .leaf)
                                                    ]))
                                                  ]))
                                                ]))
                                              ]))
                                            ]))
                                          ]))
                                        ]))
                                      ]))
                                    ]))
                                  ]))
                                ]))
                              ]))
                            ]))
                          ]))
                        ]))
                      ]))
                    ]))
                  ]))
                ]))
              ]))
            ]))
          ]))
        ]))
      ]))
    ]))
  ])
  normWords := [
  ([960, 808, 788, 688, 418, 396, 650, 368, 228, 594, 326, 550, 106, 588, 60, 282, 216, 150, 401, 537, 329, 609, 169, 645, 293, 85, 15, 51, 195, 771], ⟨[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩),
  ([928, 848, 780, 712, 452, 658, 394, 240, 312, 564, 156, 108, 554, 354, 90, 582, 166, 278, 401, 537, 329, 609, 169, 645, 293, 85, 15, 51, 195, 771], ⟨[0, 1, 3, 2, 9, 8, 4, 5, 6, 7], [0, 1, 3, 2, 6, 7, 8, 9, 5, 4]⟩),
  ([904, 836, 816, 480, 720, 674, 390, 180, 556, 284, 120, 204, 298, 586, 102, 338, 154, 534, 401, 537, 329, 609, 169, 645, 293, 85, 15, 51, 195, 771], ⟨[0, 1, 3, 2, 7, 6, 5, 4, 8, 9], [0, 1, 3, 2, 7, 6, 5, 4, 8, 9]⟩),
  ([960, 808, 788, 432, 674, 652, 394, 624, 228, 338, 582, 294, 106, 332, 60, 538, 216, 150, 657, 281, 585, 353, 169, 549, 389, 85, 15, 51, 195, 771], ⟨[0, 1, 3, 2, 5, 4, 7, 6, 8, 9], [0, 1, 3, 2, 5, 4, 7, 6, 8, 9]⟩),
  ([904, 836, 816, 736, 464, 418, 646, 180, 300, 540, 120, 204, 554, 330, 102, 594, 154, 278, 657, 281, 585, 353, 169, 549, 389, 85, 15, 51, 195, 771], ⟨[0, 1, 2, 3, 6, 7, 4, 5, 8, 9], [0, 1, 2, 3, 6, 7, 4, 5, 8, 9]⟩),
  ([928, 848, 780, 456, 708, 402, 650, 240, 568, 308, 156, 108, 298, 610, 90, 326, 166, 534, 657, 281, 585, 353, 169, 549, 389, 85, 15, 51, 195, 771], ⟨[0, 1, 3, 2, 8, 9, 4, 5, 6, 7], [0, 1, 3, 2, 6, 7, 8, 9, 4, 5]⟩),
  ([960, 808, 788, 432, 658, 652, 390, 624, 228, 354, 332, 550, 170, 586, 60, 282, 216, 86, 673, 393, 537, 337, 105, 581, 293, 149, 15, 51, 195, 771], ⟨[0, 1, 2, 3, 4, 5, 7, 6, 8, 9], [0, 1, 2, 3, 4, 5, 7, 6, 8, 9]⟩),
  ([912, 864, 780, 712, 452, 418, 646, 240, 594, 330, 554, 312, 172, 564, 154, 92, 102, 278, 673, 393, 537, 337, 105, 581, 293, 149, 15, 51, 195, 771], ⟨[0, 1, 2, 3, 8, 9, 5, 4, 6, 7], [0, 1, 2, 3, 7, 6, 8, 9, 4, 5]⟩),
  ([900, 840, 816, 480, 720, 402, 650, 610, 204, 326, 184, 298, 556, 166, 284, 116, 90, 534, 673, 393, 537, 337, 105, 581, 293, 149, 15, 51, 195, 771], ⟨[0, 1, 3, 2, 6, 7, 5, 4, 8, 9], [0, 1, 3, 2, 7, 6, 4, 5, 8, 9]⟩),
  ([960, 808, 788, 688, 402, 396, 646, 368, 228, 610, 588, 294, 170, 330, 60, 538, 216, 86, 417, 649, 281, 593, 105, 549, 325, 149, 15, 51, 195, 771], ⟨[0, 1, 3, 2, 5, 4, 6, 7, 8, 9], [0, 1, 3, 2, 5, 4, 6, 7, 8, 9]⟩),
  ([900, 840, 816, 736, 464, 658, 394, 354, 204, 582, 184, 554, 300, 166, 540, 116, 90, 278, 417, 649, 281, 593, 105, 549, 325, 149, 15, 51, 195, 771], ⟨[0, 1, 2, 3, 7, 6, 4, 5, 8, 9], [0, 1, 2, 3, 6, 7, 5, 4, 8, 9]⟩),
  ([912, 864, 780, 456, 708, 674, 390, 240, 338, 586, 298, 568, 172, 308, 154, 92, 102, 534, 417, 649, 281, 593, 105, 549, 325, 149, 15, 51, 195, 771], ⟨[0, 1, 2, 3, 9, 8, 5, 4, 6, 7], [0, 1, 2, 3, 7, 6, 8, 9, 5, 4]⟩),
  ([904, 836, 816, 736, 464, 658, 390, 354, 204, 586, 180, 550, 300, 170, 282, 540, 120, 86, 417, 553, 329, 593, 153, 645, 101, 277, 15, 51, 195, 771], ⟨[0, 1, 3, 2, 7, 6, 4, 5, 8, 9], [0, 1, 3, 2, 6, 7, 5, 4, 8, 9]⟩),
  ([912, 864, 780, 712, 452, 674, 394, 240, 338, 582, 538, 312, 106, 172, 294, 564, 92, 150, 417, 553, 329, 593, 153, 645, 101, 277, 15, 51, 195, 771], ⟨[0, 1, 3, 2, 9, 8, 5, 4, 6, 7], [0, 1, 3, 2, 7, 6, 8, 9, 5, 4]⟩),
  ([960, 804, 792, 688, 402, 396, 650, 368, 232, 610, 588, 212, 298, 90, 60, 166, 326, 534, 417, 553, 329, 593, 153, 645, 101, 277, 15, 51, 195, 771], ⟨[0, 1, 2, 3, 5, 4, 6, 7, 8, 9], [0, 1, 2, 3, 5, 4, 6, 7, 8, 9]⟩),
  ([928, 848, 780, 712, 452, 402, 646, 240, 610, 330, 538, 312, 170, 294, 156, 564, 108, 86, 657, 393, 553, 353, 89, 165, 581, 277, 15, 51, 195, 771], ⟨[0, 1, 2, 3, 8, 9, 4, 5, 6, 7], [0, 1, 2, 3, 6, 7, 8, 9, 4, 5]⟩),
  ([900, 840, 816, 736, 464, 418, 650, 594, 204, 326, 106, 184, 550, 300, 282, 540, 116, 150, 657, 393, 553, 353, 89, 165, 581, 277, 15, 51, 195, 771], ⟨[0, 1, 3, 2, 6, 7, 4, 5, 8, 9], [0, 1, 3, 2, 6, 7, 4, 5, 8, 9]⟩),
  ([960, 804, 792, 432, 674, 652, 390, 624, 232, 332, 212, 586, 298, 102, 60, 154, 338, 534, 657, 393, 553, 353, 89, 165, 581, 277, 15, 51, 195, 771], ⟨[0, 1, 2, 3, 5, 4, 7, 6, 8, 9], [0, 1, 2, 3, 5, 4, 7, 6, 8, 9]⟩),
  ([904, 836, 816, 480, 720, 402, 646, 610, 204, 330, 180, 294, 556, 170, 538, 284, 120, 86, 673, 297, 585, 337, 153, 389, 101, 533, 15, 51, 195, 771], ⟨[0, 1, 2, 3, 6, 7, 5, 4, 8, 9], [0, 1, 2, 3, 7, 6, 4, 5, 8, 9]⟩),
  ([912, 864, 780, 456, 708, 418, 650, 240, 594, 326, 282, 568, 106, 172, 550, 308, 92, 150, 673, 297, 585, 337, 153, 389, 101, 533, 15, 51, 195, 771], ⟨[0, 1, 3, 2, 8, 9, 5, 4, 6, 7], [0, 1, 3, 2, 7, 6, 8, 9, 4, 5]⟩),
  ([960, 804, 792, 432, 658, 652, 394, 624, 232, 354, 332, 212, 554, 90, 60, 166, 582, 278, 673, 297, 585, 337, 153, 389, 101, 533, 15, 51, 195, 771], ⟨[0, 1, 3, 2, 4, 5, 7, 6, 8, 9], [0, 1, 3, 2, 4, 5, 7, 6, 8, 9]⟩),
  ([928, 848, 780, 456, 708, 658, 390, 240, 354, 586, 282, 568, 170, 550, 156, 308, 108, 86, 401, 649, 297, 609, 89, 165, 325, 533, 15, 51, 195, 771], ⟨[0, 1, 2, 3, 9, 8, 4, 5, 6, 7], [0, 1, 2, 3, 6, 7, 8, 9, 5, 4]⟩),
  ([900, 840, 816, 480, 720, 674, 394, 338, 204, 582, 106, 184, 294, 556, 538, 284, 116, 150, 401, 649, 297, 609, 89, 165, 325, 533, 15, 51, 195, 771], ⟨[0, 1, 2, 3, 7, 6, 5, 4, 8, 9], [0, 1, 2, 3, 7, 6, 5, 4, 8, 9]⟩),
  ([960, 804, 792, 688, 418, 396, 646, 368, 232, 588, 212, 330, 554, 102, 60, 154, 594, 278, 401, 649, 297, 609, 89, 165, 325, 533, 15, 51, 195, 771], ⟨[0, 1, 3, 2, 4, 5, 6, 7, 8, 9], [0, 1, 3, 2, 4, 5, 6, 7, 8, 9]⟩)]
  canonical := [960, 808, 788, 688, 418, 396, 650, 368, 228, 594, 326, 550, 106, 588, 60, 282, 216, 150, 401, 537, 329, 609, 169, 645, 293, 85, 15, 51, 195, 771]
  prunes := #[
  #[960, 658, 15, 960, 554, 90, 960, 554, 166, 960, 658, 15, 658, 394, 960, 15, 15, 960, 673, 673, 960, 658, 394, 960],
  #[960, 658, 204, 960, 204, 240, 960, 240, 610, 960, 658, 240, 658, 394, 960, 240, 204, 960, 610, 240, 960, 658, 394, 960],
  #[960, 780, 816, 960, 816, 780, 960, 780, 816, 960, 816, 780, 816, 780, 960, 780, 816, 960, 816, 780, 960, 780, 816, 960],
  #[282, 848, 904, 432, 904, 848, 432, 554, 15, 15, 736, 390, 904, 582, 804, 848, 736, 804, 904, 282, 804, 848, 582, 804],
  #[418, 848, 904, 585, 904, 848, 658, 418, 610, 610, 658, 708, 904, 240, 804, 848, 418, 804, 904, 708, 804, 848, 533, 804],
  #[326, 928, 586, 394, 281, 928, 658, 780, 326, 216, 658, 780, 658, 780, 326, 928, 326, 586, 533, 780, 658, 928, 394, 649],
  #[808, 848, 15, 808, 736, 848, 808, 172, 900, 808, 900, 172, 736, 582, 650, 848, 900, 432, 294, 650, 432, 848, 900, 15],
  #[650, 928, 534, 294, 657, 928, 282, 780, 650, 610, 116, 780, 282, 780, 650, 928, 650, 534, 610, 780, 585, 928, 294, 325],
  #[609, 848, 904, 674, 904, 848, 586, 240, 534, 417, 417, 708, 904, 674, 804, 848, 657, 804, 904, 708, 804, 848, 674, 804],
  #[808, 848, 401, 808, 418, 848, 808, 418, 900, 808, 900, 456, 282, 240, 326, 848, 900, 353, 673, 456, 673, 848, 900, 418],
  #[282, 928, 390, 585, 120, 928, 390, 780, 534, 325, 354, 780, 390, 780, 212, 928, 282, 390, 120, 780, 354, 928, 401, 212],
  #[688, 848, 904, 15, 904, 848, 390, 330, 480, 688, 554, 390, 904, 172, 804, 848, 15, 804, 904, 172, 804, 848, 480, 804],
  #[326, 928, 120, 281, 646, 928, 586, 780, 402, 402, 281, 780, 586, 780, 402, 928, 326, 212, 402, 780, 212, 928, 533, 646],
  #[808, 848, 674, 808, 281, 848, 808, 240, 900, 808, 900, 456, 354, 674, 402, 848, 900, 674, 402, 456, 354, 848, 900, 325],
  #[808, 848, 480, 808, 330, 848, 808, 330, 900, 808, 900, 172, 15, 172, 688, 848, 900, 534, 480, 650, 15, 848, 900, 688],
  #[960, 780, 204, 960, 204, 780, 960, 780, 204, 960, 394, 780, 204, 780, 960, 780, 204, 960, 204, 780, 960, 780, 394, 960],
  #[960, 394, 0, 960, 585, 610, 960, 0, 610, 960, 394, 417, 417, 394, 960, 610, 0, 960, 610, 585, 960, 0, 394, 960],
  #[960, 609, 586, 960, 418, 0, 960, 418, 393, 960, 0, 586, 586, 0, 960, 393, 418, 960, 0, 418, 960, 586, 609, 960],
  #[650, 848, 390, 432, 736, 848, 432, 780, 650, 549, 736, 780, 736, 780, 650, 848, 736, 432, 297, 780, 432, 848, 582, 297],
  #[808, 848, 120, 808, 418, 848, 808, 418, 650, 808, 540, 456, 282, 172, 688, 848, 418, 0, 610, 456, 585, 848, 0, 688],
  #[808, 848, 480, 808, 120, 848, 808, 172, 480, 808, 394, 708, 586, 674, 0, 848, 0, 674, 480, 708, 394, 848, 480, 102],
  #[282, 848, 645, 432, 736, 848, 432, 780, 393, 294, 736, 780, 736, 780, 645, 848, 736, 432, 294, 780, 432, 848, 582, 554],
  #[808, 848, 480, 808, 120, 848, 808, 172, 480, 808, 0, 708, 282, 172, 610, 848, 282, 332, 480, 708, 332, 848, 480, 0],
  #[808, 848, 120, 808, 540, 848, 808, 172, 0, 808, 540, 456, 586, 172, 688, 848, 550, 586, 120, 456, 0, 848, 649, 688],
  #[688, 848, 904, 216, 904, 848, 282, 452, 0, 688, 554, 172, 904, 452, 688, 848, 418, 0, 904, 418, 554, 848, 150, 688],
  #[106, 848, 904, 106, 904, 848, 390, 172, 480, 216, 0, 390, 904, 106, 0, 848, 106, 390, 904, 282, 332, 848, 480, 401],
  #[550, 928, 390, 106, 154, 928, 390, 240, 284, 588, 649, 456, 390, 240, 588, 928, 106, 390, 284, 456, 297, 928, 106, 588],
  #[216, 848, 904, 674, 904, 848, 332, 172, 480, 402, 281, 674, 904, 674, 402, 848, 0, 674, 904, 568, 332, 848, 480, 0],
  #[688, 848, 904, 216, 904, 848, 586, 452, 402, 688, 540, 586, 904, 452, 688, 848, 540, 586, 904, 172, 0, 848, 0, 688],
  #[588, 928, 284, 294, 646, 928, 86, 452, 402, 402, 149, 240, 86, 452, 402, 928, 393, 393, 402, 240, 101, 928, 294, 646],
  #[960, 240, 816, 960, 816, 240, 960, 418, 816, 960, 816, 240, 816, 240, 960, 240, 816, 960, 816, 418, 960, 240, 816, 960],
  #[960, 401, 390, 960, 594, 0, 960, 594, 537, 960, 0, 390, 390, 0, 960, 165, 594, 960, 0, 594, 960, 390, 401, 960],
  #[960, 401, 390, 960, 102, 0, 960, 594, 581, 960, 0, 390, 390, 0, 960, 89, 594, 960, 0, 594, 960, 390, 401, 960],
  #[550, 928, 390, 106, 154, 928, 390, 240, 284, 588, 649, 456, 390, 240, 588, 928, 106, 390, 284, 456, 297, 928, 106, 588],
  #[688, 848, 154, 0, 418, 848, 550, 418, 900, 688, 900, 456, 550, 312, 688, 848, 900, 212, 0, 456, 212, 848, 900, 688],
  #[401, 848, 480, 394, 102, 848, 332, 312, 900, 0, 900, 172, 0, 394, 212, 848, 900, 332, 480, 172, 394, 848, 900, 212],
  #[588, 928, 284, 294, 646, 928, 86, 452, 402, 402, 149, 240, 86, 452, 402, 928, 393, 393, 402, 240, 101, 928, 294, 646],
  #[0, 848, 480, 674, 0, 848, 332, 312, 900, 402, 900, 674, 101, 674, 402, 848, 900, 674, 480, 172, 332, 848, 900, 212],
  #[688, 848, 0, 582, 540, 848, 0, 312, 900, 688, 900, 456, 540, 582, 688, 848, 900, 212, 402, 456, 212, 848, 900, 688],
  #[688, 848, 0, 0, 418, 848, 581, 712, 610, 688, 540, 172, 540, 712, 804, 848, 418, 804, 646, 418, 804, 848, 116, 804],
  #[106, 848, 480, 674, 0, 848, 390, 712, 480, 0, 582, 674, 390, 712, 804, 848, 106, 804, 480, 568, 804, 848, 480, 804],
  #[650, 848, 390, 432, 736, 848, 432, 780, 650, 549, 736, 780, 736, 780, 650, 848, 736, 432, 297, 780, 432, 848, 582, 297],
  #[0, 848, 480, 332, 278, 848, 332, 712, 480, 610, 116, 298, 0, 712, 804, 848, 116, 804, 480, 568, 804, 848, 480, 804],
  #[688, 848, 609, 582, 540, 848, 0, 712, 116, 688, 582, 172, 540, 712, 804, 848, 540, 804, 0, 172, 804, 848, 582, 804],
  #[282, 848, 645, 432, 736, 848, 432, 780, 393, 294, 736, 780, 736, 780, 645, 848, 736, 432, 294, 780, 432, 848, 582, 554],
  #[418, 537, 816, 106, 816, 650, 282, 418, 840, 396, 840, 92, 816, 106, 396, 165, 840, 165, 816, 418, 297, 282, 840, 418],
  #[788, 156, 390, 788, 464, 708, 788, 594, 840, 788, 840, 708, 464, 0, 688, 156, 840, 390, 556, 708, 0, 708, 840, 688],
  #[788, 293, 674, 788, 464, 708, 788, 864, 556, 788, 464, 864, 464, 864, 0, 0, 464, 674, 180, 864, 332, 708, 674, 102],
  #[106, 928, 556, 394, 464, 928, 624, 581, 840, 538, 840, 649, 464, 394, 166, 928, 840, 624, 204, 106, 394, 928, 840, 649],
  #[688, 394, 556, 394, 464, 156, 0, 312, 900, 688, 900, 417, 464, 394, 688, 538, 900, 232, 556, 0, 394, 156, 900, 688],
  #[418, 312, 180, 332, 464, 90, 332, 864, 900, 0, 900, 864, 464, 864, 232, 312, 900, 232, 180, 864, 232, 0, 900, 418],
  #[368, 928, 720, 652, 15, 928, 652, 452, 840, 402, 840, 298, 86, 452, 402, 928, 840, 652, 720, 15, 652, 928, 840, 368],
  #[609, 312, 480, 582, 0, 402, 393, 312, 900, 402, 900, 0, 0, 582, 402, 402, 900, 393, 480, 0, 166, 156, 900, 609],
  #[0, 312, 720, 582, 180, 456, 0, 864, 900, 402, 900, 864, 180, 864, 402, 402, 900, 0, 720, 864, 90, 456, 900, 0],
  #[688, 452, 298, 652, 278, 298, 652, 452, 840, 688, 840, 298, 417, 452, 804, 452, 840, 804, 610, 101, 804, 89, 840, 804],
  #[106, 582, 480, 624, 204, 166, 624, 0, 840, 60, 840, 0, 204, 582, 804, 538, 840, 804, 480, 106, 804, 297, 840, 804],
  #[228, 780, 0, 432, 549, 780, 432, 864, 0, 228, 582, 864, 282, 864, 60, 780, 106, 432, 294, 864, 432, 780, 582, 60],
  #[960, 658, 180, 960, 418, 568, 960, 418, 610, 960, 658, 568, 658, 101, 960, 610, 418, 960, 610, 418, 960, 658, 297, 960],
  #[960, 658, 390, 960, 180, 90, 960, 0, 204, 960, 658, 390, 658, 582, 960, 0, 204, 960, 204, 585, 960, 658, 204, 960],
  #[960, 780, 390, 960, 0, 780, 960, 780, 393, 960, 658, 780, 658, 780, 960, 780, 282, 960, 0, 780, 960, 780, 582, 960],
  #[396, 645, 836, 294, 836, 534, 170, 92, 816, 396, 816, 586, 836, 294, 396, 170, 816, 586, 836, 282, 101, 586, 816, 396],
  #[788, 0, 180, 788, 464, 708, 788, 864, 556, 788, 464, 864, 464, 864, 593, 294, 464, 332, 180, 864, 332, 708, 294, 0],
  #[788, 156, 556, 788, 464, 708, 788, 0, 840, 788, 840, 708, 464, 538, 688, 610, 840, 0, 610, 708, 166, 708, 840, 688],
  #[169, 928, 836, 394, 836, 928, 624, 646, 204, 646, 464, 586, 836, 394, 101, 928, 464, 624, 836, 389, 394, 928, 394, 646],
  #[0, 394, 674, 674, 464, 0, 332, 864, 900, 294, 900, 864, 464, 864, 232, 312, 900, 674, 180, 864, 394, 586, 900, 232],
  #[688, 312, 556, 0, 464, 650, 393, 418, 900, 688, 900, 0, 464, 312, 688, 610, 900, 232, 610, 418, 232, 156, 900, 688],
  #[368, 928, 836, 652, 836, 928, 652, 154, 720, 368, 15, 456, 836, 15, 368, 928, 550, 652, 836, 456, 652, 928, 720, 368],
  #[418, 312, 720, 0, 418, 456, 550, 864, 900, 0, 900, 864, 586, 864, 0, 312, 900, 586, 720, 864, 0, 456, 900, 418],
  #[401, 394, 480, 394, 0, 156, 537, 312, 900, 610, 900, 0, 0, 394, 610, 610, 900, 165, 480, 0, 394, 156, 900, 401],
  #[960, 609, 674, 960, 180, 568, 960, 102, 298, 960, 417, 674, 390, 674, 960, 657, 657, 960, 180, 568, 960, 390, 674, 960],
  #[960, 0, 180, 960, 418, 657, 960, 418, 204, 960, 204, 586, 204, 0, 960, 646, 418, 960, 646, 418, 960, 586, 204, 960],
  #[960, 780, 0, 960, 646, 780, 960, 780, 610, 960, 394, 780, 0, 780, 960, 780, 657, 960, 646, 780, 960, 780, 394, 960],
  #[688, 452, 102, 652, 418, 90, 652, 452, 840, 688, 840, 102, 277, 452, 804, 452, 840, 804, 297, 418, 804, 297, 840, 804],
  #[60, 90, 480, 624, 204, 298, 390, 102, 840, 60, 840, 390, 390, 0, 804, 165, 840, 804, 480, 0, 804, 390, 840, 804],
  #[228, 780, 390, 432, 154, 780, 432, 864, 298, 228, 281, 864, 390, 864, 298, 780, 550, 432, 0, 864, 432, 780, 0, 60],
  #[688, 156, 904, 228, 904, 308, 390, 0, 556, 688, 464, 390, 904, 417, 688, 170, 464, 390, 904, 282, 0, 390, 556, 688],
  #[418, 0, 904, 228, 904, 308, 228, 864, 184, 228, 464, 864, 904, 864, 0, 86, 464, 332, 904, 864, 332, 282, 106, 418],
  #[106, 928, 556, 394, 464, 928, 624, 581, 840, 538, 840, 649, 464, 394, 166, 928, 840, 624, 204, 106, 394, 928, 840, 649],
  #[688, 712, 836, 394, 836, 156, 0, 712, 556, 688, 464, 0, 836, 712, 792, 712, 464, 792, 836, 594, 792, 156, 394, 792],
  #[594, 712, 674, 674, 464, 0, 332, 864, 184, 0, 464, 864, 464, 864, 792, 712, 464, 792, 556, 864, 792, 297, 674, 792],
  #[418, 537, 816, 106, 816, 650, 282, 418, 840, 396, 840, 92, 816, 106, 396, 165, 840, 165, 816, 418, 297, 282, 840, 418],
  #[688, 278, 836, 652, 836, 456, 652, 594, 298, 688, 278, 456, 836, 101, 792, 89, 594, 792, 836, 456, 792, 456, 401, 792],
  #[594, 240, 154, 106, 594, 456, 550, 864, 0, 588, 0, 864, 550, 864, 792, 240, 594, 792, 297, 864, 792, 456, 106, 792],
  #[396, 401, 816, 294, 816, 0, 60, 594, 840, 396, 840, 0, 816, 106, 396, 294, 840, 60, 816, 594, 60, 282, 840, 396],
  #[960, 564, 674, 960, 102, 402, 960, 594, 402, 960, 184, 674, 277, 674, 960, 402, 594, 960, 402, 594, 960, 89, 674, 960],
  #[960, 240, 102, 960, 646, 402, 960, 646, 402, 960, 0, 240, 0, 240, 960, 402, 594, 960, 402, 240, 960, 240, 609, 960],
  #[960, 0, 816, 960, 816, 402, 960, 646, 816, 960, 816, 417, 816, 294, 960, 402, 816, 960, 816, 594, 960, 0, 816, 960],
  #[418, 452, 102, 652, 736, 15, 652, 912, 840, 368, 840, 912, 736, 912, 368, 452, 840, 652, 15, 912, 652, 282, 840, 418],
  #[594, 564, 480, 0, 300, 708, 390, 912, 840, 0, 840, 912, 390, 912, 0, 156, 840, 390, 480, 912, 0, 708, 840, 102],
  #[594, 0, 390, 281, 180, 456, 390, 912, 0, 417, 300, 912, 390, 912, 417, 0, 594, 390, 180, 912, 585, 456, 0, 154],
  #[228, 582, 904, 674, 904, 308, 390, 864, 184, 228, 464, 864, 904, 864, 298, 0, 464, 674, 904, 864, 332, 390, 674, 0],
  #[688, 156, 904, 228, 904, 308, 228, 418, 610, 688, 464, 308, 904, 0, 688, 646, 464, 0, 904, 418, 389, 156, 556, 688],
  #[169, 928, 836, 394, 836, 928, 624, 646, 204, 646, 464, 586, 836, 394, 101, 928, 464, 624, 836, 389, 394, 928, 394, 646],
  #[0, 712, 556, 582, 464, 298, 332, 864, 184, 593, 464, 864, 464, 864, 792, 712, 464, 792, 556, 864, 792, 0, 582, 792],
  #[688, 712, 836, 0, 836, 156, 170, 712, 610, 688, 464, 534, 836, 712, 792, 712, 464, 792, 836, 0, 792, 170, 556, 792],
  #[396, 645, 836, 294, 836, 534, 170, 92, 816, 396, 816, 586, 836, 294, 396, 170, 816, 586, 836, 282, 101, 586, 816, 396],
  #[960, 658, 401, 960, 278, 90, 960, 564, 184, 960, 658, 593, 658, 394, 960, 564, 184, 960, 673, 673, 960, 658, 394, 960],
  #[960, 658, 401, 960, 0, 240, 960, 240, 610, 960, 658, 240, 658, 394, 960, 240, 0, 960, 610, 240, 960, 658, 394, 960],
  #[960, 658, 816, 960, 816, 0, 960, 418, 816, 960, 816, 586, 816, 593, 960, 0, 816, 960, 816, 418, 960, 658, 816, 960],
  #[688, 90, 836, 652, 836, 456, 652, 102, 402, 688, 90, 456, 836, 593, 792, 402, 277, 792, 836, 456, 792, 456, 297, 792],
  #[588, 240, 298, 60, 102, 456, 60, 864, 402, 402, 90, 864, 593, 864, 792, 402, 0, 792, 402, 864, 792, 456, 0, 792],
  #[396, 166, 816, 60, 816, 402, 60, 105, 840, 402, 840, 298, 816, 538, 402, 402, 840, 298, 816, 0, 60, 0, 840, 396],
  #[368, 15, 836, 652, 836, 456, 652, 912, 534, 368, 736, 912, 836, 912, 368, 170, 736, 652, 836, 912, 652, 456, 15, 368],
  #[418, 0, 180, 549, 418, 456, 586, 912, 0, 593, 300, 912, 586, 912, 593, 0, 418, 586, 180, 912, 153, 456, 0, 418],
  #[0, 394, 480, 394, 300, 708, 0, 912, 840, 610, 840, 912, 300, 912, 610, 610, 840, 0, 480, 912, 394, 708, 840, 0]]

def shortlistData10 : List (List ℕ) := [
  [23, 43, 78, 101, 120, 156, 166, 177, 201, 210, 281, 300, 306, 323, 340, 389, 394, 480, 525, 538, 564, 593, 610, 643, 680, 708, 774, 801, 840, 912],
  [23, 43, 77, 90, 116, 153, 172, 178, 198, 225, 284, 294, 305, 323, 360, 389, 394, 464, 526, 549, 568, 593, 610, 643, 660, 712, 777, 786, 836, 928],
  [23, 43, 90, 108, 113, 142, 153, 180, 197, 226, 269, 294, 312, 323, 340, 402, 417, 456, 540, 549, 562, 582, 585, 643, 680, 720, 778, 785, 864, 900],
  [23, 43, 92, 101, 114, 141, 166, 184, 202, 209, 270, 281, 308, 323, 360, 402, 417, 452, 538, 556, 561, 582, 585, 643, 660, 736, 773, 802, 848, 904],
  [23, 43, 92, 102, 113, 142, 165, 184, 201, 210, 281, 300, 306, 325, 330, 387, 404, 480, 525, 538, 564, 579, 616, 657, 674, 708, 774, 801, 848, 904],
  [23, 43, 89, 108, 114, 141, 154, 180, 198, 225, 284, 294, 305, 325, 330, 387, 424, 464, 526, 549, 568, 579, 596, 657, 674, 712, 777, 786, 864, 900],
  [23, 43, 78, 89, 116, 154, 172, 177, 197, 226, 269, 294, 312, 338, 353, 387, 404, 456, 540, 549, 562, 579, 616, 646, 649, 720, 778, 785, 836, 928],
  [23, 43, 77, 102, 120, 156, 165, 178, 202, 209, 270, 281, 308, 338, 353, 387, 424, 452, 538, 556, 561, 579, 596, 646, 649, 736, 773, 802, 840, 912],
  [23, 46, 75, 92, 113, 153, 165, 178, 198, 232, 269, 291, 312, 338, 356, 394, 404, 449, 538, 553, 564, 581, 610, 643, 652, 720, 774, 785, 840, 928],
  [23, 46, 75, 101, 120, 141, 154, 177, 212, 226, 281, 291, 308, 332, 338, 390, 424, 449, 540, 553, 562, 582, 593, 643, 676, 712, 773, 778, 864, 912],
  [23, 57, 75, 92, 102, 142, 165, 178, 209, 232, 269, 298, 308, 338, 353, 387, 408, 452, 538, 547, 556, 581, 624, 649, 660, 706, 774, 785, 840, 928],
  [23, 58, 75, 108, 113, 142, 153, 165, 212, 226, 284, 294, 297, 325, 338, 387, 432, 456, 525, 547, 564, 582, 600, 658, 680, 705, 778, 785, 864, 900],
  [23, 57, 77, 90, 102, 139, 172, 178, 212, 225, 270, 291, 308, 337, 360, 389, 408, 450, 540, 549, 554, 579, 624, 646, 657, 712, 777, 786, 836, 928],
  [23, 58, 77, 102, 113, 139, 156, 165, 210, 232, 281, 291, 300, 330, 340, 390, 432, 449, 526, 553, 564, 579, 600, 657, 674, 708, 773, 786, 864, 904],
  [23, 45, 78, 89, 114, 139, 166, 184, 212, 225, 284, 298, 305, 323, 356, 389, 402, 456, 538, 547, 564, 581, 616, 652, 657, 706, 774, 777, 848, 928],
  [23, 45, 90, 102, 113, 139, 156, 178, 197, 232, 281, 298, 308, 323, 332, 390, 417, 464, 526, 547, 568, 585, 596, 657, 676, 706, 773, 786, 864, 904],
  [23, 45, 90, 99, 116, 142, 153, 178, 197, 232, 267, 294, 312, 332, 337, 404, 417, 450, 540, 554, 561, 582, 585, 643, 676, 720, 773, 786, 864, 904],
  [23, 46, 77, 99, 120, 153, 165, 178, 202, 212, 267, 284, 305, 338, 356, 390, 424, 449, 538, 553, 564, 582, 593, 643, 652, 736, 773, 802, 840, 912],
  [23, 57, 77, 90, 102, 142, 163, 180, 209, 232, 267, 300, 306, 340, 353, 389, 408, 450, 540, 549, 554, 579, 624, 649, 658, 708, 774, 785, 840, 928],
  [23, 57, 78, 101, 114, 154, 163, 172, 201, 212, 267, 284, 294, 337, 360, 389, 432, 450, 525, 554, 564, 579, 600, 646, 657, 736, 786, 801, 836, 904],
  [23, 58, 77, 99, 116, 142, 153, 165, 210, 232, 284, 294, 297, 330, 337, 387, 432, 452, 523, 556, 561, 582, 600, 660, 674, 705, 773, 786, 864, 904],
  [23, 58, 89, 99, 108, 141, 166, 177, 202, 212, 270, 297, 308, 325, 338, 387, 408, 480, 523, 540, 549, 582, 624, 658, 680, 705, 785, 802, 840, 900],
  [23, 45, 90, 102, 113, 142, 163, 184, 201, 212, 281, 298, 308, 323, 332, 389, 402, 480, 523, 540, 562, 581, 616, 657, 676, 706, 774, 801, 848, 904],
  [23, 46, 77, 90, 113, 153, 163, 180, 198, 232, 284, 297, 306, 323, 356, 389, 394, 464, 523, 549, 568, 596, 610, 652, 658, 705, 774, 785, 840, 928],
  [27, 39, 86, 108, 113, 142, 149, 184, 201, 226, 269, 298, 308, 323, 344, 402, 417, 452, 540, 553, 562, 581, 586, 643, 676, 720, 774, 785, 864, 904],
  [27, 39, 92, 105, 114, 141, 170, 180, 198, 209, 270, 277, 312, 323, 356, 402, 417, 456, 534, 556, 561, 581, 586, 643, 664, 736, 777, 802, 848, 900],
  [27, 39, 78, 105, 116, 156, 170, 177, 197, 210, 277, 300, 306, 323, 344, 390, 393, 480, 525, 534, 568, 593, 610, 643, 676, 712, 778, 801, 836, 912],
  [27, 39, 77, 86, 120, 149, 172, 178, 202, 225, 284, 298, 305, 323, 356, 390, 393, 464, 526, 553, 564, 593, 610, 643, 664, 708, 773, 786, 840, 928],
  [27, 39, 86, 108, 113, 142, 149, 184, 201, 226, 284, 297, 306, 325, 330, 387, 420, 464, 525, 554, 564, 579, 600, 658, 673, 708, 774, 785, 864, 904],
  [27, 39, 92, 105, 114, 141, 170, 180, 198, 209, 278, 300, 305, 325, 330, 387, 408, 480, 526, 533, 568, 579, 612, 658, 673, 712, 777, 802, 848, 900],
  [27, 39, 78, 105, 116, 156, 170, 177, 197, 210, 269, 278, 312, 337, 354, 387, 420, 456, 533, 556, 562, 579, 600, 646, 649, 736, 778, 801, 836, 912],
  [27, 39, 77, 86, 120, 149, 172, 178, 202, 225, 270, 297, 308, 337, 354, 387, 408, 452, 540, 554, 561, 579, 612, 646, 649, 720, 773, 786, 840, 928],
  [30, 39, 75, 108, 113, 153, 170, 180, 197, 210, 269, 275, 312, 340, 354, 390, 417, 456, 533, 553, 562, 582, 600, 643, 652, 736, 778, 804, 833, 912],
  [29, 39, 75, 86, 120, 154, 172, 177, 197, 226, 275, 298, 308, 332, 353, 390, 393, 464, 526, 553, 562, 593, 612, 643, 660, 712, 773, 792, 834, 928],
  [39, 57, 75, 86, 108, 141, 154, 180, 209, 226, 270, 277, 306, 344, 353, 387, 424, 452, 531, 540, 554, 581, 624, 646, 673, 712, 777, 804, 834, 912],
  [39, 57, 75, 92, 114, 149, 154, 172, 198, 225, 269, 278, 298, 337, 356, 387, 432, 456, 526, 531, 564, 581, 616, 649, 674, 720, 792, 801, 834, 900],
  [39, 58, 78, 89, 116, 139, 149, 172, 210, 225, 275, 284, 297, 325, 354, 390, 432, 456, 525, 534, 561, 579, 616, 664, 674, 708, 778, 804, 848, 897],
  [39, 58, 86, 89, 108, 139, 156, 177, 197, 226, 269, 275, 308, 330, 353, 390, 424, 464, 526, 533, 553, 579, 624, 658, 676, 712, 792, 802, 836, 897],
  [30, 39, 89, 108, 114, 139, 149, 184, 198, 225, 269, 298, 305, 323, 340, 402, 420, 456, 531, 553, 564, 581, 586, 652, 674, 720, 774, 792, 864, 897],
  [29, 39, 90, 105, 116, 139, 172, 178, 198, 209, 278, 298, 305, 323, 332, 389, 408, 480, 526, 531, 568, 581, 610, 660, 673, 712, 777, 804, 848, 898],
  [30, 39, 83, 105, 116, 153, 172, 178, 197, 202, 267, 277, 312, 332, 354, 390, 417, 464, 525, 554, 561, 582, 600, 643, 660, 736, 786, 804, 833, 904],
  [30, 39, 77, 83, 120, 153, 170, 180, 198, 225, 267, 300, 305, 340, 354, 389, 402, 456, 533, 553, 562, 586, 612, 643, 652, 720, 774, 792, 833, 928],
  [39, 58, 86, 89, 108, 141, 147, 180, 202, 225, 267, 284, 305, 325, 354, 390, 424, 464, 526, 533, 553, 579, 624, 664, 674, 708, 786, 804, 840, 897],
  [39, 57, 77, 90, 116, 147, 156, 170, 198, 225, 267, 278, 300, 337, 354, 389, 432, 456, 526, 533, 562, 579, 616, 649, 676, 720, 792, 801, 836, 898],
  [39, 58, 83, 92, 105, 142, 153, 180, 197, 226, 269, 278, 305, 330, 356, 387, 424, 464, 523, 533, 556, 582, 624, 658, 673, 712, 792, 802, 833, 900],
  [39, 57, 78, 83, 116, 149, 154, 172, 201, 226, 269, 278, 298, 344, 353, 387, 432, 452, 523, 540, 562, 581, 616, 646, 673, 720, 785, 804, 834, 904],
  [29, 39, 90, 105, 116, 142, 147, 184, 197, 226, 278, 298, 305, 323, 332, 393, 420, 464, 523, 556, 562, 582, 593, 660, 673, 712, 773, 792, 864, 898],
  [29, 39, 90, 108, 113, 147, 170, 180, 198, 201, 270, 297, 306, 323, 340, 389, 408, 480, 523, 534, 568, 581, 610, 652, 673, 720, 785, 804, 840, 898],
  [27, 46, 71, 105, 116, 156, 165, 178, 202, 209, 277, 291, 312, 332, 338, 390, 393, 480, 525, 534, 561, 600, 610, 643, 680, 708, 778, 804, 833, 912],
  [27, 45, 71, 92, 114, 149, 166, 184, 202, 225, 270, 291, 308, 337, 360, 393, 402, 452, 534, 554, 561, 585, 612, 643, 652, 720, 773, 792, 834, 928],
  [27, 54, 71, 92, 105, 142, 165, 184, 209, 226, 269, 298, 305, 338, 356, 387, 404, 456, 533, 547, 556, 586, 624, 649, 658, 708, 774, 792, 833, 928],
  [27, 54, 71, 108, 113, 156, 165, 170, 201, 210, 270, 277, 297, 344, 354, 387, 432, 452, 525, 547, 568, 586, 596, 646, 657, 736, 786, 804, 833, 904],
  [29, 43, 71, 108, 114, 154, 166, 177, 201, 212, 270, 275, 308, 344, 353, 389, 424, 450, 534, 549, 568, 586, 593, 643, 652, 736, 777, 802, 836, 912],
  [29, 43, 71, 90, 116, 142, 165, 178, 209, 232, 275, 294, 312, 332, 353, 393, 404, 450, 534, 556, 561, 585, 610, 643, 664, 708, 773, 778, 848, 928],
  [43, 54, 71, 89, 108, 141, 154, 177, 212, 226, 270, 277, 312, 338, 353, 387, 420, 456, 531, 540, 549, 586, 624, 646, 680, 705, 777, 802, 836, 912],
  [43, 53, 71, 92, 114, 141, 154, 166, 209, 232, 278, 281, 300, 330, 353, 387, 432, 452, 526, 531, 568, 585, 612, 660, 673, 706, 773, 802, 848, 904],
  [54, 57, 71, 90, 108, 139, 156, 165, 209, 226, 269, 275, 298, 340, 353, 390, 432, 456, 526, 533, 547, 585, 624, 658, 680, 708, 792, 804, 834, 897],
  [30, 45, 71, 89, 114, 139, 166, 177, 212, 232, 275, 298, 308, 332, 353, 389, 408, 450, 533, 547, 568, 586, 612, 652, 658, 705, 774, 777, 848, 928],
  [53, 58, 71, 89, 108, 139, 156, 166, 210, 225, 270, 275, 297, 340, 354, 389, 432, 456, 525, 534, 547, 586, 624, 657, 680, 708, 792, 804, 833, 898],
  [29, 46, 71, 90, 113, 139, 165, 178, 212, 232, 275, 297, 308, 332, 354, 390, 408, 449, 534, 547, 568, 585, 612, 652, 657, 706, 773, 778, 848, 928],
  [46, 57, 71, 90, 116, 139, 149, 178, 204, 225, 269, 278, 291, 337, 360, 408, 420, 450, 531, 540, 549, 585, 610, 646, 680, 720, 778, 816, 836, 897],
  [29, 58, 71, 105, 116, 139, 166, 177, 204, 210, 278, 291, 300, 330, 337, 389, 408, 480, 526, 531, 549, 600, 610, 660, 680, 705, 777, 816, 836, 898],
  [30, 53, 71, 105, 114, 139, 166, 184, 204, 209, 281, 291, 300, 330, 340, 389, 402, 480, 525, 531, 554, 600, 612, 660, 673, 706, 774, 816, 833, 904],
  [45, 54, 71, 90, 113, 139, 149, 184, 204, 226, 270, 281, 291, 340, 360, 402, 420, 449, 531, 540, 554, 585, 612, 646, 673, 720, 773, 816, 834, 904],
  [29, 54, 71, 90, 105, 147, 165, 170, 204, 240, 267, 300, 305, 340, 354, 390, 408, 449, 526, 547, 568, 593, 612, 649, 660, 706, 773, 786, 840, 928],
  [30, 45, 71, 89, 114, 147, 170, 180, 204, 225, 267, 294, 305, 340, 360, 389, 408, 450, 533, 547, 568, 586, 612, 646, 649, 720, 780, 786, 833, 928],
  [30, 57, 71, 108, 114, 141, 163, 180, 202, 209, 267, 277, 294, 344, 353, 402, 424, 452, 531, 549, 554, 585, 596, 646, 664, 736, 780, 816, 834, 897],
  [29, 46, 71, 105, 114, 154, 163, 180, 204, 209, 267, 278, 305, 344, 356, 389, 424, 450, 531, 549, 568, 586, 596, 646, 649, 736, 780, 802, 833, 912],
  [29, 54, 71, 90, 105, 147, 165, 170, 204, 240, 270, 291, 312, 337, 356, 393, 404, 450, 523, 556, 561, 596, 610, 646, 664, 705, 773, 786, 840, 928],
  [53, 58, 71, 92, 105, 141, 147, 166, 202, 240, 270, 281, 291, 338, 356, 404, 424, 449, 523, 534, 556, 593, 610, 664, 673, 708, 773, 816, 840, 898],
  [54, 57, 71, 90, 108, 142, 149, 163, 201, 240, 269, 275, 298, 340, 353, 408, 420, 450, 523, 540, 549, 593, 610, 658, 680, 708, 774, 816, 840, 897],
  [29, 58, 71, 108, 113, 142, 163, 180, 201, 210, 275, 294, 297, 330, 340, 389, 408, 480, 523, 534, 549, 600, 610, 657, 680, 708, 780, 816, 833, 898],
  [27, 53, 92, 102, 105, 135, 172, 178, 202, 209, 270, 291, 312, 325, 338, 393, 404, 480, 525, 534, 554, 579, 624, 664, 673, 708, 785, 804, 840, 898],
  [27, 53, 77, 102, 120, 135, 156, 170, 210, 225, 278, 291, 300, 330, 337, 393, 432, 452, 526, 553, 562, 579, 596, 657, 676, 712, 773, 792, 864, 898],
  [27, 45, 92, 102, 113, 135, 170, 180, 201, 210, 270, 277, 306, 323, 360, 408, 417, 452, 534, 547, 568, 581, 586, 652, 657, 736, 777, 804, 848, 898],
  [27, 46, 86, 101, 120, 135, 156, 177, 201, 226, 277, 297, 306, 323, 332, 394, 420, 464, 525, 547, 564, 586, 593, 658, 680, 708, 774, 792, 864, 897],
  [43, 53, 78, 89, 114, 135, 154, 172, 212, 225, 275, 284, 294, 325, 360, 393, 432, 450, 525, 534, 568, 579, 612, 657, 674, 712, 778, 801, 848, 900],
  [43, 54, 78, 89, 101, 135, 156, 177, 210, 232, 269, 275, 312, 340, 354, 394, 420, 449, 533, 538, 556, 579, 624, 649, 674, 708, 774, 801, 840, 912],
  [30, 43, 89, 101, 114, 135, 172, 177, 202, 212, 277, 294, 312, 323, 332, 393, 402, 480, 525, 531, 564, 582, 616, 664, 674, 705, 778, 801, 848, 900],
  [30, 43, 77, 102, 113, 135, 153, 180, 210, 232, 277, 300, 306, 323, 344, 394, 417, 452, 531, 549, 568, 586, 596, 652, 674, 705, 774, 777, 864, 912],
  [30, 57, 75, 101, 114, 135, 170, 180, 204, 209, 269, 275, 294, 340, 360, 408, 417, 450, 533, 547, 556, 582, 600, 649, 658, 736, 778, 816, 833, 900],
  [45, 58, 75, 86, 113, 135, 153, 180, 204, 226, 275, 284, 294, 325, 360, 394, 417, 464, 526, 533, 547, 600, 612, 658, 680, 705, 777, 816, 834, 900],
  [46, 53, 75, 86, 120, 135, 153, 178, 204, 225, 275, 284, 297, 325, 354, 394, 420, 464, 525, 538, 547, 593, 612, 660, 680, 706, 774, 816, 840, 897],
  [29, 54, 75, 101, 120, 135, 170, 177, 204, 210, 270, 275, 297, 340, 354, 408, 420, 449, 538, 547, 556, 582, 593, 649, 660, 736, 773, 816, 840, 898],
  [54, 57, 75, 92, 101, 135, 154, 172, 209, 226, 270, 277, 291, 338, 360, 393, 432, 452, 525, 531, 554, 582, 624, 660, 673, 712, 792, 804, 833, 898],
  [30, 45, 75, 102, 113, 135, 153, 178, 212, 232, 277, 291, 312, 332, 338, 394, 420, 449, 531, 554, 564, 581, 600, 652, 673, 706, 774, 777, 864, 912],
  [53, 58, 75, 92, 102, 135, 153, 172, 210, 225, 269, 278, 291, 337, 360, 394, 432, 452, 526, 531, 553, 581, 624, 660, 674, 712, 792, 804, 834, 897],
  [29, 46, 75, 101, 114, 135, 154, 177, 212, 232, 278, 291, 312, 332, 337, 393, 420, 450, 531, 553, 564, 582, 600, 652, 674, 705, 773, 778, 864, 912],
  [54, 57, 78, 83, 101, 135, 156, 170, 201, 240, 267, 277, 300, 344, 354, 402, 417, 452, 525, 538, 547, 596, 616, 657, 676, 706, 774, 816, 833, 904],
  [30, 53, 83, 102, 105, 135, 153, 170, 204, 240, 267, 300, 306, 325, 344, 404, 417, 450, 525, 547, 568, 586, 596, 658, 676, 705, 774, 785, 864, 904],
  [30, 57, 77, 99, 116, 135, 172, 178, 202, 209, 267, 277, 294, 338, 360, 408, 417, 452, 531, 549, 554, 582, 600, 649, 660, 736, 780, 816, 833, 898],
  [53, 58, 77, 86, 99, 135, 153, 172, 202, 240, 267, 284, 294, 337, 360, 402, 417, 452, 526, 531, 553, 600, 612, 660, 674, 705, 773, 816, 834, 904],
  [30, 53, 83, 102, 105, 135, 153, 170, 204, 240, 269, 291, 312, 330, 340, 402, 420, 449, 523, 556, 562, 581, 600, 660, 673, 706, 774, 785, 864, 904],
  [29, 46, 83, 105, 116, 135, 154, 177, 204, 226, 278, 291, 312, 325, 330, 393, 420, 464, 523, 549, 562, 582, 600, 660, 680, 705, 780, 785, 864, 898],
  [29, 58, 78, 99, 116, 135, 172, 177, 201, 210, 275, 294, 297, 325, 344, 394, 404, 480, 523, 534, 549, 593, 616, 664, 674, 708, 780, 816, 834, 897],
  [30, 45, 89, 99, 116, 135, 170, 177, 204, 210, 275, 294, 312, 325, 330, 393, 404, 480, 523, 533, 562, 582, 616, 664, 676, 705, 780, 801, 848, 898],
  [27, 45, 86, 99, 120, 156, 166, 177, 197, 202, 263, 298, 308, 332, 337, 393, 402, 480, 526, 533, 562, 585, 612, 643, 680, 720, 792, 801, 834, 900],
  [27, 45, 78, 99, 116, 149, 166, 184, 201, 210, 263, 284, 306, 337, 360, 394, 417, 452, 534, 554, 561, 581, 600, 643, 652, 736, 777, 804, 834, 912],
  [27, 53, 92, 102, 105, 142, 163, 184, 197, 210, 263, 300, 306, 330, 337, 393, 404, 480, 525, 534, 554, 579, 624, 657, 676, 712, 792, 801, 836, 898],
  [27, 54, 78, 101, 120, 149, 163, 172, 201, 210, 263, 284, 297, 337, 354, 394, 432, 452, 525, 554, 561, 579, 596, 646, 664, 736, 786, 804, 840, 897],
  [29, 43, 78, 83, 116, 154, 166, 177, 197, 232, 263, 300, 306, 344, 353, 393, 404, 450, 534, 549, 568, 585, 610, 643, 652, 720, 778, 785, 836, 928],
  [30, 43, 83, 101, 120, 141, 166, 177, 202, 212, 263, 281, 308, 332, 354, 402, 424, 449, 533, 556, 562, 582, 585, 643, 664, 736, 778, 801, 848, 900],
  [43, 54, 78, 89, 101, 141, 147, 184, 212, 226, 263, 284, 305, 338, 360, 394, 420, 449, 533, 538, 556, 579, 624, 646, 673, 712, 777, 802, 836, 912],
  [43, 54, 77, 90, 113, 147, 156, 165, 198, 232, 263, 281, 300, 340, 354, 394, 432, 449, 526, 533, 568, 579, 612, 649, 674, 720, 786, 801, 840, 900],
  [29, 46, 75, 86, 113, 147, 165, 184, 204, 226, 263, 297, 306, 344, 356, 394, 404, 449, 538, 547, 564, 581, 616, 646, 649, 720, 780, 785, 834, 928],
  [45, 54, 75, 92, 113, 142, 147, 184, 197, 226, 263, 281, 298, 338, 356, 404, 417, 456, 533, 538, 547, 582, 616, 649, 676, 720, 780, 816, 833, 898],
  [46, 57, 75, 86, 101, 149, 154, 163, 204, 240, 263, 284, 306, 337, 360, 393, 420, 450, 525, 531, 564, 600, 610, 646, 680, 705, 778, 801, 836, 912],
  [30, 45, 75, 102, 113, 149, 163, 184, 204, 210, 263, 281, 306, 340, 360, 394, 420, 449, 531, 554, 564, 581, 600, 646, 649, 736, 780, 801, 834, 912],
  [45, 54, 78, 83, 120, 139, 156, 177, 197, 226, 263, 281, 298, 340, 353, 402, 420, 456, 533, 538, 547, 585, 612, 646, 680, 720, 780, 816, 834, 897],
  [53, 58, 78, 83, 105, 139, 156, 166, 197, 240, 263, 281, 300, 340, 354, 402, 417, 456, 525, 534, 547, 600, 612, 657, 680, 706, 778, 816, 833, 900],
  [54, 57, 77, 90, 99, 139, 149, 172, 198, 240, 263, 284, 298, 337, 356, 402, 417, 456, 526, 531, 549, 596, 616, 664, 674, 705, 777, 816, 834, 900],
  [45, 58, 86, 89, 99, 139, 149, 166, 204, 240, 263, 284, 305, 330, 356, 402, 424, 449, 526, 531, 564, 581, 616, 664, 673, 706, 777, 802, 848, 900],
  [30, 57, 77, 83, 102, 149, 163, 172, 202, 240, 263, 298, 308, 344, 353, 393, 402, 452, 523, 549, 562, 596, 616, 646, 664, 705, 780, 785, 834, 928],
  [45, 58, 83, 92, 102, 142, 149, 163, 201, 240, 263, 281, 308, 330, 353, 402, 424, 452, 523, 534, 561, 581, 616, 664, 676, 706, 780, 802, 848, 897],
  [46, 53, 83, 92, 105, 141, 154, 163, 198, 240, 263, 281, 306, 330, 356, 404, 424, 449, 523, 534, 568, 581, 610, 657, 676, 712, 780, 801, 848, 898],
  [29, 54, 78, 83, 105, 154, 163, 172, 197, 240, 263, 298, 305, 344, 356, 393, 404, 450, 523, 549, 568, 596, 610, 646, 657, 712, 780, 786, 833, 928],
  [54, 57, 77, 90, 99, 142, 147, 165, 212, 232, 263, 284, 298, 337, 356, 393, 432, 450, 523, 533, 556, 582, 624, 664, 674, 705, 786, 801, 840, 900],
  [29, 46, 90, 99, 116, 147, 165, 184, 198, 201, 263, 297, 306, 332, 337, 394, 404, 480, 523, 534, 561, 581, 616, 652, 674, 720, 792, 804, 834, 897],
  [53, 58, 78, 89, 99, 141, 147, 166, 212, 232, 263, 284, 297, 338, 356, 394, 432, 449, 523, 534, 556, 581, 624, 664, 673, 706, 785, 802, 840, 900],
  [30, 45, 89, 99, 116, 147, 166, 184, 197, 202, 263, 298, 305, 332, 338, 393, 404, 480, 523, 533, 562, 582, 616, 652, 673, 720, 792, 804, 833, 898],
  [27, 54, 77, 99, 120, 156, 165, 170, 198, 209, 270, 277, 297, 338, 356, 387, 432, 456, 519, 556, 561, 586, 596, 649, 658, 736, 792, 802, 833, 900],
  [27, 53, 86, 99, 108, 141, 166, 184, 202, 209, 270, 297, 306, 325, 344, 387, 404, 480, 519, 540, 554, 585, 624, 658, 673, 708, 785, 804, 834, 904],
  [27, 46, 92, 101, 114, 149, 163, 184, 198, 201, 269, 278, 305, 323, 360, 394, 420, 464, 519, 553, 564, 586, 593, 652, 658, 736, 792, 802, 836, 897],
  [27, 46, 86, 101, 120, 141, 163, 180, 202, 209, 277, 297, 306, 323, 332, 390, 408, 480, 519, 540, 561, 585, 610, 658, 680, 708, 778, 804, 848, 897],
  [43, 53, 83, 92, 102, 142, 153, 178, 197, 232, 269, 278, 312, 330, 353, 387, 420, 464, 519, 538, 556, 585, 624, 660, 673, 706, 785, 802, 836, 904],
  [43, 53, 78, 83, 120, 141, 154, 166, 212, 225, 278, 281, 300, 325, 354, 387, 432, 456, 519, 540, 562, 585, 612, 657, 680, 706, 778, 801, 848, 900],
  [30, 43, 89, 101, 114, 141, 147, 180, 198, 232, 277, 294, 312, 323, 332, 394, 417, 464, 519, 556, 561, 586, 596, 664, 674, 705, 777, 786, 864, 900],
  [29, 43, 78, 101, 114, 147, 166, 184, 201, 212, 278, 300, 305, 323, 344, 389, 394, 480, 519, 538, 564, 593, 616, 652, 673, 706, 777, 802, 836, 912],
  [54, 57, 75, 92, 101, 141, 147, 170, 198, 240, 270, 277, 291, 338, 360, 408, 420, 449, 519, 538, 556, 593, 610, 660, 673, 712, 777, 816, 836, 898],
  [46, 53, 75, 92, 114, 141, 147, 184, 198, 225, 278, 281, 291, 325, 360, 394, 420, 464, 519, 538, 553, 593, 612, 660, 674, 712, 780, 816, 834, 897],
  [46, 57, 75, 86, 101, 149, 154, 163, 204, 240, 269, 275, 308, 344, 354, 390, 424, 449, 519, 540, 562, 593, 616, 649, 676, 706, 778, 801, 836, 912],
  [53, 58, 75, 86, 108, 142, 153, 163, 197, 240, 269, 275, 294, 344, 353, 404, 424, 450, 519, 540, 553, 593, 610, 658, 676, 712, 778, 816, 836, 897],
  [46, 53, 77, 83, 120, 139, 156, 178, 198, 225, 278, 281, 291, 330, 356, 389, 424, 464, 519, 538, 553, 596, 610, 657, 676, 712, 780, 816, 833, 898],
  [30, 45, 83, 102, 120, 139, 149, 178, 204, 225, 281, 291, 308, 325, 330, 390, 424, 464, 519, 554, 561, 585, 596, 664, 676, 706, 780, 786, 864, 897],
  [29, 46, 86, 99, 120, 139, 165, 178, 204, 209, 275, 297, 308, 325, 330, 390, 408, 480, 519, 538, 561, 585, 612, 660, 680, 706, 780, 802, 848, 897],
  [45, 58, 86, 89, 99, 139, 149, 166, 204, 240, 270, 275, 308, 325, 360, 408, 417, 450, 519, 540, 561, 586, 612, 658, 680, 705, 777, 802, 848, 900],
  [54, 57, 78, 83, 101, 141, 154, 163, 212, 232, 267, 277, 300, 344, 354, 390, 432, 449, 519, 540, 554, 585, 624, 657, 676, 706, 786, 801, 836, 904],
  [29, 46, 83, 101, 120, 154, 163, 180, 198, 201, 267, 278, 305, 332, 354, 389, 424, 464, 519, 553, 562, 586, 596, 652, 657, 736, 792, 804, 833, 898],
  [53, 58, 77, 83, 102, 142, 153, 163, 212, 232, 267, 278, 300, 344, 353, 389, 432, 450, 519, 540, 553, 586, 624, 658, 676, 705, 785, 802, 836, 904],
  [30, 45, 83, 102, 120, 153, 163, 180, 197, 202, 267, 277, 306, 332, 353, 390, 424, 464, 519, 554, 561, 585, 596, 652, 658, 736, 792, 804, 834, 897],
  [46, 57, 77, 86, 99, 147, 156, 165, 202, 240, 267, 277, 306, 344, 356, 390, 424, 449, 519, 538, 564, 593, 616, 649, 674, 708, 780, 801, 834, 912],
  [29, 58, 86, 99, 108, 142, 147, 165, 201, 240, 267, 294, 305, 325, 344, 404, 424, 450, 519, 553, 564, 586, 593, 664, 674, 708, 780, 786, 864, 897],
  [30, 53, 89, 99, 108, 141, 147, 170, 198, 240, 267, 294, 312, 325, 338, 404, 417, 456, 519, 553, 562, 586, 596, 664, 676, 705, 780, 785, 864, 898],
  [45, 54, 78, 89, 99, 147, 156, 170, 197, 240, 267, 277, 312, 338, 356, 390, 417, 456, 519, 538, 561, 596, 616, 649, 676, 706, 780, 802, 833, 912]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem tables10_valid : ValidTables 10 tables10 :=
  ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, rfl, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem tables10_shortlist : shortlist tables10 = shortlistData10 := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem tables10_impossible : packSearch 6 (shortlist tables10) = false := by rw [tables10_shortlist]; decide +kernel

set_option maxRecDepth 20000 in
theorem noSmallColor10 (c : (SimpleGraph.johnson 10 4).Coloring (Fin 7)) : False :=
  no_pack_of_tables tables10_valid tables10_impossible (mem_smallSets.mpr ⟨by decide, by rw [card_pointSet]; decide⟩) (colorsToSystems c)
    (codes_to_system (by decide) c) (different_colors_disjoint c)

end OMA.E835

namespace OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1

private theorem intersection_compl {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) : (A ∩ B).card + (A ∩ Bᶜ).card = A.card := by
  have he : A ∩ Bᶜ = A \ B := by
    ext x
    simp
  rw [he, add_comm]
  exact card_sdiff_add_card_inter _ _

private theorem complement_pair {k : ℕ} {S T : Finset (Fin (2*k))}
    (hS : S.card = k) (hT : T.card = k) :
    (Sᶜ ∩ Tᶜ).card = (S ∩ T).card := by
  rw [← compl_union, card_compl, Fintype.card_fin]
  have hh := card_union_add_card_inter S T
  omega

private theorem trace_le_succ {α : Type*} [DecidableEq α] (A S T : Finset α) :
    (A ∩ S).card ≤ (A ∩ T).card + (S \ T).card := by
  have hdiff : (A ∩ S) \ (A ∩ T) ⊆ S \ T := by
    intro z
    simp only [mem_sdiff, mem_inter]
    tauto
  have hsub : (A ∩ S) ∩ (A ∩ T) ⊆ A ∩ T := inter_subset_right
  have hsum := card_sdiff_add_card_inter (A ∩ S) (A ∩ T)
  have := card_le_card hdiff
  have := card_le_card hsub
  omega

/-- Extend a coloring of the closed half by reflecting the other half. -/
theorem extend_half {k : ℕ} (hk : Even k) (A : Finset (Fin (2*k))) (hA : A.card = k)
    (F : Fin (k+1) → Finset (Finset (Fin (2*k))))
    (hpart : ∀ B : Finset (Fin (2*k)), B.card = k → k ≤ 2*(A ∩ B).card → ∃! i, B ∈ F i)
    (hproper : ∀ i B C, B ∈ F i → C ∈ F i → (B ∩ C).card + 1 ≠ k)
    (heq : ∀ i B, B ∈ F i → 2*(A ∩ B).card = k → Bᶜ ∈ F i) :
    ∃ c : Finset (Fin (2*k)) → Fin (k+1),
      (∀ S T, S.card = k → T.card = k → (S ∩ T).card + 1 = k → c S ≠ c T) ∧
      (∀ S, S.card = k → c Sᶜ = c S) := by
  classical
  let fold (S : Finset (Fin (2*k))) := if k ≤ 2*(A ∩ S).card then S else Sᶜ
  have hcardcompl (S : Finset (Fin (2*k))) (hS : S.card = k) : Sᶜ.card = k := by
    rw [card_compl, Fintype.card_fin, hS]
    omega
  have hfold (S : Finset (Fin (2*k))) (hS : S.card = k) :
      (fold S).card = k ∧ k ≤ 2*(A ∩ fold S).card := by
    by_cases hs : k ≤ 2*(A ∩ S).card
    · simp [fold, hs, hS]
    · simp only [fold, if_neg hs]
      have := intersection_compl A S
      exact ⟨hcardcompl S hS, by omega⟩
  let c (S : Finset (Fin (2*k))) : Fin (k+1) :=
    if h : S.card = k then (hpart (fold S) (hfold S h).1 (hfold S h).2).exists.choose else 0
  have hc (S : Finset (Fin (2*k))) (hS : S.card = k) : fold S ∈ F (c S) := by
    simp only [c, dif_pos hS]
    exact (hpart _ (hfold S hS).1 (hfold S hS).2).exists.choose_spec
  have same (S T : Finset (Fin (2*k))) (hS : S.card = k) (hT : T.card = k)
      (h : fold S = fold T) : c S = c T := by
    obtain ⟨i, _, hu⟩ := hpart _ (hfold S hS).1 (hfold S hS).2
    exact (hu _ (hc S hS)).trans (hu _ (h ▸ hc T hT)).symm
  have hboundary (S : Finset (Fin (2*k))) (hS : S.card = k)
      (hs : k ≤ 2*(A ∩ S).card) : S ∈ F (c S) := by
    simpa only [fold, if_pos hs] using hc S hS
  have hopposite (S : Finset (Fin (2*k))) (hS : S.card = k) : c Sᶜ = c S := by
    have hSc := hcardcompl S hS
    have hsum := intersection_compl A S
    obtain hlt | he | hgt := lt_trichotomy (2*(A ∩ S).card) k
    · apply same _ _ hSc hS
      simp only [fold, if_pos (show k ≤ 2*(A ∩ Sᶜ).card by omega), if_neg (not_le.mpr hlt)]
    · have hsc : k ≤ 2*(A ∩ Sᶜ).card := by omega
      obtain ⟨i, _, hu⟩ := hpart Sᶜ hSc hsc
      exact (hu _ (hboundary _ hSc hsc)).trans
        (hu _ (heq _ _ (hboundary S hS he.ge) he)).symm
    · apply same _ _ hSc hS
      simp only [fold, if_neg (show ¬ k ≤ 2*(A ∩ Sᶜ).card by omega),
        if_pos hgt.le, compl_compl]
  have cross (S T : Finset (Fin (2*k))) (hS : S.card = k) (hT : T.card = k)
      (hadj : (S ∩ T).card + 1 = k) (hs : k ≤ 2*(A ∩ S).card)
      (ht : ¬ k ≤ 2*(A ∩ T).card) : c S ≠ c T := by
    have hdist : (S \ T).card = 1 := by
      have := card_sdiff_add_card_inter S T
      omega
    have htrace := trace_le_succ A S T
    obtain ⟨r, hr⟩ := hk
    have hes : 2*(A ∩ S).card = k := by omega
    have hts := intersection_compl A T
    have ht' : k ≤ 2*(A ∩ Tᶜ).card := by omega
    intro hcol
    have hp := hproper (c S) Sᶜ Tᶜ (heq _ _ (hboundary S hS hs) hes)
      (by rw [hcol, ← hopposite T hT]; exact hboundary _ (hcardcompl T hT) ht')
    exact hp (by rwa [complement_pair hS hT])
  refine ⟨c, ?_, hopposite⟩
  intro S T hS hT hadj
  by_cases hs : k ≤ 2*(A ∩ S).card <;> by_cases ht : k ≤ 2*(A ∩ T).card
  · intro h
    exact hproper _ _ _ (hboundary S hS hs) (h ▸ hboundary T hT ht) hadj
  · exact cross S T hS hT hadj hs ht
  · exact (cross T S hT hS (by simpa only [inter_comm] using hadj) ht hs).symm
  · intro h
    have hs' : fold S = Sᶜ := if_neg hs
    have ht' : fold T = Tᶜ := if_neg ht
    have hp := hproper _ _ _ (hc S hS) (h ▸ hc T hT)
    apply hp
    rw [hs', ht', complement_pair hS hT, hadj]

private theorem as_coloring {n k p : ℕ} (c : Finset (Fin n) → Fin p)
    (hc : ∀ S T, S.card = k → T.card = k → (S ∩ T).card + 1 = k → c S ≠ c T) :
    (johnson n k).Colorable p :=
  ⟨SimpleGraph.Coloring.mk (fun S => c S.val) fun {v w} h => hc _ _ v.property w.property h⟩

private theorem derived_coloring {n j t p : ℕ}
    (h : (johnson (n+t) (j+t)).Colorable p) :
    (johnson n j).Colorable p := by
  classical
  obtain ⟨c⟩ := h
  let e : Fin n ↪ Fin (n+t) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  let R : Finset (Fin (n+t)) := (univ : Finset (Fin t)).map
    (⟨fun i => ⟨n + i.val, by omega⟩, fun _ _ h => Fin.ext (by
      have := Fin.mk.inj h
      omega)⟩ : Fin t ↪ Fin (n+t))
  have hR : R.card = t := by simp [R]
  have hdis (S : Finset (Fin n)) : Disjoint (S.map e) R := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    obtain ⟨j, _, hj⟩ := mem_map.mp hy
    have h := congrArg Fin.val hj
    change n + j.val = i.val at h
    omega
  let f (S : {S : Finset (Fin n) // S.card = j}) :
      {S : Finset (Fin (n+t)) // S.card = j+t} :=
    ⟨S.val.map e ∪ R, by rw [card_union_of_disjoint (hdis S.val), card_map, S.property, hR]⟩
  refine ⟨SimpleGraph.Coloring.mk (fun S => c (f S)) ?_⟩
  intro S T hST
  apply c.valid
  change ((S.val.map e ∪ R) ∩ (T.val.map e ∪ R)).card + 1 = j+t
  have he : (S.val.map e ∪ R) ∩ (T.val.map e ∪ R) = (S.val ∩ T.val).map e ∪ R := by
    rw [map_inter]
    ext x
    simp only [mem_inter, mem_union]
    tauto
  rw [he, card_union_of_disjoint (hdis (S.val ∩ T.val)), card_map, hR]
  change (S.val ∩ T.val).card + 1 = j at hST
  omega

private theorem two_points (k : ℕ) (hk : 1 ≤ k) :
    ∃ (e : Fin (2*k - 2) ↪ Fin (2*k)) (x y : Fin (2*k)), x ≠ y ∧
      (∀ a, e a ≠ x ∧ e a ≠ y) ∧ (∀ z, z ≠ x → z ≠ y → ∃ a, e a = z) := by
  let x : Fin (2*k) := ⟨2*k - 2, by omega⟩
  let y : Fin (2*k) := ⟨2*k - 1, by omega⟩
  let e : Fin (2*k - 2) ↪ Fin (2*k) :=
    ⟨fun a => ⟨a.val, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  refine ⟨e, x, y, ?_, ?_, ?_⟩
  · intro h
    have := Fin.mk.inj h
    omega
  · intro a
    constructor <;> intro h <;> have := Fin.mk.inj h <;> omega
  · intro z hx hy
    have hzx : z.val ≠ 2*k - 2 := fun h => hx (Fin.ext h)
    have hzy : z.val ≠ 2*k - 1 := fun h => hy (Fin.ext h)
    exact ⟨⟨z.val, by omega⟩, Fin.ext rfl⟩

private theorem fresh_map {α β : Type*} {e : α ↪ β} {x : β}
    (hx : ∀ a, e a ≠ x) (S : Finset α) : x ∉ S.map e := by
  rintro h
  obtain ⟨a, _, hax⟩ := mem_map.mp h
  exact hx a hax

private theorem compl_insert_map {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {e : α ↪ β} {x y : β}
    (hxy : x ≠ y) (hf : ∀ a, e a ≠ x ∧ e a ≠ y)
    (hcover : ∀ z, z ≠ x → z ≠ y → ∃ a, e a = z) (S : Finset α) :
    (insert x (S.map e))ᶜ = insert y (Sᶜ.map e) := by
  ext z
  by_cases hx : z = x
  · subst z
    simp [hxy, fresh_map (fun a => (hf a).1)]
  by_cases hy : z = y
  · subst z
    simp [hxy.symm, fresh_map (fun a => (hf a).2)]
  obtain ⟨a, rfl⟩ := hcover z hx hy
  simp only [mem_compl, mem_insert, hx, hy, false_or, mem_map']

private theorem card_insert_map {α β : Type*} [DecidableEq β] {e : α ↪ β} {x : β}
    (hx : ∀ a, e a ≠ x) (S : Finset α) :
    (insert x (S.map e)).card = S.card + 1 := by
  rw [card_insert_of_notMem (fresh_map hx S), card_map]

/-- Taking the blocks through one point but avoiding a second gives the
two-point formulation with common missing colors. -/
theorem restrict_two_points {k : ℕ} (hk : 2 ≤ k) (C : Finset (Fin (2*k)) → Fin (k+1))
    (hp : ∀ S T, S.card = k → T.card = k → (S ∩ T).card + 1 = k → C S ≠ C T)
    (ha : ∀ S, S.card = k → C Sᶜ = C S) :
    ∃ (c d : Finset (Fin (2*k - 2)) → Fin (k+1)),
      (∀ S T, S.card = k-1 → T.card = k-1 → (S ∩ T).card + 1 = k-1 → c S ≠ c T) ∧
      (∀ S, S.card = k-1 → c S ≠ c Sᶜ) ∧
      (∀ T S : Finset (Fin (2*k - 2)), T.card = k-2 → S.card = k-1 → T ⊆ S →
        c S ≠ d T ∧ c Sᶜ ≠ d T) := by
  obtain ⟨e, x, y, hxy, hf, hcover⟩ := two_points k (by omega)
  let X (S : Finset (Fin (2*k - 2))) := insert x (S.map e)
  let Y (S : Finset (Fin (2*k - 2))) := insert y (S.map e)
  let Z (T : Finset (Fin (2*k - 2))) := insert y (X T)
  have hxc (S) : (X S).card = S.card + 1 := card_insert_map (fun a => (hf a).1) S
  have hyc (S) : (Y S).card = S.card + 1 := card_insert_map (fun a => (hf a).2) S
  have hxnot (S) : x ∉ Y S := by simp [Y, hxy, fresh_map (fun a => (hf a).1)]
  have hynot (S) : y ∉ X S := by simp [X, hxy.symm, fresh_map (fun a => (hf a).2)]
  have hzc (T) : (Z T).card = T.card + 2 := by
    rw [card_insert_of_notMem (hynot T), hxc]
  have hscompl (S : Finset (Fin (2*k - 2))) (hS : S.card = k-1) :
      Sᶜ.card = k-1 := by
    rw [card_compl, Fintype.card_fin, hS]
    omega
  have hcompl (S) (hS : S.card = k-1) : C (X Sᶜ) = C (Y S) := by
    have h := ha (X Sᶜ) (by rw [hxc, hscompl S hS]; omega)
    have hset : (X Sᶜ)ᶜ = Y S := by
      simpa only [compl_compl] using compl_insert_map hxy hf hcover Sᶜ
    rw [hset] at h
    exact h.symm
  refine ⟨fun S => C (X S), fun T => C (Z T), ?_, ?_, ?_⟩
  · intro S T hS hT hST
    apply hp _ _ (by rw [hxc, hS]; omega) (by rw [hxc, hT]; omega)
    have he : X S ∩ X T = X (S ∩ T) := by
      dsimp only [X]
      rw [← insert_inter_distrib, map_inter]
    rw [he, hxc]
    omega
  · intro S hS
    change C (X S) ≠ C (X Sᶜ)
    rw [hcompl S hS]
    apply hp _ _ (by rw [hxc, hS]; omega) (by rw [hyc, hS]; omega)
    have he : X S ∩ Y S = S.map e := by
      rw [show X S = insert x (S.map e) from rfl, insert_inter_of_notMem (hxnot S)]
      exact inter_eq_left.mpr (subset_insert _ _)
    rw [he, card_map, hS]
    omega
  · intro T S hT hS hTS
    have hZ : (Z T).card = k := by rw [hzc, hT]; omega
    have hXT : X T ⊆ X S := insert_subset_insert _ (map_subset_map.mpr hTS)
    have hYT : Y T ⊆ Y S := insert_subset_insert _ (map_subset_map.mpr hTS)
    have hZ' : Z T = insert x (Y T) := insert_comm _ _ _
    constructor
    · apply hp _ _ (by rw [hxc, hS]; omega) hZ
      rw [show Z T = insert y (X T) from rfl, inter_insert_of_notMem (hynot S),
        inter_eq_right.mpr hXT, hxc, hT]
      omega
    · change C (X Sᶜ) ≠ C (Z T)
      rw [hcompl S hS]
      apply hp _ _ (by rw [hyc, hS]; omega) hZ
      rw [hZ', inter_insert_of_notMem (hxnot S), inter_eq_right.mpr hYT, hyc, hT]
      omega


private theorem no_half_six : OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1.PrimeHalfAt 6 := by
  intro A hA
  rintro ⟨F, _, _, hpart, hproper, heq, _⟩
  obtain ⟨c, hc, _⟩ := extend_half (by decide : Even (6 : ℕ)) A hA F hpart hproper heq
  obtain ⟨col⟩ := derived_coloring (n := 10) (j := 4) (t := 2) (as_coloring c hc)
  exact OMA.E835.noSmallColor10 col

/-- The desired bound holds through nine and whenever the color count is composite. -/
theorem erdos835_small_or_nonprime {k : ℕ} (hk : 3 ≤ k)
    (h : k ≤ 9 ∨ ¬ (k+1).Prime) :
    k + 2 ≤ (johnson (2*k) k).chromaticNumber := by
  apply erdos835_at hk
  intro hk6 hp
  rcases h with hsmall | hnp
  · have hk_eq : k = 6 := by
      interval_cases k <;> first | decide | (exfalso; exact (by decide : ¬ Nat.Prime _) hp)
    subst k
    exact no_half_six
  · exact (hnp hp).elim

/-- The common missing-color obstruction at the remaining prime color counts. -/
def LargePrimeObstruction : Prop :=
  ∀ k : ℕ, 16 ≤ k → (k + 1).Prime →
      ¬ ∃ (c d : Finset (Fin (2*k - 2)) → Fin (k+1)),
        (∀ S T, S.card = k-1 → T.card = k-1 → (S ∩ T).card + 1 = k-1 → c S ≠ c T) ∧
        (∀ S, S.card = k-1 → c S ≠ c Sᶜ) ∧
        (∀ T S : Finset (Fin (2*k - 2)), T.card = k-2 → S.card = k-1 → T ⊆ S →
          c S ≠ d T ∧ c Sᶜ ≠ d T)

theorem erdos835_of_no_antipodal
    (h10 : ¬ (johnson 15 5).Colorable 11)
    (h12 : ¬ (johnson 17 5).Colorable 13)
    (hlarge : ∀ k : ℕ, 16 ≤ k → (k + 1).Prime →
      ∀ C : Finset (Fin (2*k)) → Fin (k+1),
        (∀ S T, S.card = k → T.card = k → (S ∩ T).card + 1 = k → C S ≠ C T) →
        (∀ S, S.card = k → C Sᶜ = C S) → False) :
    ∀ k ≥ 3, k + 2 ≤ (johnson (2 * k) k).chromaticNumber := by
  apply erdos835_of_prime_half
  intro k hk hprime A hA hbad
  have hodd : Odd (k+1) := Nat.odd_iff.mpr
    ((Nat.Prime.mod_two_eq_one_iff_ne_two hprime).mpr (by omega))
  have heven : Even k := by
    obtain ⟨t, ht⟩ := hodd
    exact ⟨t, by omega⟩
  have hbad' := hbad
  obtain ⟨F, _, _, hpart, hproper, heq, _⟩ := hbad'
  obtain ⟨c, hc, ha⟩ := extend_half heven A hA F hpart hproper heq
  by_cases hk16 : 16 ≤ k
  · exact hlarge k hk16 hprime c hc ha
  · have hkSmall : k = 6 ∨ k = 10 ∨ k = 12 := by
      interval_cases k <;> first | decide | (exfalso; exact (by decide : ¬ Nat.Prime _) hprime)
    rcases hkSmall with rfl | rfl | rfl
    · exact no_half_six A hA hbad
    · exact h10 (derived_coloring (n := 15) (j := 5) (t := 5) (as_coloring c hc))
    · exact h12 (derived_coloring (n := 17) (j := 5) (t := 7) (as_coloring c hc))

/-- The large-prime obstruction can be stated on the two-point restriction. -/
theorem erdos835_of_two_points
    (h10 : ¬ (johnson 15 5).Colorable 11)
    (h12 : ¬ (johnson 17 5).Colorable 13)
    (hlarge : LargePrimeObstruction) :
    ∀ k ≥ 3, k + 2 ≤ (johnson (2 * k) k).chromaticNumber :=
  erdos835_of_no_antipodal h10 h12 fun k hk hp C hc ha =>
    hlarge k hk hp (restrict_two_points (by omega) C hc ha)

end OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1

namespace OMA.Erdos835OddGraph

open Finset SimpleGraph

/-- In the odd graph, the closed neighborhood of a vertex consists of that
vertex and all disjoint vertices. A cover of the complete graph uses each
color once in every closed neighborhood. The ground set omits x. -/
def HasCover (k : ℕ) : Prop :=
  ∃ (x : Fin (2*k)) (c : Finset (Fin (2*k)) → Fin (k+1)),
    ∀ S : Finset (Fin (2*k)), S.card = k-1 → x ∉ S → ∀ i,
      ∃! T : Finset (Fin (2*k)),
        T.card = k-1 ∧ x ∉ T ∧ (T = S ∨ Disjoint S T) ∧ c T = i

theorem cover_of_antipodal {k : ℕ} (hk : 2 ≤ k)
    (C : Finset (Fin (2*k)) → Fin (k+1))
    (hproper : ∀ S T, S.card = k → T.card = k → (S ∩ T).card + 1 = k → C S ≠ C T)
    (hopp : ∀ S, S.card = k → C Sᶜ = C S) : HasCover k := by
  classical
  let x : Fin (2*k) := ⟨0, by omega⟩
  let col : (johnson (2*k) k).Coloring (Fin (k+1)) :=
    SimpleGraph.Coloring.mk (fun B => C B.val) fun {B D} hadj =>
      hproper _ _ B.property D.property hadj
  refine ⟨x, fun T => C (insert x T), ?_⟩
  intro S hS hx i
  have complement_card {B : Finset (Fin (2*k))} (hB : B.card = k) :
      Bᶜ.card = k := by
    rw [card_compl, Fintype.card_fin, hB]
    omega
  obtain ⟨B, ⟨hSB, hBcolor⟩, hBuniq⟩ :=
    OMA.R_Erdos835_johnson_chromaticNumber_R2.extend_colors
      (n := 2*k) (m := k) (q := k+1) (by omega) (by omega) (by omega) col S hS i
  have hB := B.property
  let f (T : Finset (Fin (2*k))) :=
    if T = S then insert x T else (insert x T)ᶜ
  have extension {T : Finset (Fin (2*k))} (hT : T.card = k - 1) (hxT : x ∉ T)
      (hrel : T = S ∨ Disjoint S T) (hcol : C (insert x T) = i) : f T = B.val := by
    have hcard : (insert x T).card = k := by
      rw [card_insert_of_notMem hxT, hT]
      omega
    by_cases heq : T = S
    · subst T
      simpa only [f, if_pos rfl] using congrArg Subtype.val
        (hBuniq ⟨insert x S, hcard⟩ ⟨subset_insert _ _, hcol⟩)
    · have hd := hrel.resolve_left heq
      have hsub : S ⊆ (insert x T)ᶜ := by
        intro y hy
        rw [mem_compl, mem_insert]
        exact fun h => h.elim (fun e => hx (e ▸ hy)) (Finset.disjoint_left.mp hd hy)
      simpa only [f, if_neg heq] using congrArg Subtype.val
        (hBuniq ⟨(insert x T)ᶜ, complement_card hcard⟩
          ⟨hsub, (hopp _ hcard).trans hcol⟩)
  have injective_on (T U : Finset (Fin (2*k))) (hxT : x ∉ T) (hxU : x ∉ U) :
      f T = f U → T = U := by
    intro h
    by_cases heT : T = S <;> by_cases heU : U = S
    · exact heT.trans heU.symm
    · have hxm : x ∈ f T := by simp [f, heT]
      rw [h] at hxm
      simp [f, heU] at hxm
    · have hxm : x ∈ f U := by simp [f, heU]
      rw [← h] at hxm
      simp [f, heT] at hxm
    · have hh := congrArg (fun D : Finset (Fin (2*k)) => Dᶜ.erase x) h
      simpa [f, heT, heU, erase_insert hxT, erase_insert hxU] using hh
  by_cases hxB : x ∈ B.val
  · have heq : insert x S = B.val := by
      refine eq_of_subset_of_card_le (insert_subset hxB hSB) ?_
      rw [card_insert_of_notMem hx, hS, hB]
      omega
    have hscol : C (insert x S) = i := heq ▸ hBcolor
    refine ⟨S, ⟨hS, hx, Or.inl rfl, hscol⟩, ?_⟩
    rintro U ⟨hU, hxU, hrel, hcol⟩
    exact injective_on U S hxU hx ((extension hU hxU hrel hcol).trans
      (extension hS hx (Or.inl rfl) hscol).symm)
  · let T := B.valᶜ.erase x
    have hxT : x ∉ T := notMem_erase _ _
    have hxBC : x ∈ B.valᶜ := mem_compl.mpr hxB
    have hT : T.card = k - 1 := by
      rw [card_erase_of_mem hxBC, complement_card hB]
    have hdis : Disjoint S T := Finset.disjoint_left.mpr fun y hy hyT =>
      mem_compl.mp (mem_of_mem_erase hyT) (hSB hy)
    have hcol : C (insert x T) = i := by
      change C (insert x (B.valᶜ.erase x)) = i
      rw [insert_erase hxBC, hopp _ hB]
      exact hBcolor
    refine ⟨T, ⟨hT, hxT, Or.inr hdis, hcol⟩, ?_⟩
    rintro U ⟨hU, hxU, hrel, hcolor⟩
    exact injective_on U T hxU hxT ((extension hU hxU hrel hcolor).trans
      (extension hT hxT (Or.inr hdis) hcol).symm)

end OMA.Erdos835OddGraph

namespace OMA.Erdos835OddGraph

open Finset SimpleGraph

theorem antipodal_of_cover {k : ℕ} (hk : 2 ≤ k) (hcover : HasCover k) :
    ∃ C : Finset (Fin (2*k)) → Fin (k+1),
      (∀ S T, S.card = k → T.card = k → (S ∩ T).card + 1 = k → C S ≠ C T) ∧
      (∀ S, S.card = k → C Sᶜ = C S) := by
  classical
  obtain ⟨x, c, hc⟩ := hcover
  have sep {R S T : Finset (Fin (2*k))}
      (hR : R.card = k-1) (hxR : x ∉ R)
      (hS : S.card = k-1) (hxS : x ∉ S) (hRS : S = R ∨ Disjoint R S)
      (hT : T.card = k-1) (hxT : x ∉ T) (hRT : T = R ∨ Disjoint R T)
      (hne : S ≠ T) : c S ≠ c T := by
    intro he
    obtain ⟨U, _, huniq⟩ := hc R hR hxR (c T)
    exact hne ((huniq S ⟨hS, hxS, hRS, he⟩).trans
      (huniq T ⟨hT, hxT, hRT, rfl⟩).symm)
  let C (A : Finset (Fin (2*k))) := if x ∈ A then c (A.erase x) else c (Aᶜ.erase x)
  have hopp (A : Finset (Fin (2*k))) : C Aᶜ = C A := by
    by_cases hx : x ∈ A <;> simp [C, hx]
  refine ⟨C, ?_, fun A _ => hopp A⟩
  have both {A B : Finset (Fin (2*k))} (hA : A.card = k) (hB : B.card = k)
      (hxA : x ∈ A) (hxB : x ∈ B) (hAB : (A ∩ B).card + 1 = k) : C A ≠ C B := by
    have hxR : x ∉ (A ∪ B)ᶜ := by simp [hxA]
    have hU := card_union_add_card_inter A B
    have hR : (A ∪ B)ᶜ.card = k-1 := by
      rw [card_compl, Fintype.card_fin]
      omega
    have hSA : (A.erase x).card = k-1 := by rw [card_erase_of_mem hxA, hA]
    have hSB : (B.erase x).card = k-1 := by rw [card_erase_of_mem hxB, hB]
    have hdis (D : Finset (Fin (2*k))) (hD : D ⊆ A ∪ B) :
        Disjoint (A ∪ B)ᶜ (D.erase x) :=
      Finset.disjoint_left.mpr fun y hy hyD =>
        mem_compl.mp hy (hD (mem_of_mem_erase hyD))
    have hne : A.erase x ≠ B.erase x := by
      intro he
      have eq := congrArg (insert x) he
      rw [insert_erase hxA, insert_erase hxB] at eq
      subst B
      rw [inter_self, hA] at hAB
      omega
    simpa only [C, if_pos hxA, if_pos hxB] using
      sep hR hxR hSA (notMem_erase _ _) (Or.inr (hdis _ subset_union_left))
        hSB (notMem_erase _ _) (Or.inr (hdis _ subset_union_right)) hne
  have mixed {A B : Finset (Fin (2*k))} (hA : A.card = k) (hB : B.card = k)
      (hxA : x ∈ A) (hxB : x ∉ B) (hAB : (A ∩ B).card + 1 = k) : C A ≠ C B := by
    have hSA : (A.erase x).card = k-1 := by rw [card_erase_of_mem hxA, hA]
    have hSB' : Bᶜ.card = k := by rw [card_compl, Fintype.card_fin, hB]; omega
    have hSB : (Bᶜ.erase x).card = k-1 := by rw [card_erase_of_mem (mem_compl.mpr hxB), hSB']
    have heq : A ∩ B = A.erase x := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨hyA, hyB⟩ := mem_inter.mp hy
        exact mem_erase.mpr ⟨fun e => hxB (e ▸ hyB), hyA⟩
      · omega
    have hdis : Disjoint (A.erase x) (Bᶜ.erase x) :=
      Finset.disjoint_left.mpr fun y hy hy' =>
        mem_compl.mp (mem_of_mem_erase hy') (mem_inter.mp (heq.symm ▸ hy)).2
    have hne : A.erase x ≠ Bᶜ.erase x := by
      intro he
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (A.erase x).card from by omega)
      exact Finset.disjoint_left.mp hdis hy (he ▸ hy)
    simpa only [C, if_pos hxA, if_neg hxB] using
      sep hSA (notMem_erase _ _) hSA (notMem_erase _ _) (Or.inl rfl)
        hSB (notMem_erase _ _) (Or.inr hdis) hne
  intro A B hA hB hAB
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
  · exact both hA hB hxA hxB hAB
  · exact mixed hA hB hxA hxB hAB
  · exact (mixed hB hA hxB hxA (by simpa only [inter_comm] using hAB)).symm
  · have card_complement (D : Finset (Fin (2*k))) (hD : D.card = k) : Dᶜ.card = k := by
      rw [card_compl, Fintype.card_fin, hD]
      omega
    have hcomp : (Aᶜ ∩ Bᶜ).card + 1 = k := by
      rw [← compl_union, card_compl, Fintype.card_fin]
      have h := card_union_add_card_inter A B
      omega
    rw [← hopp A, ← hopp B]
    exact both (card_complement A hA) (card_complement B hB)
      (mem_compl.mpr hxA) (mem_compl.mpr hxB) hcomp

end OMA.Erdos835OddGraph

namespace OMA.Erdos835Design

open Finset SimpleGraph

/-- A Steiner system in which each set of size one less than a block is
contained in exactly one block. -/
def HasSteiner (n r : ℕ) : Prop :=
  ∃ F : Finset (Finset (Fin n)),
    (∀ B ∈ F, B.card = r) ∧
    ∀ T : Finset (Fin n), T.card = r - 1 → ∃! B, B ∈ F ∧ T ⊆ B

theorem hasSteiner_of_colorable {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n)
    (h : (johnson n r).Colorable (n-r+1)) : HasSteiner n r := by
  classical
  obtain ⟨c⟩ := h
  let a : Fin (n-r+1) := ⟨0, Nat.zero_lt_succ _⟩
  let F : Finset (Finset (Fin n)) :=
    univ.filter fun B => ∃ hB : B.card = r, c ⟨B, hB⟩ = a
  have hF (B : Finset (Fin n)) : B ∈ F ↔ ∃ hB : B.card = r, c ⟨B, hB⟩ = a := by
    simp [F]
  refine ⟨F, fun B hB => ((hF B).mp hB).choose, ?_⟩
  intro T hT
  obtain ⟨X, ⟨hTX, hXa⟩, huniq⟩ :=
    OMA.R_Erdos835_johnson_chromaticNumber_R2.extend_colors rfl hr hrn c T hT a
  refine ⟨X.val, ⟨(hF _).mpr ⟨X.property, hXa⟩, hTX⟩, ?_⟩
  rintro B ⟨hB, hTB⟩
  obtain ⟨hBr, hBa⟩ := (hF B).mp hB
  exact congrArg Subtype.val (huniq ⟨B, hBr⟩ ⟨hTB, hBa⟩)

end OMA.Erdos835Design

theorem erdos835_of_steiner_and_odd_cover
    (h15 : ¬ OMA.Erdos835Design.HasSteiner 15 5)
    (h17 : ¬ OMA.Erdos835Design.HasSteiner 17 5)
    (hcover : ∀ k ≥ 16, (k+1).Prime → ¬ OMA.Erdos835OddGraph.HasCover k) :
    ∀ k ≥ 3, k + 2 ≤ (johnson (2 * k) k).chromaticNumber := by
  apply OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1.erdos835_of_no_antipodal
  · exact fun h => h15 (OMA.Erdos835Design.hasSteiner_of_colorable (by decide) (by decide) h)
  · exact fun h => h17 (OMA.Erdos835Design.hasSteiner_of_colorable (by decide) (by decide) h)
  · intro k hk hp C hc ha
    exact hcover k hk hp (OMA.Erdos835OddGraph.cover_of_antipodal (by omega) C hc ha)


namespace OMA.Erdos835Enumeration

open Finset OMA.E835

/-- The bit codes of a Steiner system whose blocks have one point more than
the subsets it covers. -/
def System (n r : ℕ) (D : Set ℕ) : Prop :=
  (∀ b ∈ D, b ∈ smallSets n r) ∧
  ∀ t ∈ smallSets n (r-1), ∃! b, b ∈ D ∧ contained t b = true

end OMA.Erdos835Enumeration

namespace OMA.Erdos835Enumeration

open Finset OMA.E835

theorem rename_system {n r : ℕ} {p : PermWord} (hp : p.good n = true)
    {D : Set ℕ} (hD : System n r D) : System n r (renameFamily p.f D) := by
  constructor
  · rintro b ⟨a,ha,rfl⟩
    exact rename_smallSets hp (hD.1 a ha)
  · intro t ht
    have htBound := (mem_smallSets.mp ht).1
    have ht' : rename p.g t ∈ smallSets n (r-1) :=
      rename_smallSets (p := p.symm) (PermWord.good_symm hp) ht
    have hrename : rename p.f (rename p.g t) = t := rename_rightInv hp htBound
    obtain ⟨a,⟨ha,hta⟩,hu⟩ := hD.2 _ ht'
    have htb : contained t (rename p.f a) = true := by
      rw [← hrename, rename_contained hp (mem_smallSets.mp (hD.1 a ha)).1
        (mem_smallSets.mp ht').1]
      exact hta
    refine ⟨rename p.f a,⟨⟨a,ha,rfl⟩,htb⟩,?_⟩
    rintro b ⟨⟨c,hc,rfl⟩,htc⟩
    have hc' := (rename_contained hp (mem_smallSets.mp (hD.1 c hc)).1
      (mem_smallSets.mp ht').1).mp (hrename.symm ▸ htc)
    exact congrArg (rename p.f) (hu c ⟨hc,hc'⟩)

private theorem pointSet_add_top {n b : ℕ} (hb : b < 2^n) :
    pointSet (b + 2^n) = insert n (pointSet b) := by
  have hn : n ∉ pointSet b := fun hn => (Nat.lt_irrefl n) (points_bounded hb hn)
  have h := code_insert hn
  rw [blockCode_pointSet] at h
  rw [← h, pointSet_blockCode]

def topLink (n : ℕ) (D : Set ℕ) : Set ℕ :=
  {b | b < 2^n ∧ b + 2^n ∈ D}

/-- Delete the largest point from every block containing that point. -/
theorem topLink_system {n r : ℕ} (hr : 1 < r) {D : Set ℕ}
    (hD : System (n+1) r D) : System n (r-1) (topLink n D) := by
  constructor
  · rintro b ⟨hb,hBD⟩
    have hc := (mem_smallSets.mp (hD.1 _ hBD)).2
    rw [pointSet_add_top hb, card_insert_of_notMem
      (fun hn => (Nat.lt_irrefl n) (points_bounded hb hn))] at hc
    exact mem_smallSets.mpr ⟨hb,by omega⟩
  · intro t ht
    obtain ⟨htn, htc⟩ := mem_smallSets.mp ht
    have hn : n ∉ pointSet t := fun hn => (Nat.lt_irrefl n) (points_bounded htn hn)
    have htc' : t + 2^n ∈ smallSets (n+1) (r-1) := by
      apply mem_smallSets.mpr
      refine ⟨by rw [pow_succ]; omega, ?_⟩
      rw [pointSet_add_top htn, card_insert_of_notMem hn, htc]
      omega
    obtain ⟨B,⟨hBD,hTB⟩,hu⟩ := hD.2 _ htc'
    have hBt := contained_iff.mp hTB
    rw [pointSet_add_top htn] at hBt
    have hnB : n ∈ pointSet B := hBt (mem_insert_self _ _)
    let S := (pointSet B).erase n
    let b := blockCode S
    have hb : b < 2^n := by
      apply code_bounded
      intro x hx
      obtain ⟨hxn,hxB⟩ := mem_erase.mp hx
      have hbig := points_bounded (mem_smallSets.mp (hD.1 _ hBD)).1 hxB
      omega
    have hbB : b + 2^n = B := by
      have h := code_insert (notMem_erase n (pointSet B))
      rw [insert_erase hnB, blockCode_pointSet] at h
      exact h.symm
    have htS : pointSet t ⊆ S := by
      intro x hx
      exact mem_erase.mpr ⟨fun h => hn (h ▸ hx), hBt (mem_insert_of_mem hx)⟩
    refine ⟨b,⟨⟨hb,hbB ▸ hBD⟩,contained_iff.mpr ?_⟩,?_⟩
    · simpa only [b,pointSet_blockCode] using htS
    · rintro c ⟨⟨hc,hcD⟩,htc⟩
      have hcB : contained (t + 2^n) (c + 2^n) = true := by
        apply contained_iff.mpr
        rw [pointSet_add_top htn, pointSet_add_top hc]
        exact insert_subset_insert _ (contained_iff.mp htc)
      have he := hu _ ⟨hcD,hcB⟩
      omega

end OMA.Erdos835Enumeration

namespace OMA.Erdos835Enumeration

open Finset OMA.E835

/-- Two Steiner quadruple systems on fourteen points with the same link at
the last point and with no common block away from that point. -/
def HasPairedLinks : Prop :=
  ∃ L R : Set ℕ,
    System 14 4 L ∧ System 14 4 R ∧
      topLink 13 L = topLink 13 R ∧
      ∀ b < 2^13, b ∈ L → b ∈ R → False

private def swapLastTwo : PermWord :=
  ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,14,13],
   [0,1,2,3,4,5,6,7,8,9,10,11,12,14,13]⟩

private theorem swapLastTwo_good : swapLastTwo.good 15 = true := by decide +kernel

private theorem swap_fixes_low (b : ℕ) (hb : b < 2^13) :
    (pointSet b).image swapLastTwo.f = pointSet b := by
  have ha (x : ℕ) (hx : x ∈ pointSet b) : swapLastTwo.f x = x := by
    have hlt := points_bounded hb hx
    have ht : x < 13 := hlt
    interval_cases x <;> decide
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,hye⟩ := mem_image.mp hx
    rw [ha y hy] at hye
    exact hye ▸ hy
  · intro hx
    exact mem_image.mpr ⟨x,hx,ha x hx⟩

private theorem swap_one {b : ℕ} (hb : b < 2^13) :
    rename swapLastTwo.f (b + 2^14) = b + 2^13 := by
  have hb' : b < 2^14 := by norm_num at hb ⊢; omega
  apply Finset.equivBitIndices.injective
  change pointSet (rename swapLastTwo.f (b + 2^14)) = pointSet (b + 2^13)
  rw [rename_eq, pointSet_blockCode, pointSet_add_top hb', pointSet_add_top hb,
    image_insert, swap_fixes_low _ hb]
  rfl

private theorem swap_both {b : ℕ} (hb : b < 2^13) :
    rename swapLastTwo.f (b + 2^13 + 2^14) = b + 2^13 + 2^14 := by
  have hb' : b + 2^13 < 2^14 := by norm_num at hb ⊢; omega
  apply Finset.equivBitIndices.injective
  change pointSet (rename swapLastTwo.f (b + 2^13 + 2^14)) = pointSet (b + 2^13 + 2^14)
  rw [rename_eq, pointSet_blockCode, pointSet_add_top hb', pointSet_add_top hb,
    image_insert, image_insert, swap_fixes_low _ hb]
  exact insert_comm _ _ _

private theorem swap_mem_iff {D : Set ℕ} (hD : System 15 5 D) {a b : ℕ} (ha : a < 2^15)
    (hab : rename swapLastTwo.f a = b) :
    b ∈ renameFamily swapLastTwo.f D ↔ a ∈ D := by
  constructor
  · rintro ⟨c,hc,hcb⟩
    have hca := rename_injective swapLastTwo_good (mem_smallSets.mp (hD.1 c hc)).1
      ha (hcb.trans hab.symm)
    exact hca ▸ hc
  · exact fun h => ⟨a,h,hab⟩

set_option maxRecDepth 20000 in
theorem pairedLinks_of_system {D : Set ℕ} (hD : System 15 5 D) : HasPairedLinks := by
  let E := renameFamily swapLastTwo.f D
  have hE : System 15 5 E := rename_system swapLastTwo_good hD
  refine ⟨topLink 14 D, topLink 14 E, topLink_system (n := 14) (r := 5) (by decide) hD,
    topLink_system (n := 14) (r := 5) (by decide) hE, ?_, ?_⟩
  · ext b
    change (b < 2^13 ∧ (b + 2^13 < 2^14 ∧ b + 2^13 + 2^14 ∈ D)) ↔
      (b < 2^13 ∧ (b + 2^13 < 2^14 ∧ b + 2^13 + 2^14 ∈ E))
    by_cases hb : b < 2^13
    · have hb' : b + 2^13 + 2^14 < 2^15 := by norm_num at hb ⊢; omega
      rw [show b + 2^13 + 2^14 ∈ E ↔ b + 2^13 + 2^14 ∈ D from
        swap_mem_iff hD hb' (swap_both hb)]
    · exact ⟨fun h => (hb h.1).elim, fun h => (hb h.1).elim⟩
  · intro b hb hL hR
    have hb₁ : b + 2^13 < 2^15 := by norm_num at hb ⊢; omega
    have hb₂ : b + 2^14 < 2^15 := by norm_num at hb ⊢; omega
    have hb13 : b + 2^13 ∈ D := by
      have h := hR.2
      change b + 2^14 ∈ renameFamily swapLastTwo.f D at h
      have hab : rename swapLastTwo.f (b + 2^13) = b + 2^14 := by
        have g := rename_leftInv swapLastTwo_good hb₂
        change rename swapLastTwo.f (rename swapLastTwo.f (b + 2^14)) = b + 2^14 at g
        simpa only [swap_one hb] using g
      exact (swap_mem_iff hD hb₁ hab).mp h
    have hb14 : b + 2^14 ∈ D := hL.2
    have hbcode : b ∈ smallSets 15 4 := by
      have hc := (mem_smallSets.mp (hD.1 _ hb14)).2
      have hb14' : b < 2^14 := by norm_num at hb ⊢; omega
      rw [pointSet_add_top hb14', card_insert_of_notMem
        (fun hmem => Nat.lt_irrefl _ (points_bounded hb14' hmem))] at hc
      exact mem_smallSets.mpr ⟨by norm_num at hb ⊢; omega, by omega⟩
    have inc (n : ℕ) (hn : b < 2^n) : contained b (b+2^n) = true := by
      apply contained_iff.mpr
      rw [pointSet_add_top hn]
      exact subset_insert _ _
    obtain ⟨w,_,hw⟩ := hD.2 b hbcode
    have eq := (hw _ ⟨hb13,inc 13 hb⟩).trans
      (hw _ ⟨hb14,inc 14 (by norm_num at hb ⊢; omega)⟩).symm
    norm_num at eq

end OMA.Erdos835Enumeration

namespace OMA.Erdos835Enumeration

open Finset OMA.E835

theorem encoded_of_steiner {n r : ℕ} (h : OMA.Erdos835Design.HasSteiner n r) :
    ∃ D : Set ℕ, System n r D := by
  classical
  obtain ⟨F, hsize, hcover⟩ := h
  let D : Set ℕ := {b | ∃ B ∈ F, blockCode (B.map (toNatPoints n)) = b}
  refine ⟨D, ?_, ?_⟩
  · rintro b ⟨A,hA,rfl⟩
    exact code_mem (by rw [card_map, hsize A hA]) (fun i hi => by
      obtain ⟨x,_,rfl⟩ := mem_map.mp hi
      exact x.isLt)
  · intro t ht
    let T : Finset (Fin n) := univ.filter (fun i => i.val ∈ pointSet t)
    have hMap : T.map (toNatPoints n) = pointSet t := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hi).2
      · intro hx
        have hn := points_bounded (mem_smallSets.mp ht).1 hx
        exact mem_map.mpr ⟨⟨x,hn⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
    have hcard : T.card = r-1 := by
      rw [← card_map (f := toNatPoints n), hMap]
      exact (mem_smallSets.mp ht).2
    have hIncl (B : Finset (Fin n)) :
        contained t (blockCode (B.map (toNatPoints n))) = true ↔ T ⊆ B := by
      rw [contained_iff, pointSet_blockCode, ← hMap, map_subset_map]
    obtain ⟨A,⟨hAF,hTA⟩,huniq⟩ := hcover T hcard
    refine ⟨blockCode (A.map (toNatPoints n)),⟨⟨A,hAF,rfl⟩,(hIncl A).mpr hTA⟩,?_⟩
    rintro b ⟨⟨B,hBF,rfl⟩,hTB⟩
    rw [huniq B ⟨hBF,(hIncl B).mp hTB⟩]

theorem pairedLinks_of_steiner (h : OMA.Erdos835Design.HasSteiner 15 5) :
    HasPairedLinks := by
  obtain ⟨D,hD⟩ := encoded_of_steiner h
  exact pairedLinks_of_system hD

end OMA.Erdos835Enumeration


namespace OMA.Erdos835Enumeration

open Finset OMA.E835

def separated (r b c : ℕ) : Bool := (b &&& c).bitIndices.length < r-1

theorem separated_of_system {n r b c : ℕ} {D : Set ℕ} (h : System n r D)
    (hb : b ∈ D) (hc : c ∈ D) (hne : b ≠ c) : separated r b c = true := by
  have he : pointSet (b &&& c) = pointSet b ∩ pointSet c := by
    ext i
    simp [Nat.testBit_and]
  simp only [separated, decide_eq_true_eq, ← card_pointSet, he]
  by_contra! hbig
  obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq hbig
  have hBt := (mem_smallSets.mp (h.1 b hb)).1
  have ht : blockCode T ∈ smallSets n (r-1) :=
    code_mem hcard (fun i hi => points_bounded hBt (mem_inter.mp (hT hi)).1)
  have hTb : contained (blockCode T) b = true := contained_iff.mpr
    (by rw [pointSet_blockCode]; exact hT.trans inter_subset_left)
  have hTc : contained (blockCode T) c = true := contained_iff.mpr
    (by rw [pointSet_blockCode]; exact hT.trans inter_subset_right)
  obtain ⟨d,_,hd⟩ := h.2 _ ht
  exact hne ((hd b ⟨hb,hTb⟩).trans (hd c ⟨hc,hTc⟩).symm)

def extensions (n r t : ℕ) (chosen : List ℕ) : List ℕ :=
  ((List.range n).filterMap fun i =>
    if t.testBit i then none else some (t + 2^i)).filter
      (fun b => chosen.all (separated r b))

theorem mem_extensions {n r t b : ℕ} (hr : 0 < r) {chosen : List ℕ}
    (ht : t ∈ smallSets n (r-1)) (hb : b ∈ smallSets n r)
    (hsub : contained t b = true) (hsep : chosen.all (separated r b) = true) :
    b ∈ extensions n r t chosen := by
  have hs := contained_iff.mp hsub
  have hcard : ((pointSet b) \ pointSet t).card = 1 := by
    rw [card_sdiff_of_subset hs, (mem_smallSets.mp hb).2, (mem_smallSets.mp ht).2]
    omega
  obtain ⟨i,hi⟩ := card_eq_one.mp hcard
  have hib : i ∈ pointSet b := (mem_sdiff.mp (by rw [hi]; exact mem_singleton_self _)).1
  have hit : i ∉ pointSet t := (mem_sdiff.mp (by rw [hi]; exact mem_singleton_self _)).2
  have hset : insert i (pointSet t) = pointSet b := by
    apply Subset.antisymm (insert_subset hib hs)
    intro j hj
    by_cases h : j ∈ pointSet t
    · exact mem_insert_of_mem h
    · have he : j ∈ pointSet b \ pointSet t := mem_sdiff.mpr ⟨hj,h⟩
      rw [hi,mem_singleton] at he
      subst j
      exact mem_insert_self _ _
  have he : t + 2^i = b := by
    rw [← blockCode_pointSet t,← code_insert hit,hset,blockCode_pointSet]
  apply List.mem_filter.mpr
  refine ⟨List.mem_filterMap.mpr ⟨i,List.mem_range.mpr (points_bounded (mem_smallSets.mp hb).1 hib),?_⟩,hsep⟩
  have hitb : t.testBit i = false := Bool.eq_false_of_not_eq_true (fun H => hit (mem_pointSet.mpr H))
  simp [hitb,he]

/-- Increasing codes of subsets, constructed without testing the whole cube. -/
def maskList : ℕ → ℕ → List ℕ
  | _, 0 => [0]
  | 0, _+1 => []
  | n+1, r+1 => maskList n (r+1) ++ (maskList n r).map (fun b => b + 2^n)

theorem mem_maskList {n r b : ℕ} : b ∈ maskList n r ↔ b ∈ smallSets n r := by
  induction n generalizing r b with
  | zero =>
    cases r with
    | zero =>
      rw [maskList, List.mem_singleton, mem_smallSets]
      constructor
      · rintro rfl
        decide
      · intro h
        have hlt : b < 1 := by simpa only [pow_zero] using h.1
        omega
    | succ r =>
      rw [maskList, mem_smallSets]
      simp only [List.not_mem_nil, pow_zero, false_iff]
      rintro ⟨hb, hc⟩
      have hz : b = 0 := by omega
      subst b
      have he : (pointSet 0).card = 0 := by decide
      omega
  | succ n ih =>
    cases r with
    | zero =>
      rw [maskList, List.mem_singleton, mem_smallSets]
      constructor
      · intro h
        subst b
        exact ⟨by positivity, by simp [pointSet]⟩
      · intro h
        have he := card_eq_zero.mp h.2
        have hz := congrArg blockCode he
        rw [blockCode_pointSet] at hz
        exact hz.trans (by decide)
    | succ r =>
      have hc {a : ℕ} (ha : a < 2^n) :
          (pointSet (a + 2^n)).card = (pointSet a).card + 1 := by
        have hn : n ∉ pointSet a := by
          intro hn
          exact (not_lt_of_ge (Nat.ge_two_pow_of_testBit (mem_pointSet.mp hn))) ha
        have e : pointSet (a + 2^n) = insert n (pointSet a) := by
          have hd : blockCode (insert n (pointSet a)) = a + 2^n := by
            rw [code_insert hn, blockCode_pointSet]
          rw [← hd, pointSet_blockCode]
        rw [e, card_insert_of_notMem hn]
      rw [maskList, List.mem_append, List.mem_map, mem_smallSets, ih, mem_smallSets]
      constructor
      · rintro (⟨hb, hbc⟩ | ⟨a, ha, rfl⟩)
        · exact ⟨by rw [pow_succ]; omega, hbc⟩
        · obtain ⟨ha, hac⟩ := mem_smallSets.mp (ih.mp ha)
          exact ⟨by rw [pow_succ]; omega, by rw [hc ha, hac]⟩
      · rintro ⟨hb,hbc⟩
        by_cases hlt : b < 2^n
        · exact Or.inl ⟨hlt,hbc⟩
        · let a := b - 2^n
          have ha : a < 2^n := by rw [pow_succ] at hb; dsimp [a]; omega
          have hab : a + 2^n = b := by dsimp [a]; omega
          refine Or.inr ⟨a, ih.mpr (mem_smallSets.mpr ⟨ha, ?_⟩), hab⟩
          rw [← hab, hc ha] at hbc
          omega

abbrev Column := ℕ × List ℕ

def best : List Column → Option Column
  | [] => none
  | t :: ts =>
    if t.2.isEmpty then some t
    else match best ts with
      | none => some t
      | some u => if t.2.length ≤ u.2.length then some t else some u

theorem best_mem {todo : List Column} {t : Column}
    (h : best todo = some t) : t ∈ todo := by
  induction todo with
  | nil => simp [best] at h
  | cons a as ih =>
    rw [best] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact List.mem_cons_self
    · split at h
      · obtain rfl := Option.some.inj h
        exact List.mem_cons_self
      · split at h
        · obtain rfl := Option.some.inj h
          exact List.mem_cons_self
        · obtain rfl := Option.some.inj h
          exact List.mem_cons_of_mem _ (ih ‹best _ = some _›)

theorem best_none {todo : List Column} (h : best todo = none) : todo = [] := by
  cases todo with
  | nil => rfl
  | cons a as =>
    rw [best] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h <;> simp at h

def dropCovered (r b : ℕ) (todo : List Column) : List Column :=
  (todo.filter fun u => !contained u.1 b).map
    fun u => (u.1, u.2.filter (separated r b))

/-- Enumerate completions by branching on a column with the fewest
available rows and then updating the surviving columns. -/
def enumerate (r : ℕ) : ℕ → List Column → List ℕ → List (List ℕ)
  | 0, _, _ => []
  | fuel+1, todo, chosen =>
    match best todo with
    | none => [chosen]
    | some t => t.2.flatMap fun b =>
      enumerate r fuel (dropCovered r b todo) (b :: chosen)

theorem enumerate_contains {n r : ℕ} {D : Set ℕ} (hD : System n r D)
    {fuel : ℕ} {todo : List Column} {chosen : List ℕ}
    (hlen : todo.length < fuel)
    (hsub : ∀ t ∈ todo, t.1 ∈ smallSets n (r-1))
    (hoptions : ∀ t ∈ todo, ∀ b ∈ D, contained t.1 b = true → b ∈ t.2)
    (hchosen : ∀ b ∈ chosen, b ∈ D) :
    ∃ L ∈ enumerate r fuel todo chosen,
      (∀ b ∈ L, b ∈ D) ∧
      (∀ t ∈ todo, ∃ b ∈ L, contained t.1 b = true) ∧
      (∀ b ∈ chosen, b ∈ L) := by
  induction fuel generalizing todo chosen with
  | zero => omega
  | succ fuel ih =>
    rw [enumerate]
    split
    next hnone =>
      obtain rfl := best_none hnone
      exact ⟨chosen, by simp, hchosen, by simp, fun _ hb => hb⟩
    next t ht =>
      have htm := best_mem ht
      obtain ⟨b, ⟨hb, htb⟩, _⟩ := hD.2 _ (hsub _ htm)
      have hbext := hoptions t htm b hb htb
      let remaining := dropCovered r b todo
      have hm (u : Column) (hu : u ∈ remaining) :
          ∃ v ∈ todo, contained v.1 b = false ∧
            u = (v.1, v.2.filter (separated r b)) := by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
        have h := List.mem_filter.mp hv
        exact ⟨v, h.1, by simpa using h.2, rfl⟩
      have hlen' : remaining.length < fuel := by
        have hlt : remaining.length < todo.length := by
          change (dropCovered r b todo).length < todo.length
          rw [dropCovered, List.length_map]
          apply List.length_filter_lt_length_iff_exists.mpr
          exact ⟨t, htm, by simpa [htb]⟩
        omega
      have hsub' (u) (hu : u ∈ remaining) : u.1 ∈ smallSets n (r-1) := by
        obtain ⟨v, hv, _, rfl⟩ := hm u hu
        exact hsub v hv
      have hop (u) (hu : u ∈ remaining) (c) (hc : c ∈ D)
          (huc : contained u.1 c = true) : c ∈ u.2 := by
        obtain ⟨v, hv, hno, rfl⟩ := hm u hu
        apply List.mem_filter.mpr
        refine ⟨hoptions _ hv _ hc huc, separated_of_system hD hb hc ?_⟩
        intro e
        rw [e, huc] at hno
        contradiction
      obtain ⟨L, hL,hLD,htot,hall⟩ := ih hlen' hsub' hop
        (fun c hc => (List.mem_cons.mp hc).elim (fun he => he.symm ▸ hb) (hchosen c))
      refine ⟨L, List.mem_flatMap.mpr ⟨b,hbext,hL⟩, hLD, ?_, ?_⟩
      · intro u hu
        by_cases hcu : contained u.1 b = true
        · exact ⟨b, hall b List.mem_cons_self, hcu⟩
        · have hu' : (u.1, u.2.filter (separated r b)) ∈ remaining :=
            List.mem_map.mpr ⟨u, List.mem_filter.mpr
              ⟨hu, by rw [Bool.eq_false_of_not_eq_true hcu]; rfl⟩, rfl⟩
          exact htot (u.1, u.2.filter (separated r b)) hu'
      · exact fun c hc => hall c (List.mem_cons_of_mem _ hc)

def unchecked (n r : ℕ) (chosen : List ℕ) : List ℕ :=
  (maskList n (r-1)).filter fun u => !(chosen.any (contained u))

def asWord (p : List ℕ) : PermWord :=
  ⟨p, (List.range 13).map fun i => p.idxOf i⟩

def Pins (D : Set ℕ) (blocks : List ℕ) : Prop := ∀ b ∈ blocks, b ∈ D

theorem exists_right_of_mem_zip {α β : Type*} {ls : List α} {ws : List β}
    (hlen : ls.length = ws.length) {a : α} (ha : a ∈ ls) :
    ∃ b : β, (a,b) ∈ ls.zip ws := by
  obtain ⟨j,hj,hja⟩ := List.mem_iff_getElem.mp ha
  have hjw : j < ws.length := hlen ▸ hj
  have hjzip : j < (ls.zip ws).length := by simp [List.length_zip,hj,hjw]
  have hzip := List.getElem_mem (l := ls.zip ws) hjzip
  exact ⟨ws[j]'hjw, by simpa only [List.getElem_zip,hja] using hzip⟩

def seed5 : List ℕ := [7, 25, 97, 385, 1537, 6145, 50, 194, 770, 3074, 4106]

def seed32 : List ℕ := [7, 25, 97, 385, 1537, 6145, 50, 194, 266, 3074, 4610]

end OMA.Erdos835Enumeration

namespace OMA.Erdos835Enumeration

open Finset

/-- Label a fixed-point-free involution by consecutive pairs. -/
theorem matching_labels {α : Type*} [Fintype α] [LinearOrder α] {m : ℕ}
    (τ : α → α) (hτ : Function.Involutive τ) (hne : ∀ a, τ a ≠ a)
    (hcard : Fintype.card α = 2*m) :
    ∃ e : Fin (2*m) ≃ α, ∀ j : Fin m,
      τ (e ⟨2*j.val, by have := j.isLt; omega⟩) =
        e ⟨2*j.val+1, by have := j.isLt; omega⟩ := by
  let L := univ.filter fun a : α => a < τ a
  let R := univ.filter fun a : α => τ a < a
  have hLR : L.card ≤ R.card := by
    refine card_le_card_of_injOn τ ?_ hτ.injective.injOn
    intro a ha
    have h := (mem_filter.mp (show a ∈ L from ha)).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [hτ]; exact h⟩
  have hRL : R.card ≤ L.card := by
    refine card_le_card_of_injOn τ ?_ hτ.injective.injOn
    intro a ha
    have h := (mem_filter.mp (show a ∈ R from ha)).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [hτ]; exact h⟩
  have hother : univ.filter (fun a : α => ¬ a < τ a) = R := by
    ext a
    simp only [R, mem_filter, mem_univ, true_and, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (hne a), le_of_lt⟩
  have hsum := (univ : Finset α).card_filter_add_card_filter_not (fun a => a < τ a)
  change L.card + (univ.filter fun a : α => ¬ a < τ a).card = (univ : Finset α).card at hsum
  rw [hother, card_univ, hcard] at hsum
  have hL : L.card = m := by omega
  let E : Fin m ≃ L := Fintype.equivOfCardEq (by simp [hL])
  let key (i : Fin (2*m)) : Fin m := ⟨i.val / 2, by have := i.isLt; omega⟩
  let repr (i : Fin (2*m)) : α := (E (key i)).val
  have hrepr (i : Fin (2*m)) : repr i < τ (repr i) := (mem_filter.mp (E (key i)).property).2
  have key_eq {i j : Fin (2*m)} (hr : repr i = repr j) : i.val / 2 = j.val / 2 :=
    congrArg Fin.val (E.injective (Subtype.ext hr))
  let f (i : Fin (2*m)) : α :=
    if i.val % 2 = 0 then repr i else τ (repr i)
  have hfi : Function.Injective f := by
    intro i j h
    apply Fin.ext
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · have eq := key_eq (by simpa only [f, if_pos hi, if_pos hj] using h)
      omega
    · have eq : repr i = τ (repr j) := by simpa only [f, if_pos hi, if_neg hj] using h
      have ht := hrepr i
      rw [eq, hτ] at ht
      exact (lt_asymm ht (hrepr j)).elim
    · have eq : τ (repr i) = repr j := by simpa only [f, if_neg hi, if_pos hj] using h
      have ht := hrepr j
      rw [← eq, hτ] at ht
      exact (lt_asymm ht (hrepr i)).elim
    · have eq := key_eq (hτ.injective (by simpa only [f, if_neg hi, if_neg hj] using h))
      omega
  have hfb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi, by simp [hcard]⟩
  refine ⟨Equiv.ofBijective f hfb, fun j => ?_⟩
  let a : Fin (2*m) := ⟨2*j.val, by have := j.isLt; omega⟩
  let b : Fin (2*m) := ⟨2*j.val+1, by have := j.isLt; omega⟩
  have ha : a.val % 2 = 0 := by dsimp [a]; omega
  have hb : b.val % 2 ≠ 0 := by dsimp [b]; omega
  have hab : key a = key b := by apply Fin.ext; dsimp [key, a, b]; omega
  change τ (f a) = f b
  simp only [f, if_pos ha, if_neg hb, repr, hab]

end OMA.Erdos835Enumeration

namespace OMA.Erdos835Enumeration

open Finset OMA.E835

abbrev NonzeroPoint := {i : Fin 13 // i ≠ 0}

private theorem value_nonzero (i : NonzeroPoint) : i.val.val ≠ 0 :=
  fun h => i.property (Fin.ext h)

private theorem pair_cover {D : Set ℕ} (hD : System 13 3 D) (a : NonzeroPoint) :
    ∃! b : NonzeroPoint, b ≠ a ∧
      blockCode ({0, a.val.val, b.val.val} : Finset ℕ) ∈ D := by
  let T : Finset ℕ := {0, a.val.val}
  have htCard : T.card = 2 := by
    rw [show T = insert a.val.val {0} by ext i; simp [T, or_comm]]
    rw [card_insert_of_notMem (by simpa using value_nonzero a), card_singleton]
  have ht : blockCode T ∈ smallSets 13 2 := by
    apply code_mem htCard
    intro i hi
    simp only [T, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · decide
    · exact a.val.isLt
  obtain ⟨B, ⟨hBD, hTB⟩, huniq⟩ := hD.2 _ ht
  have hTB : T ⊆ pointSet B := by
    have h := contained_iff.mp hTB
    rwa [pointSet_blockCode] at h
  have hc : (pointSet B).card = 3 := (mem_smallSets.mp (hD.1 _ hBD)).2
  have hd : ((pointSet B) \ T).card = 1 := by
    rw [card_sdiff_of_subset hTB,hc,htCard]
  obtain ⟨z,hz⟩ := card_eq_one.mp hd
  have hzB : z ∈ (pointSet B) \ T := by rw [hz]; exact mem_singleton_self _
  obtain ⟨hzB,hzT⟩ := mem_sdiff.mp hzB
  have hza : z ≠ a.val.val := fun e => hzT (by simp [T,e])
  have hz0 : z ≠ 0 := fun e => hzT (by simp [T,e])
  let b : NonzeroPoint :=
    ⟨⟨z,points_bounded (mem_smallSets.mp (hD.1 _ hBD)).1 hzB⟩,
      fun e => hz0 (congrArg Fin.val e)⟩
  have hzEq : insert z T = pointSet B := by
    rw [insert_eq, ← hz, sdiff_union_of_subset hTB]
  have hB : blockCode ({0, a.val.val, b.val.val} : Finset ℕ) = B := by
    change blockCode ({0,a.val.val,z} : Finset ℕ) = B
    have hset : ({0,a.val.val,z} : Finset ℕ) = insert z T := by
      ext i
      simp [T, or_comm, or_assoc]
    rw [hset, hzEq, blockCode_pointSet]
  refine ⟨b, ⟨fun e => hza (congrArg (fun u : NonzeroPoint => u.val.val) e),
    hB ▸ hBD⟩, ?_⟩
  rintro c ⟨hcne, hCD⟩
  have hTC : contained (blockCode T)
      (blockCode ({0,a.val.val,c.val.val} : Finset ℕ)) = true := by
    apply contained_iff.mpr
    rw [pointSet_blockCode, pointSet_blockCode]
    intro i hi
    simp only [T, mem_insert, mem_singleton] at hi ⊢
    exact hi.elim Or.inl (fun h => Or.inr (Or.inl h))
  have hcode := huniq _ ⟨hCD,hTC⟩
  have hcB : ({0, a.val.val, c.val.val} : Finset ℕ) = pointSet B := by
    rw [← hcode, pointSet_blockCode]
  have hm : c.val.val ∈ (pointSet B) \ T := by
    rw [← hcB]
    apply mem_sdiff.mpr
    refine ⟨by simp, ?_⟩
    simp only [T,mem_insert,mem_singleton,not_or]
    refine ⟨value_nonzero c, ?_⟩
    intro e
    have ce : c = a := Subtype.ext (Fin.ext e)
    exact hcne ce
  rw [hz, mem_singleton] at hm
  exact Subtype.ext (Fin.ext hm)

private theorem pair_swap {D : Set ℕ} (a b : NonzeroPoint)
    (h : blockCode ({0,a.val.val,b.val.val} : Finset ℕ) ∈ D) :
    blockCode ({0,b.val.val,a.val.val} : Finset ℕ) ∈ D := by
  convert h using 2
  ext x
  simp [or_comm,or_assoc]

theorem system_matching_labels {D : Set ℕ} (hD : System 13 3 D) :
    ∃ e : Fin 12 ≃ NonzeroPoint, ∀ j : Fin 6,
      blockCode ({0,
        (e ⟨2*j.val, by have := j.isLt; omega⟩).val.val,
        (e ⟨2*j.val+1, by have := j.isLt; omega⟩).val.val} :
          Finset ℕ) ∈ D := by
  classical
  let τ (a : NonzeroPoint) := (pair_cover hD a).exists.choose
  have hτ (a) : τ a ≠ a ∧ blockCode ({0,a.val.val,(τ a).val.val} : Finset ℕ) ∈ D :=
    (pair_cover hD a).exists.choose_spec
  have invol : Function.Involutive τ := by
    intro a
    exact (pair_cover hD (τ a)).unique (hτ (τ a)) ⟨(hτ a).1.symm, pair_swap _ _ (hτ a).2⟩
  have hcard : Fintype.card NonzeroPoint = 2*6 := by decide +kernel
  obtain ⟨e,he⟩ := matching_labels τ invol (fun a => (hτ a).1) hcard
  refine ⟨e,fun j => ?_⟩
  rw [← he j]
  exact (hτ _).2

end OMA.Erdos835Enumeration

namespace OMA.Erdos835Enumeration

open Finset OMA.E835

def ofFinEquiv {n : ℕ} (e : Equiv.Perm (Fin n)) : PermWord :=
  ⟨List.ofFn (fun i => (e i).val), List.ofFn (fun i => (e.symm i).val)⟩

theorem ofFinEquiv_f {n : ℕ} (e : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    (ofFinEquiv e).f i = (e ⟨i,hi⟩).val := by
  unfold ofFinEquiv PermWord.f
  rw [List.getElem?_ofFn, dif_pos hi]
  rfl

theorem ofFinEquiv_g {n : ℕ} (e : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    (ofFinEquiv e).g i = (e.symm ⟨i,hi⟩).val := ofFinEquiv_f e.symm hi

theorem ofFinEquiv_good {n : ℕ} (e : Equiv.Perm (Fin n)) :
    (ofFinEquiv e).good n = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hin := List.mem_range.mp hi
  apply decide_eq_true
  simp only [ofFinEquiv_f e hin, ofFinEquiv_g e hin]
  refine ⟨Fin.isLt _, Fin.isLt _, ?_, ?_⟩
  · rw [ofFinEquiv_f e (Fin.isLt _)]
    exact congrArg Fin.val (e.apply_symm_apply ⟨i,hin⟩)
  · rw [ofFinEquiv_g e (Fin.isLt _)]
    exact congrArg Fin.val (e.symm_apply_apply ⟨i,hin⟩)

private theorem extend_nonzero (e : Fin 12 ≃ NonzeroPoint) :
    ∃ p : Equiv.Perm (Fin 13), p 0 = 0 ∧ ∀ i : Fin 12, p i.succ = (e i).val := by
  let f : Fin 13 → Fin 13 := Fin.cases 0 (fun i => (e i).val)
  have hf : Function.Injective f := by
    intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => intro _; rfl
      | succ j =>
        intro h
        exact ((e j).property h.symm).elim
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        intro h
        exact ((e i).property h).elim
      | succ j =>
        intro h
        exact congrArg Fin.succ (e.injective (Subtype.ext h))
  exact ⟨Equiv.ofBijective f hf.bijective_of_finite, rfl, fun _ => rfl⟩

def firstSeeds : List ℕ := [7,25,97,385,1537,6145]

private theorem firstSeeds_points : ∀ j : Fin 6,
    pointSet (1+2^(2*j.val+1)+2^(2*j.val+2)) =
      ({0, 2*j.val+1, 2*j.val+2} : Finset ℕ) := by
  decide +kernel

theorem normalize_first {D : Set ℕ} (hD : System 13 3 D) :
    ∃ p : PermWord, p.good 13 = true ∧
      ∀ b ∈ firstSeeds, b ∈ renameFamily p.g D := by
  obtain ⟨e,he⟩ := system_matching_labels hD
  obtain ⟨f,hf0,hf⟩ := extend_nonzero e
  let p := ofFinEquiv f
  have hp : p.good 13 = true := ofFinEquiv_good f
  refine ⟨p,hp,?_⟩
  intro b hb
  have eval : firstSeeds = List.ofFn (fun j : Fin 6 =>
      1+2^(2*j.val+1)+2^(2*j.val+2)) := by decide +kernel
  rw [eval] at hb
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
  let a : Fin 12 := ⟨2*j.val, by have := j.isLt; omega⟩
  let c : Fin 12 := ⟨2*j.val+1, by have := j.isLt; omega⟩
  let b := 1+2^(2*j.val+1)+2^(2*j.val+2)
  have hbnd : b < 2^13 := by
    fin_cases j <;> decide +kernel
  have hbpts : pointSet b = ({0, a.succ.val, c.succ.val} : Finset ℕ) :=
    firstSeeds_points j
  have hf0' : p.f 0 = 0 := by
    rw [ofFinEquiv_f f (by decide : 0 < 13)]
    exact congrArg Fin.val hf0
  have hfa : p.f a.succ.val = (e a).val.val := by
    rw [ofFinEquiv_f f a.succ.isLt]
    exact congrArg Fin.val (hf a)
  have hfc : p.f c.succ.val = (e c).val.val := by
    rw [ofFinEquiv_f f c.succ.isLt]
    exact congrArg Fin.val (hf c)
  have hmem : rename p.f b ∈ D := by
    rw [rename_eq, hbpts, image_insert, image_insert, image_singleton, hf0', hfa, hfc]
    exact he j
  exact ⟨rename p.f b, hmem, rename_leftInv hp hbnd⟩

end OMA.Erdos835Enumeration
namespace OMA.Erdos835Enumeration

def relativeWords : List (ℕ × List ℕ) := [
  (0, [0, 1, 2, 3, 4, 7, 8, 11, 12, 10, 9, 6, 5]),
  (0, [0, 1, 2, 3, 4, 7, 8, 12, 11, 10, 9, 6, 5]),
  (0, [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 11, 6, 5]),
  (0, [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 6, 5]),
  (1, [0, 1, 2, 3, 4, 7, 8, 6, 5, 9, 10, 12, 11]),
  (0, [0, 1, 2, 3, 4, 7, 8, 12, 11, 9, 10, 6, 5]),
  (0, [0, 1, 2, 3, 4, 7, 8, 10, 9, 11, 12, 6, 5]),
  (1, [0, 1, 2, 3, 4, 7, 8, 6, 5, 9, 10, 11, 12]),
  (0, [0, 1, 2, 3, 4, 7, 8, 11, 12, 9, 10, 6, 5]),
  (0, [0, 1, 2, 3, 4, 7, 8, 10, 9, 12, 11, 6, 5]),
  (0, [0, 1, 2, 3, 4, 9, 10, 12, 11, 8, 7, 6, 5]),
  (0, [0, 1, 2, 3, 4, 9, 10, 11, 12, 8, 7, 6, 5]),
  (0, [0, 1, 2, 3, 4, 11, 12, 10, 9, 8, 7, 6, 5]),
  (0, [0, 1, 2, 3, 4, 12, 11, 10, 9, 8, 7, 6, 5]),
  (1, [0, 1, 2, 3, 4, 8, 7, 6, 5, 9, 10, 12, 11]),
  (0, [0, 1, 2, 3, 4, 10, 9, 11, 12, 8, 7, 6, 5]),
  (0, [0, 1, 2, 3, 4, 12, 11, 9, 10, 8, 7, 6, 5]),
  (1, [0, 1, 2, 3, 4, 8, 7, 6, 5, 9, 10, 11, 12]),
  (0, [0, 1, 2, 3, 4, 10, 9, 12, 11, 8, 7, 6, 5]),
  (0, [0, 1, 2, 3, 4, 11, 12, 9, 10, 8, 7, 6, 5]),
  (0, [0, 1, 2, 3, 4, 11, 12, 10, 9, 7, 8, 6, 5]),
  (0, [0, 1, 2, 3, 4, 11, 12, 8, 7, 9, 10, 6, 5]),
  (1, [0, 1, 2, 3, 4, 11, 12, 6, 5, 7, 8, 10, 9]),
  (0, [0, 1, 2, 3, 4, 8, 7, 9, 10, 12, 11, 6, 5]),
  (0, [0, 1, 2, 3, 4, 10, 9, 7, 8, 12, 11, 6, 5]),
  (1, [0, 1, 2, 3, 4, 12, 11, 6, 5, 7, 8, 10, 9]),
  (1, [0, 1, 2, 7, 8, 11, 12, 10, 9, 3, 4, 6, 5]),
  (0, [0, 1, 2, 3, 4, 10, 9, 7, 8, 11, 12, 6, 5]),
  (0, [0, 1, 2, 3, 4, 12, 11, 8, 7, 9, 10, 6, 5]),
  (1, [0, 1, 2, 7, 8, 12, 11, 10, 9, 3, 4, 6, 5]),
  (0, [0, 1, 2, 3, 4, 8, 7, 9, 10, 11, 12, 6, 5]),
  (0, [0, 1, 2, 3, 4, 12, 11, 10, 9, 7, 8, 6, 5]),
  (0, [0, 1, 2, 3, 4, 11, 12, 9, 10, 7, 8, 6, 5]),
  (0, [0, 1, 2, 3, 4, 11, 12, 8, 7, 10, 9, 6, 5]),
  (1, [0, 1, 2, 3, 4, 11, 12, 6, 5, 7, 8, 9, 10]),
  (0, [0, 1, 2, 3, 4, 8, 7, 10, 9, 12, 11, 6, 5]),
  (0, [0, 1, 2, 3, 4, 9, 10, 7, 8, 12, 11, 6, 5]),
  (1, [0, 1, 2, 3, 4, 12, 11, 6, 5, 7, 8, 9, 10]),
  (1, [0, 1, 2, 7, 8, 11, 12, 9, 10, 3, 4, 6, 5]),
  (0, [0, 1, 2, 3, 4, 9, 10, 7, 8, 11, 12, 6, 5]),
  (0, [0, 1, 2, 3, 4, 12, 11, 8, 7, 10, 9, 6, 5]),
  (1, [0, 1, 2, 7, 8, 12, 11, 9, 10, 3, 4, 6, 5]),
  (0, [0, 1, 2, 3, 4, 8, 7, 10, 9, 11, 12, 6, 5]),
  (0, [0, 1, 2, 3, 4, 12, 11, 9, 10, 7, 8, 6, 5]),
  (0, [0, 1, 2, 3, 4, 9, 10, 12, 11, 7, 8, 6, 5]),
  (1, [0, 1, 2, 3, 4, 9, 10, 6, 5, 7, 8, 12, 11]),
  (0, [0, 1, 2, 3, 4, 9, 10, 8, 7, 11, 12, 6, 5]),
  (0, [0, 1, 2, 3, 4, 8, 7, 11, 12, 10, 9, 6, 5]),
  (1, [0, 1, 2, 3, 4, 10, 9, 6, 5, 7, 8, 12, 11]),
  (0, [0, 1, 2, 3, 4, 12, 11, 7, 8, 10, 9, 6, 5]),
  (1, [0, 1, 2, 7, 8, 9, 10, 12, 11, 3, 4, 6, 5]),
  (0, [0, 1, 2, 3, 4, 10, 9, 8, 7, 11, 12, 6, 5]),
  (0, [0, 1, 2, 3, 4, 12, 11, 7, 8, 9, 10, 6, 5]),
  (1, [0, 1, 2, 7, 8, 10, 9, 12, 11, 3, 4, 6, 5]),
  (0, [0, 1, 2, 3, 4, 8, 7, 11, 12, 9, 10, 6, 5]),
  (0, [0, 1, 2, 3, 4, 10, 9, 12, 11, 7, 8, 6, 5]),
  (0, [0, 1, 2, 3, 4, 9, 10, 11, 12, 7, 8, 6, 5]),
  (1, [0, 1, 2, 3, 4, 9, 10, 6, 5, 7, 8, 11, 12]),
  (0, [0, 1, 2, 3, 4, 9, 10, 8, 7, 12, 11, 6, 5]),
  (0, [0, 1, 2, 3, 4, 8, 7, 12, 11, 10, 9, 6, 5]),
  (1, [0, 1, 2, 3, 4, 10, 9, 6, 5, 7, 8, 11, 12]),
  (0, [0, 1, 2, 3, 4, 11, 12, 7, 8, 10, 9, 6, 5]),
  (1, [0, 1, 2, 7, 8, 9, 10, 11, 12, 3, 4, 6, 5]),
  (0, [0, 1, 2, 3, 4, 10, 9, 8, 7, 12, 11, 6, 5]),
  (0, [0, 1, 2, 3, 4, 11, 12, 7, 8, 9, 10, 6, 5]),
  (1, [0, 1, 2, 7, 8, 10, 9, 11, 12, 3, 4, 6, 5]),
  (0, [0, 1, 2, 3, 4, 8, 7, 12, 11, 9, 10, 6, 5]),
  (0, [0, 1, 2, 3, 4, 10, 9, 11, 12, 7, 8, 6, 5]),
  (0, [0, 1, 2, 3, 4, 7, 8, 11, 12, 10, 9, 5, 6]),
  (0, [0, 1, 2, 3, 4, 7, 8, 12, 11, 10, 9, 5, 6]),
  (0, [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 11, 5, 6]),
  (0, [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 5, 6]),
  (1, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 12, 11]),
  (0, [0, 1, 2, 3, 4, 7, 8, 12, 11, 9, 10, 5, 6]),
  (0, [0, 1, 2, 3, 4, 7, 8, 10, 9, 11, 12, 5, 6]),
  (1, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11, 12]),
  (0, [0, 1, 2, 3, 4, 7, 8, 11, 12, 9, 10, 5, 6]),
  (0, [0, 1, 2, 3, 4, 7, 8, 10, 9, 12, 11, 5, 6]),
  (0, [0, 1, 2, 3, 4, 9, 10, 12, 11, 8, 7, 5, 6]),
  (0, [0, 1, 2, 3, 4, 9, 10, 11, 12, 8, 7, 5, 6]),
  (0, [0, 1, 2, 3, 4, 11, 12, 10, 9, 8, 7, 5, 6]),
  (0, [0, 1, 2, 3, 4, 12, 11, 10, 9, 8, 7, 5, 6]),
  (1, [0, 1, 2, 3, 4, 8, 7, 5, 6, 9, 10, 12, 11]),
  (0, [0, 1, 2, 3, 4, 10, 9, 11, 12, 8, 7, 5, 6]),
  (0, [0, 1, 2, 3, 4, 12, 11, 9, 10, 8, 7, 5, 6]),
  (1, [0, 1, 2, 3, 4, 8, 7, 5, 6, 9, 10, 11, 12]),
  (0, [0, 1, 2, 3, 4, 10, 9, 12, 11, 8, 7, 5, 6]),
  (0, [0, 1, 2, 3, 4, 11, 12, 9, 10, 8, 7, 5, 6]),
  (0, [0, 1, 2, 3, 4, 11, 12, 10, 9, 7, 8, 5, 6]),
  (0, [0, 1, 2, 3, 4, 11, 12, 8, 7, 9, 10, 5, 6]),
  (1, [0, 1, 2, 3, 4, 11, 12, 5, 6, 7, 8, 10, 9]),
  (0, [0, 1, 2, 3, 4, 8, 7, 9, 10, 12, 11, 5, 6]),
  (0, [0, 1, 2, 3, 4, 10, 9, 7, 8, 12, 11, 5, 6]),
  (1, [0, 1, 2, 3, 4, 12, 11, 5, 6, 7, 8, 10, 9]),
  (1, [0, 1, 2, 7, 8, 11, 12, 10, 9, 3, 4, 5, 6]),
  (0, [0, 1, 2, 3, 4, 10, 9, 7, 8, 11, 12, 5, 6]),
  (0, [0, 1, 2, 3, 4, 12, 11, 8, 7, 9, 10, 5, 6]),
  (1, [0, 1, 2, 7, 8, 12, 11, 10, 9, 3, 4, 5, 6]),
  (0, [0, 1, 2, 3, 4, 8, 7, 9, 10, 11, 12, 5, 6]),
  (0, [0, 1, 2, 3, 4, 12, 11, 10, 9, 7, 8, 5, 6]),
  (0, [0, 1, 2, 3, 4, 11, 12, 9, 10, 7, 8, 5, 6]),
  (0, [0, 1, 2, 3, 4, 11, 12, 8, 7, 10, 9, 5, 6]),
  (1, [0, 1, 2, 3, 4, 11, 12, 5, 6, 7, 8, 9, 10]),
  (0, [0, 1, 2, 3, 4, 8, 7, 10, 9, 12, 11, 5, 6]),
  (0, [0, 1, 2, 3, 4, 9, 10, 7, 8, 12, 11, 5, 6]),
  (1, [0, 1, 2, 3, 4, 12, 11, 5, 6, 7, 8, 9, 10]),
  (1, [0, 1, 2, 7, 8, 11, 12, 9, 10, 3, 4, 5, 6]),
  (0, [0, 1, 2, 3, 4, 9, 10, 7, 8, 11, 12, 5, 6]),
  (0, [0, 1, 2, 3, 4, 12, 11, 8, 7, 10, 9, 5, 6]),
  (1, [0, 1, 2, 7, 8, 12, 11, 9, 10, 3, 4, 5, 6]),
  (0, [0, 1, 2, 3, 4, 8, 7, 10, 9, 11, 12, 5, 6]),
  (0, [0, 1, 2, 3, 4, 12, 11, 9, 10, 7, 8, 5, 6]),
  (0, [0, 1, 2, 3, 4, 9, 10, 12, 11, 7, 8, 5, 6]),
  (1, [0, 1, 2, 3, 4, 9, 10, 5, 6, 7, 8, 12, 11]),
  (0, [0, 1, 2, 3, 4, 9, 10, 8, 7, 11, 12, 5, 6]),
  (0, [0, 1, 2, 3, 4, 8, 7, 11, 12, 10, 9, 5, 6]),
  (1, [0, 1, 2, 3, 4, 10, 9, 5, 6, 7, 8, 12, 11]),
  (0, [0, 1, 2, 3, 4, 12, 11, 7, 8, 10, 9, 5, 6]),
  (1, [0, 1, 2, 7, 8, 9, 10, 12, 11, 3, 4, 5, 6]),
  (0, [0, 1, 2, 3, 4, 10, 9, 8, 7, 11, 12, 5, 6]),
  (0, [0, 1, 2, 3, 4, 12, 11, 7, 8, 9, 10, 5, 6]),
  (1, [0, 1, 2, 7, 8, 10, 9, 12, 11, 3, 4, 5, 6]),
  (0, [0, 1, 2, 3, 4, 8, 7, 11, 12, 9, 10, 5, 6]),
  (0, [0, 1, 2, 3, 4, 10, 9, 12, 11, 7, 8, 5, 6]),
  (0, [0, 1, 2, 3, 4, 9, 10, 11, 12, 7, 8, 5, 6]),
  (1, [0, 1, 2, 3, 4, 9, 10, 5, 6, 7, 8, 11, 12]),
  (0, [0, 1, 2, 3, 4, 9, 10, 8, 7, 12, 11, 5, 6]),
  (0, [0, 1, 2, 3, 4, 8, 7, 12, 11, 10, 9, 5, 6]),
  (1, [0, 1, 2, 3, 4, 10, 9, 5, 6, 7, 8, 11, 12]),
  (0, [0, 1, 2, 3, 4, 11, 12, 7, 8, 10, 9, 5, 6]),
  (1, [0, 1, 2, 7, 8, 9, 10, 11, 12, 3, 4, 5, 6]),
  (0, [0, 1, 2, 3, 4, 10, 9, 8, 7, 12, 11, 5, 6]),
  (0, [0, 1, 2, 3, 4, 11, 12, 7, 8, 9, 10, 5, 6]),
  (1, [0, 1, 2, 7, 8, 10, 9, 11, 12, 3, 4, 5, 6]),
  (0, [0, 1, 2, 3, 4, 8, 7, 12, 11, 9, 10, 5, 6]),
  (0, [0, 1, 2, 3, 4, 10, 9, 11, 12, 7, 8, 5, 6]),
  (0, [0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 11, 8, 7]),
  (0, [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 8, 7]),
  (0, [0, 1, 2, 3, 4, 5, 6, 11, 12, 10, 9, 8, 7]),
  (0, [0, 1, 2, 3, 4, 5, 6, 12, 11, 10, 9, 8, 7]),
  (1, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 12, 11]),
  (0, [0, 1, 2, 3, 4, 5, 6, 10, 9, 11, 12, 8, 7]),
  (0, [0, 1, 2, 3, 4, 5, 6, 12, 11, 9, 10, 8, 7]),
  (1, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]),
  (0, [0, 1, 2, 3, 4, 5, 6, 10, 9, 12, 11, 8, 7]),
  (0, [0, 1, 2, 3, 4, 5, 6, 11, 12, 9, 10, 8, 7]),
  (0, [0, 1, 2, 3, 4, 9, 10, 12, 11, 6, 5, 8, 7]),
  (0, [0, 1, 2, 3, 4, 9, 10, 11, 12, 6, 5, 8, 7]),
  (0, [0, 1, 2, 3, 4, 11, 12, 10, 9, 6, 5, 8, 7]),
  (0, [0, 1, 2, 3, 4, 12, 11, 10, 9, 6, 5, 8, 7]),
  (1, [0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10, 12, 11]),
  (0, [0, 1, 2, 3, 4, 10, 9, 11, 12, 6, 5, 8, 7]),
  (0, [0, 1, 2, 3, 4, 12, 11, 9, 10, 6, 5, 8, 7]),
  (1, [0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11, 12]),
  (0, [0, 1, 2, 3, 4, 10, 9, 12, 11, 6, 5, 8, 7]),
  (0, [0, 1, 2, 3, 4, 11, 12, 9, 10, 6, 5, 8, 7]),
  (0, [0, 1, 2, 3, 4, 11, 12, 10, 9, 5, 6, 8, 7]),
  (1, [0, 1, 2, 3, 4, 11, 12, 8, 7, 5, 6, 10, 9]),
  (0, [0, 1, 2, 3, 4, 11, 12, 6, 5, 9, 10, 8, 7]),
  (1, [0, 1, 2, 5, 6, 11, 12, 10, 9, 3, 4, 8, 7]),
  (0, [0, 1, 2, 3, 4, 10, 9, 5, 6, 11, 12, 8, 7]),
  (0, [0, 1, 2, 3, 4, 12, 11, 6, 5, 9, 10, 8, 7]),
  (0, [0, 1, 2, 3, 4, 6, 5, 9, 10, 12, 11, 8, 7]),
  (0, [0, 1, 2, 3, 4, 10, 9, 5, 6, 12, 11, 8, 7]),
  (1, [0, 1, 2, 3, 4, 12, 11, 8, 7, 5, 6, 10, 9]),
  (0, [0, 1, 2, 3, 4, 6, 5, 9, 10, 11, 12, 8, 7]),
  (1, [0, 1, 2, 5, 6, 12, 11, 10, 9, 3, 4, 8, 7]),
  (0, [0, 1, 2, 3, 4, 12, 11, 10, 9, 5, 6, 8, 7]),
  (0, [0, 1, 2, 3, 4, 11, 12, 9, 10, 5, 6, 8, 7]),
  (1, [0, 1, 2, 3, 4, 11, 12, 8, 7, 5, 6, 9, 10]),
  (0, [0, 1, 2, 3, 4, 11, 12, 6, 5, 10, 9, 8, 7]),
  (1, [0, 1, 2, 5, 6, 11, 12, 9, 10, 3, 4, 8, 7]),
  (0, [0, 1, 2, 3, 4, 9, 10, 5, 6, 11, 12, 8, 7]),
  (0, [0, 1, 2, 3, 4, 12, 11, 6, 5, 10, 9, 8, 7]),
  (0, [0, 1, 2, 3, 4, 6, 5, 10, 9, 12, 11, 8, 7]),
  (0, [0, 1, 2, 3, 4, 9, 10, 5, 6, 12, 11, 8, 7]),
  (1, [0, 1, 2, 3, 4, 12, 11, 8, 7, 5, 6, 9, 10]),
  (0, [0, 1, 2, 3, 4, 6, 5, 10, 9, 11, 12, 8, 7]),
  (1, [0, 1, 2, 5, 6, 12, 11, 9, 10, 3, 4, 8, 7]),
  (0, [0, 1, 2, 3, 4, 12, 11, 9, 10, 5, 6, 8, 7]),
  (0, [0, 1, 2, 3, 4, 9, 10, 12, 11, 5, 6, 8, 7]),
  (0, [0, 1, 2, 3, 4, 9, 10, 6, 5, 11, 12, 8, 7]),
  (1, [0, 1, 2, 3, 4, 9, 10, 8, 7, 5, 6, 12, 11]),
  (1, [0, 1, 2, 5, 6, 9, 10, 12, 11, 3, 4, 8, 7]),
  (0, [0, 1, 2, 3, 4, 10, 9, 6, 5, 11, 12, 8, 7]),
  (0, [0, 1, 2, 3, 4, 12, 11, 5, 6, 9, 10, 8, 7]),
  (0, [0, 1, 2, 3, 4, 6, 5, 11, 12, 10, 9, 8, 7]),
  (1, [0, 1, 2, 3, 4, 10, 9, 8, 7, 5, 6, 12, 11]),
  (0, [0, 1, 2, 3, 4, 12, 11, 5, 6, 10, 9, 8, 7]),
  (0, [0, 1, 2, 3, 4, 6, 5, 11, 12, 9, 10, 8, 7]),
  (1, [0, 1, 2, 5, 6, 10, 9, 12, 11, 3, 4, 8, 7]),
  (0, [0, 1, 2, 3, 4, 10, 9, 12, 11, 5, 6, 8, 7]),
  (0, [0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 8, 7]),
  (0, [0, 1, 2, 3, 4, 9, 10, 6, 5, 12, 11, 8, 7]),
  (1, [0, 1, 2, 3, 4, 9, 10, 8, 7, 5, 6, 11, 12]),
  (1, [0, 1, 2, 5, 6, 9, 10, 11, 12, 3, 4, 8, 7]),
  (0, [0, 1, 2, 3, 4, 10, 9, 6, 5, 12, 11, 8, 7]),
  (0, [0, 1, 2, 3, 4, 11, 12, 5, 6, 9, 10, 8, 7]),
  (0, [0, 1, 2, 3, 4, 6, 5, 12, 11, 10, 9, 8, 7]),
  (1, [0, 1, 2, 3, 4, 10, 9, 8, 7, 5, 6, 11, 12]),
  (0, [0, 1, 2, 3, 4, 11, 12, 5, 6, 10, 9, 8, 7]),
  (0, [0, 1, 2, 3, 4, 6, 5, 12, 11, 9, 10, 8, 7]),
  (1, [0, 1, 2, 5, 6, 10, 9, 11, 12, 3, 4, 8, 7]),
  (0, [0, 1, 2, 3, 4, 10, 9, 11, 12, 5, 6, 8, 7]),
  (0, [0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 11, 7, 8]),
  (0, [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 7, 8]),
  (0, [0, 1, 2, 3, 4, 5, 6, 11, 12, 10, 9, 7, 8]),
  (0, [0, 1, 2, 3, 4, 5, 6, 12, 11, 10, 9, 7, 8]),
  (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]),
  (0, [0, 1, 2, 3, 4, 5, 6, 10, 9, 11, 12, 7, 8]),
  (0, [0, 1, 2, 3, 4, 5, 6, 12, 11, 9, 10, 7, 8]),
  (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]),
  (0, [0, 1, 2, 3, 4, 5, 6, 10, 9, 12, 11, 7, 8]),
  (0, [0, 1, 2, 3, 4, 5, 6, 11, 12, 9, 10, 7, 8]),
  (0, [0, 1, 2, 3, 4, 9, 10, 12, 11, 6, 5, 7, 8]),
  (0, [0, 1, 2, 3, 4, 9, 10, 11, 12, 6, 5, 7, 8]),
  (0, [0, 1, 2, 3, 4, 11, 12, 10, 9, 6, 5, 7, 8]),
  (0, [0, 1, 2, 3, 4, 12, 11, 10, 9, 6, 5, 7, 8]),
  (1, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 12, 11]),
  (0, [0, 1, 2, 3, 4, 10, 9, 11, 12, 6, 5, 7, 8]),
  (0, [0, 1, 2, 3, 4, 12, 11, 9, 10, 6, 5, 7, 8]),
  (1, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]),
  (0, [0, 1, 2, 3, 4, 10, 9, 12, 11, 6, 5, 7, 8]),
  (0, [0, 1, 2, 3, 4, 11, 12, 9, 10, 6, 5, 7, 8]),
  (0, [0, 1, 2, 3, 4, 11, 12, 10, 9, 5, 6, 7, 8]),
  (1, [0, 1, 2, 3, 4, 11, 12, 7, 8, 5, 6, 10, 9]),
  (0, [0, 1, 2, 3, 4, 11, 12, 6, 5, 9, 10, 7, 8]),
  (1, [0, 1, 2, 5, 6, 11, 12, 10, 9, 3, 4, 7, 8]),
  (0, [0, 1, 2, 3, 4, 10, 9, 5, 6, 11, 12, 7, 8]),
  (0, [0, 1, 2, 3, 4, 12, 11, 6, 5, 9, 10, 7, 8]),
  (0, [0, 1, 2, 3, 4, 6, 5, 9, 10, 12, 11, 7, 8]),
  (0, [0, 1, 2, 3, 4, 10, 9, 5, 6, 12, 11, 7, 8]),
  (1, [0, 1, 2, 3, 4, 12, 11, 7, 8, 5, 6, 10, 9]),
  (0, [0, 1, 2, 3, 4, 6, 5, 9, 10, 11, 12, 7, 8]),
  (1, [0, 1, 2, 5, 6, 12, 11, 10, 9, 3, 4, 7, 8]),
  (0, [0, 1, 2, 3, 4, 12, 11, 10, 9, 5, 6, 7, 8]),
  (0, [0, 1, 2, 3, 4, 11, 12, 9, 10, 5, 6, 7, 8]),
  (1, [0, 1, 2, 3, 4, 11, 12, 7, 8, 5, 6, 9, 10]),
  (0, [0, 1, 2, 3, 4, 11, 12, 6, 5, 10, 9, 7, 8]),
  (1, [0, 1, 2, 5, 6, 11, 12, 9, 10, 3, 4, 7, 8]),
  (0, [0, 1, 2, 3, 4, 9, 10, 5, 6, 11, 12, 7, 8]),
  (0, [0, 1, 2, 3, 4, 12, 11, 6, 5, 10, 9, 7, 8]),
  (0, [0, 1, 2, 3, 4, 6, 5, 10, 9, 12, 11, 7, 8]),
  (0, [0, 1, 2, 3, 4, 9, 10, 5, 6, 12, 11, 7, 8]),
  (1, [0, 1, 2, 3, 4, 12, 11, 7, 8, 5, 6, 9, 10]),
  (0, [0, 1, 2, 3, 4, 6, 5, 10, 9, 11, 12, 7, 8]),
  (1, [0, 1, 2, 5, 6, 12, 11, 9, 10, 3, 4, 7, 8]),
  (0, [0, 1, 2, 3, 4, 12, 11, 9, 10, 5, 6, 7, 8]),
  (0, [0, 1, 2, 3, 4, 9, 10, 12, 11, 5, 6, 7, 8]),
  (0, [0, 1, 2, 3, 4, 9, 10, 6, 5, 11, 12, 7, 8]),
  (1, [0, 1, 2, 3, 4, 9, 10, 7, 8, 5, 6, 12, 11]),
  (1, [0, 1, 2, 5, 6, 9, 10, 12, 11, 3, 4, 7, 8]),
  (0, [0, 1, 2, 3, 4, 10, 9, 6, 5, 11, 12, 7, 8]),
  (0, [0, 1, 2, 3, 4, 12, 11, 5, 6, 9, 10, 7, 8]),
  (0, [0, 1, 2, 3, 4, 6, 5, 11, 12, 10, 9, 7, 8]),
  (1, [0, 1, 2, 3, 4, 10, 9, 7, 8, 5, 6, 12, 11]),
  (0, [0, 1, 2, 3, 4, 12, 11, 5, 6, 10, 9, 7, 8]),
  (0, [0, 1, 2, 3, 4, 6, 5, 11, 12, 9, 10, 7, 8]),
  (1, [0, 1, 2, 5, 6, 10, 9, 12, 11, 3, 4, 7, 8]),
  (0, [0, 1, 2, 3, 4, 10, 9, 12, 11, 5, 6, 7, 8]),
  (0, [0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 7, 8]),
  (0, [0, 1, 2, 3, 4, 9, 10, 6, 5, 12, 11, 7, 8]),
  (1, [0, 1, 2, 3, 4, 9, 10, 7, 8, 5, 6, 11, 12]),
  (1, [0, 1, 2, 5, 6, 9, 10, 11, 12, 3, 4, 7, 8]),
  (0, [0, 1, 2, 3, 4, 10, 9, 6, 5, 12, 11, 7, 8]),
  (0, [0, 1, 2, 3, 4, 11, 12, 5, 6, 9, 10, 7, 8]),
  (0, [0, 1, 2, 3, 4, 6, 5, 12, 11, 10, 9, 7, 8]),
  (1, [0, 1, 2, 3, 4, 10, 9, 7, 8, 5, 6, 11, 12]),
  (0, [0, 1, 2, 3, 4, 11, 12, 5, 6, 10, 9, 7, 8]),
  (0, [0, 1, 2, 3, 4, 6, 5, 12, 11, 9, 10, 7, 8]),
  (1, [0, 1, 2, 5, 6, 10, 9, 11, 12, 3, 4, 7, 8]),
  (0, [0, 1, 2, 3, 4, 10, 9, 11, 12, 5, 6, 7, 8]),
  (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 10, 9]),
  (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 11, 10, 9]),
  (0, [0, 1, 2, 3, 4, 5, 6, 11, 12, 8, 7, 10, 9]),
  (0, [0, 1, 2, 3, 4, 5, 6, 12, 11, 8, 7, 10, 9]),
  (0, [0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 12, 10, 9]),
  (1, [0, 1, 2, 3, 4, 5, 6, 10, 9, 7, 8, 12, 11]),
  (0, [0, 1, 2, 3, 4, 5, 6, 12, 11, 7, 8, 10, 9]),
  (0, [0, 1, 2, 3, 4, 5, 6, 8, 7, 12, 11, 10, 9]),
  (1, [0, 1, 2, 3, 4, 5, 6, 10, 9, 7, 8, 11, 12]),
  (0, [0, 1, 2, 3, 4, 5, 6, 11, 12, 7, 8, 10, 9]),
  (1, [0, 1, 2, 3, 4, 11, 12, 10, 9, 5, 6, 8, 7]),
  (0, [0, 1, 2, 3, 4, 11, 12, 8, 7, 5, 6, 10, 9]),
  (0, [0, 1, 2, 3, 4, 11, 12, 6, 5, 7, 8, 10, 9]),
  (0, [0, 1, 2, 3, 4, 8, 7, 5, 6, 11, 12, 10, 9]),
  (1, [0, 1, 2, 5, 6, 11, 12, 8, 7, 3, 4, 10, 9]),
  (0, [0, 1, 2, 3, 4, 12, 11, 6, 5, 7, 8, 10, 9]),
  (0, [0, 1, 2, 3, 4, 6, 5, 7, 8, 11, 12, 10, 9]),
  (1, [0, 1, 2, 5, 6, 12, 11, 8, 7, 3, 4, 10, 9]),
  (0, [0, 1, 2, 3, 4, 12, 11, 8, 7, 5, 6, 10, 9]),
  (0, [0, 1, 2, 3, 4, 6, 5, 7, 8, 12, 11, 10, 9]),
  (0, [0, 1, 2, 3, 4, 8, 7, 5, 6, 12, 11, 10, 9]),
  (1, [0, 1, 2, 3, 4, 12, 11, 10, 9, 5, 6, 8, 7]),
  (1, [0, 1, 2, 3, 4, 11, 12, 10, 9, 5, 6, 7, 8]),
  (0, [0, 1, 2, 3, 4, 11, 12, 7, 8, 5, 6, 10, 9]),
  (0, [0, 1, 2, 3, 4, 11, 12, 6, 5, 8, 7, 10, 9]),
  (0, [0, 1, 2, 3, 4, 7, 8, 5, 6, 11, 12, 10, 9]),
  (1, [0, 1, 2, 5, 6, 11, 12, 7, 8, 3, 4, 10, 9]),
  (0, [0, 1, 2, 3, 4, 12, 11, 6, 5, 8, 7, 10, 9]),
  (0, [0, 1, 2, 3, 4, 6, 5, 8, 7, 11, 12, 10, 9]),
  (1, [0, 1, 2, 5, 6, 12, 11, 7, 8, 3, 4, 10, 9]),
  (0, [0, 1, 2, 3, 4, 12, 11, 7, 8, 5, 6, 10, 9]),
  (0, [0, 1, 2, 3, 4, 6, 5, 8, 7, 12, 11, 10, 9]),
  (0, [0, 1, 2, 3, 4, 7, 8, 5, 6, 12, 11, 10, 9]),
  (1, [0, 1, 2, 3, 4, 12, 11, 10, 9, 5, 6, 7, 8]),
  (0, [0, 1, 2, 3, 4, 7, 8, 12, 11, 6, 5, 10, 9]),
  (0, [0, 1, 2, 3, 4, 7, 8, 11, 12, 6, 5, 10, 9]),
  (0, [0, 1, 2, 3, 4, 11, 12, 8, 7, 6, 5, 10, 9]),
  (0, [0, 1, 2, 3, 4, 12, 11, 8, 7, 6, 5, 10, 9]),
  (1, [0, 1, 2, 3, 4, 6, 5, 10, 9, 7, 8, 12, 11]),
  (0, [0, 1, 2, 3, 4, 8, 7, 11, 12, 6, 5, 10, 9]),
  (0, [0, 1, 2, 3, 4, 12, 11, 7, 8, 6, 5, 10, 9]),
  (1, [0, 1, 2, 3, 4, 6, 5, 10, 9, 7, 8, 11, 12]),
  (0, [0, 1, 2, 3, 4, 8, 7, 12, 11, 6, 5, 10, 9]),
  (0, [0, 1, 2, 3, 4, 11, 12, 7, 8, 6, 5, 10, 9]),
  (0, [0, 1, 2, 3, 4, 7, 8, 6, 5, 11, 12, 10, 9]),
  (0, [0, 1, 2, 3, 4, 7, 8, 12, 11, 5, 6, 10, 9]),
  (1, [0, 1, 2, 3, 4, 7, 8, 10, 9, 5, 6, 12, 11]),
  (0, [0, 1, 2, 3, 4, 8, 7, 6, 5, 11, 12, 10, 9]),
  (1, [0, 1, 2, 5, 6, 7, 8, 12, 11, 3, 4, 10, 9]),
  (0, [0, 1, 2, 3, 4, 12, 11, 5, 6, 7, 8, 10, 9]),
  (0, [0, 1, 2, 3, 4, 6, 5, 11, 12, 8, 7, 10, 9]),
  (1, [0, 1, 2, 3, 4, 8, 7, 10, 9, 5, 6, 12, 11]),
  (0, [0, 1, 2, 3, 4, 12, 11, 5, 6, 8, 7, 10, 9]),
  (0, [0, 1, 2, 3, 4, 6, 5, 11, 12, 7, 8, 10, 9]),
  (0, [0, 1, 2, 3, 4, 8, 7, 12, 11, 5, 6, 10, 9]),
  (1, [0, 1, 2, 5, 6, 8, 7, 12, 11, 3, 4, 10, 9]),
  (0, [0, 1, 2, 3, 4, 7, 8, 6, 5, 12, 11, 10, 9]),
  (0, [0, 1, 2, 3, 4, 7, 8, 11, 12, 5, 6, 10, 9]),
  (1, [0, 1, 2, 3, 4, 7, 8, 10, 9, 5, 6, 11, 12]),
  (0, [0, 1, 2, 3, 4, 8, 7, 6, 5, 12, 11, 10, 9]),
  (1, [0, 1, 2, 5, 6, 7, 8, 11, 12, 3, 4, 10, 9]),
  (0, [0, 1, 2, 3, 4, 11, 12, 5, 6, 7, 8, 10, 9]),
  (0, [0, 1, 2, 3, 4, 6, 5, 12, 11, 8, 7, 10, 9]),
  (1, [0, 1, 2, 3, 4, 8, 7, 10, 9, 5, 6, 11, 12]),
  (0, [0, 1, 2, 3, 4, 11, 12, 5, 6, 8, 7, 10, 9]),
  (0, [0, 1, 2, 3, 4, 6, 5, 12, 11, 7, 8, 10, 9]),
  (0, [0, 1, 2, 3, 4, 8, 7, 11, 12, 5, 6, 10, 9]),
  (1, [0, 1, 2, 5, 6, 8, 7, 11, 12, 3, 4, 10, 9]),
  (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 9, 10]),
  (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 11, 9, 10]),
  (0, [0, 1, 2, 3, 4, 5, 6, 11, 12, 8, 7, 9, 10]),
  (0, [0, 1, 2, 3, 4, 5, 6, 12, 11, 8, 7, 9, 10]),
  (0, [0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 12, 9, 10]),
  (1, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 12, 11]),
  (0, [0, 1, 2, 3, 4, 5, 6, 12, 11, 7, 8, 9, 10]),
  (0, [0, 1, 2, 3, 4, 5, 6, 8, 7, 12, 11, 9, 10]),
  (1, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11, 12]),
  (0, [0, 1, 2, 3, 4, 5, 6, 11, 12, 7, 8, 9, 10]),
  (1, [0, 1, 2, 3, 4, 11, 12, 9, 10, 5, 6, 8, 7]),
  (0, [0, 1, 2, 3, 4, 11, 12, 8, 7, 5, 6, 9, 10]),
  (0, [0, 1, 2, 3, 4, 11, 12, 6, 5, 7, 8, 9, 10]),
  (0, [0, 1, 2, 3, 4, 8, 7, 5, 6, 11, 12, 9, 10]),
  (1, [0, 1, 2, 5, 6, 11, 12, 8, 7, 3, 4, 9, 10]),
  (0, [0, 1, 2, 3, 4, 12, 11, 6, 5, 7, 8, 9, 10]),
  (0, [0, 1, 2, 3, 4, 6, 5, 7, 8, 11, 12, 9, 10]),
  (1, [0, 1, 2, 5, 6, 12, 11, 8, 7, 3, 4, 9, 10]),
  (0, [0, 1, 2, 3, 4, 12, 11, 8, 7, 5, 6, 9, 10]),
  (0, [0, 1, 2, 3, 4, 6, 5, 7, 8, 12, 11, 9, 10]),
  (0, [0, 1, 2, 3, 4, 8, 7, 5, 6, 12, 11, 9, 10]),
  (1, [0, 1, 2, 3, 4, 12, 11, 9, 10, 5, 6, 8, 7]),
  (1, [0, 1, 2, 3, 4, 11, 12, 9, 10, 5, 6, 7, 8]),
  (0, [0, 1, 2, 3, 4, 11, 12, 7, 8, 5, 6, 9, 10]),
  (0, [0, 1, 2, 3, 4, 11, 12, 6, 5, 8, 7, 9, 10]),
  (0, [0, 1, 2, 3, 4, 7, 8, 5, 6, 11, 12, 9, 10]),
  (1, [0, 1, 2, 5, 6, 11, 12, 7, 8, 3, 4, 9, 10]),
  (0, [0, 1, 2, 3, 4, 12, 11, 6, 5, 8, 7, 9, 10]),
  (0, [0, 1, 2, 3, 4, 6, 5, 8, 7, 11, 12, 9, 10]),
  (1, [0, 1, 2, 5, 6, 12, 11, 7, 8, 3, 4, 9, 10]),
  (0, [0, 1, 2, 3, 4, 12, 11, 7, 8, 5, 6, 9, 10]),
  (0, [0, 1, 2, 3, 4, 6, 5, 8, 7, 12, 11, 9, 10]),
  (0, [0, 1, 2, 3, 4, 7, 8, 5, 6, 12, 11, 9, 10]),
  (1, [0, 1, 2, 3, 4, 12, 11, 9, 10, 5, 6, 7, 8]),
  (0, [0, 1, 2, 3, 4, 7, 8, 12, 11, 6, 5, 9, 10]),
  (0, [0, 1, 2, 3, 4, 7, 8, 11, 12, 6, 5, 9, 10]),
  (0, [0, 1, 2, 3, 4, 11, 12, 8, 7, 6, 5, 9, 10]),
  (0, [0, 1, 2, 3, 4, 12, 11, 8, 7, 6, 5, 9, 10]),
  (1, [0, 1, 2, 3, 4, 6, 5, 9, 10, 7, 8, 12, 11]),
  (0, [0, 1, 2, 3, 4, 8, 7, 11, 12, 6, 5, 9, 10]),
  (0, [0, 1, 2, 3, 4, 12, 11, 7, 8, 6, 5, 9, 10]),
  (1, [0, 1, 2, 3, 4, 6, 5, 9, 10, 7, 8, 11, 12]),
  (0, [0, 1, 2, 3, 4, 8, 7, 12, 11, 6, 5, 9, 10]),
  (0, [0, 1, 2, 3, 4, 11, 12, 7, 8, 6, 5, 9, 10]),
  (0, [0, 1, 2, 3, 4, 7, 8, 6, 5, 11, 12, 9, 10]),
  (0, [0, 1, 2, 3, 4, 7, 8, 12, 11, 5, 6, 9, 10]),
  (1, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6, 12, 11]),
  (0, [0, 1, 2, 3, 4, 8, 7, 6, 5, 11, 12, 9, 10]),
  (1, [0, 1, 2, 5, 6, 7, 8, 12, 11, 3, 4, 9, 10]),
  (0, [0, 1, 2, 3, 4, 12, 11, 5, 6, 7, 8, 9, 10]),
  (0, [0, 1, 2, 3, 4, 6, 5, 11, 12, 8, 7, 9, 10]),
  (1, [0, 1, 2, 3, 4, 8, 7, 9, 10, 5, 6, 12, 11]),
  (0, [0, 1, 2, 3, 4, 12, 11, 5, 6, 8, 7, 9, 10]),
  (0, [0, 1, 2, 3, 4, 6, 5, 11, 12, 7, 8, 9, 10]),
  (0, [0, 1, 2, 3, 4, 8, 7, 12, 11, 5, 6, 9, 10]),
  (1, [0, 1, 2, 5, 6, 8, 7, 12, 11, 3, 4, 9, 10]),
  (0, [0, 1, 2, 3, 4, 7, 8, 6, 5, 12, 11, 9, 10]),
  (0, [0, 1, 2, 3, 4, 7, 8, 11, 12, 5, 6, 9, 10]),
  (1, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6, 11, 12]),
  (0, [0, 1, 2, 3, 4, 8, 7, 6, 5, 12, 11, 9, 10]),
  (1, [0, 1, 2, 5, 6, 7, 8, 11, 12, 3, 4, 9, 10]),
  (0, [0, 1, 2, 3, 4, 11, 12, 5, 6, 7, 8, 9, 10]),
  (0, [0, 1, 2, 3, 4, 6, 5, 12, 11, 8, 7, 9, 10]),
  (1, [0, 1, 2, 3, 4, 8, 7, 9, 10, 5, 6, 11, 12]),
  (0, [0, 1, 2, 3, 4, 11, 12, 5, 6, 8, 7, 9, 10]),
  (0, [0, 1, 2, 3, 4, 6, 5, 12, 11, 7, 8, 9, 10]),
  (0, [0, 1, 2, 3, 4, 8, 7, 11, 12, 5, 6, 9, 10]),
  (1, [0, 1, 2, 5, 6, 8, 7, 11, 12, 3, 4, 9, 10]),
  (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]),
  (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 12, 11]),
  (0, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 12, 11]),
  (0, [0, 1, 2, 3, 4, 5, 6, 10, 9, 7, 8, 12, 11]),
  (1, [0, 1, 2, 3, 4, 5, 6, 12, 11, 7, 8, 10, 9]),
  (0, [0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9, 12, 11]),
  (0, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 12, 11]),
  (1, [0, 1, 2, 3, 4, 5, 6, 12, 11, 7, 8, 9, 10]),
  (0, [0, 1, 2, 3, 4, 5, 6, 9, 10, 8, 7, 12, 11]),
  (0, [0, 1, 2, 3, 4, 5, 6, 10, 9, 8, 7, 12, 11]),
  (1, [0, 1, 2, 3, 4, 9, 10, 12, 11, 5, 6, 8, 7]),
  (0, [0, 1, 2, 3, 4, 9, 10, 6, 5, 7, 8, 12, 11]),
  (0, [0, 1, 2, 3, 4, 9, 10, 8, 7, 5, 6, 12, 11]),
  (0, [0, 1, 2, 3, 4, 8, 7, 5, 6, 9, 10, 12, 11]),
  (0, [0, 1, 2, 3, 4, 10, 9, 6, 5, 7, 8, 12, 11]),
  (1, [0, 1, 2, 5, 6, 9, 10, 8, 7, 3, 4, 12, 11]),
  (0, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 12, 11]),
  (0, [0, 1, 2, 3, 4, 10, 9, 8, 7, 5, 6, 12, 11]),
  (1, [0, 1, 2, 5, 6, 10, 9, 8, 7, 3, 4, 12, 11]),
  (0, [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 12, 11]),
  (0, [0, 1, 2, 3, 4, 8, 7, 5, 6, 10, 9, 12, 11]),
  (1, [0, 1, 2, 3, 4, 10, 9, 12, 11, 5, 6, 8, 7]),
  (1, [0, 1, 2, 3, 4, 9, 10, 12, 11, 5, 6, 7, 8]),
  (0, [0, 1, 2, 3, 4, 9, 10, 6, 5, 8, 7, 12, 11]),
  (0, [0, 1, 2, 3, 4, 9, 10, 7, 8, 5, 6, 12, 11]),
  (0, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 12, 11]),
  (0, [0, 1, 2, 3, 4, 10, 9, 6, 5, 8, 7, 12, 11]),
  (1, [0, 1, 2, 5, 6, 9, 10, 7, 8, 3, 4, 12, 11]),
  (0, [0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10, 12, 11]),
  (0, [0, 1, 2, 3, 4, 10, 9, 7, 8, 5, 6, 12, 11]),
  (1, [0, 1, 2, 5, 6, 10, 9, 7, 8, 3, 4, 12, 11]),
  (0, [0, 1, 2, 3, 4, 6, 5, 8, 7, 10, 9, 12, 11]),
  (0, [0, 1, 2, 3, 4, 7, 8, 5, 6, 10, 9, 12, 11]),
  (1, [0, 1, 2, 3, 4, 10, 9, 12, 11, 5, 6, 7, 8]),
  (0, [0, 1, 2, 3, 4, 7, 8, 6, 5, 9, 10, 12, 11]),
  (1, [0, 1, 2, 3, 4, 7, 8, 12, 11, 5, 6, 10, 9]),
  (0, [0, 1, 2, 3, 4, 7, 8, 10, 9, 5, 6, 12, 11]),
  (0, [0, 1, 2, 3, 4, 8, 7, 6, 5, 9, 10, 12, 11]),
  (0, [0, 1, 2, 3, 4, 10, 9, 5, 6, 7, 8, 12, 11]),
  (1, [0, 1, 2, 5, 6, 7, 8, 10, 9, 3, 4, 12, 11]),
  (0, [0, 1, 2, 3, 4, 6, 5, 9, 10, 7, 8, 12, 11]),
  (0, [0, 1, 2, 3, 4, 8, 7, 10, 9, 5, 6, 12, 11]),
  (1, [0, 1, 2, 5, 6, 8, 7, 10, 9, 3, 4, 12, 11]),
  (0, [0, 1, 2, 3, 4, 6, 5, 9, 10, 8, 7, 12, 11]),
  (1, [0, 1, 2, 3, 4, 8, 7, 12, 11, 5, 6, 10, 9]),
  (0, [0, 1, 2, 3, 4, 10, 9, 5, 6, 8, 7, 12, 11]),
  (0, [0, 1, 2, 3, 4, 7, 8, 6, 5, 10, 9, 12, 11]),
  (1, [0, 1, 2, 3, 4, 7, 8, 12, 11, 5, 6, 9, 10]),
  (0, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6, 12, 11]),
  (0, [0, 1, 2, 3, 4, 8, 7, 6, 5, 10, 9, 12, 11]),
  (0, [0, 1, 2, 3, 4, 9, 10, 5, 6, 7, 8, 12, 11]),
  (1, [0, 1, 2, 5, 6, 7, 8, 9, 10, 3, 4, 12, 11]),
  (0, [0, 1, 2, 3, 4, 6, 5, 10, 9, 7, 8, 12, 11]),
  (0, [0, 1, 2, 3, 4, 8, 7, 9, 10, 5, 6, 12, 11]),
  (1, [0, 1, 2, 5, 6, 8, 7, 9, 10, 3, 4, 12, 11]),
  (0, [0, 1, 2, 3, 4, 6, 5, 10, 9, 8, 7, 12, 11]),
  (1, [0, 1, 2, 3, 4, 8, 7, 12, 11, 5, 6, 9, 10]),
  (0, [0, 1, 2, 3, 4, 9, 10, 5, 6, 8, 7, 12, 11]),
  (0, [0, 1, 2, 3, 4, 7, 8, 10, 9, 6, 5, 12, 11]),
  (0, [0, 1, 2, 3, 4, 7, 8, 9, 10, 6, 5, 12, 11]),
  (0, [0, 1, 2, 3, 4, 9, 10, 8, 7, 6, 5, 12, 11]),
  (0, [0, 1, 2, 3, 4, 10, 9, 8, 7, 6, 5, 12, 11]),
  (1, [0, 1, 2, 3, 4, 6, 5, 12, 11, 7, 8, 10, 9]),
  (0, [0, 1, 2, 3, 4, 8, 7, 9, 10, 6, 5, 12, 11]),
  (0, [0, 1, 2, 3, 4, 10, 9, 7, 8, 6, 5, 12, 11]),
  (1, [0, 1, 2, 3, 4, 6, 5, 12, 11, 7, 8, 9, 10]),
  (0, [0, 1, 2, 3, 4, 8, 7, 10, 9, 6, 5, 12, 11]),
  (0, [0, 1, 2, 3, 4, 9, 10, 7, 8, 6, 5, 12, 11]),
  (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]),
  (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11, 12]),
  (0, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]),
  (0, [0, 1, 2, 3, 4, 5, 6, 10, 9, 7, 8, 11, 12]),
  (1, [0, 1, 2, 3, 4, 5, 6, 11, 12, 7, 8, 10, 9]),
  (0, [0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11, 12]),
  (0, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 11, 12]),
  (1, [0, 1, 2, 3, 4, 5, 6, 11, 12, 7, 8, 9, 10]),
  (0, [0, 1, 2, 3, 4, 5, 6, 9, 10, 8, 7, 11, 12]),
  (0, [0, 1, 2, 3, 4, 5, 6, 10, 9, 8, 7, 11, 12]),
  (1, [0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 8, 7]),
  (0, [0, 1, 2, 3, 4, 9, 10, 6, 5, 7, 8, 11, 12]),
  (0, [0, 1, 2, 3, 4, 9, 10, 8, 7, 5, 6, 11, 12]),
  (0, [0, 1, 2, 3, 4, 8, 7, 5, 6, 9, 10, 11, 12]),
  (0, [0, 1, 2, 3, 4, 10, 9, 6, 5, 7, 8, 11, 12]),
  (1, [0, 1, 2, 5, 6, 9, 10, 8, 7, 3, 4, 11, 12]),
  (0, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]),
  (0, [0, 1, 2, 3, 4, 10, 9, 8, 7, 5, 6, 11, 12]),
  (1, [0, 1, 2, 5, 6, 10, 9, 8, 7, 3, 4, 11, 12]),
  (0, [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12]),
  (0, [0, 1, 2, 3, 4, 8, 7, 5, 6, 10, 9, 11, 12]),
  (1, [0, 1, 2, 3, 4, 10, 9, 11, 12, 5, 6, 8, 7]),
  (1, [0, 1, 2, 3, 4, 9, 10, 11, 12, 5, 6, 7, 8]),
  (0, [0, 1, 2, 3, 4, 9, 10, 6, 5, 8, 7, 11, 12]),
  (0, [0, 1, 2, 3, 4, 9, 10, 7, 8, 5, 6, 11, 12]),
  (0, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11, 12]),
  (0, [0, 1, 2, 3, 4, 10, 9, 6, 5, 8, 7, 11, 12]),
  (1, [0, 1, 2, 5, 6, 9, 10, 7, 8, 3, 4, 11, 12]),
  (0, [0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11, 12]),
  (0, [0, 1, 2, 3, 4, 10, 9, 7, 8, 5, 6, 11, 12]),
  (1, [0, 1, 2, 5, 6, 10, 9, 7, 8, 3, 4, 11, 12]),
  (0, [0, 1, 2, 3, 4, 6, 5, 8, 7, 10, 9, 11, 12]),
  (0, [0, 1, 2, 3, 4, 7, 8, 5, 6, 10, 9, 11, 12]),
  (1, [0, 1, 2, 3, 4, 10, 9, 11, 12, 5, 6, 7, 8]),
  (0, [0, 1, 2, 3, 4, 7, 8, 6, 5, 9, 10, 11, 12]),
  (1, [0, 1, 2, 3, 4, 7, 8, 11, 12, 5, 6, 10, 9]),
  (0, [0, 1, 2, 3, 4, 7, 8, 10, 9, 5, 6, 11, 12]),
  (0, [0, 1, 2, 3, 4, 8, 7, 6, 5, 9, 10, 11, 12]),
  (0, [0, 1, 2, 3, 4, 10, 9, 5, 6, 7, 8, 11, 12]),
  (1, [0, 1, 2, 5, 6, 7, 8, 10, 9, 3, 4, 11, 12]),
  (0, [0, 1, 2, 3, 4, 6, 5, 9, 10, 7, 8, 11, 12]),
  (0, [0, 1, 2, 3, 4, 8, 7, 10, 9, 5, 6, 11, 12]),
  (1, [0, 1, 2, 5, 6, 8, 7, 10, 9, 3, 4, 11, 12]),
  (0, [0, 1, 2, 3, 4, 6, 5, 9, 10, 8, 7, 11, 12]),
  (1, [0, 1, 2, 3, 4, 8, 7, 11, 12, 5, 6, 10, 9]),
  (0, [0, 1, 2, 3, 4, 10, 9, 5, 6, 8, 7, 11, 12]),
  (0, [0, 1, 2, 3, 4, 7, 8, 6, 5, 10, 9, 11, 12]),
  (1, [0, 1, 2, 3, 4, 7, 8, 11, 12, 5, 6, 9, 10]),
  (0, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6, 11, 12]),
  (0, [0, 1, 2, 3, 4, 8, 7, 6, 5, 10, 9, 11, 12]),
  (0, [0, 1, 2, 3, 4, 9, 10, 5, 6, 7, 8, 11, 12]),
  (1, [0, 1, 2, 5, 6, 7, 8, 9, 10, 3, 4, 11, 12]),
  (0, [0, 1, 2, 3, 4, 6, 5, 10, 9, 7, 8, 11, 12]),
  (0, [0, 1, 2, 3, 4, 8, 7, 9, 10, 5, 6, 11, 12]),
  (1, [0, 1, 2, 5, 6, 8, 7, 9, 10, 3, 4, 11, 12]),
  (0, [0, 1, 2, 3, 4, 6, 5, 10, 9, 8, 7, 11, 12]),
  (1, [0, 1, 2, 3, 4, 8, 7, 11, 12, 5, 6, 9, 10]),
  (0, [0, 1, 2, 3, 4, 9, 10, 5, 6, 8, 7, 11, 12]),
  (0, [0, 1, 2, 3, 4, 7, 8, 10, 9, 6, 5, 11, 12]),
  (0, [0, 1, 2, 3, 4, 7, 8, 9, 10, 6, 5, 11, 12]),
  (0, [0, 1, 2, 3, 4, 9, 10, 8, 7, 6, 5, 11, 12]),
  (0, [0, 1, 2, 3, 4, 10, 9, 8, 7, 6, 5, 11, 12]),
  (1, [0, 1, 2, 3, 4, 6, 5, 11, 12, 7, 8, 10, 9]),
  (0, [0, 1, 2, 3, 4, 8, 7, 9, 10, 6, 5, 11, 12]),
  (0, [0, 1, 2, 3, 4, 10, 9, 7, 8, 6, 5, 11, 12]),
  (1, [0, 1, 2, 3, 4, 6, 5, 11, 12, 7, 8, 9, 10]),
  (0, [0, 1, 2, 3, 4, 8, 7, 10, 9, 6, 5, 11, 12]),
  (0, [0, 1, 2, 3, 4, 9, 10, 7, 8, 6, 5, 11, 12])]

end OMA.Erdos835Enumeration

namespace OMA.Erdos835Enumeration

open OMA.E835

def secondSeeds (i : ℕ) : List ℕ :=
  if i = 0 then seed5 else seed32

def secondColumns : List Column :=
  ((unchecked 13 3 firstSeeds).filter fun t => t.testBit 1).map
    fun t => (t, extensions 13 3 t firstSeeds)

def secondPaths : List (List ℕ) :=
  enumerate 3 (secondColumns.length+1) secondColumns firstSeeds

def checkSecondWords : Bool :=
  secondPaths.length == relativeWords.length &&
  (secondPaths.zip relativeWords).all fun (L, i, p) =>
    (asWord p).good 13 &&
    (secondSeeds i).all fun b => L.contains (rename (asWord p).f b)

theorem normalize_second_of_check {D : Set ℕ} (hD : System 13 3 D)
    (hfirst : Pins D firstSeeds) (hcheck : checkSecondWords = true) :
    ∃ (i : ℕ) (p : PermWord), p.good 13 = true ∧
      Pins (renameFamily p.g D) (secondSeeds i) := by
  have ht (u) (hu : u ∈ secondColumns) :
      ∃ t ∈ unchecked 13 3 firstSeeds, u = (t, extensions 13 3 t firstSeeds) := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
    exact ⟨t,(List.mem_filter.mp ht).1,rfl⟩
  have hsub (u) (hu : u ∈ secondColumns) : u.1 ∈ smallSets 13 2 := by
    obtain ⟨t,ht,rfl⟩ := ht u hu
    exact mem_maskList.mp (List.mem_filter.mp ht).1
  have hopt (u) (hu : u ∈ secondColumns) (b) (hb : b ∈ D)
      (hub : contained u.1 b = true) : b ∈ u.2 := by
    obtain ⟨t,ht,rfl⟩ := ht u hu
    apply mem_extensions (n := 13) (r := 3) (t := t) (chosen := firstSeeds) (by decide)
      (mem_maskList.mp (List.mem_filter.mp ht).1) (hD.1 _ hb) hub
    apply List.all_eq_true.mpr
    intro c hc
    apply separated_of_system hD hb (hfirst c hc)
    intro e
    have hex : firstSeeds.any (contained t) = true :=
      List.any_eq_true.mpr ⟨c,hc,e ▸ hub⟩
    simpa [hex] using (List.mem_filter.mp ht).2
  obtain ⟨L,hL,hLD,_,_⟩ :=
    enumerate_contains hD (Nat.lt_succ_self secondColumns.length) hsub hopt hfirst
  have hL' : L ∈ secondPaths := hL
  obtain ⟨hlen,hall⟩ := Bool.and_eq_true_iff.mp hcheck
  have hlen : secondPaths.length = relativeWords.length := eq_of_beq hlen
  obtain ⟨w,hget⟩ := exists_right_of_mem_zip hlen hL'
  have hrow := List.all_eq_true.mp hall _ hget
  let i := w.1
  let p := asWord w.2
  have hcond : (p.good 13 && (secondSeeds i).all
      (fun b => L.contains (rename p.f b))) = true := hrow
  obtain ⟨hp,hpins⟩ := Bool.and_eq_true_iff.mp hcond
  refine ⟨i,p,hp,?_⟩
  intro b hb
  have hm : rename p.f b ∈ L :=
    List.contains_iff_mem.mp (List.all_eq_true.mp hpins b hb)
  have hbnd : b < 2^13 := by
    have hbound : (secondSeeds i).all (fun c => decide (c < 2^13)) = true := by
      by_cases he : i = 0
      · simpa only [secondSeeds,if_pos he] using
          (show seed5.all (fun c => decide (c < 2^13)) = true from by decide +kernel)
      · simpa only [secondSeeds,if_neg he] using
          (show seed32.all (fun c => decide (c < 2^13)) = true from by decide +kernel)
    exact of_decide_eq_true (List.all_eq_true.mp hbound b hb)
  exact ⟨rename p.f b,hLD _ hm,rename_leftInv hp hbnd⟩

end OMA.Erdos835Enumeration

namespace OMA.Erdos835Enumeration

open Finset OMA.E835

def liftWord (n : ℕ) (p : PermWord) : PermWord :=
  ⟨List.ofFn (fun i : Fin (n+1) => if i.val < n then p.f i.val else i.val),
    List.ofFn (fun i : Fin (n+1) => if i.val < n then p.g i.val else i.val)⟩

theorem liftWord_f {n i : ℕ} {p : PermWord} (hi : i < n+1) :
    (liftWord n p).f i = if i < n then p.f i else i := by
  unfold liftWord PermWord.f
  rw [List.getElem?_ofFn, dif_pos hi]
  rfl

theorem liftWord_g {n i : ℕ} {p : PermWord} (hi : i < n+1) :
    (liftWord n p).g i = if i < n then p.g i else i := by
  unfold liftWord PermWord.g
  rw [List.getElem?_ofFn, dif_pos hi]
  rfl

theorem liftWord_good {n : ℕ} {p : PermWord} (hp : p.good n = true) :
    (liftWord n p).good (n+1) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  apply decide_eq_true
  by_cases hin : i < n
  · have hs := p.spec hp hin
    simp only [liftWord_f hi', liftWord_g hi', if_pos hin]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [liftWord_f (by omega : p.g i < n+1), if_pos hs.2.1, hs.2.2.1]
    · rw [liftWord_g (by omega : p.f i < n+1), if_pos hs.1, hs.2.2.2]
  · have he : i = n := by omega
    subst i
    simp [liftWord_f (Nat.lt_succ_self n), liftWord_g (Nat.lt_succ_self n)]

theorem rename_lift_low {n b : ℕ} {p : PermWord} (hb : b < 2^n) :
    rename (liftWord n p).f b = rename p.f b := by
  rw [rename_eq, rename_eq]
  congr 1
  ext x
  constructor <;> intro hx <;> obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  · have h := points_bounded hb hy
    rw [liftWord_f (by omega : y < n+1), if_pos h]
    exact mem_image.mpr ⟨y, hy, rfl⟩
  · have h := points_bounded hb hy
    refine mem_image.mpr ⟨y, hy, ?_⟩
    rw [liftWord_f (by omega : y < n+1), if_pos h]

theorem rename_lift_top {n b : ℕ} {p : PermWord} (hp : p.good n = true) (hb : b < 2^n) :
    rename (liftWord n p).f (b + 2^n) = rename p.f b + 2^n := by
  apply Finset.equivBitIndices.injective
  change pointSet (rename (liftWord n p).f (b+2^n)) = pointSet (rename p.f b + 2^n)
  rw [pointSet_add_top (rename_bounded hp hb), rename_eq, pointSet_blockCode,
    pointSet_add_top hb, image_insert, liftWord_f (Nat.lt_succ_self n), if_neg (lt_irrefl n)]
  congr 1
  rw [← pointSet_blockCode ((pointSet b).image (liftWord n p).f), ← rename_eq,
    rename_lift_low hb, rename_eq, pointSet_blockCode]

theorem topLink_rename {n r : ℕ} {D : Set ℕ} (hD : System (n+1) r D)
    {p : PermWord} (hp : p.good n = true) :
    topLink n (renameFamily (liftWord n p).f D) =
      renameFamily p.f (topLink n D) := by
  ext b
  constructor
  · rintro ⟨hb, ⟨d,hd,hdb⟩⟩
    let a := rename p.g b
    have ha : a < 2^n := rename_bounded (p := p.symm) (PermWord.good_symm hp) hb
    have hab : rename p.f a = b := rename_rightInv hp hb
    have hd' := (mem_smallSets.mp (hD.1 d hd)).1
    have hatop : a+2^n < 2^(n+1) := by rw [pow_succ]; omega
    have he : d = a + 2^n := rename_injective (liftWord_good hp) hd' hatop
      (hdb.trans ((rename_lift_top hp ha).trans (congrArg (· + 2^n) hab)).symm)
    exact ⟨a, ⟨ha, he ▸ hd⟩, hab⟩
  · rintro ⟨a,⟨ha,haD⟩,rfl⟩
    exact ⟨rename_bounded hp ha, ⟨a+2^n, haD, rename_lift_top hp ha⟩⟩

end OMA.Erdos835Enumeration

namespace OMA.Erdos835Enumeration

open OMA.E835

structure PairedSystems (L R : Set ℕ) : Prop where
  left : System 14 4 L
  right : System 14 4 R
  common : topLink 13 L = topLink 13 R
  apart : ∀ b < 2^13, b ∈ L → b ∈ R → False

theorem PairedSystems.rename {L R : Set ℕ} (h : PairedSystems L R) {p : PermWord}
    (hp : p.good 13 = true) :
    PairedSystems (renameFamily (liftWord 13 p).f L) (renameFamily (liftWord 13 p).f R) := by
  have hg := liftWord_good hp
  refine ⟨rename_system hg h.left, rename_system hg h.right, ?_, ?_⟩
  · rw [topLink_rename h.left hp, topLink_rename h.right hp, h.common]
  · rintro b hb ⟨u, hu, hub⟩ ⟨v, hv, hvb⟩
    let a := OMA.E835.rename p.g b
    have ha : a < 2^13 := rename_bounded (p := p.symm) (PermWord.good_symm hp) hb
    have hat : a < 2^14 := by norm_num at ha ⊢; omega
    have hab : OMA.E835.rename (liftWord 13 p).f a = b := by
      rw [rename_lift_low ha]
      exact rename_rightInv hp hb
    have hU := rename_injective hg (mem_smallSets.mp (h.left.1 u hu)).1 hat
      (hub.trans hab.symm)
    have hV := rename_injective hg (mem_smallSets.mp (h.right.1 v hv)).1 hat
      (hvb.trans hab.symm)
    exact h.apart a ha (hU ▸ hu) (hV ▸ hv)

def PinnedPaired (seed : List ℕ) : Prop :=
  ∃ L R : Set ℕ, PairedSystems L R ∧ Pins (topLink 13 L) seed

theorem normalize_paired (hcheck : checkSecondWords = true) (h : HasPairedLinks) :
    PinnedPaired seed5 ∨ PinnedPaired seed32 := by
  obtain ⟨L,R,hL,hR,heq,hdis⟩ := h
  have paired : PairedSystems L R := ⟨hL,hR,heq,hdis⟩
  have link : System 13 3 (topLink 13 L) :=
    topLink_system (n := 13) (r := 4) (by decide) hL
  obtain ⟨p,hp,hpinned⟩ := normalize_first link
  let L₁ := renameFamily (liftWord 13 p.symm).f L
  let R₁ := renameFamily (liftWord 13 p.symm).f R
  have hp' := PermWord.good_symm hp
  have pair₁ : PairedSystems L₁ R₁ := paired.rename hp'
  have hpin : Pins (topLink 13 L₁) firstSeeds := by
    intro b hb
    change b ∈ topLink 13 (renameFamily (liftWord 13 p.symm).f L)
    rw [topLink_rename hL hp']
    exact hpinned b hb
  have link₁ : System 13 3 (topLink 13 L₁) :=
    topLink_system (n := 13) (r := 4) (by decide) pair₁.left
  obtain ⟨i,q,hq,hqpinned⟩ := normalize_second_of_check link₁ hpin hcheck
  let L₂ := renameFamily (liftWord 13 q.symm).f L₁
  let R₂ := renameFamily (liftWord 13 q.symm).f R₁
  have hq' := PermWord.good_symm hq
  have pair₂ : PairedSystems L₂ R₂ := pair₁.rename hq'
  have hpins : Pins (topLink 13 L₂) (secondSeeds i) := by
    intro b hb
    change b ∈ topLink 13 (renameFamily (liftWord 13 q.symm).f L₁)
    rw [topLink_rename pair₁.left hq']
    exact hqpinned b hb
  have hout : PinnedPaired (secondSeeds i) := ⟨L₂,R₂,pair₂,hpins⟩
  by_cases hi : i = 0
  · exact Or.inl (by simpa only [secondSeeds,if_pos hi] using hout)
  · exact Or.inr (by simpa only [secondSeeds,if_neg hi] using hout)

end OMA.Erdos835Enumeration

namespace OMA.Erdos835Enumeration

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checkSecondWords_true : checkSecondWords = true := by decide +kernel

end OMA.Erdos835Enumeration

namespace OMA.Erdos835Enumeration

open Finset OMA.E835

def completions (n r : ℕ) (chosen : List ℕ) : List (List ℕ) :=
  let todo := (unchecked n r chosen).map fun t => (t, extensions n r t chosen)
  enumerate r (todo.length+1) todo chosen

theorem complete_system {n r : ℕ} {D : Set ℕ} (hD : System n r D) (hr : 0 < r)
    {chosen : List ℕ} (hchosen : ∀ b ∈ chosen, b ∈ D) :
    ∃ L ∈ completions n r chosen, D = {b | b ∈ L} := by
  let todo := (unchecked n r chosen).map fun t => (t, extensions n r t chosen)
  have hs (u : Column) (hu : u ∈ todo) :
      ∃ t ∈ unchecked n r chosen, u = (t, extensions n r t chosen) := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    exact ⟨t,ht,rfl⟩
  have hsub (u : Column) (hu : u ∈ todo) : u.1 ∈ smallSets n (r-1) := by
    obtain ⟨t,ht,rfl⟩ := hs u hu
    exact mem_maskList.mp (List.mem_filter.mp ht).1
  have hop (u : Column) (hu : u ∈ todo) (b) (hb : b ∈ D)
      (hub : contained u.1 b = true) : b ∈ u.2 := by
    obtain ⟨t,ht,rfl⟩ := hs u hu
    apply mem_extensions hr (mem_maskList.mp (List.mem_filter.mp ht).1) (hD.1 _ hb) hub
    apply List.all_eq_true.mpr
    intro c hc
    apply separated_of_system hD hb (hchosen c hc)
    intro e
    have hex : (chosen.any (contained t)) = true :=
      List.any_eq_true.mpr ⟨c,hc,e ▸ hub⟩
    simpa [hex] using (List.mem_filter.mp ht).2
  obtain ⟨L, hL, hLD, hcover, hchosenL⟩ :=
    enumerate_contains hD (Nat.lt_succ_self todo.length) hsub hop hchosen
  refine ⟨L, hL, ?_⟩
  ext b
  change b ∈ D ↔ b ∈ L
  refine ⟨?_, hLD b⟩
  intro hb
  obtain ⟨hbnd, hcard⟩ := mem_smallSets.mp (hD.1 b hb)
  obtain ⟨S,hS,hSc⟩ := exists_subset_card_eq (s := pointSet b) (n := r-1) (by omega)
  have hSt : blockCode S ∈ smallSets n (r-1) :=
    code_mem hSc (fun i hi => points_bounded hbnd (hS hi))
  have hsB : contained (blockCode S) b = true := contained_iff.mpr (by simpa using hS)
  have cover : ∃ a ∈ L, contained (blockCode S) a = true := by
    by_cases h : (chosen.any (contained (blockCode S))) = true
    · obtain ⟨a, ha, hsa⟩ := List.any_eq_true.mp h
      exact ⟨a, hchosenL a ha, hsa⟩
    · have ht : blockCode S ∈ unchecked n r chosen :=
        List.mem_filter.mpr ⟨mem_maskList.mpr hSt, by simpa using h⟩
      exact hcover _ (List.mem_map.mpr ⟨_, ht, rfl⟩)
  obtain ⟨a,ha,hsa⟩ := cover
  obtain ⟨z,_,hu⟩ := hD.2 _ hSt
  have he := (hu a ⟨hLD a ha,hsa⟩).trans (hu b ⟨hb,hsB⟩).symm
  exact he ▸ ha

def rep8 : List ℕ := [7, 25, 50, 76, 97, 194, 296, 385, 592, 644, 770, 1060, 1160, 1296, 1537, 2068, 2208, 2368, 2568, 3074, 4106, 4240, 4356, 4640, 5184, 6145]

def rep13 : List ℕ := [7, 25, 50, 97, 164, 194, 328, 385, 524, 656, 770, 1064, 1104, 1284, 1537, 2116, 2184, 2320, 2592, 3074, 4106, 4116, 4384, 4672, 5248, 6145]

def representative (i : ℕ) : List ℕ := if i = 0 then rep8 else rep13

def KnownRepresentative (D : Set ℕ) : Prop :=
  ∃ (i : ℕ) (p : PermWord), p.good 13 = true ∧
      renameFamily p.f D = {b | b ∈ representative i}

/-- The common point link of paired quadruple systems is a fixed STS model,
up to simultaneous relabeling of the two systems. -/
def WithKnownLink (i : ℕ) : Prop :=
  ∃ L R : Set ℕ, PairedSystems L R ∧ topLink 13 L = {b | b ∈ representative i}

/-- Once every triple system through a seed is classified, a pinned pair can be
relabeled so that its common link is one of the two explicit models. -/
theorem withKnownLink_of_classified {seed : List ℕ}
    (hclass : ∀ D : Set ℕ, System 13 3 D → Pins D seed → KnownRepresentative D)
    (hseed : PinnedPaired seed) :
    WithKnownLink 0 ∨ WithKnownLink 1 := by
  obtain ⟨L,R,hpair,hpin⟩ := hseed
  obtain ⟨i,p,hp,hlink⟩ :=
    hclass _ (topLink_system (n:=13) (r:=4) (by decide) hpair.left) hpin
  let L' := renameFamily (liftWord 13 p).f L
  let R' := renameFamily (liftWord 13 p).f R
  have hrelabeled : PairedSystems L' R' := hpair.rename hp
  have hactual : topLink 13 L' = {b | b ∈ representative i} := by
    rw [topLink_rename hpair.left hp]
    exact hlink
  by_cases hi : i = 0
  · subst i
    exact Or.inl ⟨L',R',hrelabeled,hactual⟩
  · have hrep : representative i = representative 1 := by
      unfold representative
      rw [if_neg hi, if_neg Nat.one_ne_zero]
    exact Or.inr ⟨L',R',hrelabeled,by rw [← hrep]; exact hactual⟩

end OMA.Erdos835Enumeration

namespace OMA.Erdos835Overlap

def check (models : List (List ℕ × List ℕ)) : Bool :=
  (models.all fun M => M.2.all fun b => b < 8192 && M.1.contains b) &&
  models.all fun L => models.all fun R => L.2.any R.2.contains

theorem overlap_of_check {models : List (List ℕ × List ℕ)} (h : check models = true)
    {L R : List ℕ × List ℕ} (hL : L ∈ models) (hR : R ∈ models) :
    ∃ b < 2^13, b ∈ L.1 ∧ b ∈ R.1 := by
  obtain ⟨hsub,hall⟩ := Bool.and_eq_true_iff.mp h
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hall L hL) R hR
  obtain ⟨b, hbL, hbR⟩ := List.any_eq_true.mp hh
  have hbR' := List.contains_iff_mem.mp hbR
  have hl := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp hsub L hL) b hbL)
  have hr := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp hsub R hR) b hbR')
  exact ⟨b, of_decide_eq_true hl.1, List.contains_iff_mem.mp hl.2, List.contains_iff_mem.mp hr.2⟩

def models8 : List (List ℕ × List ℕ) := [
  ([43, 53, 150, 172, 197, 240, 275, 294, 330, 340, 408, 540, 585, 610, 650, 673, 773, 816, 960, 1038, 1091, 1112, 1169, 1186, 1289, 1376, 1412, 1554, 1576, 1604, 2074, 2118, 2129, 2152, 2185, 2316, 2337, 2434, 2563, 2596, 2704, 3077, 3120, 3264, 3840, 4109, 4152, 4178, 4196, 4227, 4296, 4417, 4512, 4614, 4625, 4872, 5140, 5153, 5378, 5760, 6178, 6276, 6416, 6720, 7176], [197, 540, 610, 1169, 2118, 2337, 3120, 4614]),
  ([43, 116, 141, 147, 166, 216, 270, 329, 338, 404, 480, 534, 568, 581, 586, 673, 785, 804, 904, 1045, 1050, 1091, 1128, 1200, 1313, 1348, 1410, 1548, 1570, 1728, 2092, 2097, 2118, 2186, 2241, 2309, 2328, 2338, 2563, 2656, 2704, 3081, 3152, 3204, 3840, 4124, 4133, 4177, 4194, 4264, 4292, 4355, 4400, 4617, 4738, 4928, 5126, 5249, 5384, 5648, 6162, 6216, 6528, 6660, 7200], [147, 404, 785, 904, 1128, 1410, 2118, 2309, 4292]),
  ([43, 116, 156, 177, 201, 270, 277, 344, 354, 402, 420, 534, 549, 568, 579, 650, 736, 777, 836, 1050, 1094, 1105, 1128, 1157, 1186, 1283, 1472, 1548, 1680, 1824, 2067, 2092, 2117, 2122, 2182, 2256, 2337, 2440, 2594, 2689, 2832, 3081, 3120, 3332, 3648, 4109, 4134, 4178, 4227, 4264, 4292, 4400, 4417, 4625, 4680, 4992, 5140, 5153, 5384, 5634, 6168, 6240, 6402, 6660, 7296], [201, 420, 1128, 2337, 2440, 3120, 4292, 4680, 6240]),
  ([75, 85, 141, 170, 180, 216, 284, 305, 338, 356, 390, 538, 550, 553, 643, 736, 773, 840, 912, 1046, 1059, 1128, 1169, 1220, 1290, 1345, 1440, 1548, 1584, 1602, 2062, 2085, 2104, 2146, 2194, 2241, 2307, 2440, 2577, 2628, 2848, 3081, 3152, 3332, 3712, 4115, 4140, 4166, 4208, 4257, 4361, 4386, 4544, 4628, 4673, 4744, 5125, 5144, 5250, 5888, 6216, 6276, 6416, 6658, 7200], [390, 1046, 1128, 1169, 2104, 2440, 2628, 4361, 5144]),
  ([75, 116, 154, 163, 172, 269, 275, 294, 344, 404, 480, 526, 533, 553, 610, 688, 705, 836, 904, 1052, 1066, 1073, 1094, 1157, 1232, 1345, 1410, 1554, 1608, 1824, 2104, 2117, 2130, 2182, 2193, 2248, 2314, 2337, 2563, 2596, 2832, 3081, 3168, 3332, 3712, 4118, 4133, 4177, 4200, 4233, 4292, 4400, 4418, 4632, 4738, 4865, 5123, 5280, 5384, 5636, 6156, 6178, 6528, 6720, 7184], [269, 404, 610, 904, 1410, 2104, 2193, 2337, 4292]),
  ([75, 116, 149, 154, 166, 232, 278, 291, 325, 396, 464, 526, 549, 568, 610, 649, 785, 840, 928, 1052, 1065, 1094, 1105, 1155, 1200, 1290, 1376, 1554, 1728, 1796, 2061, 2090, 2097, 2130, 2241, 2328, 2340, 2434, 2563, 2628, 2704, 3144, 3204, 3329, 3616, 4115, 4140, 4184, 4257, 4292, 4361, 4400, 4418, 4628, 4673, 4738, 5125, 5154, 5504, 5640, 6150, 6240, 6280, 6912, 7184], [291, 464, 610, 785, 2628, 4292, 4361, 5154, 6240]),
  ([60, 85, 102, 139, 165, 240, 270, 291, 338, 404, 456, 525, 561, 586, 658, 680, 792, 804, 833, 1050, 1091, 1128, 1158, 1169, 1289, 1348, 1440, 1556, 1570, 1728, 2067, 2090, 2121, 2200, 2244, 2309, 2352, 2434, 2566, 2656, 2689, 3084, 3105, 3152, 3840, 4118, 4137, 4184, 4236, 4258, 4289, 4369, 4448, 4611, 4676, 4992, 5125, 5168, 5378, 5640, 6180, 6210, 6408, 6672, 7296], [139, 291, 404, 833, 1128, 1169, 1556, 2309]),
  ([30, 45, 106, 139, 177, 212, 308, 325, 338, 390, 408, 480, 547, 585, 612, 658, 680, 780, 785, 1080, 1094, 1105, 1157, 1186, 1283, 1352, 1546, 1556, 1728, 1824, 2067, 2086, 2136, 2188, 2241, 2314, 2337, 2565, 2608, 2626, 2944, 3081, 3168, 3216, 3332, 4117, 4163, 4208, 4260, 4296, 4361, 4386, 4614, 4632, 4737, 4928, 5132, 5138, 5153, 5504, 6184, 6212, 6274, 6416, 7680], [139, 390, 785, 1546, 1556, 2086, 2136, 2337, 4361, 4614]),
  ([46, 53, 139, 150, 184, 209, 282, 329, 340, 354, 420, 540, 553, 579, 612, 674, 712, 773, 912, 1043, 1094, 1112, 1157, 1248, 1292, 1313, 1410, 1546, 1584, 1856, 2061, 2083, 2122, 2160, 2244, 2310, 2321, 2440, 2578, 2689, 2848, 3112, 3137, 3216, 3588, 4165, 4178, 4200, 4236, 4257, 4355, 4400, 4544, 4614, 4625, 4872, 5129, 5140, 5154, 5760, 6168, 6180, 6274, 6720, 7424], [139, 420, 540, 1410, 1546, 2440, 4614, 5154]),
  ([85, 90, 142, 163, 180, 232, 267, 284, 293, 326, 464, 525, 550, 568, 658, 705, 785, 864, 904, 1046, 1065, 1091, 1136, 1169, 1314, 1352, 1412, 1546, 1604, 1696, 2067, 2090, 2121, 2148, 2181, 2200, 2352, 2434, 2593, 2626, 2820, 3084, 3264, 3329, 3600, 4140, 4145, 4194, 4233, 4292, 4370, 4417, 4512, 4611, 4628, 4680, 5125, 5144, 5250, 5888, 6150, 6224, 6408, 6784, 7200], [267, 464, 785, 904, 1046, 1169, 1546, 4292, 4680, 5144]),
  ([30, 83, 106, 172, 177, 212, 267, 308, 325, 390, 408, 480, 549, 568, 582, 649, 674, 785, 840, 1059, 1097, 1136, 1157, 1170, 1292, 1346, 1546, 1556, 1728, 1824, 2061, 2086, 2136, 2186, 2241, 2322, 2337, 2563, 2656, 2704, 2820, 3089, 3112, 3140, 3456, 4117, 4137, 4196, 4227, 4296, 4386, 4432, 4620, 4626, 4673, 4992, 5126, 5144, 5280, 5377, 6192, 6210, 6276, 6408, 7680], [267, 390, 785, 1546, 1556, 2086, 2136, 2337, 5144]),
  ([53, 86, 120, 154, 172, 201, 267, 337, 356, 404, 418, 526, 553, 610, 643, 688, 773, 792, 960, 1043, 1066, 1093, 1158, 1185, 1232, 1292, 1346, 1556, 1608, 1824, 2061, 2083, 2122, 2193, 2244, 2310, 2352, 2440, 2578, 2596, 2625, 3096, 3168, 3329, 3712, 4124, 4134, 4163, 4229, 4320, 4370, 4385, 4424, 4625, 4676, 4744, 5129, 5168, 5504, 5634, 6184, 6224, 6274, 6912, 7172], [201, 267, 404, 610, 1185, 1556, 2193, 2440]),
  ([45, 120, 142, 163, 180, 197, 278, 330, 337, 356, 408, 523, 540, 561, 610, 658, 712, 773, 928, 1050, 1091, 1108, 1169, 1248, 1289, 1314, 1412, 1542, 1576, 1856, 2067, 2090, 2118, 2185, 2256, 2316, 2337, 2434, 2596, 2625, 2832, 3077, 3120, 3144, 3712, 4117, 4134, 4169, 4178, 4264, 4355, 4400, 4544, 4676, 4737, 4872, 5132, 5153, 5250, 5648, 6168, 6240, 6276, 6658, 7424], [197, 540, 610, 1169, 2118, 2337, 3120, 6240]),
  ([102, 149, 154, 172, 240, 269, 278, 291, 330, 337, 452, 523, 540, 549, 616, 674, 705, 816, 904, 1038, 1043, 1080, 1097, 1108, 1185, 1376, 1410, 1602, 1680, 1796, 2090, 2097, 2115, 2136, 2182, 2185, 2340, 2448, 2578, 2628, 2817, 3077, 3264, 3336, 3616, 4137, 4148, 4165, 4178, 4227, 4296, 4376, 4512, 4614, 4625, 4928, 5154, 5252, 5377, 5640, 6156, 6240, 6402, 6784, 7184], [269, 291, 540, 904, 1185, 1410, 2136, 2628, 4614, 5154, 6240]),
  ([45, 90, 142, 177, 201, 212, 284, 291, 326, 368, 402, 420, 523, 533, 568, 612, 674, 833, 904, 1046, 1066, 1105, 1155, 1248, 1285, 1352, 1548, 1602, 1680, 1824, 2086, 2115, 2152, 2181, 2200, 2314, 2321, 2578, 2593, 2752, 2820, 3081, 3120, 3140, 3456, 4115, 4148, 4165, 4194, 4264, 4361, 4544, 4614, 4680, 4737, 4880, 5144, 5153, 5252, 5378, 6156, 6224, 6274, 6432, 7680], [201, 291, 420, 833, 904, 1046, 2086, 3120, 4361, 4614, 4680, 5144]),
  ([86, 120, 147, 170, 180, 197, 269, 282, 305, 356, 390, 456, 523, 556, 610, 664, 673, 788, 833, 1038, 1045, 1059, 1097, 1232, 1346, 1440, 1584, 1604, 1666, 1800, 2086, 2089, 2122, 2129, 2188, 2307, 2448, 2565, 2578, 2752, 2848, 3096, 3168, 3201, 3332, 4124, 4133, 4163, 4233, 4320, 4386, 4432, 4614, 4625, 4680, 4992, 5138, 5160, 5252, 5377, 6192, 6212, 6274, 6408, 7680], [147, 197, 269, 390, 610, 833, 2086, 4614, 4680]),
  ([106, 116, 142, 149, 184, 201, 275, 293, 326, 344, 418, 523, 556, 561, 658, 736, 788, 833, 904, 1037, 1046, 1091, 1185, 1232, 1290, 1376, 1412, 1560, 1570, 1604, 2074, 2086, 2089, 2129, 2179, 2244, 2316, 2448, 2565, 2626, 2848, 3120, 3144, 3329, 3712, 4124, 4131, 4165, 4178, 4260, 4361, 4400, 4544, 4614, 4680, 4737, 5137, 5160, 5250, 5888, 6240, 6280, 6402, 6672, 7172], [201, 833, 904, 1046, 1185, 2086, 3120, 4361, 4614, 4680, 6240]),
  ([46, 83, 150, 184, 201, 228, 282, 291, 308, 325, 396, 464, 540, 549, 586, 657, 674, 777, 864, 1035, 1045, 1094, 1136, 1185, 1352, 1410, 1554, 1576, 1728, 1796, 2089, 2136, 2146, 2181, 2186, 2310, 2321, 2563, 2608, 2628, 2944, 3084, 3137, 3216, 3360, 4109, 4145, 4180, 4200, 4227, 4418, 4512, 4614, 4673, 4744, 4880, 5144, 5154, 5252, 5377, 6162, 6180, 6336, 6408, 7680], [201, 291, 464, 540, 1185, 1410, 2136, 2628, 4614, 5144, 5154]),
  ([106, 116, 141, 166, 184, 209, 277, 282, 291, 326, 456, 531, 540, 553, 650, 736, 804, 833, 912, 1035, 1093, 1106, 1172, 1185, 1292, 1376, 1410, 1542, 1584, 1608, 2062, 2085, 2115, 2136, 2194, 2313, 2352, 2436, 2594, 2628, 2689, 3089, 3112, 3264, 3840, 4118, 4140, 4145, 4169, 4227, 4292, 4432, 4512, 4613, 4674, 4872, 5144, 5154, 5377, 5760, 6240, 6280, 6402, 6672, 7172], [291, 540, 833, 1185, 1410, 2136, 2628, 4292, 5144, 5154, 6240]),
  ([60, 102, 142, 147, 197, 240, 269, 305, 330, 340, 408, 418, 533, 538, 547, 585, 680, 804, 960, 1035, 1106, 1128, 1172, 1185, 1286, 1345, 1584, 1604, 1666, 1800, 2085, 2090, 2115, 2136, 2185, 2322, 2436, 2566, 2656, 2704, 2817, 3084, 3089, 3264, 3360, 4118, 4137, 4177, 4260, 4296, 4355, 4448, 4620, 4674, 4737, 4880, 5125, 5144, 5154, 5504, 6192, 6212, 6274, 6408, 7680], [147, 197, 269, 1128, 1185, 2136, 5144, 5154]),
  ([120, 147, 156, 165, 170, 201, 270, 277, 338, 356, 432, 525, 538, 547, 564, 582, 736, 833, 904, 1035, 1046, 1105, 1122, 1220, 1313, 1352, 1410, 1576, 1680, 1796, 2086, 2089, 2117, 2122, 2256, 2307, 2328, 2436, 2577, 2690, 2848, 3084, 3120, 3201, 3648, 4140, 4145, 4163, 4180, 4230, 4361, 4386, 4544, 4680, 4737, 4880, 5125, 5144, 5280, 5634, 6162, 6240, 6280, 6660, 7424], [147, 201, 833, 904, 1046, 1410, 2086, 3120, 4361, 4680, 5144, 6240]),
  ([83, 102, 156, 165, 170, 240, 282, 305, 329, 340, 390, 526, 553, 564, 643, 712, 773, 864, 912, 1035, 1046, 1093, 1128, 1169, 1292, 1314, 1472, 1560, 1602, 1696, 2061, 2104, 2122, 2194, 2241, 2307, 2340, 2440, 2577, 2594, 2628, 3105, 3152, 3204, 3840, 4117, 4131, 4140, 4184, 4233, 4292, 4418, 4512, 4626, 4673, 4872, 5168, 5250, 5377, 5636, 6150, 6240, 6416, 6784, 7176], [390, 1046, 1128, 1169, 2104, 2440, 2628, 4292, 6240]),
  ([60, 85, 154, 163, 201, 228, 270, 305, 344, 354, 404, 525, 531, 554, 582, 688, 804, 833, 904, 1046, 1065, 1098, 1157, 1232, 1283, 1348, 1440, 1560, 1632, 1666, 2059, 2086, 2130, 2152, 2188, 2193, 2309, 2434, 2593, 2752, 2832, 3120, 3137, 3336, 3588, 4133, 4163, 4208, 4230, 4264, 4361, 4370, 4544, 4628, 4680, 4737, 5132, 5137, 5154, 5888, 6168, 6212, 6432, 6658, 7296], [201, 404, 833, 904, 1046, 2086, 2193, 2309, 3120, 4361, 4680, 5154]),
  ([30, 45, 83, 170, 197, 240, 291, 330, 340, 408, 420, 533, 550, 616, 649, 658, 780, 816, 833, 1073, 1112, 1122, 1155, 1172, 1286, 1289, 1472, 1546, 1604, 1696, 2059, 2104, 2148, 2182, 2193, 2248, 2309, 2322, 2593, 2626, 2944, 3084, 3137, 3360, 3600, 4148, 4166, 4169, 4236, 4257, 4369, 4448, 4482, 4611, 4632, 4800, 5125, 5138, 5160, 5888, 6178, 6224, 6408, 6660, 7296], [197, 291, 420, 833, 1546, 2104, 2193, 2309]),
  ([53, 86, 154, 166, 197, 232, 270, 291, 329, 368, 404, 540, 554, 579, 649, 688, 785, 804, 960, 1037, 1043, 1080, 1098, 1185, 1232, 1348, 1410, 1542, 1632, 1800, 2059, 2092, 2136, 2146, 2193, 2309, 2322, 2440, 2593, 2628, 2690, 3137, 3204, 3360, 3600, 4137, 4177, 4196, 4227, 4236, 4376, 4418, 4512, 4613, 4626, 4680, 5140, 5154, 5377, 5760, 6150, 6192, 6336, 6912, 7176], [197, 291, 404, 540, 785, 1185, 1410, 2136, 2193, 2309, 2440, 2628, 4680, 5154]),
  ([30, 45, 83, 170, 180, 201, 305, 330, 356, 390, 464, 550, 581, 616, 643, 664, 777, 788, 928, 1045, 1112, 1122, 1170, 1185, 1220, 1283, 1292, 1546, 1584, 1856, 2059, 2118, 2160, 2188, 2193, 2309, 2328, 2338, 2578, 2593, 2752, 3112, 3137, 3456, 3588, 4131, 4152, 4180, 4229, 4320, 4370, 4417, 4488, 4620, 4625, 4674, 5126, 5129, 5408, 5760, 6180, 6216, 6274, 6912, 7184], [201, 390, 464, 1185, 1546, 2118, 2193, 2309])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem models8_checked : check models8 = true := by decide +kernel

def models13 : List (List ℕ × List ℕ) := [
  ([43, 78, 116, 147, 184, 197, 277, 300, 338, 394, 480, 534, 549, 600, 610, 649, 816, 833, 900, 1052, 1073, 1091, 1158, 1224, 1289, 1314, 1424, 1546, 1604, 1696, 2061, 2074, 2129, 2152, 2196, 2210, 2310, 2337, 2563, 2752, 2824, 3108, 3201, 3392, 3600, 4134, 4169, 4236, 4257, 4304, 4355, 4376, 4420, 4625, 4648, 4738, 5125, 5138, 5216, 5888, 6192, 6210, 6528, 6660, 7176], [338, 549, 600, 833, 900, 1052, 1091, 1314, 1424, 1604, 1696, 2061, 2152, 2196, 2824, 4376, 5125, 5138]),
  ([43, 77, 86, 142, 149, 275, 300, 368, 408, 418, 452, 550, 568, 586, 593, 649, 736, 788, 801, 1052, 1061, 1122, 1155, 1200, 1224, 1290, 1345, 1554, 1604, 1920, 2074, 2100, 2115, 2152, 2209, 2256, 2310, 2313, 2565, 2690, 2880, 3089, 3204, 3360, 3592, 4145, 4184, 4196, 4242, 4264, 4289, 4357, 4418, 4611, 4740, 4872, 5126, 5129, 5392, 5664, 6156, 6178, 6528, 6672, 7232], [77, 149, 568, 788, 801, 1052, 1061, 1155, 1200, 1290, 1604, 2100, 2152, 2256, 2690, 2880, 3360, 4196, 4289, 6672]),
  ([43, 92, 149, 154, 201, 240, 269, 312, 338, 356, 390, 531, 550, 581, 586, 680, 788, 801, 960, 1038, 1076, 1091, 1185, 1220, 1297, 1314, 1416, 1560, 1632, 1666, 2070, 2092, 2097, 2146, 2179, 2314, 2369, 2464, 2569, 2640, 2692, 3077, 3144, 3216, 3840, 4133, 4166, 4177, 4200, 4236, 4258, 4355, 4496, 4656, 4737, 4872, 5129, 5138, 5440, 5636, 6168, 6336, 6404, 6658, 7200], [149, 154, 269, 338, 356, 531, 788, 801, 1038, 1076, 1091, 1314, 2569, 4166, 4258, 5138]),
  ([43, 78, 116, 141, 147, 312, 325, 338, 394, 404, 480, 534, 561, 600, 610, 680, 705, 777, 804, 1052, 1061, 1091, 1158, 1200, 1224, 1297, 1314, 1546, 1604, 1920, 2069, 2074, 2092, 2121, 2210, 2256, 2310, 2337, 2563, 2692, 2880, 3168, 3201, 3336, 3600, 4134, 4177, 4200, 4248, 4257, 4292, 4355, 4364, 4613, 4738, 4880, 5129, 5138, 5440, 5664, 6192, 6210, 6528, 6664, 7172], [325, 338, 600, 1052, 1061, 1091, 1200, 1314, 1604, 2256, 2880, 3168, 5138]),
  ([43, 77, 86, 142, 177, 232, 282, 337, 356, 404, 418, 531, 564, 600, 610, 649, 708, 773, 808, 1052, 1061, 1098, 1170, 1217, 1283, 1328, 1416, 1542, 1696, 1856, 2069, 2086, 2104, 2179, 2256, 2316, 2337, 2370, 2570, 2625, 2944, 3081, 3168, 3204, 3600, 4140, 4163, 4208, 4229, 4248, 4358, 4361, 4544, 4641, 4738, 4880, 5137, 5154, 5188, 5640, 6162, 6216, 6304, 6660, 7424], [77, 177, 232, 356, 531, 600, 1052, 1061, 1696, 2086, 2256, 3168, 4208, 5640, 6216, 7424]),
  ([43, 78, 85, 150, 184, 201, 305, 338, 356, 396, 418, 538, 549, 624, 643, 708, 788, 808, 833, 1037, 1076, 1122, 1162, 1169, 1283, 1304, 1472, 1542, 1608, 1696, 2067, 2076, 2086, 2152, 2209, 2256, 2309, 2314, 2569, 2626, 2944, 3137, 3204, 3360, 3600, 4140, 4163, 4184, 4229, 4320, 4358, 4361, 4496, 4625, 4642, 4744, 5138, 5153, 5188, 5888, 6192, 6274, 6464, 6660, 7176], [85, 305, 338, 356, 396, 538, 549, 624, 788, 833, 1076, 1472, 1696, 2086, 2152, 2256, 2309, 2569, 2626, 3360, 4744, 5138]),
  ([43, 78, 116, 154, 209, 232, 278, 305, 325, 396, 418, 533, 568, 610, 643, 708, 777, 804, 848, 1052, 1061, 1091, 1158, 1161, 1290, 1376, 1424, 1554, 1608, 1696, 2061, 2067, 2086, 2136, 2196, 2209, 2344, 2370, 2570, 2625, 2944, 3120, 3264, 3329, 3588, 4140, 4169, 4178, 4229, 4272, 4355, 4376, 4544, 4614, 4641, 4744, 5137, 5154, 5188, 5888, 6240, 6274, 6404, 6672, 7176], [154, 232, 278, 305, 325, 396, 568, 1052, 1061, 1091, 1161, 1290, 1424, 1696, 2061, 2086, 2196, 4178, 4376, 4744, 6672]),
  ([46, 75, 116, 149, 184, 204, 269, 278, 305, 354, 394, 464, 531, 549, 600, 674, 705, 808, 836, 1052, 1059, 1094, 1161, 1170, 1345, 1440, 1546, 1632, 1668, 1808, 2074, 2129, 2152, 2182, 2209, 2307, 2340, 2569, 2580, 2626, 2944, 3077, 3120, 3264, 3336, 4137, 4165, 4178, 4227, 4320, 4376, 4484, 4614, 4656, 4744, 4865, 5137, 5156, 5192, 5378, 6156, 6178, 6288, 6464, 7680], [75, 149, 269, 278, 305, 531, 549, 600, 1052, 1161, 2152, 2307, 2569, 2626, 4137, 4178, 4376, 4744]),
  ([60, 75, 86, 141, 170, 240, 270, 277, 297, 356, 402, 531, 550, 600, 673, 708, 816, 833, 904, 1059, 1093, 1158, 1169, 1224, 1304, 1346, 1440, 1546, 1556, 1632, 2074, 2085, 2129, 2152, 2179, 2196, 2338, 2496, 2569, 2626, 2820, 3084, 3120, 3329, 3712, 4145, 4172, 4194, 4248, 4289, 4355, 4432, 4484, 4613, 4648, 4738, 5129, 5138, 5156, 5888, 6150, 6304, 6408, 6672, 7232], [75, 170, 356, 531, 600, 673, 833, 1346, 2152, 2196, 2569, 2626, 3712, 4289, 5138, 6672]),
  ([30, 75, 116, 170, 177, 204, 291, 300, 325, 338, 404, 533, 553, 582, 600, 643, 736, 816, 904, 1037, 1122, 1158, 1176, 1217, 1290, 1297, 1440, 1554, 1572, 1856, 2067, 2086, 2104, 2181, 2256, 2313, 2400, 2434, 2570, 2625, 2820, 3092, 3105, 3144, 3712, 4133, 4177, 4200, 4233, 4242, 4358, 4376, 4544, 4642, 4740, 4865, 5123, 5168, 5188, 5640, 6156, 6210, 6304, 6672, 7424], [75, 170, 177, 291, 325, 338, 582, 600, 1290, 2086, 2256, 2434, 3712, 4376, 5640, 6672, 7424]),
  ([45, 75, 92, 150, 177, 232, 298, 308, 326, 337, 396, 547, 594, 612, 650, 705, 773, 792, 928, 1045, 1050, 1161, 1186, 1220, 1283, 1376, 1424, 1542, 1584, 1608, 2062, 2067, 2104, 2146, 2181, 2256, 2337, 2434, 2569, 2580, 2880, 3108, 3137, 3336, 3712, 4134, 4165, 4208, 4227, 4248, 4361, 4370, 4544, 4625, 4648, 4740, 5132, 5153, 5186, 5888, 6216, 6304, 6404, 6658, 7184], [45, 75, 177, 232, 396, 1161, 1424, 2062, 2256, 2434, 2569, 2880, 3712, 4208, 6216]),
  ([75, 92, 150, 163, 232, 269, 298, 308, 326, 337, 408, 533, 568, 594, 612, 650, 705, 801, 900, 1038, 1043, 1061, 1161, 1200, 1220, 1376, 1410, 1570, 1608, 1808, 2074, 2092, 2097, 2146, 2181, 2256, 2307, 2464, 2566, 2569, 2880, 3092, 3137, 3336, 3712, 4134, 4137, 4165, 4208, 4236, 4241, 4370, 4544, 4611, 4768, 4872, 5144, 5186, 5377, 5636, 6216, 6274, 6404, 6672, 7200], [75, 232, 269, 568, 801, 900, 1038, 1043, 1061, 1161, 1200, 2256, 2307, 2569, 2880, 3712, 4137, 4208, 6216, 6672]),
  ([75, 108, 154, 177, 212, 278, 293, 312, 337, 354, 396, 533, 554, 582, 624, 643, 712, 777, 928, 1052, 1059, 1093, 1158, 1161, 1248, 1290, 1424, 1554, 1572, 1856, 2062, 2089, 2100, 2130, 2181, 2210, 2307, 2496, 2584, 2625, 2820, 3089, 3144, 3360, 3712, 4109, 4115, 4134, 4184, 4264, 4289, 4420, 4482, 4641, 4740, 4880, 5168, 5186, 5377, 5640, 6240, 6288, 6408, 6658, 7172], [75, 154, 177, 278, 396, 554, 582, 624, 1052, 1161, 1290, 1424, 2062, 2100, 2307, 3360, 3712, 4289, 5640]),
  ([60, 75, 102, 149, 169, 216, 282, 305, 340, 396, 418, 531, 554, 581, 624, 646, 777, 804, 960, 1046, 1061, 1100, 1162, 1217, 1283, 1376, 1424, 1560, 1602, 1696, 2062, 2083, 2129, 2194, 2272, 2309, 2344, 2370, 2580, 2632, 2689, 3081, 3120, 3204, 3840, 4109, 4178, 4200, 4227, 4272, 4292, 4358, 4417, 4641, 4744, 4880, 5137, 5154, 5384, 5636, 6168, 6180, 6528, 6658, 7232], [75, 149, 216, 305, 396, 531, 554, 624, 646, 1061, 1424, 1696, 2062, 2083, 2309, 4178, 4744]),
  ([53, 75, 108, 142, 169, 212, 284, 291, 326, 368, 402, 531, 554, 600, 645, 736, 804, 833, 904, 1037, 1046, 1122, 1176, 1217, 1290, 1297, 1440, 1584, 1604, 1666, 2074, 2086, 2129, 2179, 2224, 2309, 2344, 2496, 2569, 2580, 2626, 3105, 3144, 3204, 3840, 4152, 4165, 4178, 4241, 4258, 4296, 4361, 4484, 4614, 4641, 4880, 5123, 5156, 5440, 5640, 6156, 6240, 6402, 6784, 7184], [75, 284, 291, 531, 554, 600, 833, 1290, 1604, 2086, 2309, 2569, 2626, 4178, 4258, 5640]),
  ([60, 75, 85, 150, 169, 216, 270, 305, 338, 356, 418, 549, 554, 624, 643, 708, 788, 833, 904, 1043, 1062, 1100, 1157, 1162, 1248, 1289, 1424, 1560, 1602, 1824, 2061, 2074, 2146, 2224, 2241, 2307, 2344, 2436, 2566, 2577, 2632, 3092, 3105, 3392, 3712, 4131, 4166, 4200, 4236, 4241, 4357, 4376, 4544, 4617, 4626, 4768, 5168, 5185, 5378, 5636, 6180, 6224, 6274, 6912, 7176], [75, 85, 216, 305, 338, 356, 549, 554, 624, 788, 833, 1043, 1062, 1424, 1824, 2061, 2307, 2577, 3712, 4131, 4166, 4376]),
  ([45, 75, 86, 156, 177, 232, 294, 312, 325, 394, 464, 531, 554, 600, 612, 646, 705, 788, 801, 1038, 1045, 1122, 1155, 1220, 1289, 1298, 1440, 1584, 1672, 1856, 2074, 2100, 2129, 2181, 2210, 2307, 2316, 2400, 2569, 2626, 2944, 3105, 3144, 3216, 3588, 4131, 4172, 4208, 4233, 4242, 4369, 4418, 4484, 4613, 4768, 4872, 5144, 5156, 5185, 5634, 6150, 6184, 6336, 6672, 7424], [45, 75, 177, 232, 294, 325, 531, 554, 600, 646, 788, 801, 1038, 1155, 2100, 2307, 2569, 2626, 4131, 4208, 6672, 7424]),
  ([60, 75, 102, 163, 197, 216, 270, 277, 368, 402, 424, 538, 561, 596, 616, 646, 649, 804, 833, 1043, 1061, 1100, 1162, 1172, 1289, 1314, 1472, 1602, 1696, 1808, 2061, 2070, 2090, 2129, 2224, 2337, 2370, 2436, 2563, 2752, 2824, 3096, 3168, 3201, 3588, 4137, 4178, 4236, 4241, 4320, 4355, 4376, 4420, 4613, 4642, 4992, 5126, 5168, 5185, 5640, 6180, 6216, 6274, 6672, 7424], [75, 216, 538, 646, 833, 1043, 1061, 1314, 1472, 1696, 2061, 2824, 3168, 4137, 4178, 4376, 4992, 5640, 6216, 6672, 7424]),
  ([30, 75, 108, 149, 169, 216, 293, 312, 340, 354, 402, 547, 564, 582, 593, 650, 736, 777, 900, 1062, 1093, 1155, 1164, 1200, 1290, 1297, 1472, 1554, 1608, 1824, 2090, 2097, 2130, 2182, 2241, 2307, 2316, 2464, 2565, 2584, 2880, 3081, 3092, 3168, 3712, 4109, 4115, 4208, 4258, 4292, 4358, 4417, 4488, 4648, 4737, 4880, 5144, 5153, 5186, 5636, 6180, 6216, 6288, 6658, 7424], [75, 149, 216, 582, 900, 1062, 1155, 1200, 1290, 1472, 1824, 2307, 2880, 3168, 3712, 4208, 4258, 6216, 7424]),
  ([75, 85, 108, 169, 240, 270, 275, 308, 408, 418, 452, 534, 561, 600, 610, 645, 650, 808, 833, 1037, 1050, 1062, 1155, 1172, 1224, 1313, 1346, 1604, 1696, 1808, 2076, 2085, 2090, 2130, 2182, 2193, 2313, 2400, 2563, 2752, 2820, 3120, 3137, 3456, 3592, 4131, 4152, 4166, 4236, 4242, 4289, 4357, 4432, 4617, 4644, 4992, 5137, 5216, 5384, 5634, 6216, 6304, 6402, 6672, 7172], [75, 85, 600, 833, 1062, 1155, 1346, 1604, 1696, 4131, 4166, 4289, 4644, 4992, 6216, 6672]),
  ([45, 90, 102, 139, 156, 209, 278, 291, 368, 424, 452, 554, 561, 585, 596, 646, 736, 773, 792, 1043, 1076, 1100, 1157, 1186, 1290, 1345, 1424, 1602, 1672, 1824, 2062, 2069, 2115, 2152, 2224, 2313, 2340, 2434, 2578, 2689, 2880, 3096, 3105, 3264, 3588, 4152, 4165, 4242, 4257, 4296, 4364, 4369, 4418, 4611, 4644, 4992, 5126, 5129, 5216, 5648, 6178, 6224, 6276, 6664, 7424], [45, 278, 291, 554, 585, 646, 1043, 1076, 1290, 1424, 1824, 2062, 2152, 2434, 2880, 4644, 4992, 7424]),
  ([30, 85, 106, 139, 177, 204, 291, 300, 326, 368, 404, 549, 568, 585, 594, 646, 736, 785, 904, 1076, 1091, 1157, 1176, 1186, 1289, 1298, 1472, 1546, 1604, 1824, 2086, 2089, 2136, 2194, 2241, 2309, 2314, 2464, 2563, 2580, 2880, 3084, 3089, 3168, 3712, 4109, 4115, 4196, 4264, 4304, 4376, 4417, 4482, 4642, 4737, 4868, 5126, 5153, 5192, 5648, 6192, 6210, 6276, 6664, 7424], [85, 177, 291, 549, 568, 585, 646, 1076, 1091, 1472, 1604, 1824, 2086, 2309, 2880, 3168, 3712, 4196, 4376, 7424]),
  ([46, 83, 92, 139, 149, 232, 278, 291, 312, 356, 396, 464, 553, 581, 586, 624, 646, 785, 928, 1050, 1061, 1094, 1200, 1217, 1289, 1410, 1556, 1570, 1672, 1856, 2061, 2100, 2146, 2194, 2209, 2314, 2369, 2563, 2584, 2752, 2820, 3089, 3144, 3204, 3360, 4145, 4169, 4248, 4258, 4292, 4357, 4418, 4626, 4644, 4737, 4872, 5123, 5132, 5216, 5392, 6150, 6184, 6224, 6528, 7680], [149, 232, 278, 291, 356, 396, 624, 646, 1061, 1200, 2061, 2100, 3360, 4258, 4644]),
  ([78, 120, 139, 156, 209, 269, 291, 308, 338, 424, 452, 531, 549, 554, 596, 646, 736, 792, 833, 1046, 1073, 1097, 1124, 1157, 1186, 1290, 1424, 1602, 1672, 1824, 2069, 2074, 2086, 2089, 2115, 2224, 2400, 2434, 2632, 2689, 2820, 3084, 3264, 3329, 3600, 4140, 4165, 4194, 4242, 4257, 4296, 4358, 4369, 4617, 4656, 4992, 5123, 5144, 5440, 5636, 6224, 6276, 6408, 6658, 7200], [269, 291, 338, 531, 549, 554, 646, 833, 1290, 1424, 1824, 2086, 2434, 4992]),
  ([85, 108, 139, 177, 216, 270, 297, 308, 354, 402, 452, 534, 547, 586, 624, 645, 680, 792, 833, 1037, 1050, 1062, 1091, 1172, 1248, 1297, 1416, 1604, 1666, 1824, 2076, 2085, 2090, 2121, 2130, 2182, 2307, 2464, 2577, 2752, 2820, 3120, 3201, 3392, 3592, 4115, 4152, 4166, 4236, 4258, 4289, 4357, 4432, 4617, 4644, 4992, 5153, 5192, 5378, 5648, 6240, 6288, 6408, 6658, 7172], [85, 177, 216, 624, 833, 1062, 1091, 1604, 1824, 2307, 2577, 4166, 4258, 4289, 4644, 4992]),
  ([60, 77, 83, 139, 150, 232, 282, 293, 340, 354, 396, 432, 533, 554, 582, 624, 673, 777, 960, 1038, 1059, 1124, 1176, 1217, 1297, 1410, 1554, 1608, 1668, 1824, 2086, 2097, 2122, 2181, 2256, 2307, 2344, 2584, 2625, 2690, 2820, 3081, 3092, 3232, 3392, 4137, 4184, 4241, 4258, 4292, 4358, 4417, 4611, 4644, 4744, 4880, 5125, 5168, 5186, 5384, 6156, 6162, 6240, 6528, 7680], [77, 232, 396, 432, 554, 582, 624, 673, 1038, 1824, 2086, 2256, 2307, 2690, 4137, 4258, 4644, 4744, 5125]),
  ([53, 90, 108, 139, 156, 240, 269, 294, 323, 340, 402, 424, 534, 554, 585, 673, 708, 785, 864, 1059, 1093, 1158, 1169, 1224, 1290, 1328, 1560, 1572, 1602, 1920, 2062, 2067, 2104, 2146, 2241, 2337, 2436, 2565, 2640, 2690, 2824, 3081, 3092, 3232, 3392, 4137, 4166, 4177, 4229, 4258, 4376, 4544, 4611, 4656, 4744, 4868, 5132, 5138, 5216, 5377, 6180, 6216, 6288, 6402, 7680], [269, 294, 554, 585, 673, 1290, 2062, 2690, 2824, 4137, 4166, 4258, 4376, 4744, 5138, 6216]),
  ([30, 106, 139, 177, 212, 297, 308, 325, 338, 396, 418, 531, 549, 582, 585, 624, 680, 792, 960, 1062, 1091, 1100, 1157, 1176, 1248, 1290, 1297, 1556, 1666, 1824, 2069, 2083, 2092, 2136, 2194, 2241, 2310, 2400, 2570, 2692, 2817, 3081, 3120, 3456, 3648, 4109, 4152, 4177, 4196, 4230, 4296, 4355, 4496, 4642, 4737, 4868, 5138, 5153, 5440, 5640, 6210, 6304, 6408, 6672, 7172], [177, 325, 338, 396, 531, 549, 582, 585, 624, 1062, 1091, 1290, 1824, 2083, 4196, 5138, 5640, 6672]),
  ([30, 85, 106, 139, 184, 204, 269, 294, 305, 338, 404, 480, 531, 549, 600, 674, 705, 808, 836, 1076, 1094, 1097, 1170, 1185, 1283, 1416, 1546, 1632, 1668, 1808, 2083, 2092, 2160, 2182, 2193, 2314, 2369, 2569, 2580, 2626, 2944, 3077, 3096, 3264, 3360, 4137, 4163, 4196, 4229, 4304, 4376, 4482, 4614, 4656, 4744, 4865, 5132, 5137, 5154, 5440, 6162, 6216, 6304, 6404, 7680], [85, 269, 294, 305, 338, 531, 549, 600, 1076, 2083, 2569, 2626, 3360, 4137, 4196, 4376, 4744, 6216]),
  ([46, 83, 92, 139, 149, 232, 278, 297, 354, 432, 452, 538, 561, 585, 612, 674, 773, 848, 904, 1076, 1093, 1098, 1164, 1170, 1185, 1283, 1304, 1542, 1728, 1824, 2061, 2083, 2104, 2182, 2256, 2314, 2340, 2369, 2580, 2626, 2689, 3089, 3168, 3456, 3592, 4133, 4166, 4208, 4248, 4289, 4364, 4369, 4482, 4611, 4648, 4740, 5129, 5154, 5440, 5648, 6162, 6216, 6304, 6912, 7172], [149, 232, 278, 432, 538, 585, 1076, 1824, 2061, 2083, 2256, 2626, 3168, 4166, 4208, 4289, 6216]),
  ([53, 78, 139, 156, 209, 232, 275, 312, 340, 354, 390, 534, 554, 581, 600, 673, 777, 804, 960, 1037, 1050, 1062, 1091, 1200, 1220, 1313, 1416, 1632, 1666, 1808, 2083, 2092, 2121, 2160, 2194, 2309, 2314, 2464, 2577, 2626, 2692, 3092, 3201, 3392, 3592, 4137, 4178, 4196, 4229, 4258, 4364, 4417, 4496, 4611, 4656, 4744, 5137, 5192, 5378, 5636, 6150, 6168, 6336, 6912, 7200], [232, 554, 600, 673, 1062, 1091, 1200, 2083, 2309, 2577, 2626, 4137, 4178, 4196, 4258, 4744]),
  ([60, 102, 139, 150, 197, 216, 270, 305, 323, 340, 424, 533, 554, 585, 594, 673, 792, 864, 900, 1043, 1061, 1098, 1164, 1248, 1289, 1314, 1424, 1584, 1604, 1666, 2061, 2074, 2083, 2129, 2152, 2224, 2340, 2434, 2566, 2752, 2817, 3092, 3201, 3392, 3592, 4137, 4172, 4208, 4241, 4258, 4357, 4370, 4544, 4611, 4644, 4744, 5126, 5144, 5185, 5888, 6210, 6276, 6408, 6672, 7200], [216, 305, 554, 585, 673, 900, 1043, 1061, 1314, 1424, 1604, 2061, 2083, 2152, 2434, 4137, 4208, 4258, 4644, 4744, 6672]),
  ([60, 77, 83, 139, 212, 232, 278, 298, 305, 356, 408, 538, 553, 610, 646, 705, 773, 848, 928, 1045, 1062, 1098, 1164, 1170, 1185, 1283, 1472, 1584, 1604, 1800, 2062, 2085, 2160, 2193, 2210, 2313, 2370, 2436, 2563, 2580, 2632, 3096, 3137, 3360, 3712, 4131, 4166, 4184, 4229, 4272, 4364, 4417, 4482, 4625, 4644, 4744, 5129, 5216, 5392, 5634, 6162, 6184, 6336, 6912, 7172], [77, 232, 278, 305, 356, 538, 646, 1062, 1472, 1604, 2062, 3360, 3712, 4131, 4166, 4644, 4744]),
  ([46, 83, 92, 149, 163, 232, 267, 278, 312, 356, 396, 464, 549, 582, 585, 624, 650, 785, 928, 1050, 1093, 1158, 1161, 1200, 1313, 1346, 1556, 1570, 1728, 1800, 2089, 2100, 2122, 2194, 2241, 2309, 2338, 2563, 2584, 2692, 2880, 3084, 3089, 3168, 3456, 4109, 4145, 4194, 4248, 4292, 4417, 4482, 4626, 4648, 4737, 4868, 5123, 5156, 5192, 5392, 6150, 6224, 6304, 6408, 7680], [149, 232, 267, 278, 356, 396, 549, 582, 585, 624, 1161, 1200, 1346, 2100, 2309, 2880, 3168]),
  ([92, 102, 142, 163, 184, 197, 267, 300, 305, 338, 404, 533, 538, 553, 579, 624, 712, 836, 928, 1037, 1046, 1098, 1169, 1248, 1314, 1345, 1416, 1572, 1666, 1808, 2067, 2090, 2100, 2121, 2256, 2309, 2400, 2434, 2566, 2689, 2824, 3096, 3105, 3204, 3648, 4133, 4177, 4200, 4233, 4242, 4358, 4376, 4544, 4642, 4740, 4865, 5123, 5168, 5188, 5640, 6156, 6210, 6304, 6672, 7424], [267, 305, 338, 538, 624, 1314, 2100, 2256, 2309, 2434, 2824, 4376, 5640, 6672, 7424]),
  ([30, 77, 116, 170, 177, 216, 267, 277, 300, 338, 390, 480, 547, 582, 593, 616, 645, 816, 904, 1062, 1091, 1161, 1170, 1220, 1304, 1313, 1546, 1556, 1696, 1856, 2085, 2104, 2122, 2179, 2196, 2338, 2369, 2569, 2578, 2752, 2820, 3084, 3089, 3168, 3456, 4115, 4137, 4194, 4236, 4289, 4420, 4496, 4632, 4644, 4738, 4865, 5125, 5168, 5192, 5378, 6150, 6224, 6304, 6408, 7680], [77, 170, 177, 216, 267, 338, 582, 1062, 1091, 1161, 1696, 2196, 2569, 3168, 4137, 4289, 4644, 5125]),
  ([30, 116, 170, 204, 209, 267, 300, 305, 325, 354, 402, 550, 553, 579, 600, 645, 736, 788, 904, 1045, 1059, 1098, 1158, 1161, 1200, 1304, 1472, 1554, 1604, 1824, 2085, 2104, 2121, 2130, 2179, 2196, 2310, 2464, 2570, 2577, 2880, 3084, 3168, 3329, 3712, 4109, 4115, 4166, 4200, 4248, 4257, 4432, 4484, 4656, 4738, 4865, 5156, 5185, 5378, 5640, 6178, 6336, 6408, 6660, 7184], [170, 267, 305, 325, 600, 788, 1161, 1200, 1472, 1604, 1824, 2196, 2577, 2880, 3168, 3712, 4166, 5640]),
  ([53, 90, 108, 141, 240, 267, 284, 294, 325, 402, 424, 554, 579, 596, 646, 673, 712, 785, 864, 1046, 1059, 1097, 1162, 1169, 1220, 1328, 1346, 1560, 1572, 1920, 2062, 2104, 2129, 2146, 2179, 2196, 2337, 2496, 2569, 2578, 2820, 3077, 3232, 3336, 3648, 4115, 4137, 4166, 4248, 4258, 4289, 4432, 4484, 4613, 4656, 4872, 5132, 5216, 5377, 5634, 6180, 6216, 6402, 6784, 7184], [267, 284, 294, 325, 554, 646, 673, 1346, 2062, 2196, 2569, 4137, 4166, 4258, 4289, 6216]),
  ([45, 85, 106, 154, 177, 204, 267, 294, 338, 404, 480, 534, 585, 624, 643, 680, 792, 801, 836, 1043, 1052, 1094, 1157, 1186, 1328, 1345, 1416, 1546, 1572, 1728, 2062, 2083, 2100, 2136, 2241, 2309, 2344, 2434, 2577, 2626, 2692, 3081, 3168, 3216, 3840, 4152, 4163, 4196, 4230, 4233, 4304, 4364, 4369, 4613, 4642, 4992, 5153, 5192, 5378, 5648, 6162, 6304, 6464, 6664, 7172], [45, 85, 154, 177, 267, 294, 338, 585, 624, 801, 1043, 1052, 2062, 2083, 2100, 2309, 2434, 2577, 2626, 3168, 4196, 4992]),
  ([45, 86, 106, 147, 184, 204, 267, 284, 294, 337, 480, 533, 579, 600, 612, 650, 673, 816, 900, 1050, 1076, 1093, 1158, 1161, 1313, 1346, 1424, 1570, 1728, 1800, 2062, 2083, 2160, 2196, 2241, 2309, 2344, 2434, 2569, 2578, 2880, 3089, 3144, 3232, 3588, 4145, 4169, 4229, 4258, 4304, 4370, 4420, 4488, 4614, 4648, 4865, 5123, 5132, 5216, 5648, 6168, 6180, 6210, 6784, 7424], [45, 267, 284, 294, 600, 673, 900, 1076, 1161, 1346, 1424, 2062, 2083, 2196, 2309, 2434, 2569, 2880, 4258, 7424]),
  ([45, 86, 120, 156, 170, 197, 267, 305, 356, 390, 464, 531, 550, 586, 649, 736, 788, 808, 833, 1038, 1045, 1091, 1170, 1185, 1224, 1304, 1314, 1584, 1604, 1920, 2074, 2083, 2100, 2121, 2193, 2316, 2370, 2464, 2565, 2640, 2690, 3168, 3204, 3329, 3592, 4172, 4177, 4194, 4227, 4272, 4357, 4370, 4488, 4632, 4641, 4740, 5129, 5156, 5440, 5634, 6150, 6184, 6336, 6912, 7184], [45, 170, 267, 305, 356, 531, 788, 833, 1038, 1091, 1314, 1604, 2083, 2100, 2690, 3168]),
  ([45, 90, 116, 149, 170, 201, 267, 284, 294, 432, 452, 531, 568, 581, 610, 646, 801, 848, 904, 1046, 1091, 1100, 1176, 1185, 1297, 1376, 1410, 1546, 1572, 1728, 2062, 2083, 2129, 2194, 2272, 2309, 2344, 2370, 2580, 2632, 2689, 3081, 3120, 3204, 3840, 4145, 4166, 4200, 4227, 4236, 4304, 4370, 4417, 4617, 4768, 4868, 5125, 5154, 5384, 5648, 6168, 6180, 6528, 6658, 7232], [45, 149, 170, 267, 284, 294, 432, 531, 568, 646, 801, 1091, 2062, 2083, 2309, 4166, 5125]),
  ([45, 83, 92, 150, 170, 201, 267, 294, 368, 408, 452, 538, 561, 582, 616, 645, 788, 833, 928, 1045, 1098, 1124, 1155, 1164, 1200, 1298, 1313, 1570, 1728, 1800, 2062, 2083, 2100, 2193, 2272, 2309, 2344, 2370, 2569, 2640, 2690, 3096, 3137, 3456, 3588, 4152, 4165, 4194, 4257, 4304, 4364, 4369, 4482, 4611, 4644, 4744, 5126, 5129, 5440, 5648, 6162, 6216, 6276, 6912, 7200], [45, 170, 267, 294, 538, 582, 788, 833, 1155, 1200, 2062, 2083, 2100, 2309, 2569, 2690, 4644, 4744, 6216]),
  ([46, 85, 90, 147, 156, 232, 267, 305, 356, 390, 464, 549, 582, 624, 649, 674, 788, 808, 833, 1037, 1076, 1091, 1162, 1185, 1220, 1304, 1314, 1554, 1608, 1920, 2070, 2083, 2104, 2121, 2181, 2316, 2370, 2464, 2570, 2577, 2752, 3168, 3216, 3329, 3588, 4137, 4172, 4194, 4272, 4289, 4357, 4370, 4488, 4611, 4632, 4740, 5126, 5137, 5440, 5664, 6180, 6224, 6274, 6912, 7176], [85, 232, 267, 305, 356, 549, 582, 624, 788, 833, 1076, 1091, 1314, 2083, 2577, 3168, 4137, 4289]),
  ([86, 120, 149, 154, 204, 267, 284, 294, 305, 325, 424, 531, 553, 586, 612, 674, 705, 848, 900, 1038, 1061, 1097, 1122, 1155, 1200, 1298, 1472, 1556, 1672, 1824, 2061, 2090, 2100, 2115, 2209, 2256, 2400, 2434, 2566, 2584, 2817, 3089, 3204, 3336, 3648, 4131, 4140, 4177, 4230, 4233, 4320, 4418, 4496, 4613, 4656, 4872, 5144, 5188, 5377, 5634, 6162, 6216, 6404, 6784, 7200], [149, 154, 267, 284, 294, 305, 325, 531, 900, 1038, 1061, 1155, 1200, 1472, 1824, 2061, 2100, 2256, 2434, 4131, 6216]),
  ([45, 86, 120, 149, 170, 267, 308, 325, 354, 396, 464, 538, 579, 612, 646, 673, 712, 785, 808, 1038, 1073, 1097, 1155, 1176, 1220, 1298, 1440, 1556, 1570, 1856, 2067, 2076, 2086, 2122, 2224, 2241, 2337, 2434, 2569, 2640, 2820, 3077, 3168, 3336, 3712, 4131, 4172, 4177, 4233, 4242, 4320, 4358, 4376, 4613, 4656, 4992, 5156, 5186, 5377, 5640, 6184, 6276, 6464, 6658, 7184], [45, 149, 170, 267, 325, 396, 538, 646, 673, 1038, 1155, 2086, 2434, 2569, 3168, 3712, 4131, 4376, 4992, 5640]),
  ([45, 92, 142, 163, 197, 240, 277, 298, 338, 356, 408, 523, 534, 568, 593, 610, 712, 801, 900, 1043, 1062, 1098, 1161, 1172, 1328, 1345, 1410, 1604, 1696, 1800, 2074, 2100, 2115, 2152, 2193, 2310, 2313, 2464, 2565, 2690, 2880, 3084, 3105, 3264, 3600, 4145, 4166, 4169, 4242, 4264, 4355, 4364, 4544, 4644, 4737, 4880, 5125, 5144, 5216, 5634, 6178, 6224, 6276, 6664, 7424], [45, 338, 356, 568, 801, 900, 1043, 1062, 1161, 1604, 1696, 2100, 2152, 2690, 2880, 4166, 4644, 5125, 7424]),
  ([45, 78, 85, 154, 201, 240, 278, 291, 312, 356, 396, 523, 564, 594, 616, 645, 674, 785, 960, 1043, 1052, 1122, 1158, 1185, 1290, 1345, 1424, 1604, 1672, 1824, 2090, 2097, 2136, 2179, 2196, 2309, 2370, 2464, 2566, 2625, 2824, 3081, 3108, 3264, 3600, 4134, 4163, 4241, 4264, 4292, 4361, 4432, 4482, 4632, 4641, 4868, 5125, 5168, 5192, 5634, 6156, 6162, 6240, 6784, 7424], [45, 85, 154, 278, 291, 356, 396, 1043, 1052, 1290, 1424, 1604, 1824, 2196, 2309, 2824, 5125, 7424]),
  ([60, 85, 106, 141, 147, 282, 305, 356, 390, 424, 464, 523, 549, 582, 624, 674, 712, 788, 833, 1046, 1059, 1100, 1162, 1200, 1217, 1289, 1346, 1560, 1668, 1824, 2062, 2089, 2115, 2136, 2196, 2272, 2309, 2338, 2578, 2689, 2824, 3089, 3108, 3456, 3648, 4134, 4169, 4178, 4248, 4257, 4292, 4355, 4364, 4625, 4648, 4992, 5125, 5216, 5392, 5634, 6192, 6274, 6464, 6660, 7176], [85, 305, 356, 549, 582, 624, 788, 833, 1200, 1346, 1824, 2062, 2196, 2309, 2824, 4178, 4992, 5125]),
  ([46, 120, 147, 169, 212, 277, 282, 323, 356, 396, 432, 523, 564, 581, 610, 646, 712, 801, 848, 1052, 1073, 1094, 1097, 1157, 1162, 1314, 1472, 1554, 1696, 1800, 2061, 2070, 2083, 2122, 2129, 2272, 2344, 2434, 2584, 2689, 2820, 3108, 3216, 3329, 3648, 4133, 4172, 4178, 4248, 4258, 4289, 4358, 4361, 4625, 4648, 4992, 5123, 5216, 5392, 5636, 6192, 6276, 6464, 6658, 7176], [356, 396, 432, 646, 801, 1052, 1314, 1472, 1696, 2061, 2083, 2434, 4178, 4258, 4289, 4992]),
  ([53, 77, 106, 154, 169, 212, 278, 323, 368, 396, 418, 523, 550, 600, 645, 736, 785, 808, 836, 1043, 1052, 1124, 1158, 1217, 1290, 1313, 1424, 1584, 1602, 1672, 2062, 2083, 2104, 2130, 2193, 2313, 2340, 2496, 2580, 2625, 2690, 3077, 3144, 3232, 3840, 4140, 4166, 4177, 4227, 4272, 4296, 4357, 4376, 4626, 4641, 4992, 5129, 5154, 5440, 5636, 6240, 6276, 6402, 6664, 7184], [77, 154, 278, 396, 600, 1043, 1052, 1290, 1424, 2062, 2083, 2690, 4166, 4376, 4992]),
  ([45, 78, 149, 154, 201, 240, 275, 294, 312, 340, 396, 523, 564, 581, 594, 616, 674, 801, 960, 1052, 1073, 1122, 1155, 1220, 1290, 1345, 1440, 1542, 1672, 1808, 2070, 2090, 2115, 2136, 2209, 2309, 2400, 2434, 2577, 2692, 2824, 3081, 3108, 3216, 3648, 4131, 4177, 4196, 4230, 4264, 4361, 4418, 4496, 4632, 4737, 4868, 5125, 5138, 5192, 5664, 6156, 6192, 6336, 6658, 7424], [45, 149, 154, 294, 396, 801, 1052, 1155, 1290, 2309, 2434, 2577, 2824, 4131, 4196, 5125, 5138, 7424]),
  ([46, 77, 120, 149, 154, 275, 284, 293, 326, 424, 464, 523, 596, 610, 646, 673, 712, 816, 833, 1046, 1073, 1091, 1161, 1186, 1220, 1290, 1376, 1560, 1572, 1920, 2089, 2100, 2122, 2129, 2179, 2272, 2338, 2436, 2565, 2578, 2824, 3084, 3216, 3329, 3648, 4131, 4178, 4196, 4236, 4272, 4289, 4361, 4482, 4625, 4648, 4868, 5125, 5192, 5392, 5634, 6150, 6168, 6464, 6784, 7200], [77, 149, 154, 284, 646, 673, 833, 1091, 1161, 1290, 2100, 2824, 4131, 4178, 4196, 4289, 5125]),
  ([90, 102, 156, 163, 197, 232, 269, 278, 298, 337, 432, 531, 549, 568, 585, 596, 650, 864, 900, 1035, 1076, 1100, 1158, 1169, 1313, 1346, 1416, 1570, 1728, 1808, 2062, 2069, 2089, 2160, 2194, 2307, 2340, 2496, 2626, 2689, 2824, 3096, 3137, 3232, 3588, 4140, 4145, 4163, 4233, 4304, 4376, 4420, 4482, 4614, 4768, 4865, 5125, 5138, 5216, 5640, 6178, 6216, 6276, 6672, 7424], [232, 269, 278, 432, 531, 549, 568, 585, 900, 1076, 1346, 2062, 2307, 2626, 2824, 4376, 5125, 5138, 5640, 6216, 6672, 7424]),
  ([53, 90, 108, 141, 170, 212, 270, 291, 325, 368, 408, 531, 585, 610, 646, 673, 788, 808, 960, 1035, 1052, 1062, 1170, 1217, 1297, 1346, 1440, 1584, 1604, 1672, 2070, 2104, 2115, 2193, 2272, 2313, 2340, 2434, 2565, 2570, 2640, 3105, 3144, 3204, 3840, 4137, 4166, 4177, 4227, 4272, 4296, 4370, 4484, 4632, 4644, 4865, 5125, 5216, 5384, 5634, 6156, 6178, 6464, 6784, 7184], [170, 291, 325, 531, 585, 646, 673, 788, 1052, 1062, 1346, 1604, 2434, 4137, 4166, 4644, 5125]),
  ([83, 108, 149, 170, 216, 269, 282, 305, 340, 390, 480, 534, 547, 568, 586, 649, 708, 804, 833, 1035, 1052, 1061, 1094, 1200, 1217, 1314, 1416, 1632, 1666, 1808, 2062, 2100, 2121, 2146, 2194, 2209, 2307, 2344, 2565, 2640, 2944, 3089, 3204, 3392, 3592, 4134, 4137, 4165, 4208, 4227, 4236, 4418, 4496, 4625, 4768, 4872, 5138, 5192, 5377, 5636, 6168, 6336, 6404, 6658, 7200], [149, 170, 216, 269, 305, 568, 833, 1052, 1061, 1200, 1314, 2062, 2100, 2307, 4137, 4208, 5138]),
  ([30, 108, 184, 201, 212, 277, 294, 297, 323, 368, 394, 554, 561, 581, 594, 643, 736, 792, 900, 1035, 1061, 1094, 1164, 1169, 1186, 1298, 1472, 1556, 1608, 1824, 2083, 2100, 2122, 2129, 2181, 2194, 2316, 2464, 2566, 2569, 2880, 3096, 3168, 3329, 3712, 4109, 4115, 4184, 4194, 4230, 4257, 4420, 4496, 4644, 4744, 4865, 5168, 5185, 5384, 5634, 6184, 6336, 6402, 6672, 7172], [294, 554, 900, 1061, 1472, 1824, 2083, 2100, 2569, 2880, 3168, 3712, 4644, 4744, 6672]),
  ([46, 85, 120, 150, 201, 284, 297, 323, 356, 394, 432, 538, 561, 610, 643, 680, 708, 773, 848, 1035, 1061, 1094, 1164, 1169, 1186, 1298, 1472, 1556, 1608, 1824, 2061, 2067, 2100, 2122, 2209, 2256, 2338, 2436, 2566, 2625, 2824, 3096, 3168, 3329, 3712, 4131, 4172, 4178, 4229, 4248, 4320, 4358, 4369, 4617, 4644, 4992, 5168, 5185, 5384, 5634, 6184, 6274, 6464, 6672, 7172], [85, 284, 356, 432, 538, 1061, 1472, 1824, 2061, 2100, 2256, 2824, 3168, 3712, 4131, 4178, 4644, 4992, 6672]),
  ([77, 90, 102, 149, 163, 184, 278, 300, 337, 394, 480, 549, 554, 579, 596, 712, 777, 816, 900, 1038, 1043, 1076, 1161, 1220, 1313, 1346, 1424, 1560, 1632, 1666, 2059, 2076, 2097, 2152, 2182, 2256, 2309, 2338, 2578, 2689, 2880, 3137, 3232, 3336, 3588, 4137, 4208, 4236, 4242, 4289, 4355, 4376, 4420, 4614, 4625, 4768, 5125, 5154, 5192, 5888, 6180, 6210, 6528, 6664, 7184], [77, 149, 278, 549, 554, 900, 1038, 1043, 1076, 1161, 1346, 1424, 2152, 2256, 2309, 2880, 4137, 4208, 4289, 4376, 5125]),
  ([45, 92, 102, 154, 163, 197, 275, 298, 308, 396, 464, 534, 568, 586, 593, 649, 736, 801, 836, 1038, 1045, 1091, 1200, 1224, 1289, 1376, 1410, 1570, 1668, 1808, 2059, 2097, 2130, 2152, 2196, 2310, 2369, 2464, 2565, 2690, 2824, 3096, 3108, 3201, 3648, 4169, 4208, 4230, 4241, 4264, 4357, 4376, 4418, 4611, 4644, 4992, 5138, 5153, 5188, 5640, 6156, 6178, 6336, 6672, 7424], [45, 154, 396, 568, 801, 1038, 1091, 1200, 2152, 2196, 2690, 2824, 4208, 4376, 4644, 4992, 5138, 5640, 6672, 7424]),
  ([53, 77, 106, 142, 147, 216, 284, 294, 297, 338, 432, 452, 538, 547, 596, 680, 705, 773, 864, 1091, 1124, 1161, 1172, 1186, 1290, 1297, 1542, 1584, 1608, 1920, 2059, 2070, 2092, 2160, 2209, 2369, 2434, 2577, 2626, 2692, 2824, 3077, 3096, 3264, 3360, 4152, 4166, 4177, 4229, 4320, 4355, 4488, 4617, 4644, 4738, 4880, 5132, 5138, 5153, 5440, 6178, 6216, 6288, 6404, 7680], [77, 216, 284, 294, 338, 432, 538, 1091, 1161, 1290, 2434, 2577, 2626, 2824, 3360, 4166, 4644, 5138, 6216]),
  ([78, 85, 120, 141, 154, 275, 284, 293, 298, 432, 452, 547, 564, 594, 646, 680, 705, 777, 864, 1062, 1073, 1097, 1155, 1172, 1248, 1346, 1416, 1546, 1604, 1808, 2059, 2070, 2092, 2146, 2209, 2256, 2369, 2434, 2577, 2632, 2820, 3077, 3096, 3360, 3712, 4137, 4163, 4196, 4241, 4258, 4296, 4358, 4432, 4613, 4632, 4992, 5132, 5138, 5377, 5664, 6192, 6276, 6408, 6658, 7232], [85, 154, 284, 432, 646, 1062, 1155, 1346, 1604, 2256, 2434, 2577, 3360, 3712, 4137, 4196, 4258, 4992, 5138]),
  ([77, 142, 147, 212, 232, 278, 293, 298, 323, 368, 408, 538, 553, 564, 593, 610, 645, 836, 928, 1052, 1059, 1098, 1124, 1161, 1200, 1297, 1410, 1542, 1728, 1800, 2059, 2069, 2086, 2104, 2130, 2209, 2316, 2496, 2632, 2690, 2817, 3137, 3204, 3360, 3600, 4140, 4145, 4166, 4184, 4258, 4289, 4361, 4484, 4611, 4744, 4880, 5125, 5138, 5440, 5664, 6240, 6288, 6402, 6660, 7176], [77, 232, 278, 538, 1052, 1161, 1200, 2086, 2690, 3360, 4166, 4258, 4289, 4744, 5125, 5138]),
  ([60, 77, 86, 106, 147, 216, 282, 293, 323, 404, 424, 550, 553, 593, 645, 650, 736, 816, 836, 1038, 1059, 1161, 1200, 1220, 1297, 1376, 1410, 1556, 1602, 1800, 2059, 2069, 2160, 2182, 2209, 2316, 2338, 2496, 2578, 2632, 2817, 3096, 3108, 3137, 3712, 4145, 4196, 4236, 4258, 4289, 4358, 4361, 4432, 4611, 4632, 4992, 5125, 5138, 5192, 5664, 6184, 6210, 6288, 6660, 7424], [77, 216, 1038, 1161, 1200, 3712, 4196, 4258, 4289, 4992, 5125, 5138, 7424]),
  ([78, 85, 141, 147, 232, 284, 294, 297, 338, 394, 432, 554, 564, 579, 600, 673, 708, 773, 864, 1050, 1073, 1097, 1124, 1172, 1186, 1283, 1472, 1542, 1672, 1808, 2059, 2070, 2085, 2104, 2146, 2256, 2369, 2436, 2577, 2690, 2824, 3084, 3201, 3360, 3648, 4131, 4140, 4208, 4230, 4248, 4289, 4369, 4420, 4617, 4626, 4992, 5125, 5186, 5384, 5664, 6216, 6304, 6402, 6660, 7184], [85, 232, 284, 294, 338, 432, 554, 600, 673, 1472, 2256, 2577, 2690, 2824, 3360, 4131, 4208, 4289, 4992, 5125, 6216])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem models13_checked : check models13 = true := by decide +kernel

end OMA.Erdos835Overlap

namespace OMA.Erdos835Enumeration

/-- A list of off-point block families is exhaustive for one prescribed
point link. The second entry of each pair contains overlap witnesses. -/
def ExhaustiveOffPointModels (i : ℕ) (models : List (List ℕ × List ℕ)) : Prop :=
  ∀ L : Set ℕ, System 14 4 L → topLink 13 L = {b | b ∈ representative i} →
    ∃ M ∈ models, ∀ b < 2^13, b ∈ L ↔ b ∈ M.1

open OMA.E835

def checkOffPointCompleteness (i : ℕ) (models : List (List ℕ × List ℕ)) : Bool :=
  let seeds := (representative i).map (fun b => b+2^13)
  (completions 14 4 seeds).all fun L =>
    models.any fun M => ((L.filter (· < 2^13)).insertionSort (· ≤ ·)) == M.1

theorem exhaustive_of_check {i : ℕ} {models : List (List ℕ × List ℕ)}
    (hcheck : checkOffPointCompleteness i models = true) :
    ExhaustiveOffPointModels i models := by
  intro L hL hlink
  let seeds := (representative i).map (fun b => b+2^13)
  have hpin : ∀ b ∈ seeds, b ∈ L := by
    intro b hb
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    have hq' : q ∈ topLink 13 L := by rw [hlink]; exact hq
    exact hq'.2
  obtain ⟨sel,hsel,hall⟩ := complete_system hL (by decide) hpin
  have hcomplete : models.any
      (fun M => ((sel.filter (· < 2^13)).insertionSort (· ≤ ·)) == M.1) = true :=
    List.all_eq_true.mp hcheck sel hsel
  obtain ⟨M,hM,hmatch⟩ := List.any_eq_true.mp hcomplete
  have heq := eq_of_beq hmatch
  refine ⟨M,hM,?_⟩
  intro b hb
  have hmem := congrArg (fun xs : List ℕ => b ∈ xs) heq
  rw [hall]
  simpa only [List.mem_insertionSort, List.mem_filter, decide_eq_true_eq, hb, and_true,
    Set.mem_ofPred_eq] using Iff.of_eq hmem

theorem exclude_paired_of_exhaustive {i : ℕ} {models : List (List ℕ × List ℕ)}
    (hcheck : OMA.Erdos835Overlap.check models = true)
    (hcomplete : ExhaustiveOffPointModels i models) :
    ¬ WithKnownLink i := by
  rintro ⟨L,R,hpair,hlink⟩
  obtain ⟨A,hA,hAc⟩ := hcomplete L hpair.left hlink
  obtain ⟨B,hB,hBc⟩ := hcomplete R hpair.right (hpair.common.symm.trans hlink)
  obtain ⟨b,hb,hbA,hbB⟩ := OMA.Erdos835Overlap.overlap_of_check hcheck hA hB
  exact hpair.apart b hb ((hAc b hb).mpr hbA) ((hBc b hb).mpr hbB)

end OMA.Erdos835Enumeration

namespace OMA.Erdos835Enumeration

open Finset OMA.E835

theorem Pins.cons {D : Set ℕ} {L : List ℕ} {b : ℕ} (hL : Pins D L) (hb : b ∈ D) :
    Pins D (b::L) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hb
  · exact hL _ ha

theorem branch_cases {n r : ℕ} {D : Set ℕ} (hD : System n r D) (hr : 0 < r)
    {seed : List ℕ} (hpin : Pins D seed) {t : ℕ} (ht : t ∈ unchecked n r seed)
    {opts : List ℕ} (hopt : extensions n r t seed = opts) :
    ∃ b ∈ opts, Pins D (b::seed) := by
  obtain ⟨b, ⟨hb, htb⟩, _⟩ := hD.2 t (mem_maskList.mp (List.mem_filter.mp ht).1)
  refine ⟨b, hopt ▸ ?_, hpin.cons hb⟩
  apply mem_extensions hr (mem_maskList.mp (List.mem_filter.mp ht).1) (hD.1 _ hb) htb
  apply List.all_eq_true.mpr
  intro c hc
  apply separated_of_system hD hb (hpin c hc)
  intro he
  have h := (List.mem_filter.mp ht).2
  have hex : seed.any (contained t) = true := List.any_eq_true.mpr ⟨c,hc,he ▸ htb⟩
  simp [hex] at h

/-- Containment of bit codes is a single bitwise test. -/
theorem contained_eq_land (t b : ℕ) : contained t b = (t &&& b == t) := by
  rw [Bool.eq_iff_iff, contained_iff, beq_iff_eq]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : t.testBit i
    · have hb : b.testBit i = true := mem_pointSet.mp (h (mem_pointSet.mpr hi))
      rw [hi, hb]; rfl
    · simp [hi]
  · intro h i hi
    have hi' : (t &&& b).testBit i = true := by rw [h]; exact mem_pointSet.mp hi
    rw [Nat.testBit_and] at hi'
    exact mem_pointSet.mpr (Bool.and_eq_true_iff.mp hi').2

/-- A code with at most one point vanishes after clearing its lowest point. -/
theorem land_pred_of_short {x : ℕ} (h : x.bitIndices.length < 2) : x &&& (x - 1) = 0 := by
  have hx := Nat.sum_map_two_pow_bitIndices x
  rcases hL : x.bitIndices with _ | ⟨k, _ | ⟨m, rest⟩⟩
  · rw [hL] at hx
    simp at hx
    subst hx
    rfl
  · rw [hL] at hx
    simp at hx
    subst hx
    exact (Nat.and_two_pow_sub_one_eq_mod _ _).trans (Nat.mod_self _)
  · rw [hL] at h
    simp at h

/-- First code of a list that is not contained in a chosen block. -/
def firstOpen (seed : List ℕ) : List ℕ → Option ℕ
  | [] => none
  | t :: ts => if seed.any (fun c => t &&& c == t) then firstOpen seed ts else some t

theorem firstOpen_some {seed ts : List ℕ} {t : ℕ} (h : firstOpen seed ts = some t) :
    t ∈ ts ∧ seed.any (contained t) = false := by
  induction ts with
  | nil => simp [firstOpen] at h
  | cons u us ih =>
    by_cases hu : seed.any (fun c => u &&& c == u) = true
    · rw [firstOpen, if_pos hu] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
    · rw [firstOpen, if_neg hu] at h
      have hut : u = t := Option.some.inj h
      subst hut
      refine ⟨List.mem_cons_self, ?_⟩
      have hfun : contained u = fun c => u &&& c == u := funext (contained_eq_land u)
      rw [hfun]
      simpa using hu

theorem firstOpen_none {seed ts : List ℕ} (h : firstOpen seed ts = none) :
    ∀ t ∈ ts, seed.any (contained t) = true := by
  induction ts with
  | nil => intro t ht; simp at ht
  | cons u us ih =>
    by_cases hu : seed.any (fun c => u &&& c == u) = true
    · rw [firstOpen, if_pos hu] at h
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · have hfun : contained t = fun c => t &&& c == t := funext (contained_eq_land t)
        rw [hfun]
        exact hu
      · exact ih h t ht
    · rw [firstOpen, if_neg hu] at h
      cases h

/-- The extension candidates with a bitwise separation test. -/
def fastExt (n t : ℕ) (seed : List ℕ) : List ℕ :=
  ((List.range n).filterMap fun i =>
    if t.testBit i then none else some (t + 2^i)).filter
      (fun b => seed.all (fun c => (b &&& c) &&& ((b &&& c) - 1) == 0))

theorem ext_sub_fast {n t b : ℕ} {seed : List ℕ} (h : b ∈ extensions n 3 t seed) :
    b ∈ fastExt n t seed := by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  refine List.mem_filter.mpr ⟨h1, ?_⟩
  refine List.all_eq_true.mpr fun c hc => ?_
  have hsep : separated 3 b c = true := List.all_eq_true.mp h2 c hc
  have hshort : (b &&& c).bitIndices.length < 2 := by
    simpa [separated] using hsep
  rw [beq_iff_eq]
  exact land_pred_of_short hshort

/-- A pinned list covering every pair is the whole triple system. -/
theorem system_eq_of_covered {D : Set ℕ} (hD : System 13 3 D) {seed : List ℕ}
    (hpin : Pins D seed)
    (hcov : ∀ t ∈ maskList 13 2, seed.any (contained t) = true) : D = {b | b ∈ seed} := by
  ext b
  change b ∈ D ↔ b ∈ seed
  refine ⟨fun hb => ?_, fun hb => hpin b hb⟩
  obtain ⟨hbnd, hcard⟩ := mem_smallSets.mp (hD.1 b hb)
  obtain ⟨S,hS,hSc⟩ := exists_subset_card_eq (s := pointSet b) (n := 2) (by omega)
  have hSt : blockCode S ∈ smallSets 13 2 :=
    code_mem hSc (fun i hi => points_bounded hbnd (hS hi))
  have hsB : contained (blockCode S) b = true := contained_iff.mpr (by simpa using hS)
  obtain ⟨a, ha, hsa⟩ := List.any_eq_true.mp (hcov _ (mem_maskList.mpr hSt))
  obtain ⟨z,_,hu⟩ := hD.2 _ hSt
  have he := (hu a ⟨hpin a ha,hsa⟩).trans (hu b ⟨hb,hsB⟩).symm
  exact he ▸ ha

end OMA.Erdos835Enumeration

namespace OMA.Erdos835Enumeration

open Finset OMA.E835

/-- Certificate rows: a key of the completed system, the model index and a relabeling. -/
abbrev LeafCert := List (ℕ × ℕ × List ℕ)

def leafKey (seed : List ℕ) : ℕ := (seed.map fun b => 3 ^ b).sum % 2305843009213693951

def leafOK (cert : LeafCert) (seed : List ℕ) : Bool :=
  match cert.find? (fun e => e.1 == leafKey seed) with
  | some e => (asWord e.2.2).good 13 &&
      ((seed.map (rename (asWord e.2.2).f)).insertionSort (· ≤ ·) == representative e.2.1)
  | none => false

theorem known_of_leafOK {cert : LeafCert} {seed : List ℕ} {D : Set ℕ}
    (hEq : D = {b | b ∈ seed}) (h : leafOK cert seed = true) : KnownRepresentative D := by
  unfold leafOK at h
  split at h
  · rename_i e _
    obtain ⟨hp, hsort⟩ := Bool.and_eq_true_iff.mp h
    simp only [beq_iff_eq] at hsort
    refine ⟨e.2.1, asWord e.2.2, hp, ?_⟩
    rw [hEq, rename_family_list]
    ext b
    have eq := congrArg (fun s : List ℕ => b ∈ s) hsort
    simpa only [Set.mem_ofPred_eq, List.mem_insertionSort] using Iff.of_eq eq
  · cases h

/-- A point lying in the largest number of chosen blocks, among points still missing a block. -/
def bestPoint (seed : List ℕ) : ℕ :=
  ((List.range 13).foldl (fun (acc : ℕ × ℕ) i =>
    if (seed.filter fun c => c.testBit i).length < 6 &&
        acc.2 < (seed.filter fun c => c.testBit i).length + 1
    then (i, (seed.filter fun c => c.testBit i).length + 1) else acc) (13, 0)).1

/-- Heuristic branching pair: the point from bestPoint with its lowest free partner.
Soundness never depends on this choice, since the classifier rechecks it. -/
def pairAt (seed : List ℕ) (i : ℕ) : ℕ :=
  2^i + ((8191 - seed.foldl (fun a c => if c.testBit i then a ||| c else a) (2^i)) -
    ((8191 - seed.foldl (fun a c => if c.testBit i then a ||| c else a) (2^i)) &&&
      ((8191 - seed.foldl (fun a c => if c.testBit i then a ||| c else a) (2^i)) - 1)))

/-- Depth-first classification of all triple systems through a pinned list. -/
def classify (cert : LeafCert) (pairs : List ℕ) : ℕ → List ℕ → Bool
  | 0, _ => false
  | fuel+1, seed =>
    if pairs.contains (pairAt seed (bestPoint seed)) &&
        !(seed.any fun c => pairAt seed (bestPoint seed) &&& c == pairAt seed (bestPoint seed)) then
      (fastExt 13 (pairAt seed (bestPoint seed)) seed).all fun b =>
        classify cert pairs fuel (b :: seed)
    else
      match firstOpen seed pairs with
      | none => leafOK cert seed
      | some t => (fastExt 13 t seed).all fun b => classify cert pairs fuel (b :: seed)

theorem classify_sound {cert : LeafCert} {pairs : List ℕ}
    (hpairs : ∀ t, t ∈ pairs ↔ t ∈ maskList 13 2) (fuel : ℕ) :
    ∀ {seed : List ℕ} {D : Set ℕ}, System 13 3 D → Pins D seed →
      classify cert pairs fuel seed = true → KnownRepresentative D := by
  induction fuel with
  | zero =>
    intro seed D hD hpin h
    simp [classify] at h
  | succ fuel ih =>
    intro seed D hD hpin h
    have step : ∀ t, t ∈ pairs → seed.any (contained t) = false →
        ((fastExt 13 t seed).all fun b => classify cert pairs fuel (b :: seed)) = true →
        KnownRepresentative D := by
      intro t htmem htfree hall
      have htu : t ∈ unchecked 13 3 seed :=
        List.mem_filter.mpr ⟨(hpairs t).mp htmem, by simp [htfree]⟩
      obtain ⟨b, hb, hpin'⟩ := branch_cases hD (by decide) hpin htu rfl
      exact ih hD hpin' (List.all_eq_true.mp hall b (ext_sub_fast hb))
    rw [classify] at h
    split at h
    · rename_i hcond
      obtain ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp hcond
      refine step _ (List.contains_iff_mem.mp hc1) ?_ h
      have hfun : contained (pairAt seed (bestPoint seed)) =
          fun c => pairAt seed (bestPoint seed) &&& c == pairAt seed (bestPoint seed) :=
        funext (contained_eq_land _)
      rw [hfun]
      simpa using hc2
    · split at h
      · rename_i hnone
        exact known_of_leafOK (system_eq_of_covered hD hpin
          (fun t ht => firstOpen_none hnone t ((hpairs t).mpr ht))) h
      · rename_i t hsome
        obtain ⟨htmem, htfree⟩ := firstOpen_some hsome
        exact step t htmem htfree h

end OMA.Erdos835Enumeration

namespace OMA.Erdos835Enumeration

open Finset OMA.E835

def pairsLit : List ℕ := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 192, 257, 258, 260, 264, 272, 288, 320, 384, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 1536, 2049, 2050, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4224, 4352, 4608, 5120, 6144]

def cert5 : LeafCert := [
  (1624772493481602460, 0, [1, 8, 9, 12, 3, 5, 4, 10, 11, 6, 7, 0, 2]),
  (2198601022538639332, 0, [1, 8, 9, 2, 0, 7, 6, 11, 10, 4, 5, 3, 12]),
  (2196434898099515360, 0, [2, 6, 3, 11, 4, 9, 7, 1, 0, 5, 10, 12, 8]),
  (1136223302108900348, 0, [12, 1, 3, 5, 9, 8, 2, 0, 11, 10, 6, 7, 4]),
  (1934158139664479301, 0, [2, 4, 11, 3, 6, 9, 7, 12, 8, 10, 5, 1, 0]),
  (1729878084600703060, 0, [1, 3, 12, 9, 8, 5, 4, 0, 2, 6, 7, 10, 11]),
  (869419276124419025, 0, [1, 12, 3, 7, 6, 10, 11, 0, 2, 8, 9, 5, 4]),
  (12394468218778394, 1, [0, 2, 1, 3, 4, 12, 11, 6, 5, 7, 8, 10, 9]),
  (1451885701167957495, 0, [0, 7, 8, 6, 5, 11, 12, 4, 3, 10, 9, 2, 1]),
  (2249820538723536448, 1, [0, 1, 2, 4, 3, 12, 11, 10, 9, 8, 7, 6, 5]),
  (910469510985829216, 0, [0, 1, 2, 7, 8, 9, 10, 11, 12, 3, 4, 5, 6]),
  (1782025182666202260, 0, [0, 2, 1, 8, 7, 9, 10, 5, 6, 3, 4, 11, 12]),
  (1737047623898757657, 1, [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 3, 4]),
  (295779004305302734, 0, [0, 7, 8, 1, 2, 9, 10, 3, 4, 12, 11, 5, 6]),
  (681003763295127993, 1, [0, 2, 1, 9, 10, 8, 7, 5, 6, 11, 12, 4, 3]),
  (2283216688913408138, 0, [1, 6, 7, 3, 12, 10, 11, 8, 9, 4, 5, 0, 2]),
  (2304278974856636272, 0, [1, 4, 5, 10, 11, 2, 0, 3, 12, 7, 6, 9, 8]),
  (1783085354632930793, 0, [1, 9, 8, 0, 2, 7, 6, 4, 5, 12, 3, 11, 10]),
  (1179011532869267841, 0, [2, 3, 6, 4, 11, 9, 7, 10, 5, 8, 12, 1, 0]),
  (250879972336309579, 0, [1, 9, 8, 3, 12, 5, 4, 6, 7, 2, 0, 10, 11]),
  (1244264056299429875, 0, [0, 5, 6, 8, 7, 11, 12, 9, 10, 2, 1, 4, 3]),
  (184052460308814863, 1, [0, 2, 1, 6, 5, 7, 8, 10, 9, 3, 4, 12, 11]),
  (981987297864393816, 0, [0, 7, 8, 4, 3, 10, 9, 2, 1, 6, 5, 11, 12]),
  (787078873603461117, 0, [0, 5, 6, 10, 9, 12, 11, 7, 8, 3, 4, 1, 2]),
  (2223091443538027491, 1, [0, 1, 2, 10, 9, 8, 7, 6, 5, 4, 3, 12, 11]),
  (1536138134678241323, 0, [1, 0, 2, 9, 8, 7, 6, 5, 4, 3, 12, 11, 10]),
  (1701662483050038037, 0, [1, 11, 10, 5, 4, 2, 0, 12, 3, 9, 8, 6, 7]),
  (1239833002639395590, 0, [2, 0, 1, 9, 7, 8, 12, 11, 4, 3, 6, 5, 10]),
  (1660418887286748025, 0, [1, 3, 12, 6, 7, 10, 11, 9, 8, 5, 4, 0, 2]),
  (1821298937943871050, 0, [12, 1, 3, 10, 6, 7, 4, 5, 9, 8, 2, 0, 11]),
  (954947161679356200, 0, [2, 4, 11, 10, 5, 1, 0, 3, 6, 9, 7, 12, 8]),
  (1752881999234935153, 0, [1, 12, 3, 8, 9, 5, 4, 7, 6, 10, 11, 0, 2]),
  (2241173515729750517, 0, [2, 6, 3, 8, 12, 10, 5, 0, 1, 7, 9, 4, 11]),
  (373614520756745399, 0, [2, 3, 6, 10, 5, 8, 12, 1, 0, 4, 11, 9, 7]),
  (1572795270073474265, 0, [0, 5, 6, 2, 1, 4, 3, 8, 7, 11, 12, 9, 10]),
  (2164622174751726770, 0, [0, 5, 6, 3, 4, 1, 2, 10, 9, 12, 11, 7, 8]),
  (48803535012128940, 0, [0, 1, 2, 6, 5, 4, 3, 12, 11, 10, 9, 8, 7]),
  (2227269417927422698, 0, [0, 2, 1, 12, 11, 4, 3, 6, 5, 10, 9, 7, 8]),
  (489586284586553432, 0, [2, 3, 6, 12, 8, 5, 10, 7, 9, 11, 4, 0, 1]),
  (360817802535370404, 0, [0, 2, 1, 5, 6, 3, 4, 11, 12, 8, 7, 9, 10]),
  (2123757932343816647, 0, [0, 1, 2, 11, 12, 3, 4, 5, 6, 7, 8, 9, 10]),
  (646508775215551210, 0, [2, 12, 8, 3, 6, 10, 5, 9, 7, 4, 11, 0, 1]),
  (622161652443318373, 0, [12, 2, 8, 0, 11, 4, 7, 9, 5, 10, 6, 3, 1]),
  (1075856730584872970, 0, [2, 6, 3, 5, 10, 12, 8, 11, 4, 9, 7, 1, 0]),
  (327765048966558681, 0, [0, 2, 1, 4, 3, 6, 5, 10, 9, 7, 8, 12, 11]),
  (1886013061607744151, 0, [0, 1, 2, 4, 3, 12, 11, 10, 9, 8, 7, 6, 5]),
  (1038939917141534298, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]),
  (1490856121709889094, 0, [0, 2, 1, 3, 4, 11, 12, 8, 7, 9, 10, 5, 6]),
  (1747524784949064401, 0, [1, 6, 7, 2, 0, 5, 4, 9, 8, 11, 10, 12, 3]),
  (105353277738244335, 0, [1, 6, 7, 8, 9, 4, 5, 0, 2, 3, 12, 10, 11]),
  (1751826798955046048, 0, [1, 11, 10, 7, 6, 8, 9, 3, 12, 0, 2, 4, 5]),
  (47200936820287970, 0, [1, 11, 10, 12, 3, 9, 8, 6, 7, 5, 4, 2, 0]),
  (793922921546170415, 0, [2, 3, 6, 0, 1, 12, 8, 5, 10, 7, 9, 11, 4]),
  (1864101929372201245, 0, [1, 12, 3, 2, 0, 11, 10, 6, 7, 4, 5, 9, 8]),
  (422833309778746322, 0, [2, 4, 11, 8, 12, 7, 9, 6, 3, 0, 1, 5, 10]),
  (2085778949179588133, 0, [1, 3, 12, 2, 0, 4, 5, 8, 9, 11, 10, 7, 6]),
  (808058068768571581, 0, [12, 1, 3, 11, 0, 2, 8, 9, 5, 4, 7, 6, 10]),
  (1368590805012884304, 0, [1, 6, 7, 5, 4, 9, 8, 11, 10, 12, 3, 2, 0]),
  (616327922751920417, 0, [1, 4, 5, 6, 7, 12, 3, 0, 2, 11, 10, 8, 9]),
  (1879431749994063888, 0, [2, 6, 3, 1, 0, 5, 10, 12, 8, 11, 4, 9, 7]),
  (914133179076904705, 0, [2, 6, 3, 0, 1, 7, 9, 4, 11, 8, 12, 10, 5]),
  (882304459540988745, 0, [1, 8, 9, 10, 11, 6, 7, 0, 2, 12, 3, 5, 4]),
  (1400873104233896436, 0, [1, 8, 9, 11, 10, 4, 5, 3, 12, 2, 0, 7, 6]),
  (483933757696098441, 0, [2, 6, 3, 10, 5, 0, 1, 7, 9, 4, 11, 8, 12]),
  (1496685736838897972, 0, [12, 2, 8, 4, 7, 9, 5, 10, 6, 3, 1, 0, 11]),
  (424687264472308508, 0, [0, 1, 2, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3]),
  (721578889357829311, 0, [0, 2, 1, 6, 5, 10, 9, 7, 8, 12, 11, 4, 3]),
  (6290109143739695, 0, [2, 12, 8, 6, 3, 1, 0, 11, 4, 7, 9, 5, 10]),
  (614042029335993797, 0, [0, 5, 6, 7, 8, 3, 4, 1, 2, 10, 9, 12, 11]),
  (1591262509075322262, 0, [0, 5, 6, 9, 10, 2, 1, 4, 3, 8, 7, 11, 12]),
  (1152177008709541861, 0, [12, 1, 3, 6, 10, 11, 0, 2, 8, 9, 5, 4, 7]),
  (779411178616376800, 0, [1, 11, 10, 4, 5, 7, 6, 8, 9, 3, 12, 0, 2]),
  (495468283670925286, 0, [2, 4, 11, 5, 10, 8, 12, 7, 9, 6, 3, 0, 1]),
  (1417079944299569317, 0, [1, 12, 3, 9, 8, 2, 0, 11, 10, 6, 7, 4, 5]),
  (2095839567277227412, 0, [1, 3, 12, 7, 6, 2, 0, 4, 5, 8, 9, 11, 10]),
  (354839775690960856, 0, [2, 0, 1, 7, 9, 10, 5, 6, 3, 4, 11, 12, 8]),
  (211054807396102079, 1, [0, 1, 2, 9, 10, 11, 12, 3, 4, 5, 6, 7, 8]),
  (1980510914970977258, 1, [0, 2, 1, 5, 6, 11, 12, 4, 3, 9, 10, 8, 7]),
  (596279566385927338, 0, [0, 7, 8, 3, 4, 12, 11, 5, 6, 1, 2, 9, 10]),
  (321281854519317942, 0, [1, 0, 2, 8, 9, 10, 11, 12, 3, 4, 5, 6, 7]),
  (986729007438788324, 0, [1, 3, 12, 11, 10, 7, 6, 2, 0, 4, 5, 8, 9]),
  (285523352083351259, 0, [1, 12, 3, 4, 5, 9, 8, 2, 0, 11, 10, 6, 7]),
  (269796575917512246, 0, [2, 4, 11, 0, 1, 5, 10, 8, 12, 7, 9, 6, 3]),
  (1134370965537751274, 0, [12, 1, 3, 4, 7, 6, 10, 11, 0, 2, 8, 9, 5]),
  (1957879738768265366, 0, [1, 9, 8, 6, 7, 2, 0, 10, 11, 3, 12, 5, 4]),
  (420473187127855414, 0, [2, 3, 6, 7, 9, 11, 4, 0, 1, 12, 8, 5, 10]),
  (226613367401755252, 0, [1, 9, 8, 4, 5, 12, 3, 11, 10, 0, 2, 7, 6]),
  (208972011105327512, 1, [0, 1, 2, 11, 12, 3, 4, 5, 6, 7, 8, 9, 10]),
  (193245234939488499, 0, [0, 7, 8, 12, 11, 5, 6, 1, 2, 9, 10, 3, 4]),
  (1057819624559727527, 1, [0, 2, 1, 11, 12, 4, 3, 9, 10, 8, 7, 5, 6]),
  (1379744047645090472, 0, [0, 1, 2, 10, 9, 8, 7, 6, 5, 4, 3, 12, 11]),
  (159302174922529988, 0, [0, 2, 1, 10, 9, 7, 8, 12, 11, 4, 3, 6, 5]),
  (1492639801550884792, 0, [1, 4, 5, 8, 9, 6, 7, 12, 3, 0, 2, 11, 10]),
  (142825374919203040, 0, [1, 4, 5, 3, 12, 7, 6, 9, 8, 10, 11, 2, 0]),
  (928573720263539035, 0, [1, 0, 2, 10, 11, 12, 3, 4, 5, 6, 7, 8, 9]),
  (1364868944387963929, 0, [2, 0, 1, 10, 5, 6, 3, 4, 11, 12, 8, 7, 9]),
  (229547017699843784, 0, [12, 2, 8, 1, 3, 6, 10, 5, 9, 7, 4, 11, 0]),
  (951416977240796373, 0, [2, 12, 8, 1, 0, 11, 4, 7, 9, 5, 10, 6, 3]),
  (525905786145348080, 0, [2, 0, 1, 11, 4, 3, 6, 5, 10, 9, 7, 8, 12]),
  (2096781048376479257, 0, [1, 0, 2, 5, 4, 3, 12, 11, 10, 9, 8, 7, 6]),
  (861768639263505781, 0, [1, 9, 8, 10, 11, 3, 12, 5, 4, 6, 7, 2, 0]),
  (769735201933866210, 0, [1, 9, 8, 11, 10, 0, 2, 7, 6, 4, 5, 12, 3]),
  (1932979096974157681, 0, [1, 12, 3, 0, 2, 8, 9, 5, 4, 7, 6, 10, 11]),
  (1889455410200482936, 0, [2, 3, 6, 1, 0, 4, 11, 9, 7, 10, 5, 8, 12]),
  (347335858723644685, 0, [12, 1, 3, 0, 11, 10, 6, 7, 4, 5, 9, 8, 2]),
  (1588440004397278360, 0, [2, 4, 11, 12, 8, 10, 5, 1, 0, 3, 6, 9, 7]),
  (871507572876002282, 0, [1, 3, 12, 0, 2, 6, 7, 10, 11, 9, 8, 5, 4]),
  (2302632900988534133, 0, [1, 6, 7, 4, 5, 0, 2, 3, 12, 10, 11, 8, 9]),
  (328546846469829161, 0, [1, 4, 5, 7, 6, 9, 8, 10, 11, 2, 0, 3, 12]),
  (195496673730780673, 0, [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 3, 4]),
  (933042918268297890, 0, [0, 2, 1, 11, 12, 8, 7, 9, 10, 5, 6, 3, 4]),
  (446049339070793011, 0, [2, 3, 6, 8, 12, 1, 0, 4, 11, 9, 7, 10, 5]),
  (1644809856055416055, 1, [0, 1, 2, 6, 5, 4, 3, 12, 11, 10, 9, 8, 7]),
  (59166617804903059, 1, [0, 2, 1, 10, 9, 3, 4, 12, 11, 6, 5, 7, 8]),
  (1300270763478536734, 0, [0, 7, 8, 2, 1, 6, 5, 11, 12, 4, 3, 10, 9]),
  (1496972664039024878, 0, [2, 3, 6, 11, 4, 0, 1, 12, 8, 5, 10, 7, 9]),
  (263616994584348563, 0, [1, 6, 7, 12, 3, 2, 0, 5, 4, 9, 8, 11, 10]),
  (44729580830916445, 0, [1, 4, 5, 11, 10, 8, 9, 6, 7, 12, 3, 0, 2]),
  (1337053242689447236, 0, [1, 9, 8, 12, 3, 11, 10, 0, 2, 7, 6, 4, 5]),
  (1098565813918397418, 0, [1, 9, 8, 2, 0, 10, 11, 3, 12, 5, 4, 6, 7]),
  (959162312821516946, 0, [1, 6, 7, 11, 10, 12, 3, 2, 0, 5, 4, 9, 8]),
  (753614556680922767, 0, [1, 4, 5, 0, 2, 11, 10, 8, 9, 6, 7, 12, 3]),
  (2271225593312044765, 0, [2, 6, 3, 7, 9, 4, 11, 8, 12, 10, 5, 0, 1]),
  (698526474388462729, 0, [1, 3, 12, 4, 5, 8, 9, 11, 10, 7, 6, 2, 0]),
  (494246419324686488, 0, [2, 4, 11, 7, 9, 6, 3, 0, 1, 5, 10, 8, 12]),
  (478519643158847475, 0, [12, 1, 3, 2, 8, 9, 5, 4, 7, 6, 10, 11, 0]),
  (2143380703499763864, 0, [1, 12, 3, 11, 10, 6, 7, 4, 5, 9, 8, 2, 0]),
  (1249938000279345569, 0, [1, 11, 10, 8, 9, 3, 12, 0, 2, 4, 5, 7, 6]),
  (1555228956986082525, 0, [1, 0, 2, 12, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (939881217959306325, 0, [2, 0, 1, 6, 3, 4, 11, 12, 8, 7, 9, 10, 5]),
  (1874272388316893967, 0, [2, 12, 8, 4, 11, 0, 1, 3, 6, 10, 5, 9, 7]),
  (1382182629672131119, 0, [12, 2, 8, 6, 10, 5, 9, 7, 4, 11, 0, 1, 3]),
  (1911923423565945915, 0, [1, 11, 10, 6, 7, 5, 4, 2, 0, 12, 3, 9, 8]),
  (25181996379403585, 0, [1, 6, 7, 0, 2, 3, 12, 10, 11, 8, 9, 4, 5]),
  (980771846619468423, 0, [1, 6, 7, 9, 8, 11, 10, 12, 3, 2, 0, 5, 4]),
  (551138591272732568, 0, [1, 11, 10, 3, 12, 0, 2, 4, 5, 7, 6, 8, 9]),
  (950934229550980617, 0, [0, 5, 6, 1, 2, 10, 9, 12, 11, 7, 8, 3, 4]),
  (1728013768232007690, 0, [2, 6, 3, 12, 8, 11, 4, 9, 7, 1, 0, 5, 10]),
  (555593321753819671, 0, [0, 5, 6, 4, 3, 8, 7, 11, 12, 9, 10, 2, 1]),
  (1636044434312652073, 0, [2, 3, 6, 5, 10, 7, 9, 11, 4, 0, 1, 12, 8]),
  (1623754182647204289, 0, [1, 8, 9, 3, 12, 2, 0, 7, 6, 11, 10, 4, 5]),
  (1619177480564424037, 1, [0, 2, 1, 4, 3, 9, 10, 8, 7, 5, 6, 11, 12]),
  (1246411650471258976, 0, [1, 8, 9, 0, 2, 12, 3, 5, 4, 10, 11, 6, 7]),
  (962468755525807462, 0, [0, 7, 8, 5, 6, 1, 2, 9, 10, 3, 4, 12, 11]),
  (1884080416154451493, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]),
  (282876161067737620, 0, [2, 6, 3, 4, 11, 8, 12, 10, 5, 0, 1, 7, 9]),
  (1190226017950632306, 0, [0, 2, 1, 7, 8, 12, 11, 4, 3, 6, 5, 10, 9]),
  (713812544302434086, 0, [0, 1, 2, 8, 7, 6, 5, 4, 3, 12, 11, 10, 9]),
  (2185731948341539853, 0, [1, 12, 3, 6, 7, 4, 5, 9, 8, 2, 0, 11, 10]),
  (1649345046702721081, 0, [12, 1, 3, 9, 5, 4, 7, 6, 10, 11, 0, 2, 8]),
  (265113698117671161, 0, [2, 4, 11, 6, 3, 0, 1, 5, 10, 8, 12, 7, 9]),
  (2086661006869286946, 0, [1, 3, 12, 8, 9, 11, 10, 7, 6, 2, 0, 4, 5]),
  (2263577097248133972, 0, [1, 0, 2, 6, 7, 8, 9, 10, 11, 12, 3, 4, 5]),
  (2233843973529237629, 0, [1, 11, 10, 0, 2, 4, 5, 7, 6, 8, 9, 3, 12]),
  (1960618263185806795, 0, [2, 0, 1, 12, 8, 7, 9, 10, 5, 6, 3, 4, 11]),
  (1797839539931046214, 0, [1, 8, 9, 4, 5, 3, 12, 2, 0, 7, 6, 11, 10]),
  (2157292632551213882, 0, [1, 8, 9, 6, 7, 0, 2, 12, 3, 5, 4, 10, 11]),
  (1859835307483949374, 0, [1, 11, 10, 9, 8, 6, 7, 5, 4, 2, 0, 12, 3]),
  (2118217940500763206, 0, [1, 0, 2, 3, 12, 11, 10, 9, 8, 7, 6, 5, 4]),
  (467962998190622875, 0, [2, 0, 1, 3, 6, 5, 10, 9, 7, 8, 12, 11, 4]),
  (1160954976534314775, 0, [1, 4, 5, 9, 8, 10, 11, 2, 0, 3, 12, 7, 6]),
  (1656708773586628190, 0, [2, 0, 1, 5, 10, 9, 7, 8, 12, 11, 4, 3, 6]),
  (1785539579941824841, 0, [1, 0, 2, 11, 10, 9, 8, 7, 6, 5, 4, 3, 12]),
  (572851460783309031, 0, [12, 2, 8, 3, 1, 0, 11, 4, 7, 9, 5, 10, 6]),
  (824940247520519034, 0, [2, 12, 8, 0, 1, 3, 6, 10, 5, 9, 7, 4, 11]),
  (965830393208318224, 0, [1, 4, 5, 12, 3, 0, 2, 11, 10, 8, 9, 6, 7]),
  (16557748430743581, 0, [2, 0, 1, 4, 11, 12, 8, 7, 9, 10, 5, 6, 3]),
  (2302531535115034639, 0, [1, 0, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 3]),
  (1832661569776764768, 0, [0, 5, 6, 12, 11, 7, 8, 3, 4, 1, 2, 10, 9]),
  (55682395789406491, 0, [0, 7, 8, 9, 10, 3, 4, 12, 11, 5, 6, 1, 2]),
  (39955619623567478, 1, [0, 2, 1, 8, 7, 5, 6, 11, 12, 4, 3, 9, 10]),
  (1382060777615474641, 0, [0, 5, 6, 11, 12, 9, 10, 2, 1, 4, 3, 8, 7]),
  (1704816679964483867, 1, [0, 1, 2, 7, 8, 9, 10, 11, 12, 3, 4, 5, 6]),
  (1018623586155397039, 0, [0, 7, 8, 10, 9, 2, 1, 6, 5, 11, 12, 4, 3]),
  (152271809890882189, 1, [0, 1, 2, 8, 7, 6, 5, 4, 3, 12, 11, 10, 9]),
  (1566680448842776320, 1, [0, 2, 1, 7, 8, 10, 9, 3, 4, 12, 11, 6, 5]),
  (1104306033558726216, 0, [1, 11, 10, 2, 0, 12, 3, 9, 8, 6, 7, 5, 4]),
  (2237728596294232148, 0, [1, 8, 9, 7, 6, 11, 10, 4, 5, 3, 12, 2, 0]),
  (811373976744065572, 0, [1, 8, 9, 5, 4, 10, 11, 6, 7, 0, 2, 12, 3]),
  (1543496244130998634, 0, [2, 0, 1, 8, 12, 11, 4, 3, 6, 5, 10, 9, 7]),
  (2080331914359439968, 0, [1, 0, 2, 7, 6, 5, 4, 3, 12, 11, 10, 9, 8]),
  (1087202498270610474, 0, [1, 6, 7, 10, 11, 8, 9, 4, 5, 0, 2, 3, 12]),
  (1444056545168377801, 0, [2, 6, 3, 9, 7, 1, 0, 5, 10, 12, 8, 11, 4]),
  (1564915054170378365, 0, [1, 3, 12, 5, 4, 0, 2, 6, 7, 10, 11, 9, 8]),
  (193091705690626138, 0, [1, 4, 5, 2, 0, 3, 12, 7, 6, 9, 8, 10, 11]),
  (1080619353708300199, 0, [2, 4, 11, 9, 7, 12, 8, 10, 5, 1, 0, 3, 6]),
  (214267577443785349, 0, [1, 12, 3, 10, 11, 0, 2, 8, 9, 5, 4, 7, 6]),
  (1628676216395679480, 0, [12, 1, 3, 8, 2, 0, 11, 10, 6, 7, 4, 5, 9]),
  (1247753210206222484, 0, [1, 12, 3, 5, 4, 7, 6, 10, 11, 0, 2, 8, 9]),
  (75332763728034465, 1, [0, 1, 2, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3]),
  (132864433492759954, 0, [1, 3, 12, 10, 11, 9, 8, 5, 4, 0, 2, 6, 7]),
  (1795810072893601765, 0, [2, 4, 11, 1, 0, 3, 6, 9, 7, 12, 8, 10, 5]),
  (623389626415413746, 0, [0, 7, 8, 11, 12, 4, 3, 10, 9, 2, 1, 6, 5]),
  (1451270980316722444, 0, [12, 1, 3, 7, 4, 5, 9, 8, 2, 0, 11, 10, 6]),
  (278850533838534425, 1, [0, 2, 1, 12, 11, 6, 5, 7, 8, 10, 9, 3, 4]),
  (1695203601551789175, 0, [0, 1, 2, 9, 10, 11, 12, 3, 4, 5, 6, 7, 8]),
  (603759010813714263, 0, [2, 3, 6, 9, 7, 10, 5, 8, 12, 1, 0, 4, 11]),
  (1224044514488723534, 0, [0, 2, 1, 9, 10, 5, 6, 3, 4, 11, 12, 8, 7]),
  (118197500723733152, 0, [1, 9, 8, 7, 6, 4, 5, 12, 3, 11, 10, 0, 2]),
  (321093612273620348, 0, [1, 9, 8, 5, 4, 6, 7, 2, 0, 10, 11, 3, 12])]

def cert32 : LeafCert := [
  (929906249932744567, 1, [0, 7, 8, 4, 3, 11, 12, 10, 9, 6, 5, 2, 1]),
  (656680539589313733, 0, [0, 9, 10, 6, 5, 12, 11, 3, 4, 2, 1, 8, 7]),
  (335068495630307473, 1, [0, 8, 7, 3, 4, 11, 12, 5, 6, 9, 10, 2, 1]),
  (1478477470692184593, 0, [1, 7, 6, 12, 3, 10, 11, 5, 4, 2, 0, 8, 9]),
  (2140780170563524079, 0, [1, 10, 11, 4, 5, 2, 0, 9, 8, 7, 6, 12, 3]),
  (1319325417554970580, 0, [1, 2, 0, 8, 9, 7, 6, 3, 12, 10, 11, 4, 5]),
  (412391653644083976, 0, [1, 5, 4, 11, 10, 2, 0, 6, 7, 8, 9, 12, 3]),
  (622060193074795576, 0, [2, 1, 0, 7, 9, 8, 12, 3, 6, 10, 5, 4, 11]),
  (1047350025422311259, 1, [0, 8, 7, 3, 4, 11, 12, 5, 6, 10, 9, 1, 2]),
  (725737981463304999, 0, [0, 9, 10, 6, 5, 12, 11, 3, 4, 1, 2, 7, 8]),
  (569190744321919145, 1, [0, 7, 8, 4, 3, 11, 12, 10, 9, 5, 6, 1, 2]),
  (600420447076766893, 0, [1, 2, 0, 8, 9, 7, 6, 3, 12, 11, 10, 5, 4]),
  (693471496930425847, 0, [1, 5, 4, 11, 10, 2, 0, 6, 7, 9, 8, 3, 12]),
  (382112448827724446, 0, [2, 1, 0, 7, 9, 8, 12, 3, 6, 5, 10, 11, 4]),
  (426280429409497701, 0, [1, 7, 6, 12, 3, 10, 11, 5, 4, 0, 2, 9, 8]),
  (1169235480552689894, 0, [1, 10, 11, 4, 5, 2, 0, 9, 8, 6, 7, 3, 12]),
  (1893987327415281081, 0, [1, 10, 11, 4, 5, 2, 0, 9, 8, 12, 3, 7, 6]),
  (250447018072926616, 0, [1, 7, 6, 12, 3, 10, 11, 5, 4, 8, 9, 2, 0]),
  (415382760018454163, 0, [2, 1, 0, 7, 9, 8, 12, 3, 6, 4, 11, 10, 5]),
  (1949850964358275798, 0, [1, 5, 4, 11, 10, 2, 0, 6, 7, 12, 3, 8, 9]),
  (2042902014211934752, 0, [1, 2, 0, 8, 9, 7, 6, 3, 12, 4, 5, 10, 11]),
  (107536703160505172, 1, [0, 7, 8, 4, 3, 11, 12, 10, 9, 2, 1, 6, 5]),
  (1705562078413046041, 0, [0, 9, 10, 6, 5, 12, 11, 3, 4, 8, 7, 2, 1]),
  (721315926922903908, 1, [0, 8, 7, 3, 4, 11, 12, 5, 6, 2, 1, 9, 10]),
  (752141366267343965, 0, [2, 1, 0, 7, 9, 8, 12, 3, 6, 11, 4, 5, 10]),
  (1421825662469226480, 0, [1, 5, 4, 11, 10, 2, 0, 6, 7, 3, 12, 9, 8]),
  (514891898558339876, 0, [1, 2, 0, 8, 9, 7, 6, 3, 12, 5, 4, 11, 10]),
  (1579379808084210998, 0, [1, 10, 11, 4, 5, 2, 0, 9, 8, 3, 12, 6, 7]),
  (16491850013709240, 0, [1, 7, 6, 12, 3, 10, 11, 5, 4, 9, 8, 0, 2]),
  (67962320212795510, 1, [0, 8, 7, 3, 4, 11, 12, 5, 6, 1, 2, 10, 9]),
  (1389559177936347328, 0, [0, 9, 10, 6, 5, 12, 11, 3, 4, 7, 8, 1, 2]),
  (565063070773149266, 1, [0, 7, 8, 4, 3, 11, 12, 10, 9, 1, 2, 5, 6]),
  (212155574699413318, 0, [0, 11, 12, 1, 2, 4, 3, 9, 10, 8, 7, 5, 6]),
  (1939376662306498642, 0, [0, 12, 11, 2, 1, 3, 4, 7, 8, 10, 9, 5, 6]),
  (1380630625529470364, 0, [2, 8, 12, 6, 3, 5, 10, 4, 11, 1, 0, 7, 9]),
  (287389929067609367, 0, [12, 0, 11, 2, 8, 7, 4, 3, 1, 6, 10, 9, 5]),
  (429678675226234042, 0, [0, 12, 11, 2, 1, 3, 4, 7, 8, 9, 10, 6, 5]),
  (2273578236035364346, 0, [0, 11, 12, 1, 2, 4, 3, 9, 10, 7, 8, 6, 5]),
  (2160821248931462764, 0, [2, 8, 12, 6, 3, 5, 10, 4, 11, 0, 1, 9, 7]),
  (357988023670566935, 0, [12, 0, 11, 2, 8, 7, 4, 3, 1, 10, 6, 5, 9]),
  (1298373144492804763, 0, [12, 0, 11, 2, 8, 7, 4, 3, 1, 9, 5, 6, 10]),
  (1341367171674431970, 0, [2, 8, 12, 6, 3, 5, 10, 4, 11, 7, 9, 1, 0]),
  (1373607498861000812, 0, [0, 11, 12, 1, 2, 4, 3, 9, 10, 5, 6, 8, 7]),
  (782621134897403692, 0, [0, 12, 11, 2, 1, 3, 4, 7, 8, 5, 6, 10, 9]),
  (530445488052952741, 0, [12, 0, 11, 2, 8, 7, 4, 3, 1, 5, 9, 10, 6]),
  (2203063557575956610, 0, [2, 8, 12, 6, 3, 5, 10, 4, 11, 9, 7, 0, 1]),
  (1628363122067491381, 0, [0, 12, 11, 2, 1, 3, 4, 7, 8, 6, 5, 9, 10]),
  (920698284901849281, 0, [0, 11, 12, 1, 2, 4, 3, 9, 10, 6, 5, 7, 8]),
  (1084652087531854986, 0, [2, 1, 0, 8, 12, 3, 6, 7, 9, 11, 4, 5, 10]),
  (1580405884584168401, 0, [1, 10, 11, 2, 0, 9, 8, 4, 5, 12, 3, 7, 6]),
  (1383603134648699156, 0, [1, 2, 0, 7, 6, 3, 12, 8, 9, 5, 4, 11, 10]),
  (1056960555406188155, 0, [1, 5, 4, 2, 0, 6, 7, 11, 10, 3, 12, 9, 8]),
  (749114498548239164, 0, [0, 9, 10, 12, 11, 3, 4, 6, 5, 1, 2, 7, 8]),
  (974022738682513703, 1, [0, 8, 7, 11, 12, 5, 6, 3, 4, 10, 9, 1, 2]),
  (522217676216858518, 0, [1, 7, 6, 10, 11, 5, 4, 12, 3, 8, 9, 2, 0]),
  (1159886441900051035, 1, [0, 7, 8, 11, 12, 10, 9, 4, 3, 5, 6, 1, 2]),
  (629886075860965036, 0, [1, 2, 0, 7, 6, 3, 12, 8, 9, 4, 5, 10, 11]),
  (549761799127540771, 0, [1, 10, 11, 2, 0, 9, 8, 4, 5, 3, 12, 6, 7]),
  (1045515596179854186, 0, [2, 1, 0, 8, 12, 3, 6, 7, 9, 4, 11, 10, 5]),
  (1296289786026133482, 1, [0, 8, 7, 11, 12, 5, 6, 3, 4, 9, 10, 2, 1]),
  (145840028648348002, 0, [1, 7, 6, 10, 11, 5, 4, 12, 3, 9, 8, 0, 2]),
  (1435768393028750726, 1, [0, 7, 8, 11, 12, 10, 9, 4, 3, 6, 5, 2, 1]),
  (1708276321654602720, 0, [1, 5, 4, 2, 0, 6, 7, 11, 10, 12, 3, 8, 9]),
  (1521198026160408021, 0, [0, 9, 10, 12, 11, 3, 4, 6, 5, 2, 1, 8, 7]),
  (618988406469921498, 0, [0, 9, 10, 12, 11, 3, 4, 6, 5, 7, 8, 1, 2]),
  (311142349611972507, 0, [1, 5, 4, 2, 0, 6, 7, 11, 10, 9, 8, 3, 12]),
  (2119650141140349315, 1, [0, 7, 8, 11, 12, 10, 9, 4, 3, 1, 2, 5, 6]),
  (1103735496307058088, 0, [1, 7, 6, 10, 11, 5, 4, 12, 3, 2, 0, 8, 9]),
  (1799112991371795644, 1, [0, 8, 7, 11, 12, 5, 6, 3, 4, 1, 2, 10, 9]),
  (2194884495508545364, 0, [2, 1, 0, 8, 12, 3, 6, 7, 9, 5, 10, 11, 4]),
  (45547287939748205, 0, [1, 10, 11, 2, 0, 9, 8, 4, 5, 7, 6, 12, 3]),
  (1389532595405610191, 0, [1, 2, 0, 7, 6, 3, 12, 8, 9, 11, 10, 5, 4]),
  (1137105994546970086, 1, [0, 7, 8, 11, 12, 10, 9, 4, 3, 2, 1, 6, 5]),
  (1774774760230162603, 0, [1, 7, 6, 10, 11, 5, 4, 12, 3, 0, 2, 9, 8]),
  (1782985454535678333, 1, [0, 8, 7, 11, 12, 5, 6, 3, 4, 2, 1, 9, 10]),
  (657267030223858528, 0, [0, 9, 10, 12, 11, 3, 4, 6, 5, 8, 7, 2, 1]),
  (470188734729663829, 0, [1, 5, 4, 2, 0, 6, 7, 11, 10, 8, 9, 12, 3]),
  (143546155487152828, 0, [1, 2, 0, 7, 6, 3, 12, 8, 9, 10, 11, 4, 5]),
  (1370852989750969834, 0, [1, 10, 11, 2, 0, 9, 8, 4, 5, 6, 7, 3, 12]),
  (1527358791395866626, 0, [2, 1, 0, 8, 12, 3, 6, 7, 9, 10, 5, 4, 11]),
  (264172931731807664, 1, [0, 7, 8, 12, 11, 3, 4, 9, 10, 5, 6, 1, 2]),
  (260581821448060310, 0, [0, 9, 10, 11, 12, 5, 6, 4, 3, 1, 2, 7, 8]),
  (264712479431071503, 1, [0, 8, 7, 12, 11, 4, 3, 6, 5, 10, 9, 1, 2]),
  (3001919526482238, 0, [1, 7, 6, 11, 10, 3, 12, 4, 5, 8, 9, 2, 0]),
  (1000953728921360401, 0, [1, 10, 11, 0, 2, 5, 4, 8, 9, 12, 3, 7, 6]),
  (2011809451867737176, 0, [1, 2, 0, 6, 7, 9, 8, 12, 3, 5, 4, 11, 10]),
  (1114782095538371796, 0, [1, 5, 4, 0, 2, 10, 11, 7, 6, 3, 12, 9, 8]),
  (190241645289160888, 0, [2, 1, 0, 12, 8, 9, 7, 6, 3, 11, 4, 5, 10]),
  (2070148059107002103, 0, [12, 0, 11, 7, 4, 3, 1, 2, 8, 5, 9, 10, 6]),
  (1707156429856085064, 0, [2, 8, 12, 3, 6, 11, 4, 10, 5, 1, 0, 7, 9]),
  (1297576033889899611, 0, [0, 12, 11, 1, 2, 8, 7, 4, 3, 10, 9, 5, 6]),
  (1996216772664355327, 0, [0, 11, 12, 2, 1, 10, 9, 3, 4, 8, 7, 5, 6]),
  (930316442510192179, 0, [2, 1, 0, 9, 7, 6, 3, 12, 8, 10, 5, 4, 11]),
  (356751891415712568, 0, [1, 2, 0, 9, 8, 12, 3, 6, 7, 10, 11, 4, 5]),
  (326708246983974663, 0, [1, 10, 11, 5, 4, 8, 9, 0, 2, 7, 6, 12, 3]),
  (489936145062286023, 0, [0, 9, 10, 5, 6, 4, 3, 11, 12, 2, 1, 8, 7]),
  (1944899652125956002, 0, [1, 5, 4, 10, 11, 7, 6, 0, 2, 8, 9, 12, 3]),
  (940382656685134404, 0, [1, 7, 6, 3, 12, 4, 5, 11, 10, 2, 0, 8, 9]),
  (1739877445602724405, 1, [0, 8, 7, 4, 3, 6, 5, 12, 11, 9, 10, 2, 1]),
  (1784516716600503665, 1, [0, 7, 8, 3, 4, 9, 10, 12, 11, 6, 5, 2, 1]),
  (1364077615236775358, 1, [0, 7, 8, 10, 9, 4, 3, 11, 12, 2, 1, 6, 5]),
  (1016762270982422947, 1, [0, 8, 7, 5, 6, 3, 4, 11, 12, 2, 1, 9, 10]),
  (1512516068034736362, 0, [0, 9, 10, 3, 4, 6, 5, 12, 11, 7, 8, 1, 2]),
  (917519724288817184, 0, [0, 11, 12, 9, 10, 1, 2, 4, 3, 5, 6, 8, 7]),
  (1224205847811141229, 0, [0, 12, 11, 7, 8, 2, 1, 3, 4, 5, 6, 10, 9]),
  (1283199101152366095, 1, [0, 8, 7, 6, 5, 12, 11, 4, 3, 1, 2, 10, 9]),
  (992728810325870517, 1, [0, 7, 8, 9, 10, 12, 11, 3, 4, 1, 2, 5, 6]),
  (472487017520166582, 0, [0, 9, 10, 4, 3, 11, 12, 5, 6, 8, 7, 2, 1]),
  (407665123304590312, 0, [1, 7, 6, 5, 4, 12, 3, 10, 11, 0, 2, 9, 8]),
  (1391922045229253419, 0, [1, 10, 11, 9, 8, 4, 5, 2, 0, 3, 12, 6, 7]),
  (2224853801113213209, 0, [1, 7, 6, 4, 5, 11, 10, 3, 12, 9, 8, 0, 2]),
  (1302136346086531095, 0, [1, 10, 11, 8, 9, 0, 2, 5, 4, 6, 7, 3, 12]),
  (1604106466401852262, 0, [1, 5, 4, 6, 7, 11, 10, 2, 0, 9, 8, 3, 12]),
  (2241775232085044779, 0, [1, 2, 0, 3, 12, 8, 9, 7, 6, 4, 5, 10, 11]),
  (2060165296242696839, 0, [2, 1, 0, 3, 6, 7, 9, 8, 12, 4, 11, 10, 5]),
  (1071507360233027372, 0, [2, 8, 12, 4, 11, 6, 3, 5, 10, 7, 9, 1, 0]),
  (1100470346234242004, 0, [12, 0, 11, 1, 3, 4, 7, 8, 2, 10, 6, 5, 9]),
  (1391671625779577664, 0, [1, 5, 4, 7, 6, 0, 2, 10, 11, 12, 3, 8, 9]),
  (1555439071557152863, 0, [2, 1, 0, 6, 3, 12, 8, 9, 7, 5, 10, 11, 4]),
  (1130500613574252238, 0, [1, 2, 0, 12, 3, 6, 7, 9, 8, 11, 10, 5, 4]),
  (1467585527952944338, 1, [0, 8, 7, 12, 11, 4, 3, 6, 5, 9, 10, 2, 1]),
  (1471716185935955531, 0, [0, 9, 10, 11, 12, 5, 6, 4, 3, 2, 1, 8, 7]),
  (1584803548854253157, 1, [0, 7, 8, 12, 11, 3, 4, 9, 10, 6, 5, 2, 1]),
  (892885092444479109, 0, [1, 2, 0, 6, 7, 9, 8, 12, 3, 4, 5, 10, 11]),
  (2100266794463943886, 0, [1, 5, 4, 0, 2, 10, 11, 7, 6, 12, 3, 8, 9]),
  (733952200029516022, 0, [2, 1, 0, 12, 8, 9, 7, 6, 3, 4, 11, 10, 5]),
  (697540124244029897, 0, [1, 7, 6, 11, 10, 3, 12, 4, 5, 9, 8, 0, 2]),
  (2229083125611010460, 0, [1, 10, 11, 0, 2, 5, 4, 8, 9, 3, 12, 6, 7]),
  (1853247224411924372, 0, [2, 8, 12, 3, 6, 11, 4, 10, 5, 0, 1, 9, 7]),
  (691360845633834862, 0, [12, 0, 11, 7, 4, 3, 1, 2, 8, 9, 5, 6, 10]),
  (213807925363398867, 0, [0, 12, 11, 1, 2, 8, 7, 4, 3, 9, 10, 6, 5]),
  (2146352506022791678, 0, [0, 11, 12, 2, 1, 10, 9, 3, 4, 7, 8, 6, 5]),
  (2137320149015076207, 0, [1, 10, 11, 5, 4, 8, 9, 0, 2, 6, 7, 3, 12]),
  (717006718098861802, 0, [1, 2, 0, 9, 8, 12, 3, 6, 7, 11, 10, 5, 4]),
  (1533711953488858691, 0, [2, 1, 0, 9, 7, 6, 3, 12, 8, 5, 10, 11, 4]),
  (768445146178521669, 0, [1, 7, 6, 3, 12, 4, 5, 11, 10, 0, 2, 9, 8]),
  (1881559522794471730, 1, [0, 8, 7, 4, 3, 6, 5, 12, 11, 10, 9, 1, 2]),
  (2162262562016847046, 1, [0, 7, 8, 3, 4, 9, 10, 12, 11, 5, 6, 1, 2]),
  (825657814121216161, 0, [0, 9, 10, 5, 6, 4, 3, 11, 12, 1, 2, 7, 8]),
  (1479540247442331147, 0, [1, 5, 4, 10, 11, 7, 6, 0, 2, 9, 8, 3, 12]),
  (1601942792212587577, 0, [0, 9, 10, 3, 4, 6, 5, 12, 11, 8, 7, 2, 1]),
  (2097696589264900992, 1, [0, 8, 7, 5, 6, 3, 4, 11, 12, 1, 2, 10, 9]),
  (834808022281331130, 1, [0, 7, 8, 10, 9, 4, 3, 11, 12, 1, 2, 5, 6]),
  (483095789066918729, 0, [0, 12, 11, 7, 8, 2, 1, 3, 4, 6, 5, 9, 10]),
  (2180051699073719274, 0, [0, 11, 12, 9, 10, 1, 2, 4, 3, 6, 5, 7, 8]),
  (737514160346552792, 0, [0, 9, 10, 4, 3, 11, 12, 5, 6, 7, 8, 1, 2]),
  (2232645085928047230, 1, [0, 8, 7, 6, 5, 12, 11, 4, 3, 2, 1, 9, 10]),
  (1607542154025325357, 1, [0, 7, 8, 9, 10, 12, 11, 3, 4, 2, 1, 6, 5]),
  (331097836607387955, 0, [1, 5, 4, 6, 7, 11, 10, 2, 0, 8, 9, 12, 3]),
  (1621026200987790679, 0, [1, 2, 0, 3, 12, 8, 9, 7, 6, 5, 4, 11, 10]),
  (2127978447050293195, 0, [2, 1, 0, 3, 6, 7, 9, 8, 12, 11, 4, 5, 10]),
  (1485827358142533906, 0, [2, 8, 12, 4, 11, 6, 3, 5, 10, 9, 7, 0, 1]),
  (1665528209159428870, 0, [12, 0, 11, 1, 3, 4, 7, 8, 2, 6, 10, 9, 5]),
  (1816797070400191716, 0, [1, 5, 4, 7, 6, 0, 2, 10, 11, 3, 12, 9, 8]),
  (929533645789968456, 0, [1, 2, 0, 12, 3, 6, 7, 9, 8, 10, 11, 4, 5]),
  (387916714605022851, 0, [2, 1, 0, 6, 3, 12, 8, 9, 7, 10, 5, 4, 11]),
  (937308267195587030, 0, [1, 7, 6, 5, 4, 12, 3, 10, 11, 2, 0, 8, 9]),
  (490378688850042664, 0, [1, 10, 11, 9, 8, 4, 5, 2, 0, 12, 3, 7, 6]),
  (1782509644593728642, 0, [1, 7, 6, 4, 5, 11, 10, 3, 12, 8, 9, 2, 0]),
  (641219440075644619, 0, [1, 10, 11, 8, 9, 0, 2, 5, 4, 7, 6, 12, 3]),
  (889028042382612184, 0, [1, 10, 11, 0, 2, 5, 4, 8, 9, 7, 6, 12, 3]),
  (1886979851777490347, 0, [1, 7, 6, 11, 10, 3, 12, 4, 5, 2, 0, 8, 9]),
  (1073647713609913863, 0, [2, 1, 0, 12, 8, 9, 7, 6, 3, 5, 10, 11, 4]),
  (1553160371618009035, 0, [1, 5, 4, 0, 2, 10, 11, 7, 6, 9, 8, 3, 12]),
  (454699064423779861, 0, [1, 2, 0, 6, 7, 9, 8, 12, 3, 11, 10, 5, 4]),
  (999716427167267087, 1, [0, 7, 8, 12, 11, 3, 4, 9, 10, 1, 2, 5, 6]),
  (101517636494626570, 0, [0, 9, 10, 11, 12, 5, 6, 4, 3, 7, 8, 1, 2]),
  (2201796036860445534, 1, [0, 8, 7, 12, 11, 4, 3, 6, 5, 1, 2, 10, 9]),
  (1587299179126577511, 0, [0, 11, 12, 2, 1, 10, 9, 3, 4, 5, 6, 8, 7]),
  (1845923498663896306, 0, [0, 12, 11, 1, 2, 8, 7, 4, 3, 5, 6, 10, 9]),
  (1513367892683930735, 0, [12, 0, 11, 7, 4, 3, 1, 2, 8, 10, 6, 5, 9]),
  (1436343102697710853, 0, [2, 8, 12, 3, 6, 11, 4, 10, 5, 7, 9, 1, 0]),
  (1116110985067066302, 0, [1, 5, 4, 10, 11, 7, 6, 0, 2, 12, 3, 8, 9]),
  (265231482917042330, 0, [0, 9, 10, 5, 6, 4, 3, 11, 12, 8, 7, 2, 1]),
  (1428720425352051595, 1, [0, 7, 8, 3, 4, 9, 10, 12, 11, 2, 1, 6, 5]),
  (495518960223523810, 1, [0, 8, 7, 4, 3, 6, 5, 12, 11, 2, 1, 9, 10]),
  (516694831976683021, 0, [1, 7, 6, 3, 12, 4, 5, 11, 10, 8, 9, 2, 0]),
  (2282920699442363081, 0, [2, 1, 0, 9, 7, 6, 3, 12, 8, 4, 11, 10, 5]),
  (1878644514410535647, 0, [1, 2, 0, 9, 8, 12, 3, 6, 7, 4, 5, 10, 11]),
  (1130369241677842762, 0, [1, 10, 11, 5, 4, 8, 9, 0, 2, 12, 3, 7, 6]),
  (490559249423353240, 0, [1, 10, 11, 9, 8, 4, 5, 2, 0, 6, 7, 3, 12]),
  (1474816171348016347, 0, [1, 7, 6, 5, 4, 12, 3, 10, 11, 9, 8, 0, 2]),
  (623520866806518020, 0, [1, 10, 11, 8, 9, 0, 2, 5, 4, 3, 12, 6, 7]),
  (2006646420993529857, 0, [1, 7, 6, 4, 5, 11, 10, 3, 12, 0, 2, 9, 8]),
  (881228735256350766, 0, [2, 1, 0, 3, 6, 7, 9, 8, 12, 10, 5, 4, 11]),
  (174276476967950181, 0, [1, 2, 0, 3, 12, 8, 9, 7, 6, 10, 11, 4, 5]),
  (1464204841348352905, 0, [1, 5, 4, 6, 7, 11, 10, 2, 0, 3, 12, 9, 8]),
  (1415923707130676600, 0, [12, 0, 11, 1, 3, 4, 7, 8, 2, 5, 9, 10, 6]),
  (381720053796668463, 0, [2, 8, 12, 4, 11, 6, 3, 5, 10, 1, 0, 7, 9]),
  (1618903650330650796, 0, [2, 1, 0, 6, 3, 12, 8, 9, 7, 11, 4, 5, 10]),
  (2169225224008496041, 0, [1, 2, 0, 12, 3, 6, 7, 9, 8, 5, 4, 11, 10]),
  (1281961799398272781, 0, [1, 5, 4, 7, 6, 0, 2, 10, 11, 8, 9, 12, 3]),
  (1577316416262272247, 1, [0, 7, 8, 10, 9, 4, 3, 11, 12, 6, 5, 2, 1]),
  (1399289438070572013, 1, [0, 8, 7, 5, 6, 3, 4, 11, 12, 9, 10, 2, 1]),
  (1555795239715468805, 0, [0, 9, 10, 3, 4, 6, 5, 12, 11, 1, 2, 7, 8]),
  (1598874329076101420, 0, [0, 11, 12, 9, 10, 1, 2, 4, 3, 8, 7, 5, 6]),
  (229021566218554606, 0, [0, 12, 11, 7, 8, 2, 1, 3, 4, 10, 9, 5, 6]),
  (2181613911561933142, 1, [0, 7, 8, 9, 10, 12, 11, 3, 4, 5, 6, 1, 2]),
  (2016526736430382184, 1, [0, 8, 7, 6, 5, 12, 11, 4, 3, 10, 9, 1, 2]),
  (2201146407657683863, 0, [0, 9, 10, 4, 3, 11, 12, 5, 6, 2, 1, 8, 7]),
  (1697133895671763648, 0, [2, 1, 0, 12, 8, 9, 7, 6, 3, 10, 5, 4, 11]),
  (1232609202193723655, 0, [1, 5, 4, 0, 2, 10, 11, 7, 6, 8, 9, 12, 3]),
  (335581845864358275, 0, [1, 2, 0, 6, 7, 9, 8, 12, 3, 10, 11, 4, 5]),
  (1881753566899065327, 0, [1, 10, 11, 0, 2, 5, 4, 8, 9, 6, 7, 3, 12]),
  (1107453559052351939, 0, [1, 7, 6, 11, 10, 3, 12, 4, 5, 0, 2, 9, 8]),
  (2066724419569586997, 1, [0, 8, 7, 12, 11, 4, 3, 6, 5, 2, 1, 9, 10]),
  (1861159810721712010, 0, [0, 9, 10, 11, 12, 5, 6, 4, 3, 8, 7, 2, 1]),
  (846282546847026513, 1, [0, 7, 8, 12, 11, 3, 4, 9, 10, 2, 1, 6, 5]),
  (183405688776336082, 0, [0, 11, 12, 2, 1, 10, 9, 3, 4, 6, 5, 7, 8]),
  (250123679459171863, 0, [0, 12, 11, 1, 2, 8, 7, 4, 3, 6, 5, 9, 10]),
  (916527389624340309, 0, [2, 8, 12, 3, 6, 11, 4, 10, 5, 9, 7, 0, 1]),
  (1638397349165292898, 0, [12, 0, 11, 7, 4, 3, 1, 2, 8, 6, 10, 9, 5]),
  (161182407011120883, 1, [0, 7, 8, 3, 4, 9, 10, 12, 11, 1, 2, 5, 6]),
  (1419726182359803244, 1, [0, 8, 7, 4, 3, 6, 5, 12, 11, 1, 2, 10, 9]),
  (1005316466926490144, 0, [1, 7, 6, 3, 12, 4, 5, 11, 10, 9, 8, 0, 2]),
  (996131226345169738, 0, [1, 5, 4, 10, 11, 7, 6, 0, 2, 3, 12, 9, 8]),
  (1650013659666284724, 0, [0, 9, 10, 5, 6, 4, 3, 11, 12, 7, 8, 1, 2]),
  (1942284473303629557, 0, [1, 10, 11, 5, 4, 8, 9, 0, 2, 3, 12, 6, 7]),
  (278435977841719221, 0, [1, 2, 0, 9, 8, 12, 3, 6, 7, 5, 4, 11, 10]),
  (789733015539109238, 0, [2, 1, 0, 9, 7, 6, 3, 12, 8, 11, 4, 5, 10]),
  (326852865423832350, 0, [2, 1, 0, 3, 6, 7, 9, 8, 12, 5, 10, 11, 4]),
  (1359147433932387511, 0, [1, 2, 0, 3, 12, 8, 9, 7, 6, 11, 10, 5, 4]),
  (1996816199615580028, 0, [1, 5, 4, 6, 7, 11, 10, 2, 0, 12, 3, 8, 9]),
  (807522152595981466, 0, [12, 0, 11, 1, 3, 4, 7, 8, 2, 9, 5, 6, 10]),
  (2050389642948099199, 0, [2, 8, 12, 4, 11, 6, 3, 5, 10, 0, 1, 9, 7]),
  (1111015519369388709, 0, [1, 2, 0, 12, 3, 6, 7, 9, 8, 4, 5, 10, 11]),
  (1778015566249278934, 0, [2, 1, 0, 6, 3, 12, 8, 9, 7, 4, 11, 10, 5]),
  (849844507164063283, 0, [1, 5, 4, 7, 6, 0, 2, 10, 11, 9, 8, 3, 12]),
  (717522351256829876, 0, [1, 10, 11, 9, 8, 4, 5, 2, 0, 7, 6, 12, 3]),
  (270592772911285510, 0, [1, 7, 6, 5, 4, 12, 3, 10, 11, 8, 9, 2, 0]),
  (467555340559717759, 0, [1, 10, 11, 8, 9, 0, 2, 5, 4, 12, 3, 7, 6]),
  (1632108145255327687, 0, [1, 7, 6, 4, 5, 11, 10, 3, 12, 2, 0, 8, 9]),
  (725971244010380406, 0, [0, 9, 10, 3, 4, 6, 5, 12, 11, 2, 1, 8, 7]),
  (882477045655277198, 1, [0, 8, 7, 5, 6, 3, 4, 11, 12, 10, 9, 1, 2]),
  (1620023290192794415, 1, [0, 7, 8, 10, 9, 4, 3, 11, 12, 5, 6, 1, 2]),
  (747278202810020425, 0, [0, 12, 11, 7, 8, 2, 1, 3, 4, 9, 10, 6, 5]),
  (292998662681691062, 0, [0, 11, 12, 9, 10, 1, 2, 4, 3, 7, 8, 6, 5]),
  (1929127417217702207, 0, [0, 9, 10, 4, 3, 11, 12, 5, 6, 1, 2, 7, 8]),
  (558390126828976428, 1, [0, 7, 8, 9, 10, 12, 11, 3, 4, 6, 5, 2, 1]),
  (2113747088445003886, 1, [0, 8, 7, 6, 5, 12, 11, 4, 3, 9, 10, 2, 1])]

theorem pairsLit_eq : maskList 13 2 = pairsLit := by decide +kernel

theorem pairsLit_mem (t : ℕ) : t ∈ pairsLit ↔ t ∈ maskList 13 2 := by
  rw [pairsLit_eq]

/-- Every triple system on thirteen points through the first seed is one of the two models,
given the Boolean evaluation of the classifier on the first certificate. -/
theorem classifySeed5 (h : classify cert5 pairsLit 20 seed5 = true) (D : Set ℕ)
    (hD : System 13 3 D) (hpin : Pins D seed5) : KnownRepresentative D :=
  classify_sound pairsLit_mem 20 hD hpin h

/-- The same statement for the second seed and the second certificate. -/
theorem classifySeed32 (h : classify cert32 pairsLit 20 seed32 = true) (D : Set ℕ)
    (hD : System 13 3 D) (hpin : Pins D seed32) : KnownRepresentative D :=
  classify_sound pairsLit_mem 20 hD hpin h

end OMA.Erdos835Enumeration

theorem OMA.solution : type_of% @Erdos835.johnson_chromaticNumber := by
  have hremaining :
      (OMA.Erdos835Enumeration.classify OMA.Erdos835Enumeration.cert5
        OMA.Erdos835Enumeration.pairsLit 20 OMA.Erdos835Enumeration.seed5 = true) ∧
      (OMA.Erdos835Enumeration.classify OMA.Erdos835Enumeration.cert32
        OMA.Erdos835Enumeration.pairsLit 20 OMA.Erdos835Enumeration.seed32 = true) ∧
      (OMA.Erdos835Enumeration.checkOffPointCompleteness 0 OMA.Erdos835Overlap.models8 = true) ∧
      (OMA.Erdos835Enumeration.checkOffPointCompleteness 1 OMA.Erdos835Overlap.models13 = true) ∧
      (¬ OMA.Erdos835Design.HasSteiner 17 5) ∧
      (∀ k ≥ 16, (k+1).Prime → ¬ OMA.Erdos835OddGraph.HasCover k) := by
    sorry
  obtain ⟨hc5, hc32, hm8, hm13, h17, hlarge⟩ := hremaining
  have hk0 : ¬ OMA.Erdos835Enumeration.WithKnownLink 0 :=
    OMA.Erdos835Enumeration.exclude_paired_of_exhaustive OMA.Erdos835Overlap.models8_checked
      (OMA.Erdos835Enumeration.exhaustive_of_check hm8)
  have hk1 : ¬ OMA.Erdos835Enumeration.WithKnownLink 1 :=
    OMA.Erdos835Enumeration.exclude_paired_of_exhaustive OMA.Erdos835Overlap.models13_checked
      (OMA.Erdos835Enumeration.exhaustive_of_check hm13)
  have hpaired : ¬ OMA.Erdos835Enumeration.HasPairedLinks := fun h =>
    (OMA.Erdos835Enumeration.normalize_paired OMA.Erdos835Enumeration.checkSecondWords_true h).elim
      (fun h5 => (OMA.Erdos835Enumeration.withKnownLink_of_classified
        (OMA.Erdos835Enumeration.classifySeed5 hc5) h5).elim hk0 hk1)
      (fun h32 => (OMA.Erdos835Enumeration.withKnownLink_of_classified
        (OMA.Erdos835Enumeration.classifySeed32 hc32) h32).elim hk0 hk1)
  exact erdos835_of_steiner_and_odd_cover
    (fun h => hpaired (OMA.Erdos835Enumeration.pairedLinks_of_steiner h))
    h17 hlarge
