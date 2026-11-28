import FormalConjectures.Wikipedia.TotalColoringConjecture
import Mathlib

-- Problem: The total colouring conjecture (Behzad 1965, Vizing 1968) — maxDegree le five
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/TotalColoringConjecture.lean:65 (declaration TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- CREDIT: namespace OMA.TotalC3 (Delta in {2, 3}, Rosenfeld-Vijayaditya) adapted from @koolkao PR #8576
-- (https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/8576, proofs/TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1.H1.lean).
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Structure of this (partial) proof.

* A total colouring is handled as a pair `φ : V → Fin n` (vertices) and a symmetric
  `ψ : V → V → Fin n` (edges); `totalColorable_of_good` converts it to `TotalColorable`.
* Maximum degree 0 and 1: direct constructions (`case_zero`, `case_one`).
* Maximum degree 2: vertices are added one at a time (`step2`); when the new vertex has two
  coloured neighbours and all three lists coincide, one neighbour is recoloured; the finite core
  is the `decide` lemma `fin2` over `Fin 4`.
* Maximum degree `D` in `3..5`: a vertex with at most two coloured neighbours is added greedily
  (`stepD`), so by strong induction everything reduces to induced subgraphs of minimum degree at
  least three (`reduce_to_core`).
* Kempe-chain tools for the remaining core: `kempe_swap` and the inductive component `KR` with
  `kempe_component`.
* Remaining gap: `core_colorable` (Rosenfeld and Vijayaditya for three, Kostochka for four and
  five). A radius-one local recolouring is provably insufficient there, so a global chain argument
  is required.
-/

open SimpleGraph

namespace OMATC

def Good {V : Type} (G : SimpleGraph V) {n : ℕ} (φ : V → Fin n) (ψ : V → V → Fin n) : Prop :=
  (∀ u v, ψ u v = ψ v u) ∧ (∀ u v, G.Adj u v → φ u ≠ φ v) ∧
  (∀ u v, G.Adj u v → φ u ≠ ψ u v) ∧
  (∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → ψ u v ≠ ψ u w)

lemma totalColorable_of_good {V : Type} (G : SimpleGraph V) {n : ℕ} (φ : V → Fin n)
    (ψ : V → V → Fin n) (h : Good G φ ψ) : G.TotalColorable n := by
  obtain ⟨hs, hv, hve, he⟩ := h
  let c : V ⊕ G.edgeSet → Fin n := fun x =>
    match x with
    | Sum.inl v => φ v
    | Sum.inr e => Sym2.lift ⟨fun a b => ψ a b, fun a b => hs a b⟩ e.1
  refine ⟨c, ?_, ?_, ?_⟩
  · intro u v huv
    exact hv u v huv
  · rintro ⟨e, he1⟩ ⟨f, hf1⟩ hne ⟨v, hve1, hvf1⟩
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hve1
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hvf1
    have hab : a ≠ b := by
      rintro rfl
      exact hne rfl
    have ha : G.Adj v a := (G.mem_edgeSet).mp he1
    have hb : G.Adj v b := (G.mem_edgeSet).mp hf1
    show ψ v a ≠ ψ v b
    exact he v a b ha hb hab
  · rintro v ⟨e, he1⟩ hve1
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hve1
    have ha : G.Adj v a := (G.mem_edgeSet).mp he1
    show φ v ≠ ψ v a
    exact hve v a ha

lemma tcn_le {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (h : G.TotalColorable n) : G.totalChromaticNumber ≤ n := Nat.sInf_le h

lemma adj_unique_of_deg_le_one {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 1) {u v w : V} (hv : G.Adj u v) (hw : G.Adj u w) :
    v = w := by
  by_contra hne
  have hsub : ({v, w} : Finset V) ⊆ G.neighborFinset u := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (G.mem_neighborFinset u x).mpr hv
    · exact (G.mem_neighborFinset u x).mpr hw
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_pair hne, G.card_neighborFinset_eq_degree] at h1
  have h2 := G.degree_le_maxDegree u
  omega

lemma no_adj_of_deg_zero {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : G.maxDegree = 0) {u v : V} (hv : G.Adj u v) : False := by
  classical
  have h1 : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hv
  have h2 : 0 < G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, h1⟩
  have h3 := G.degree_le_maxDegree u
  omega

lemma case_zero {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : G.maxDegree = 0) : G.TotalColorable 2 := by
  refine totalColorable_of_good G (fun _ => 0) (fun _ _ => 0) ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro u v h; exact (no_adj_of_deg_zero G hΔ h).elim
  · intro u v h; exact (no_adj_of_deg_zero G hΔ h).elim
  · intro u v w h; exact (no_adj_of_deg_zero G hΔ h).elim

lemma case_one {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 1) : G.TotalColorable 3 := by
  classical
  let f : V → ℕ := fun v => (Fintype.equivFin V v : ℕ)
  have hf : Function.Injective f := fun a b h =>
    (Fintype.equivFin V).injective (Fin.ext h)
  let φ : V → Fin 3 := fun v => if ∃ w, G.Adj v w ∧ f w < f v then 1 else 0
  refine totalColorable_of_good G φ (fun _ _ => 2) ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro u v huv
    have key : ∀ a b, G.Adj a b → f a < f b → φ a ≠ φ b := by
      intro a b hab hlt
      have hb : φ b = 1 := by
        simp only [φ]
        rw [if_pos ⟨a, hab.symm, hlt⟩]
      have ha : φ a = 0 := by
        simp only [φ]
        rw [if_neg]
        rintro ⟨w, hw, hwlt⟩
        have := adj_unique_of_deg_le_one G hΔ hab hw
        subst this
        omega
      rw [ha, hb]; decide
    rcases lt_trichotomy (f u) (f v) with h | h | h
    · exact key u v huv h
    · exact (G.ne_of_adj huv (hf h)).elim
    · exact (key v u huv.symm h).symm
  · intro u v huv
    simp only [φ]
    split_ifs <;> decide
  · intro u v w hv hw hne
    exact (hne (adj_unique_of_deg_le_one G hΔ hv hw)).elim


def GoodR {V : Type} (R : V → V → Prop) {n : ℕ} (φ : V → Fin n) (ψ : V → V → Fin n) : Prop :=
  (∀ u v, ψ u v = ψ v u) ∧ (∀ u v, R u v → φ u ≠ φ v) ∧
  (∀ u v, R u v → φ u ≠ ψ u v) ∧
  (∀ u v w, R u v → R u w → v ≠ w → ψ u v ≠ ψ u w)

lemma three_le_degree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a x y z : V} (hx : G.Adj a x) (hy : G.Adj a y) (hz : G.Adj a z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : 3 ≤ G.degree a := by
  have hsub : ({x, y, z} : Finset V) ⊆ G.neighborFinset a := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact (G.mem_neighborFinset a w).mpr hx
    · exact (G.mem_neighborFinset a w).mpr hy
    · exact (G.mem_neighborFinset a w).mpr hz
  have h1 := Finset.card_le_card hsub
  rw [G.card_neighborFinset_eq_degree] at h1
  have h3 : ({x, y, z} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
    simp [hxy, hxz]
  omega

lemma other_nbr {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 2) (S : Finset V) {v a : V} (hv : v ∉ S)
    (hva : G.Adj v a) {n : ℕ} [NeZero n] (φ : V → Fin n) (ψ : V → V → Fin n) :
    ∃ ea fa : Fin n, ∀ w, w ∈ S → G.Adj a w → ψ a w = ea ∧ φ w = fa := by
  by_cases hex : ∃ w, w ∈ S ∧ G.Adj a w
  · obtain ⟨a', ha'S, ha'⟩ := hex
    refine ⟨ψ a a', φ a', ?_⟩
    intro w hwS hw
    have : w = a' := by
      by_contra hne
      have h3 := three_le_degree G hva.symm ha' hw (fun h => hv (h ▸ ha'S))
        (fun h => hv (h ▸ hwS)) (fun h => hne h.symm)
      have := G.degree_le_maxDegree a
      omega
    subst this
    exact ⟨rfl, rfl⟩
  · exact ⟨0, 0, fun w hwS hw => (hex ⟨w, hwS, hw⟩).elim⟩

def P2 (pa pb ea eb fa na cv cva cvb : Fin 4) : Prop :=
    (na = pa ∨ (na ≠ fa ∧ na ≠ ea)) ∧ cv ≠ na ∧ cv ≠ pb ∧ cva ≠ na ∧ cva ≠ ea ∧ cva ≠ cv ∧
    cvb ≠ pb ∧ cvb ≠ eb ∧ cvb ≠ cv ∧ cva ≠ cvb

instance (pa pb ea eb fa na cv cva cvb : Fin 4) : Decidable (P2 pa pb ea eb fa na cv cva cvb) := by
  unfold P2; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma fin2 : ∀ pa pb ea eb fa : Fin 4, ∃ na cv cva cvb : Fin 4, P2 pa pb ea eb fa na cv cva cvb := by
  decide

lemma fin1 : ∀ pa ea : Fin 4, ∃ cv cva : Fin 4, cv ≠ pa ∧ cva ≠ pa ∧ cva ≠ ea ∧ cva ≠ cv := by
  decide

set_option maxHeartbeats 2000000 in
lemma step2 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 2) (S : Finset V) (v : V) (hv : v ∉ S)
    (φ : V → Fin 4) (ψ : V → V → Fin 4)
    (h : GoodR (fun x y => G.Adj x y ∧ x ∈ S ∧ y ∈ S) φ ψ) :
    ∃ φ' : V → Fin 4, ∃ ψ' : V → V → Fin 4,
      GoodR (fun x y => G.Adj x y ∧ x ∈ insert v S ∧ y ∈ insert v S) φ' ψ' := by
  obtain ⟨hs, hvv, hve, hee⟩ := h
  set N := S.filter (G.Adj v) with hN
  have hmemN : ∀ w, w ∈ N ↔ w ∈ S ∧ G.Adj v w := fun w => by simp [hN]
  have hNcard : N.card ≤ 2 := by
    have hsub : N ⊆ G.neighborFinset v := by
      intro w hw
      exact (G.mem_neighborFinset v w).mpr ((hmemN w).mp hw).2
    have := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree] at this
    have := G.degree_le_maxDegree v
    omega
  have hSv : ∀ x, x ∈ S → x ≠ v := fun x hx h => hv (h ▸ hx)
  interval_cases hc : N.card
  · -- no neighbours in S
    have hN0 : N = ∅ := Finset.card_eq_zero.mp hc
    refine ⟨φ, ψ, hs, ?_, ?_, ?_⟩
    · rintro x y ⟨hxy, hx, hy⟩
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx
      · have : y ∈ N := (hmemN y).mpr ⟨hy.resolve_left (G.ne_of_adj hxy).symm, hxy⟩
        simp [hN0] at this
      rcases hy with rfl | hy
      · have : x ∈ N := (hmemN x).mpr ⟨hx, hxy.symm⟩
        simp [hN0] at this
      exact hvv x y ⟨hxy, hx, hy⟩
    · rintro x y ⟨hxy, hx, hy⟩
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx
      · have : y ∈ N := (hmemN y).mpr ⟨hy.resolve_left (G.ne_of_adj hxy).symm, hxy⟩
        simp [hN0] at this
      rcases hy with rfl | hy
      · have : x ∈ N := (hmemN x).mpr ⟨hx, hxy.symm⟩
        simp [hN0] at this
      exact hve x y ⟨hxy, hx, hy⟩
    · rintro x y z ⟨hxy, hx, hy⟩ ⟨hxz, -, hz⟩ hyz
      rw [Finset.mem_insert] at hx hy hz
      rcases hx with rfl | hx
      · have : y ∈ N := (hmemN y).mpr ⟨hy.resolve_left (G.ne_of_adj hxy).symm, hxy⟩
        simp [hN0] at this
      rcases hy with rfl | hy
      · have : x ∈ N := (hmemN x).mpr ⟨hx, hxy.symm⟩
        simp [hN0] at this
      rcases hz with rfl | hz
      · have : x ∈ N := (hmemN x).mpr ⟨hx, hxz.symm⟩
        simp [hN0] at this
      exact hee x y z ⟨hxy, hx, hy⟩ ⟨hxz, hx, hz⟩ hyz
  · -- one neighbour a in S
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
    have haN : a ∈ N := by rw [ha]; exact Finset.mem_singleton_self a
    have haS : a ∈ S := ((hmemN a).mp haN).1
    have hva : G.Adj v a := ((hmemN a).mp haN).2
    have hav : a ≠ v := hSv a haS
    have hNa : ∀ y, y ∈ S → G.Adj v y → y = a := by
      intro y hy hvy
      have : y ∈ N := (hmemN y).mpr ⟨hy, hvy⟩
      rw [ha] at this
      exact Finset.mem_singleton.mp this
    obtain ⟨ea, fa, hA⟩ := other_nbr G hΔ S hv hva φ ψ
    obtain ⟨cv, cva, h1, h2, h3, h4⟩ := fin1 (φ a) ea
    refine ⟨fun x => if x = v then cv else φ x,
      fun x y => if (x = v ∧ y = a) ∨ (x = a ∧ y = v) then cva else ψ x y, ?_, ?_, ?_, ?_⟩
    · intro x y
      simp only []
      by_cases c1 : (x = v ∧ y = a) ∨ (x = a ∧ y = v)
      · rw [if_pos c1, if_pos (by tauto)]
      · rw [if_neg c1, if_neg (by tauto)]
        exact hs x y
    · rintro x y ⟨hxy, hx, hy⟩
      simp only []
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx
      · have hyS : y ∈ S := hy.resolve_left (G.ne_of_adj hxy).symm
        have := hNa y hyS hxy
        subst this
        rw [if_pos rfl, if_neg hav]
        exact h1
      rcases hy with rfl | hy
      · have := hNa x hx hxy.symm
        subst this
        rw [if_pos rfl, if_neg hav]
        exact h1.symm
      rw [if_neg (hSv x hx), if_neg (hSv y hy)]
      exact hvv x y ⟨hxy, hx, hy⟩
    · rintro x y ⟨hxy, hx, hy⟩
      simp only []
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx
      · have hyS : y ∈ S := hy.resolve_left (G.ne_of_adj hxy).symm
        have := hNa y hyS hxy
        subst this
        rw [if_pos rfl, if_pos (Or.inl ⟨rfl, rfl⟩)]
        exact h4.symm
      rcases hy with rfl | hy
      · have := hNa x hx hxy.symm
        subst this
        rw [if_neg hav, if_pos (Or.inr ⟨rfl, rfl⟩)]
        exact h2.symm
      have hxv := hSv x hx
      have hyv := hSv y hy
      rw [if_neg hxv, if_neg (by tauto)]
      exact hve x y ⟨hxy, hx, hy⟩
    · rintro x y z ⟨hxy, hx, hy⟩ ⟨hxz, -, hz⟩ hyz
      simp only []
      rw [Finset.mem_insert] at hx hy hz
      rcases hx with rfl | hx
      · have hyS : y ∈ S := hy.resolve_left (G.ne_of_adj hxy).symm
        have hzS : z ∈ S := hz.resolve_left (G.ne_of_adj hxz).symm
        exact (hyz ((hNa y hyS hxy).trans (hNa z hzS hxz).symm)).elim
      have hxv := hSv x hx
      rcases hy with rfl | hy
      · have := hNa x hx hxy.symm
        subst this
        have hzS : z ∈ S := hz.resolve_left (Ne.symm hyz)
        have hzv := hSv z hzS
        rw [if_pos (Or.inr ⟨rfl, rfl⟩), if_neg (by tauto), (hA z hzS hxz).1]
        exact h3
      rcases hz with rfl | hz
      · have := hNa x hx hxz.symm
        subst this
        have hyv := hSv y hy
        rw [if_neg (by tauto), if_pos (Or.inr ⟨rfl, rfl⟩), (hA y hy hxy).1]
        exact h3.symm
      have hyv := hSv y hy
      have hzv := hSv z hz
      rw [if_neg (by tauto), if_neg (by tauto)]
      exact hee x y z ⟨hxy, hx, hy⟩ ⟨hxz, hx, hz⟩ hyz
  · -- two neighbours a, b in S
    obtain ⟨a, b, hab, hNab⟩ := Finset.card_eq_two.mp hc
    have haN : a ∈ N := by rw [hNab]; simp
    have hbN : b ∈ N := by rw [hNab]; simp
    have haS : a ∈ S := ((hmemN a).mp haN).1
    have hva : G.Adj v a := ((hmemN a).mp haN).2
    have hbS : b ∈ S := ((hmemN b).mp hbN).1
    have hvb : G.Adj v b := ((hmemN b).mp hbN).2
    have hav : a ≠ v := hSv a haS
    have hbv : b ≠ v := hSv b hbS
    have hba : b ≠ a := Ne.symm hab
    have hNa : ∀ y, y ∈ S → G.Adj v y → y = a ∨ y = b := by
      intro y hy hvy
      have : y ∈ N := (hmemN y).mpr ⟨hy, hvy⟩
      rw [hNab] at this
      simpa using this
    obtain ⟨ea, fa, hA⟩ := other_nbr G hΔ S hv hva φ ψ
    obtain ⟨eb, fb, hB⟩ := other_nbr G hΔ S hv hvb φ ψ
    obtain ⟨na, cv, cva, cvb, hP⟩ := fin2 (φ a) (φ b) ea eb fa
    unfold P2 at hP
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hP
    obtain ⟨φ', hφ'⟩ : ∃ f : V → Fin 4, ∀ x, f x = if x = v then cv else if x = a then na else φ x :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨ψ', hψ'⟩ : ∃ f : V → V → Fin 4, ∀ x y, f x y =
        if (x = v ∧ y = a) ∨ (x = a ∧ y = v) then cva else
        if (x = v ∧ y = b) ∨ (x = b ∧ y = v) then cvb else ψ x y := ⟨_, fun _ _ => rfl⟩
    have pφv : φ' v = cv := by rw [hφ', if_pos rfl]
    have pφa : φ' a = na := by rw [hφ', if_neg hav, if_pos rfl]
    have pφo : ∀ x, x ≠ v → x ≠ a → φ' x = φ x := by
      intro x h1 h2; rw [hφ', if_neg h1, if_neg h2]
    have pψva : ψ' v a = cva := by rw [hψ', if_pos (Or.inl ⟨rfl, rfl⟩)]
    have pψav : ψ' a v = cva := by rw [hψ', if_pos (Or.inr ⟨rfl, rfl⟩)]
    have pψvb : ψ' v b = cvb := by
      rw [hψ', if_neg (by tauto), if_pos (Or.inl ⟨rfl, rfl⟩)]
    have pψbv : ψ' b v = cvb := by
      rw [hψ', if_neg (by tauto), if_pos (Or.inr ⟨rfl, rfl⟩)]
    have pψo : ∀ x y, x ≠ v → y ≠ v → ψ' x y = ψ x y := by
      intro x y h1 h2; rw [hψ', if_neg (by tauto), if_neg (by tauto)]
    refine ⟨φ', ψ', ?_, ?_, ?_, ?_⟩
    · intro x y
      rw [hψ' x y, hψ' y x]
      split_ifs <;> first | rfl | exact hs x y | (exfalso; tauto)
    · rintro x y ⟨hxy, hx, hy⟩
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx
      · have hyS : y ∈ S := hy.resolve_left (G.ne_of_adj hxy).symm
        rcases hNa y hyS hxy with rfl | rfl
        · rw [pφv, pφa]; exact g2
        · rw [pφv, pφo y hbv hba]; exact g3
      rcases hy with rfl | hy
      · rcases hNa x hx hxy.symm with rfl | rfl
        · rw [pφv, pφa]; exact g2.symm
        · rw [pφv, pφo x hbv hba]; exact g3.symm
      have hxv := hSv x hx
      have hyv := hSv y hy
      by_cases hxa : x = a
      · subst hxa
        have hya : y ≠ x := (G.ne_of_adj hxy).symm
        rw [pφa, pφo y hyv hya]
        rcases g1 with g1 | g1
        · rw [g1]; exact hvv x y ⟨hxy, hx, hy⟩
        · rw [(hA y hy hxy).2]; exact g1.1
      by_cases hya : y = a
      · subst hya
        rw [pφa, pφo x hxv hxa]
        rcases g1 with g1 | g1
        · rw [g1]; exact hvv x y ⟨hxy, hx, hy⟩
        · rw [(hA x hx hxy.symm).2]; exact Ne.symm g1.1
      rw [pφo x hxv hxa, pφo y hyv hya]
      exact hvv x y ⟨hxy, hx, hy⟩
    · rintro x y ⟨hxy, hx, hy⟩
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx
      · have hyS : y ∈ S := hy.resolve_left (G.ne_of_adj hxy).symm
        rcases hNa y hyS hxy with rfl | rfl
        · rw [pφv, pψva]; exact g6.symm
        · rw [pφv, pψvb]; exact g9.symm
      rcases hy with rfl | hy
      · rcases hNa x hx hxy.symm with rfl | rfl
        · rw [pφa, pψav]; exact g4.symm
        · rw [pφo x hbv hba, pψbv]; exact g7.symm
      have hxv := hSv x hx
      have hyv := hSv y hy
      rw [pψo x y hxv hyv]
      by_cases hxa : x = a
      · subst hxa
        rw [pφa]
        rcases g1 with g1 | g1
        · rw [g1]; exact hve x y ⟨hxy, hx, hy⟩
        · rw [(hA y hy hxy).1]; exact g1.2
      rw [pφo x hxv hxa]
      exact hve x y ⟨hxy, hx, hy⟩
    · rintro x y z ⟨hxy, hx, hy⟩ ⟨hxz, -, hz⟩ hyz
      rw [Finset.mem_insert] at hx hy hz
      rcases hx with rfl | hx
      · have hyS : y ∈ S := hy.resolve_left (G.ne_of_adj hxy).symm
        have hzS : z ∈ S := hz.resolve_left (G.ne_of_adj hxz).symm
        rcases hNa y hyS hxy with rfl | rfl <;> rcases hNa z hzS hxz with rfl | rfl
        · exact (hyz rfl).elim
        · rw [pψva, pψvb]; exact g10
        · rw [pψva, pψvb]; exact g10.symm
        · exact (hyz rfl).elim
      have hxv := hSv x hx
      rcases hy with rfl | hy
      · have hzS : z ∈ S := hz.resolve_left (Ne.symm hyz)
        have hzv := hSv z hzS
        rcases hNa x hx hxy.symm with rfl | rfl
        · rw [pψav, pψo x z hxv hzv, (hA z hzS hxz).1]; exact g5
        · rw [pψbv, pψo x z hxv hzv, (hB z hzS hxz).1]; exact g8
      rcases hz with rfl | hz
      · have hyv := hSv y hy
        rcases hNa x hx hxz.symm with rfl | rfl
        · rw [pψav, pψo x y hxv hyv, (hA y hy hxy).1]; exact g5.symm
        · rw [pψbv, pψo x y hxv hyv, (hB y hy hxy).1]; exact g8.symm
      have hyv := hSv y hy
      have hzv := hSv z hz
      rw [pψo x y hxv hyv, pψo x z hxv hzv]
      exact hee x y z ⟨hxy, hx, hy⟩ ⟨hxz, hx, hz⟩ hyz


lemma case_two {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 2) : G.TotalColorable 4 := by
  have key : ∀ S : Finset V, ∃ φ : V → Fin 4, ∃ ψ : V → V → Fin 4,
      GoodR (fun x y => G.Adj x y ∧ x ∈ S ∧ y ∈ S) φ ψ := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · refine ⟨fun _ => 0, fun _ _ => 0, fun _ _ => rfl, ?_, ?_, ?_⟩
      · rintro x y ⟨-, hx, -⟩; simp at hx
      · rintro x y ⟨-, hx, -⟩; simp at hx
      · rintro x y z ⟨-, hx, -⟩; simp at hx
    · intro v S hv ih
      obtain ⟨φ, ψ, h⟩ := ih
      exact step2 G hΔ S v hv φ ψ h
  obtain ⟨φ, ψ, hs, h1, h2, h3⟩ := key Finset.univ
  refine totalColorable_of_good G φ ψ ⟨hs, ?_, ?_, ?_⟩
  · intro u v h; exact h1 u v ⟨h, Finset.mem_univ _, Finset.mem_univ _⟩
  · intro u v h; exact h2 u v ⟨h, Finset.mem_univ _, Finset.mem_univ _⟩
  · intro u v w h h'
    exact h3 u v w ⟨h, Finset.mem_univ _, Finset.mem_univ _⟩ ⟨h', Finset.mem_univ _, Finset.mem_univ _⟩

lemma exists_not_mem_fin {n : ℕ} (F : Finset (Fin n)) (h : F.card < n) : ∃ c, c ∉ F := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ F := fun c _ => hc c
  have := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

lemma other_card_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : ℕ} (hΔ : G.maxDegree ≤ D) (S : Finset V) {v a : V} (hv : v ∉ S)
    (hva : G.Adj v a) : (S.filter (G.Adj a)).card + 1 ≤ D := by
  have hsub : insert v (S.filter (G.Adj a)) ⊆ G.neighborFinset a := by
    intro w hw
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · exact (G.mem_neighborFinset a w).mpr hva.symm
    · exact (G.mem_neighborFinset a w).mpr (Finset.mem_filter.mp hw).2
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (fun h => hv (Finset.mem_filter.mp h).1),
    G.card_neighborFinset_eq_degree] at h1
  have := G.degree_le_maxDegree a
  omega

/-- Choose a colour for the edge from `v` to `a` avoiding the colour of `a`, the colours of the
edges from `a` into `S`, and an extra colour `x`. -/
lemma pick_edge {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : ℕ} (hΔ : G.maxDegree ≤ D) (S : Finset V) {v a : V} (hv : v ∉ S)
    (hva : G.Adj v a) (φ : V → Fin (D + 2)) (ψ : V → V → Fin (D + 2)) (x : Fin (D + 2)) :
    ∃ c : Fin (D + 2), c ≠ φ a ∧ c ≠ x ∧ ∀ w, w ∈ S → G.Adj a w → c ≠ ψ a w := by
  have hc := other_card_le G hΔ S hv hva
  obtain ⟨c, hcF⟩ := exists_not_mem_fin
    (insert (φ a) (insert x ((S.filter (G.Adj a)).image (ψ a)))) (by
      have h1 := Finset.card_insert_le (φ a) (insert x ((S.filter (G.Adj a)).image (ψ a)))
      have h2 := Finset.card_insert_le x ((S.filter (G.Adj a)).image (ψ a))
      have h3 := Finset.card_image_le (s := S.filter (G.Adj a)) (f := ψ a)
      omega)
  refine ⟨c, fun h => hcF (h ▸ Finset.mem_insert_self _ _), fun h => hcF ?_, ?_⟩
  · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · intro w hw haw h
    apply hcF
    rw [h]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw, haw⟩)))

set_option maxHeartbeats 2000000 in
/-- For `D ≥ 3`, a vertex with at most two neighbours already coloured can be added greedily. -/
lemma stepD {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : ℕ} (hD : 3 ≤ D) (hΔ : G.maxDegree ≤ D) (S : Finset V) (v : V) (hv : v ∉ S)
    (hN2 : (S.filter (G.Adj v)).card ≤ 2)
    (φ : V → Fin (D + 2)) (ψ : V → V → Fin (D + 2))
    (h : GoodR (fun x y => G.Adj x y ∧ x ∈ S ∧ y ∈ S) φ ψ) :
    ∃ φ' : V → Fin (D + 2), ∃ ψ' : V → V → Fin (D + 2),
      GoodR (fun x y => G.Adj x y ∧ x ∈ insert v S ∧ y ∈ insert v S) φ' ψ' := by
  obtain ⟨hs, hvv, hve, hee⟩ := h
  set N := S.filter (G.Adj v) with hN
  have hmemN : ∀ w, w ∈ N ↔ w ∈ S ∧ G.Adj v w := fun w => by simp [hN]
  have hSv : ∀ x, x ∈ S → x ≠ v := fun x hx h => hv (h ▸ hx)
  interval_cases hc : N.card
  · -- no neighbours in S
    have hN0 : N = ∅ := Finset.card_eq_zero.mp hc
    refine ⟨φ, ψ, hs, ?_, ?_, ?_⟩
    · rintro x y ⟨hxy, hx, hy⟩
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx
      · have : y ∈ N := (hmemN y).mpr ⟨hy.resolve_left (G.ne_of_adj hxy).symm, hxy⟩
        simp [hN0] at this
      rcases hy with rfl | hy
      · have : x ∈ N := (hmemN x).mpr ⟨hx, hxy.symm⟩
        simp [hN0] at this
      exact hvv x y ⟨hxy, hx, hy⟩
    · rintro x y ⟨hxy, hx, hy⟩
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx
      · have : y ∈ N := (hmemN y).mpr ⟨hy.resolve_left (G.ne_of_adj hxy).symm, hxy⟩
        simp [hN0] at this
      rcases hy with rfl | hy
      · have : x ∈ N := (hmemN x).mpr ⟨hx, hxy.symm⟩
        simp [hN0] at this
      exact hve x y ⟨hxy, hx, hy⟩
    · rintro x y z ⟨hxy, hx, hy⟩ ⟨hxz, -, hz⟩ hyz
      rw [Finset.mem_insert] at hx hy hz
      rcases hx with rfl | hx
      · have : y ∈ N := (hmemN y).mpr ⟨hy.resolve_left (G.ne_of_adj hxy).symm, hxy⟩
        simp [hN0] at this
      rcases hy with rfl | hy
      · have : x ∈ N := (hmemN x).mpr ⟨hx, hxy.symm⟩
        simp [hN0] at this
      rcases hz with rfl | hz
      · have : x ∈ N := (hmemN x).mpr ⟨hx, hxz.symm⟩
        simp [hN0] at this
      exact hee x y z ⟨hxy, hx, hy⟩ ⟨hxz, hx, hz⟩ hyz
  · -- one neighbour a in S
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
    have haN : a ∈ N := by rw [ha]; exact Finset.mem_singleton_self a
    have haS : a ∈ S := ((hmemN a).mp haN).1
    have hva : G.Adj v a := ((hmemN a).mp haN).2
    have hav : a ≠ v := hSv a haS
    have hNa : ∀ y, y ∈ S → G.Adj v y → y = a := by
      intro y hy hvy
      have : y ∈ N := (hmemN y).mpr ⟨hy, hvy⟩
      rw [ha] at this
      exact Finset.mem_singleton.mp this
    obtain ⟨cva, h2, -, hA⟩ := pick_edge G hΔ S hv hva φ ψ (φ a)
    obtain ⟨cv, hcvF⟩ := exists_not_mem_fin ({φ a, cva} : Finset (Fin (D + 2))) (by
      have := Finset.card_le_two (a := φ a) (b := cva)
      omega)
    have h1 : cv ≠ φ a := fun h => hcvF (by simp [h])
    have h4 : cva ≠ cv := fun h => hcvF (by simp [h])
    refine ⟨fun x => if x = v then cv else φ x,
      fun x y => if (x = v ∧ y = a) ∨ (x = a ∧ y = v) then cva else ψ x y, ?_, ?_, ?_, ?_⟩
    · intro x y
      simp only []
      by_cases c1 : (x = v ∧ y = a) ∨ (x = a ∧ y = v)
      · rw [if_pos c1, if_pos (by tauto)]
      · rw [if_neg c1, if_neg (by tauto)]
        exact hs x y
    · rintro x y ⟨hxy, hx, hy⟩
      simp only []
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx
      · have hyS : y ∈ S := hy.resolve_left (G.ne_of_adj hxy).symm
        have := hNa y hyS hxy
        subst this
        rw [if_pos rfl, if_neg hav]
        exact h1
      rcases hy with rfl | hy
      · have := hNa x hx hxy.symm
        subst this
        rw [if_pos rfl, if_neg hav]
        exact h1.symm
      rw [if_neg (hSv x hx), if_neg (hSv y hy)]
      exact hvv x y ⟨hxy, hx, hy⟩
    · rintro x y ⟨hxy, hx, hy⟩
      simp only []
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx
      · have hyS : y ∈ S := hy.resolve_left (G.ne_of_adj hxy).symm
        have := hNa y hyS hxy
        subst this
        rw [if_pos rfl, if_pos (Or.inl ⟨rfl, rfl⟩)]
        exact h4.symm
      rcases hy with rfl | hy
      · have := hNa x hx hxy.symm
        subst this
        rw [if_neg hav, if_pos (Or.inr ⟨rfl, rfl⟩)]
        exact h2.symm
      have hxv := hSv x hx
      have hyv := hSv y hy
      rw [if_neg hxv, if_neg (by tauto)]
      exact hve x y ⟨hxy, hx, hy⟩
    · rintro x y z ⟨hxy, hx, hy⟩ ⟨hxz, -, hz⟩ hyz
      simp only []
      rw [Finset.mem_insert] at hx hy hz
      rcases hx with rfl | hx
      · have hyS : y ∈ S := hy.resolve_left (G.ne_of_adj hxy).symm
        have hzS : z ∈ S := hz.resolve_left (G.ne_of_adj hxz).symm
        exact (hyz ((hNa y hyS hxy).trans (hNa z hzS hxz).symm)).elim
      have hxv := hSv x hx
      rcases hy with rfl | hy
      · have := hNa x hx hxy.symm
        subst this
        have hzS : z ∈ S := hz.resolve_left (Ne.symm hyz)
        have hzv := hSv z hzS
        rw [if_pos (Or.inr ⟨rfl, rfl⟩), if_neg (by tauto)]
        exact hA z hzS hxz
      rcases hz with rfl | hz
      · have := hNa x hx hxz.symm
        subst this
        have hyv := hSv y hy
        rw [if_neg (by tauto), if_pos (Or.inr ⟨rfl, rfl⟩)]
        exact (hA y hy hxy).symm
      have hyv := hSv y hy
      have hzv := hSv z hz
      rw [if_neg (by tauto), if_neg (by tauto)]
      exact hee x y z ⟨hxy, hx, hy⟩ ⟨hxz, hx, hz⟩ hyz
  · -- two neighbours a, b in S
    obtain ⟨a, b, hab, hNab⟩ := Finset.card_eq_two.mp hc
    have haN : a ∈ N := by rw [hNab]; simp
    have hbN : b ∈ N := by rw [hNab]; simp
    have haS : a ∈ S := ((hmemN a).mp haN).1
    have hva : G.Adj v a := ((hmemN a).mp haN).2
    have hbS : b ∈ S := ((hmemN b).mp hbN).1
    have hvb : G.Adj v b := ((hmemN b).mp hbN).2
    have hav : a ≠ v := hSv a haS
    have hbv : b ≠ v := hSv b hbS
    have hba : b ≠ a := Ne.symm hab
    have hNa : ∀ y, y ∈ S → G.Adj v y → y = a ∨ y = b := by
      intro y hy hvy
      have : y ∈ N := (hmemN y).mpr ⟨hy, hvy⟩
      rw [hNab] at this
      simpa using this
    obtain ⟨cva, g1, -, hA⟩ := pick_edge G hΔ S hv hva φ ψ (φ a)
    obtain ⟨cvb, g2, g3, hB⟩ := pick_edge G hΔ S hv hvb φ ψ cva
    obtain ⟨cv, hcvF⟩ := exists_not_mem_fin ({φ a, φ b, cva, cvb} : Finset (Fin (D + 2))) (by
      have := Finset.card_le_four (a := φ a) (b := φ b) (c := cva) (d := cvb)
      omega)
    have k1 : cv ≠ φ a := fun h => hcvF (by simp [h])
    have k2 : cv ≠ φ b := fun h => hcvF (by simp [h])
    have k3 : cv ≠ cva := fun h => hcvF (by simp [h])
    have k4 : cv ≠ cvb := fun h => hcvF (by simp [h])
    obtain ⟨φ', hφ'⟩ : ∃ f : V → Fin (D + 2), ∀ x, f x = if x = v then cv else φ x :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨ψ', hψ'⟩ : ∃ f : V → V → Fin (D + 2), ∀ x y, f x y =
        if (x = v ∧ y = a) ∨ (x = a ∧ y = v) then cva else
        if (x = v ∧ y = b) ∨ (x = b ∧ y = v) then cvb else ψ x y := ⟨_, fun _ _ => rfl⟩
    have pφv : φ' v = cv := by rw [hφ', if_pos rfl]
    have pφo : ∀ x, x ≠ v → φ' x = φ x := by
      intro x h1; rw [hφ', if_neg h1]
    have pψva : ψ' v a = cva := by rw [hψ', if_pos (Or.inl ⟨rfl, rfl⟩)]
    have pψav : ψ' a v = cva := by rw [hψ', if_pos (Or.inr ⟨rfl, rfl⟩)]
    have pψvb : ψ' v b = cvb := by
      rw [hψ', if_neg (by tauto), if_pos (Or.inl ⟨rfl, rfl⟩)]
    have pψbv : ψ' b v = cvb := by
      rw [hψ', if_neg (by tauto), if_pos (Or.inr ⟨rfl, rfl⟩)]
    have pψo : ∀ x y, x ≠ v → y ≠ v → ψ' x y = ψ x y := by
      intro x y h1 h2; rw [hψ', if_neg (by tauto), if_neg (by tauto)]
    refine ⟨φ', ψ', ?_, ?_, ?_, ?_⟩
    · intro x y
      rw [hψ' x y, hψ' y x]
      split_ifs <;> first | rfl | exact hs x y | (exfalso; tauto)
    · rintro x y ⟨hxy, hx, hy⟩
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx
      · have hyS : y ∈ S := hy.resolve_left (G.ne_of_adj hxy).symm
        rcases hNa y hyS hxy with rfl | rfl
        · rw [pφv, pφo y hav]; exact k1
        · rw [pφv, pφo y hbv]; exact k2
      rcases hy with rfl | hy
      · rcases hNa x hx hxy.symm with rfl | rfl
        · rw [pφv, pφo x hav]; exact k1.symm
        · rw [pφv, pφo x hbv]; exact k2.symm
      rw [pφo x (hSv x hx), pφo y (hSv y hy)]
      exact hvv x y ⟨hxy, hx, hy⟩
    · rintro x y ⟨hxy, hx, hy⟩
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx
      · have hyS : y ∈ S := hy.resolve_left (G.ne_of_adj hxy).symm
        rcases hNa y hyS hxy with rfl | rfl
        · rw [pφv, pψva]; exact k3
        · rw [pφv, pψvb]; exact k4
      rcases hy with rfl | hy
      · rcases hNa x hx hxy.symm with rfl | rfl
        · rw [pφo x hav, pψav]; exact g1.symm
        · rw [pφo x hbv, pψbv]; exact g2.symm
      rw [pψo x y (hSv x hx) (hSv y hy), pφo x (hSv x hx)]
      exact hve x y ⟨hxy, hx, hy⟩
    · rintro x y z ⟨hxy, hx, hy⟩ ⟨hxz, -, hz⟩ hyz
      rw [Finset.mem_insert] at hx hy hz
      rcases hx with rfl | hx
      · have hyS : y ∈ S := hy.resolve_left (G.ne_of_adj hxy).symm
        have hzS : z ∈ S := hz.resolve_left (G.ne_of_adj hxz).symm
        rcases hNa y hyS hxy with rfl | rfl <;> rcases hNa z hzS hxz with rfl | rfl
        · exact (hyz rfl).elim
        · rw [pψva, pψvb]; exact g3.symm
        · rw [pψva, pψvb]; exact g3
        · exact (hyz rfl).elim
      have hxv := hSv x hx
      rcases hy with rfl | hy
      · have hzS : z ∈ S := hz.resolve_left (Ne.symm hyz)
        have hzv := hSv z hzS
        rcases hNa x hx hxy.symm with rfl | rfl
        · rw [pψav, pψo x z hxv hzv]; exact hA z hzS hxz
        · rw [pψbv, pψo x z hxv hzv]; exact hB z hzS hxz
      rcases hz with rfl | hz
      · have hyv := hSv y hy
        rcases hNa x hx hxz.symm with rfl | rfl
        · rw [pψav, pψo x y hxv hyv]; exact (hA y hy hxy).symm
        · rw [pψbv, pψo x y hxv hyv]; exact (hB y hy hxy).symm
      rw [pψo x y hxv (hSv y hy), pψo x z hxv (hSv z hz)]
      exact hee x y z ⟨hxy, hx, hy⟩ ⟨hxz, hx, hz⟩ hyz

/-- For `D ≥ 3`, total `(D+2)`-colourability reduces to the induced subgraphs of minimum
degree at least three (vertices of degree at most two are added back greedily). -/
lemma reduce_to_core {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : ℕ} (hD : 3 ≤ D) (hΔ : G.maxDegree ≤ D)
    (hcore : ∀ S : Finset V, (∀ v, v ∈ S → 3 ≤ (S.filter (G.Adj v)).card) →
      ∃ φ : V → Fin (D + 2), ∃ ψ : V → V → Fin (D + 2),
        GoodR (fun x y => G.Adj x y ∧ x ∈ S ∧ y ∈ S) φ ψ) :
    ∀ S : Finset V, ∃ φ : V → Fin (D + 2), ∃ ψ : V → V → Fin (D + 2),
      GoodR (fun x y => G.Adj x y ∧ x ∈ S ∧ y ∈ S) φ ψ := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hall : ∀ v, v ∈ S → 3 ≤ (S.filter (G.Adj v)).card
    · exact hcore S hall
    · push Not at hall
      obtain ⟨v, hvS, hlt⟩ := hall
      obtain ⟨φ, ψ, h⟩ := ih (S.erase v) (Finset.erase_ssubset hvS)
      have hN2 : ((S.erase v).filter (G.Adj v)).card ≤ 2 := by
        have := Finset.card_le_card (Finset.filter_subset_filter (G.Adj v) (Finset.erase_subset v S))
        omega
      obtain ⟨φ', ψ', h'⟩ := stepD G hD hΔ (S.erase v) v (Finset.notMem_erase v S) hN2 φ ψ h
      rw [Finset.insert_erase hvS] at h'
      exact ⟨φ', ψ', h'⟩


/-- Swap the colours `α` and `β`. -/
def swapC {n : ℕ} (α β c : Fin n) : Fin n := if c = α then β else if c = β then α else c

lemma swapC_inj {n : ℕ} (α β : Fin n) {x y : Fin n} (h : swapC α β x = swapC α β y) : x = y := by
  unfold swapC at h
  split_ifs at h <;> subst_vars <;> first | rfl | (exfalso; tauto)

lemma swapC_of_ne {n : ℕ} (α β : Fin n) {c : Fin n} (h1 : c ≠ α) (h2 : c ≠ β) :
    swapC α β c = c := by
  unfold swapC; rw [if_neg h1, if_neg h2]

lemma swapC_mem {n : ℕ} (α β : Fin n) {c : Fin n} (h : c = α ∨ c = β) :
    swapC α β c = α ∨ swapC α β c = β := by
  unfold swapC
  rcases h with rfl | rfl
  · rw [if_pos rfl]; exact Or.inr rfl
  · by_cases h : c = α
    · rw [if_pos h]; exact Or.inr rfl
    · rw [if_neg h, if_pos rfl]; exact Or.inl rfl

/-- Swapped element versus unswapped element: the new colours differ. -/
lemma swap_vs_fixed {n : ℕ} (α β x y : Fin n) (hxy : x ≠ y)
    (hc : (x = α ∨ x = β) → y ≠ α ∧ y ≠ β) : swapC α β x ≠ y := by
  by_cases hx : x = α ∨ x = β
  · obtain ⟨h1, h2⟩ := hc hx
    rcases swapC_mem α β hx with h | h <;> rw [h] <;> [exact Ne.symm h1; exact Ne.symm h2]
  · push Not at hx
    rw [swapC_of_ne α β hx.1 hx.2]; exact hxy

/-- **Kempe swap.** Swapping two colours on a set of vertices `A` and a symmetric set of edges
`B` that is closed under conflicts preserves the colouring. -/
lemma kempe_swap {V : Type} (R : V → V → Prop) {n : ℕ} (φ : V → Fin n) (ψ : V → V → Fin n)
    (h : GoodR R φ ψ) (α β : Fin n) (A : V → Prop) (B : V → V → Prop)
    [DecidablePred A] [∀ u v, Decidable (B u v)] (hR : ∀ u v, R u v → R v u)
    (hB : ∀ u v, B u v ↔ B v u)
    (cvv : ∀ u v, R u v → A u → ¬ A v → (φ u = α ∨ φ u = β) → φ v ≠ α ∧ φ v ≠ β)
    (cve : ∀ u v, R u v → A u → ¬ B u v → (φ u = α ∨ φ u = β) → ψ u v ≠ α ∧ ψ u v ≠ β)
    (cev : ∀ u v, R u v → B u v → ¬ A u → (ψ u v = α ∨ ψ u v = β) → φ u ≠ α ∧ φ u ≠ β)
    (cee : ∀ u v w, R u v → R u w → v ≠ w → B u v → ¬ B u w →
      (ψ u v = α ∨ ψ u v = β) → ψ u w ≠ α ∧ ψ u w ≠ β) :
    GoodR R (fun v => if A v then swapC α β (φ v) else φ v)
      (fun u v => if B u v then swapC α β (ψ u v) else ψ u v) := by
  obtain ⟨hs, hvv, hve, hee⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    simp only []
    by_cases huv : B u v
    · rw [if_pos huv, if_pos ((hB u v).mp huv), hs u v]
    · rw [if_neg huv, if_neg (fun h => huv ((hB u v).mpr h)), hs u v]
  · intro u v hr
    simp only []
    by_cases hu : A u <;> by_cases hv : A v
    · rw [if_pos hu, if_pos hv]
      exact fun h => hvv u v hr (swapC_inj α β h)
    · rw [if_pos hu, if_neg hv]
      exact swap_vs_fixed α β _ _ (hvv u v hr) (cvv u v hr hu hv)
    · rw [if_neg hu, if_pos hv]
      exact Ne.symm (swap_vs_fixed α β _ _ (hvv v u (hR u v hr)) (cvv v u (hR u v hr) hv hu))
    · rw [if_neg hu, if_neg hv]; exact hvv u v hr
  · intro u v hr
    simp only []
    by_cases hu : A u <;> by_cases he : B u v
    · rw [if_pos hu, if_pos he]
      exact fun h => hve u v hr (swapC_inj α β h)
    · rw [if_pos hu, if_neg he]
      exact swap_vs_fixed α β _ _ (hve u v hr) (cve u v hr hu he)
    · rw [if_neg hu, if_pos he]
      exact Ne.symm (swap_vs_fixed α β _ _ (Ne.symm (hve u v hr)) (cev u v hr he hu))
    · rw [if_neg hu, if_neg he]; exact hve u v hr
  · intro u v w hrv hrw hvw
    simp only []
    by_cases hv : B u v <;> by_cases hw : B u w
    · rw [if_pos hv, if_pos hw]
      exact fun h => hee u v w hrv hrw hvw (swapC_inj α β h)
    · rw [if_pos hv, if_neg hw]
      exact swap_vs_fixed α β _ _ (hee u v w hrv hrw hvw) (cee u v w hrv hrw hvw hv hw)
    · rw [if_neg hv, if_pos hw]
      exact Ne.symm (swap_vs_fixed α β _ _ (hee u w v hrw hrv (Ne.symm hvw))
        (cee u w v hrw hrv (Ne.symm hvw) hw hv))
    · rw [if_neg hv, if_neg hw]; exact hee u v w hrv hrw hvw


/-- Elements reachable from `s` through conflicts whose colours lie in `{α, β}` (a Kempe
component; edge elements are ordered pairs, closed under flipping). -/
inductive KR {V : Type} (R : V → V → Prop) {n : ℕ} (φ : V → Fin n) (ψ : V → V → Fin n)
    (α β : Fin n) (s : V ⊕ (V × V)) : V ⊕ (V × V) → Prop
  | base : KR R φ ψ α β s s
  | vv {u v : V} : KR R φ ψ α β s (Sum.inl u) → R u v → (φ v = α ∨ φ v = β) →
      KR R φ ψ α β s (Sum.inl v)
  | ve {u v : V} : KR R φ ψ α β s (Sum.inl u) → R u v → (ψ u v = α ∨ ψ u v = β) →
      KR R φ ψ α β s (Sum.inr (u, v))
  | ev {u v : V} : KR R φ ψ α β s (Sum.inr (u, v)) → R u v → (φ u = α ∨ φ u = β) →
      KR R φ ψ α β s (Sum.inl u)
  | ee {u v w : V} : KR R φ ψ α β s (Sum.inr (u, v)) → R u v → R u w → v ≠ w →
      (ψ u w = α ∨ ψ u w = β) → KR R φ ψ α β s (Sum.inr (u, w))
  | flip {u v : V} : KR R φ ψ α β s (Sum.inr (u, v)) → KR R φ ψ α β s (Sum.inr (v, u))

lemma not_ab {n : ℕ} {α β c : Fin n} (h : ¬ (c = α ∨ c = β)) : c ≠ α ∧ c ≠ β := by
  push Not at h; exact h

/-- **Kempe component swap.** Swapping `α` and `β` on the Kempe component of any element gives
another valid colouring. -/
lemma kempe_component {V : Type} (R : V → V → Prop) (hR : ∀ u v, R u v → R v u) {n : ℕ}
    (φ : V → Fin n) (ψ : V → V → Fin n) (h : GoodR R φ ψ) (α β : Fin n) (s : V ⊕ (V × V)) :
    ∃ φ' : V → Fin n, ∃ ψ' : V → V → Fin n, GoodR R φ' ψ' ∧
      (∀ v, (KR R φ ψ α β s (Sum.inl v) → φ' v = swapC α β (φ v)) ∧
        (¬ KR R φ ψ α β s (Sum.inl v) → φ' v = φ v)) ∧
      (∀ u v, (KR R φ ψ α β s (Sum.inr (u, v)) → ψ' u v = swapC α β (ψ u v)) ∧
        (¬ KR R φ ψ α β s (Sum.inr (u, v)) → ψ' u v = ψ u v)) := by
  classical
  refine ⟨_, _, kempe_swap R φ ψ h α β (fun v => KR R φ ψ α β s (Sum.inl v))
    (fun u v => KR R φ ψ α β s (Sum.inr (u, v))) hR
    (fun u v => ⟨fun h => KR.flip h, fun h => KR.flip h⟩) ?_ ?_ ?_ ?_, ?_, ?_⟩
  · intro u v hr hu hv _
    exact not_ab (fun hc => hv (KR.vv hu hr hc))
  · intro u v hr hu he _
    exact not_ab (fun hc => he (KR.ve hu hr hc))
  · intro u v hr he hu _
    exact not_ab (fun hc => hu (KR.ev he hr hc))
  · intro u v w hrv hrw hvw hv hw _
    exact not_ab (fun hc => hw (KR.ee hv hrv hrw hvw hc))
  · intro v
    exact ⟨fun hk => if_pos hk, fun hk => if_neg hk⟩
  · intro u v
    exact ⟨fun hk => if_pos hk, fun hk => if_neg hk⟩


/-- In the maximum-degree-three core every vertex has all its neighbours inside `S`, and exactly
three of them: the core is a union of cubic components. -/
lemma core_three_closed {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 3) (S : Finset V)
    (hS : ∀ v, v ∈ S → 3 ≤ (S.filter (G.Adj v)).card) (v : V) (hv : v ∈ S) :
    G.degree v = 3 ∧ ∀ w, G.Adj v w → w ∈ S := by
  have hsub : S.filter (G.Adj v) ⊆ G.neighborFinset v := by
    intro w hw
    exact (G.mem_neighborFinset v w).mpr (Finset.mem_filter.mp hw).2
  have h1 := Finset.card_le_card hsub
  rw [G.card_neighborFinset_eq_degree] at h1
  have h2 := G.degree_le_maxDegree v
  have h3 := hS v hv
  have heq : S.filter (G.Adj v) = G.neighborFinset v := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [G.card_neighborFinset_eq_degree]
    omega
  refine ⟨by omega, fun w hw => ?_⟩
  have : w ∈ S.filter (G.Adj v) := by
    rw [heq]; exact (G.mem_neighborFinset v w).mpr hw
  exact (Finset.mem_filter.mp this).1


/-- The remaining core (Kostochka for maximum degree four and five): induced subgraphs of
minimum degree at least three. Not yet formalized. -/
lemma core_colorable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 5) (h4 : 4 ≤ G.maxDegree) (S : Finset V)
    (hS : ∀ v, v ∈ S → 3 ≤ (S.filter (G.Adj v)).card) :
    ∃ φ : V → Fin (G.maxDegree + 2), ∃ ψ : V → V → Fin (G.maxDegree + 2),
      GoodR (fun x y => G.Adj x y ∧ x ∈ S ∧ y ∈ S) φ ψ := by
  sorry

lemma case_high {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 5) (h4 : 4 ≤ G.maxDegree) : G.TotalColorable (G.maxDegree + 2) := by
  obtain ⟨φ, ψ, hs, h1, h2, h5⟩ :=
    reduce_to_core G (by omega) le_rfl (core_colorable G hΔ h4) Finset.univ
  refine totalColorable_of_good G φ ψ ⟨hs, ?_, ?_, ?_⟩
  · intro u v h; exact h1 u v ⟨h, Finset.mem_univ _, Finset.mem_univ _⟩
  · intro u v h; exact h2 u v ⟨h, Finset.mem_univ _, Finset.mem_univ _⟩
  · intro u v w h h'
    exact h5 u v w ⟨h, Finset.mem_univ _, Finset.mem_univ _⟩ ⟨h', Finset.mem_univ _, Finset.mem_univ _⟩

end OMATC

namespace OMA.TotalC3

open SimpleGraph

/-- A colour in `0..3` avoiding the three given values. -/
def l1_pick (u v w : ℕ) : ℕ :=
  if 0 ≠ u ∧ 0 ≠ v ∧ 0 ≠ w then 0
  else if 1 ≠ u ∧ 1 ≠ v ∧ 1 ≠ w then 1
  else if 2 ≠ u ∧ 2 ≠ v ∧ 2 ≠ w then 2 else 3

lemma l1_pick_spec (u v w : ℕ) :
    l1_pick u v w < 4 ∧ l1_pick u v w ≠ u ∧ l1_pick u v w ≠ v ∧ l1_pick u v w ≠ w := by
  unfold l1_pick
  split_ifs <;> omega

lemma l1_per {k : ℕ} {a : ℕ → ℕ} (ha : ∀ i, a (i + k) = a i) (n i : ℕ) :
    a (i + k * n) = a i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, ha, ih]

lemma l1_mod {k : ℕ} {a : ℕ → ℕ} (ha : ∀ i, a (i + k) = a i) (i j : ℕ) :
    a (i + j) = a (i % k + j) := by
  have h := Nat.mod_add_div i k
  rw [← l1_per ha (i / k) (i % k + j)]
  congr 1
  omega

lemma l1_succ_mod {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    (i % k = k - 1 ∧ (i + 1) % k = 0) ∨ (i % k < k - 1 ∧ (i + 1) % k = i % k + 1) := by
  have hlt := Nat.mod_lt i (by omega : 0 < k)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
  rcases Nat.lt_or_ge (i % k + 1) k with h | h
  · right; exact ⟨by omega, Nat.mod_eq_of_lt h⟩
  · left; refine ⟨by omega, ?_⟩
    rw [show i % k + 1 = k by omega, Nat.mod_self]

lemma l1_three (k : ℕ) (hk : 2 ≤ k) (P : ℕ → Prop) (c1 c2 c3 : ℕ)
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3) (p1 : P c1) (p2 : P c2) (p3 : P c3) :
    ∃ f : ℕ → ℕ, (∀ i, f (i + k) = f i) ∧ ∀ i, P (f i) ∧ f i ≠ f (i + 1) := by
  refine ⟨fun i => if i % k = k - 1 then c3 else if i % k % 2 = 0 then c1 else c2, ?_, ?_⟩
  · intro i; simp only [Nat.add_mod_right]
  · intro i
    refine ⟨by dsimp only; split_ifs <;> assumption, ?_⟩
    dsimp only
    rcases l1_succ_mod hk i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; split_ifs <;> omega
    · rw [h2]; split_ifs <;> omega

lemma l1_two (k : ℕ) (hk : k % 2 = 0) (P : ℕ → Prop) (c1 c2 : ℕ) (h12 : c1 ≠ c2)
    (p1 : P c1) (p2 : P c2) :
    ∃ f : ℕ → ℕ, (∀ i, f (i + k) = f i) ∧ ∀ i, P (f i) ∧ f i ≠ f (i + 1) := by
  refine ⟨fun i => if i % 2 = 0 then c1 else c2, ?_, ?_⟩
  · intro i; dsimp only
    rw [show (i + k) % 2 = i % 2 by omega]
  · intro i
    refine ⟨by dsimp only; split_ifs <;> assumption, ?_⟩
    dsimp only; split_ifs <;> omega

/-- Greedy colouring of a path starting with colour `x`. -/
def l1_g (a : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | j + 1 => l1_pick (a (j + 1)) (a (j + 2)) (l1_g a x j)

lemma l1_caseA0 (k : ℕ) (hk : 2 ≤ k) (a : ℕ → ℕ) (ha : ∀ i, a (i + k) = a i)
    (hx : a (k - 1) < 4 ∧ a (k - 1) ≠ a 0 ∧ a (k - 1) ≠ a 1) :
    ∃ f : ℕ → ℕ, (∀ i, f (i + k) = f i) ∧
      ∀ i, f i < 4 ∧ f i ≠ a i ∧ f i ≠ a (i + 1) ∧ f i ≠ f (i + 1) := by
  have hg : ∀ j, l1_g a (a (k - 1)) j < 4 ∧ l1_g a (a (k - 1)) j ≠ a j ∧
      l1_g a (a (k - 1)) j ≠ a (j + 1) := by
    intro j
    cases j with
    | zero => exact hx
    | succ j =>
      have := l1_pick_spec (a (j + 1)) (a (j + 2)) (l1_g a (a (k - 1)) j)
      exact ⟨this.1, this.2.1, this.2.2.1⟩
  refine ⟨fun i => l1_g a (a (k - 1)) (i % k), ?_, ?_⟩
  · intro i; simp only [Nat.add_mod_right]
  · intro i
    dsimp only
    have e0 : a i = a (i % k) := by simpa using l1_mod ha i 0
    have e1 := l1_mod ha i 1
    obtain ⟨g1, g2, g3⟩ := hg (i % k)
    refine ⟨g1, by rw [e0]; exact g2, by rw [e1]; exact g3, ?_⟩
    rcases l1_succ_mod hk i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, h1]; rw [h1] at g2; exact g2
    · rw [h2]; exact (l1_pick_spec _ _ (l1_g a (a (k - 1)) (i % k))).2.2.2.symm

lemma l1_caseA (k : ℕ) (hk : 2 ≤ k) (a : ℕ → ℕ) (ha : ∀ i, a (i + k) = a i) (s : ℕ)
    (hx : a (s + k - 1) < 4 ∧ a (s + k - 1) ≠ a s ∧ a (s + k - 1) ≠ a (s + 1)) :
    ∃ f : ℕ → ℕ, (∀ i, f (i + k) = f i) ∧
      ∀ i, f i < 4 ∧ f i ≠ a i ∧ f i ≠ a (i + 1) ∧ f i ≠ f (i + 1) := by
  obtain ⟨f, hf1, hf2⟩ := l1_caseA0 k hk (fun j => a (j + s))
    (fun i => by rw [show i + k + s = i + s + k by omega, ha])
    (by rw [show k - 1 + s = s + k - 1 by omega, Nat.zero_add,
      show 1 + s = s + 1 by omega]; exact hx)
  have hts : ∀ i, i + (k - s % k) + s = i + k * (s / k + 1) := by
    intro i
    have h := Nat.mod_add_div s k
    have := Nat.mod_lt s (by omega : 0 < k)
    rw [Nat.mul_add, Nat.mul_one]; omega
  refine ⟨fun i => f (i + (k - s % k)), ?_, ?_⟩
  · intro i; dsimp only
    rw [show i + k + (k - s % k) = i + (k - s % k) + k by omega, hf1]
  · intro i; simp only
    obtain ⟨h1, h2, h3, h4⟩ := hf2 (i + (k - s % k))
    rw [hts, l1_per ha] at h2
    rw [show i + (k - s % k) + 1 + s = (i + 1) + k * (s / k + 1) by rw [← hts]; omega,
      l1_per ha] at h3
    rw [show i + 1 + (k - s % k) = i + (k - s % k) + 1 by omega]
    exact ⟨h1, h2, h3, h4⟩

def l1_P (a : ℕ → ℕ) (i c : ℕ) : Prop := c < 4 ∧ c ≠ a i ∧ c ≠ a (i + 1)

lemma l1_caseB (k : ℕ) (hk : 3 ≤ k) (a : ℕ → ℕ) (ha : ∀ i, a (i + k) = a i)
    (hB : ∀ i, a i < 4 → a i ≠ a (i + 1) → a i = a (i + 2)) :
    ∃ f : ℕ → ℕ, (∀ i, f (i + k) = f i) ∧
      ∀ i, f i < 4 ∧ f i ≠ a i ∧ f i ≠ a (i + 1) ∧ f i ≠ f (i + 1) := by
  have step : ∀ m i c, l1_P a (i + m) c → l1_P a i c := by
    intro m
    induction m with
    | zero => intro i c h; exact h
    | succ m ih =>
      intro i c h
      have h' := ih (i + 1) c (by rw [show i + 1 + m = i + (m + 1) by omega]; exact h)
      have := hB i
      unfold l1_P at h' ⊢
      rw [show i + 1 + 1 = i + 2 by omega] at h'
      omega
  have up : ∀ c, l1_P a 0 c → ∀ i, l1_P a i c := by
    intro c h i
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show i ≤ k * (i + 1) by nlinarith)
    apply step m i c
    rw [← hm]
    have e0 : a (k * (i + 1)) = a 0 := by simpa using l1_per ha (i + 1) 0
    have e1 : a (k * (i + 1) + 1) = a 1 := by rw [Nat.add_comm]; exact l1_per ha (i + 1) 1
    unfold l1_P at h ⊢
    rw [e0, e1]; exact h
  have fin : ∀ f : ℕ → ℕ, (∀ i, f (i + k) = f i) →
      (∀ i, (∀ j, l1_P a j (f i)) ∧ f i ≠ f (i + 1)) →
      ∃ f : ℕ → ℕ, (∀ i, f (i + k) = f i) ∧
        ∀ i, f i < 4 ∧ f i ≠ a i ∧ f i ≠ a (i + 1) ∧ f i ≠ f (i + 1) := by
    intro f hf hf2
    refine ⟨f, hf, fun i => ?_⟩
    obtain ⟨hp, hne⟩ := hf2 i
    obtain ⟨x1, x2, x3⟩ := hp i
    exact ⟨x1, x2, x3, hne⟩
  obtain ⟨p1, p11, p12, p13⟩ := l1_pick_spec (a 0) (a 1) (a 0)
  obtain ⟨p2, p21, p22, p23⟩ := l1_pick_spec (a 0) (a 1) (l1_pick (a 0) (a 1) (a 0))
  have q1 : l1_P a 0 (l1_pick (a 0) (a 1) (a 0)) := ⟨p1, p11, p12⟩
  have q2 : l1_P a 0 (l1_pick (a 0) (a 1) (l1_pick (a 0) (a 1) (a 0))) := ⟨p2, p21, p22⟩
  by_cases hpar : k % 2 = 0
  · obtain ⟨f, hf, hf2⟩ := l1_two k hpar (fun c => ∀ j, l1_P a j c) _ _ (Ne.symm p23)
      (up _ q1) (up _ q2)
    exact fin f hf hf2
  by_cases h3 : ∃ c3, l1_P a 0 c3 ∧ c3 ≠ l1_pick (a 0) (a 1) (a 0) ∧
      c3 ≠ l1_pick (a 0) (a 1) (l1_pick (a 0) (a 1) (a 0))
  · obtain ⟨c3, hc3, n1, n2⟩ := h3
    obtain ⟨f, hf, hf2⟩ := l1_three k (by omega) (fun c => ∀ j, l1_P a j c) _ _ _
      (Ne.symm p23) (Ne.symm n1) (Ne.symm n2) (up _ q1) (up _ q2) (up _ hc3)
    exact fin f hf hf2
  exfalso
  have hno : ∀ c, l1_P a 0 c → c = l1_pick (a 0) (a 1) (a 0) ∨
      c = l1_pick (a 0) (a 1) (l1_pick (a 0) (a 1) (a 0)) := fun c hc => by
    by_contra hh
    exact h3 ⟨c, hc, fun e => hh (Or.inl e), fun e => hh (Or.inr e)⟩
  have hne : a 0 < 4 ∧ a 1 < 4 ∧ a 0 ≠ a 1 := by
    have t0 := hno 0
    have t1 := hno 1
    have t2 := hno 2
    have t3 := hno 3
    unfold l1_P at t0 t1 t2 t3
    simp only [imp_iff_not_or, not_and_or, not_not, Nat.zero_add] at t0 t1 t2 t3
    omega
  have hn : ∀ i, ¬ l1_P a i (a 0) ∧ ¬ l1_P a i (a 1) := fun i =>
    ⟨fun h => (step i 0 _ (by rwa [Nat.zero_add])).2.1 rfl,
     fun h => (step i 0 _ (by rwa [Nat.zero_add])).2.2 rfl⟩
  have h2 : ∀ i, a (i + 2) = a i := by
    intro i
    have u := hn i
    have v := hn (i + 1)
    unfold l1_P at u v
    rw [show i + 1 + 1 = i + 2 by omega] at v
    omega
  have hev : ∀ j, a (2 * j) = a 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ, h2, ih]
  have e := ha 1
  rw [show 1 + k = 2 * ((k + 1) / 2) by omega, hev] at e
  exact hne.2.2 e

theorem cyc_col (q k : ℕ) (hq3 : 3 ≤ q) (hq4 : q ≤ 4) (hk : 3 ≤ k) (a : ℕ → ℕ)
    (ha : ∀ i, a (i + k) = a i) (h3 : q = 3 → ∀ i, q ≤ a i) :
    ∃ f : ℕ → ℕ, (∀ i, f (i + k) = f i) ∧
      ∀ i, f i < q ∧ f i ≠ a i ∧ f i ≠ a (i + 1) ∧ f i ≠ f (i + 1) := by
  rcases (show q = 3 ∨ q = 4 by omega) with rfl | rfl
  · obtain ⟨f, hf, hf2⟩ := l1_three k (by omega) (fun c => c < 3) 0 1 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨f, hf, fun i => ?_⟩
    have u1 := h3 rfl i
    have u2 := h3 rfl (i + 1)
    obtain ⟨h4, h5⟩ := hf2 i
    exact ⟨h4, by omega, by omega, h5⟩
  · by_cases hA : ∃ s, a (s + k - 1) < 4 ∧ a (s + k - 1) ≠ a s ∧ a (s + k - 1) ≠ a (s + 1)
    · obtain ⟨s, hs⟩ := hA
      exact l1_caseA k (by omega) a ha s hs
    · apply l1_caseB k hk a ha
      intro i u1 u2
      by_contra u4
      apply hA
      refine ⟨i + 1, ?_⟩
      rw [show i + 1 + k - 1 = i + k by omega, ha, show i + 1 + 1 = i + 2 by omega]
      exact ⟨u1, u2, u4⟩


/-- Successor modulo `k` for `k ≥ 2`. -/
lemma lc_succ_mod {k r : ℕ} (hk : 2 ≤ k) (i : ℕ) (hr : i % k = r) :
    (i + 1) % k = if r + 1 = k then 0 else r + 1 := by
  have h1 : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
  have hlt : r < k := hr ▸ Nat.mod_lt _ (by omega)
  rw [Nat.add_mod, hr, h1]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- A cycle extracted from a nodup chain whose entry `j ≥ 2` is adjacent to its head. -/
lemma lc_cycle {V : Type} (H : SimpleGraph V) (l : List V) (hnd : l.Nodup)
    (hc : l.IsChain H.Adj) (j : ℕ) (hj2 : 2 ≤ j) (hjl : j < l.length)
    (hadj : H.Adj l[j] l[0]) :
    ∃ (k : ℕ) (z : ℕ → V), 3 ≤ k ∧ (∀ i, z (i + k) = z i) ∧
      (∀ i j, i < k → j < k → z i = z j → i = j) ∧ ∀ i, H.Adj (z i) (z (i + 1)) := by
  have hl0 : 0 < l.length := by omega
  refine ⟨j + 1, fun i => l.getD (i % (j + 1)) l[0], by omega, ?_, ?_, ?_⟩
  · intro i
    simp only [Nat.add_mod_right]
  · intro a b ha hb hab
    simp only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hab
    exact (hnd.getElem_inj_iff).1 hab
  · intro i
    have hr : i % (j + 1) < j + 1 := Nat.mod_lt _ (by omega)
    have hs := lc_succ_mod (k := j + 1) (by omega) i rfl
    simp only
    rw [hs]
    split_ifs with h
    · have hij : i % (j + 1) = j := by omega
      rw [hij, List.getD_eq_getElem _ _ hjl, List.getD_eq_getElem _ _ hl0]
      exact hadj
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact hc.getElem _ (by omega)

theorem leaf_or_cycle {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) {u v : V}
    (huv : H.Adj u v) :
    (∃ l x : V, H.Adj l x ∧ ∀ y, H.Adj l y → y = x) ∨
    (∃ (k : ℕ) (z : ℕ → V), 3 ≤ k ∧ (∀ i, z (i + k) = z i) ∧
      (∀ i j, i < k → j < k → z i = z j → i = j) ∧ ∀ i, H.Adj (z i) (z (i + 1))) := by
  classical
  let P : ℕ → Prop := fun m => ∃ l : List V, l.Nodup ∧ l.IsChain H.Adj ∧ l.length = m
  let n := Fintype.card V
  have h2 : P 2 := ⟨[u, v], by simp [H.ne_of_adj huv], by simp [huv], rfl⟩
  have h2n : 2 ≤ n := by
    have := List.Nodup.length_le_card (show [u, v].Nodup by simp [H.ne_of_adj huv])
    simpa using this
  have hN : 2 ≤ Nat.findGreatest P n := Nat.le_findGreatest h2n h2
  obtain ⟨l, hnd, hc, hlen⟩ := Nat.findGreatest_spec (P := P) h2n h2
  -- every neighbour of the head lies on `l`
  match l, hnd, hc, hlen with
  | a :: b :: t, hnd, hc, hlen =>
    have hmem : ∀ y, H.Adj a y → y ∈ a :: b :: t := by
      intro y hy
      by_contra hy'
      have hnd' : (y :: a :: b :: t).Nodup := List.nodup_cons.2 ⟨hy', hnd⟩
      have hle := hnd'.length_le_card
      have hP : P (Nat.findGreatest P n + 1) :=
        ⟨y :: a :: b :: t, hnd', List.IsChain.cons_cons hy.symm hc, by simp [← hlen]⟩
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (by rw [← hlen]; simpa [n] using hle) hP
    by_cases hcyc : ∃ j, ∃ hj : j < (a :: b :: t).length, 2 ≤ j ∧
        H.Adj (a :: b :: t)[j] a
    · obtain ⟨j, hj, hj2, hadj⟩ := hcyc
      exact Or.inr (lc_cycle H _ hnd hc j hj2 hj hadj)
    · refine Or.inl ⟨a, b, List.rel_of_isChain_cons_cons hc, fun y hy => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hmem y hy)
      match j, hj with
      | 0, _ => exact absurd hy (by simp)
      | 1, _ => rfl
      | j + 2, hj => exact absurd ⟨j + 2, hj, by omega, hy.symm⟩ hcyc
  | [], _, _, hlen => simp at hlen; omega
  | [_], _, _, hlen => simp at hlen; omega


/-! ## Edge colourings with one forbidden colour per vertex -/

section edge

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- Degree, with classical decidability. -/
noncomputable def dg (H : SimpleGraph V) (z : V) : ℕ := (Finset.univ.filter (H.Adj z)).card

open Classical in
/-- Number of ordered adjacent pairs (twice the number of edges). -/
noncomputable def em (H : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (fun p : V × V => H.Adj p.1 p.2)).card

/-- `1` if `b` is a real colour (below `q`), `0` otherwise. -/
def ind (b q : ℕ) : ℕ := if b < q then 1 else 0

lemma ind_le (b q : ℕ) : ind b q ≤ 1 := by unfold ind; split_ifs <;> omega

/-- A proper edge colouring of `H` with colours below `q` avoiding `b x` at every end `x`. -/
def GoodE (H : SimpleGraph V) (b : V → ℕ) (q : ℕ) (φ : Sym2 V → ℕ) : Prop :=
  (∀ x y, H.Adj x y → φ s(x, y) < q ∧ φ s(x, y) ≠ b x) ∧
  (∀ x y w, H.Adj x y → H.Adj x w → y ≠ w → φ s(x, y) ≠ φ s(x, w))

lemma exists_avoid {q : ℕ} (S : Finset ℕ) (h : (S.filter (· < q)).card < q) :
    ∃ c, c < q ∧ c ∉ S := by
  by_contra hc
  push_neg at hc
  have : Finset.range q ⊆ S.filter (· < q) := by
    intro c hc'
    rw [Finset.mem_range] at hc'
    exact Finset.mem_filter.mpr ⟨hc c hc', hc'⟩
  have := Finset.card_le_card this
  simp at this
  omega

lemma card_pair_filter (a c q : ℕ) :
    (({a, c} : Finset ℕ).filter (· < q)).card ≤ ind a q + ind c q := by
  unfold ind
  by_cases ha : a < q <;> by_cases hc : c < q
  · rw [if_pos ha, if_pos hc]
    exact (Finset.card_filter_le _ _).trans (Finset.card_insert_le _ _)
  · rw [if_pos ha, if_neg hc]
    have : ({a, c} : Finset ℕ).filter (· < q) ⊆ {a} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with ⟨rfl | rfl, h⟩
      · simp
      · exact absurd h hc
    exact (Finset.card_le_card this).trans (by simp)
  · rw [if_neg ha, if_pos hc]
    have : ({a, c} : Finset ℕ).filter (· < q) ⊆ {c} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with ⟨rfl | rfl, h⟩
      · exact absurd h ha
      · simp
    exact (Finset.card_le_card this).trans (by simp)
  · rw [if_neg ha, if_neg hc]
    have : ({a, c} : Finset ℕ).filter (· < q) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> assumption
    rw [this]; simp

lemma card_single_filter (a q : ℕ) : (({a} : Finset ℕ).filter (· < q)).card ≤ ind a q := by
  unfold ind
  by_cases ha : a < q
  · rw [if_pos ha]; exact (Finset.card_filter_le _ _).trans (by simp)
  · rw [if_neg ha]
    have : ({a} : Finset ℕ).filter (· < q) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]; rintro rfl; exact ha
    rw [this]; simp

lemma dg_mono {H H' : SimpleGraph V} (h : H' ≤ H) (z : V) : dg H' z ≤ dg H z := by
  classical
  unfold dg
  apply Finset.card_le_card
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  convert h hy

lemma em_lt {H H' : SimpleGraph V} (h : H' ≤ H) {x y : V} (hxy : H.Adj x y)
    (hn : ¬ H'.Adj x y) : em H' < em H := by
  classical
  unfold em
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(x, y), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; convert hxy
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; convert hn
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    convert h hp

lemma dg_pos {H : SimpleGraph V} {x y : V} (h : H.Adj x y) : 1 ≤ dg H x := by
  classical
  unfold dg
  apply Finset.card_pos.mpr
  exact ⟨y, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; convert h⟩

lemma dg_erase_two {H H' : SimpleGraph V} (h : H' ≤ H) {z a c : V} (ha : H.Adj z a) (hc : H.Adj z c)
    (hac : a ≠ c) (hna : ¬ H'.Adj z a) (hnc : ¬ H'.Adj z c) : dg H' z + 2 ≤ dg H z := by
  classical
  unfold dg
  have hsub : Finset.univ.filter (H'.Adj z) ⊆ ((Finset.univ.filter (H.Adj z)).erase a).erase c := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hy ⊢
    have hy' : H'.Adj z y := by convert hy
    refine ⟨fun e => hnc (e ▸ hy'), fun e => hna (e ▸ hy'), ?_⟩
    convert h hy'
  have h1 := Finset.card_le_card hsub
  have hmc : c ∈ (Finset.univ.filter (H.Adj z)).erase a := by
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun e => hac e.symm, by convert hc⟩
  have hma : a ∈ Finset.univ.filter (H.Adj z) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; convert ha
  rw [Finset.card_erase_of_mem hmc, Finset.card_erase_of_mem hma] at h1
  have : 2 ≤ (Finset.univ.filter (H.Adj z)).card := by
    have := Finset.card_le_card (show {a, c} ⊆ Finset.univ.filter (H.Adj z) by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hma
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; convert hc)
    rwa [Finset.card_pair hac] at this
  omega

lemma dg_erase_one {H H' : SimpleGraph V} (h : H' ≤ H) {z a : V} (ha : H.Adj z a)
    (hna : ¬ H'.Adj z a) : dg H' z + 1 ≤ dg H z := by
  classical
  unfold dg
  have hsub : Finset.univ.filter (H'.Adj z) ⊆ (Finset.univ.filter (H.Adj z)).erase a := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hy ⊢
    have hy' : H'.Adj z y := by convert hy
    refine ⟨fun e => hna (e ▸ hy'), ?_⟩
    convert h hy'
  have h1 := Finset.card_le_card hsub
  have hma : a ∈ Finset.univ.filter (H.Adj z) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; convert ha
  rw [Finset.card_erase_of_mem hma] at h1
  have : 1 ≤ (Finset.univ.filter (H.Adj z)).card := Finset.card_pos.mpr ⟨a, hma⟩
  omega

/-- Periodic sequences agree on residues. -/
lemma per_mod {α : Type*} {z : ℕ → α} {k : ℕ} (hper : ∀ i, z (i + k) = z i) (i : ℕ) :
    z i = z (i % k) := by
  have key : ∀ m r, z (r + k * m) = z r := by
    intro m
    induction m with
    | zero => intro r; simp
    | succ m ih => intro r; rw [show r + k * (m + 1) = (r + k * m) + k by ring, hper, ih]
  conv_lhs => rw [← Nat.mod_add_div i k]
  exact key _ _

lemma mod_succ' {i k : ℕ} (hk : 2 ≤ k) :
    (i + 1) % k = if i % k + 1 < k then i % k + 1 else 0 := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega)]
  have hr := Nat.mod_lt i (show 0 < k by omega)
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i % k + 1 = k by omega, Nat.mod_self]

lemma mod_pred' {p k : ℕ} (hk : 2 ≤ k) (hp : p < k) :
    (p + k - 1) % k = if p = 0 then k - 1 else p - 1 := by
  split_ifs with h
  · subst h; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show p + k - 1 = (p - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

end edge

section lem2

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The leaf step: colour the pendant edge last. -/
lemma leaf_step {q : ℕ} {H : SimpleGraph V} {b : V → ℕ}
    (hb : ∀ z, dg H z + ind (b z) q + 1 ≤ q) {l x : V} (hlx : H.Adj l x)
    (hl : ∀ y, H.Adj l y → y = x) {φ' : Sym2 V → ℕ}
    (hφ' : GoodE (H.deleteEdges {s(l, x)}) b q φ') : ∃ φ, GoodE H b q φ := by
  classical
  set H' := H.deleteEdges {s(l, x)} with hH'
  have adj' : ∀ a c, H'.Adj a c ↔ H.Adj a c ∧ s(a, c) ≠ s(l, x) := by
    intro a c; simp [hH', deleteEdges_adj]
  set N := Finset.univ.filter (fun y => H.Adj x y ∧ y ≠ l) with hN
  set S := N.image (fun y => φ' s(x, y)) ∪ {b l, b x} with hS
  have hNc : N.card + 1 ≤ dg H x := by
    have hsub : N ⊆ (Finset.univ.filter (H.Adj x)).erase l := by
      intro y hy
      simp only [hN, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hy.2, hy.1⟩
    have hm : l ∈ Finset.univ.filter (H.Adj x) := by simp [hlx.symm]
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hm] at this
    have h1 : 1 ≤ (Finset.univ.filter (H.Adj x)).card := Finset.card_pos.mpr ⟨l, hm⟩
    have hd : dg H x = (Finset.univ.filter (H.Adj x)).card := rfl
    omega
  have hSc : (S.filter (· < q)).card < q := by
    rw [hS, Finset.filter_union]
    have e1 := Finset.card_union_le ((N.image (fun y => φ' s(x, y))).filter (· < q))
      (({b l, b x} : Finset ℕ).filter (· < q))
    have e2 := (Finset.card_filter_le ((N.image (fun y => φ' s(x, y)))) (· < q)).trans
      (Finset.card_image_le (s := N) (f := fun y => φ' s(x, y)))
    have e3 := card_pair_filter (b l) (b x) q
    have h1 := hb l
    have h2 := hb x
    have hl1 := dg_pos hlx
    have := ind_le (b l) q
    omega
  obtain ⟨c, hcq, hcS⟩ := exists_avoid S hSc
  have cne : ∀ y, H.Adj x y → y ≠ l → c ≠ φ' s(x, y) := by
    intro y hy hyl h
    exact hcS (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, by simp [hN, hy, hyl], h.symm⟩))
  have cbl : c ≠ b l := fun h => hcS (Finset.mem_union_right _ (by simp [h]))
  have cbx : c ≠ b x := fun h => hcS (Finset.mem_union_right _ (by simp [h]))
  refine ⟨fun e => if e = s(l, x) then c else φ' e, ?_, ?_⟩
  · intro a d had
    by_cases he : s(a, d) = s(l, x)
    · simp only [he, if_true]
      refine ⟨hcq, ?_⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact cbl
      · exact cbx
    · simp only [he, if_false]
      exact hφ'.1 a d ((adj' a d).mpr ⟨had, he⟩)
  · intro a d w had haw hdw
    by_cases h1 : s(a, d) = s(l, x) <;> by_cases h2 : s(a, w) = s(l, x)
    · exact absurd (h1.trans h2.symm) (fun h => hdw (Sym2.congr_right.mp h))
    · simp only [h1, h2, if_true, if_false]
      rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (hl w haw) (fun h => hdw h.symm)
      · exact cne w haw (fun h => hdw h.symm)
    · simp only [h1, h2, if_true, if_false]
      rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (hl d had) hdw
      · exact (cne d had hdw).symm
    · simp only [h1, h2, if_false]
      exact hφ'.2 a d w ((adj' a d).mpr ⟨had, h1⟩) ((adj' a w).mpr ⟨haw, h2⟩) hdw

/-- The cycle step: recolour a whole cycle using `cyc_col`. -/
lemma cycle_step {q : ℕ} (hq3 : 3 ≤ q) (hq4 : q ≤ 4) {H : SimpleGraph V} {b : V → ℕ}
    (hb : ∀ z, dg H z + ind (b z) q + 1 ≤ q) {k : ℕ} {z : ℕ → V} (hk : 3 ≤ k)
    (hper : ∀ i, z (i + k) = z i) (hinj : ∀ i j, i < k → j < k → z i = z j → i = j)
    (hadj : ∀ i, H.Adj (z i) (z (i + 1))) {φ' : Sym2 V → ℕ}
    (hφ' : GoodE (H.deleteEdges {e | ∃ i, e = s(z i, z (i + 1))}) b q φ') :
    ∃ φ, GoodE H b q φ := by
  classical
  set CE : Set (Sym2 V) := {e | ∃ i, e = s(z i, z (i + 1))} with hCE
  set H' := H.deleteEdges CE with hH'
  have adj' : ∀ a c, H'.Adj a c ↔ H.Adj a c ∧ s(a, c) ∉ CE := by
    intro a c; simp only [hH', deleteEdges_adj]
  have hk0 : 0 < k := by omega
  have zm : ∀ i, z i = z (i % k) := per_mod hper
  have zeq : ∀ a c, z a = z c → a % k = c % k := by
    intro a c h
    rw [zm a, zm c] at h
    exact hinj _ _ (Nat.mod_lt _ hk0) (Nat.mod_lt _ hk0) h
  have zs : ∀ i, z (i + 1) = z (i % k + 1) := by
    intro i
    rw [zm (i + 1), zm (i % k + 1)]
    congr 1
    rw [Nat.add_mod i 1 k, Nat.add_mod (i % k) 1 k, Nat.mod_mod]
  -- the two cycle neighbours of `z p`
  have nb : ∀ p, p < k → ∀ y, s(z p, y) ∈ CE → y = z (p + 1) ∨ y = z (p + k - 1) := by
    intro p hp y hy
    obtain ⟨i, hi⟩ := hy
    rcases Sym2.eq_iff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      have := zeq _ _ h1
      rw [Nat.mod_eq_of_lt hp] at this
      rw [h2, zs i, ← this]
    · right
      have := zeq _ _ h1
      rw [Nat.mod_eq_of_lt hp, mod_succ' (by omega)] at this
      have key : i % k = (p + k - 1) % k := by
        rw [mod_pred' (by omega) hp]
        have hr := Nat.mod_lt i hk0
        split_ifs at this ⊢ <;> omega
      rw [h2, zm i, zm (p + k - 1), key]
  have nne : ∀ p, p < k → z (p + 1) ≠ z (p + k - 1) := by
    intro p hp h
    have := zeq _ _ h
    rw [mod_pred' (by omega) hp, mod_succ' (by omega), Nat.mod_eq_of_lt hp] at this
    split_ifs at this <;> omega
  have zk : ∀ p, z (p + k - 1 + 1) = z p := by
    intro p; rw [show p + k - 1 + 1 = p + k by omega, hper]
  have inCE1 : ∀ p, s(z p, z (p + 1)) ∈ CE := fun p => ⟨p, rfl⟩
  have inCE2 : ∀ p, s(z p, z (p + k - 1)) ∈ CE := fun p => ⟨p + k - 1, by rw [zk, Sym2.eq_swap]⟩
  have hle : H' ≤ H := deleteEdges_le _
  -- forbidden colours at a vertex
  set A : V → Finset ℕ := fun w =>
    ((Finset.univ.filter (H'.Adj w)).image (fun y => φ' s(w, y)) ∪ {b w}).filter (· < q) with hA
  have hAc : ∀ i, (A (z i)).card + 3 ≤ q := by
    intro i
    rw [zm i]
    set p := i % k
    have hp : p < k := Nat.mod_lt _ hk0
    have hb2 : H.Adj (z p) (z (p + k - 1)) := by
      have := hadj (p + k - 1); rw [zk] at this; exact this.symm
    have hd := dg_erase_two hle (hadj p) hb2 (nne p hp) (fun h => ((adj' _ _).mp h).2 (inCE1 p)) (fun h => ((adj' _ _).mp h).2 (inCE2 p))
    have e1 : (A (z p)).card ≤ dg H' (z p) + ind (b (z p)) q := by
      simp only [hA, Finset.filter_union]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (card_single_filter _ _))
      refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
      unfold dg; apply le_of_eq; congr 1; ext; simp
    have := hb (z p)
    omega
  set aa : ℕ → ℕ := fun i => if h : (A (z i)).Nonempty then (A (z i)).min' h else q with haa
  have aa_per : ∀ i, aa (i + k) = aa i := by intro i; simp only [haa, hper]
  have aa_eq : ∀ i, ∀ c ∈ A (z i), c = aa i := by
    intro i c hc
    have hne : (A (z i)).Nonempty := ⟨c, hc⟩
    simp only [haa, dif_pos hne]
    have h1 : (A (z i)).card ≤ 1 := by have := hAc i; omega
    exact Finset.card_le_one.mp h1 _ hc _ (Finset.min'_mem _ _)
  have aa3 : q = 3 → ∀ i, q ≤ aa i := by
    intro h3 i
    have h0 : A (z i) = ∅ := by
      have := hAc i
      exact Finset.card_eq_zero.mp (by omega)
    simp only [haa, h0, Finset.not_nonempty_empty, dif_neg, not_false_eq_true, le_refl]
  obtain ⟨f, fper, hf⟩ := cyc_col q k hq3 hq4 hk aa aa_per aa3
  have fm : ∀ i, f i = f (i % k) := per_mod fper
  -- the new colouring
  let φ : Sym2 V → ℕ := fun e =>
    if h : ∃ i, i < k ∧ e = s(z i, z (i + 1)) then f (Nat.find h) else φ' e
  have φc : ∀ i, φ s(z i, z (i + 1)) = f i := by
    intro i
    have h : ∃ j, j < k ∧ s(z i, z (i + 1)) = s(z j, z (j + 1)) :=
      ⟨i % k, Nat.mod_lt _ hk0, by rw [zm i, zs i, ← zm i]⟩
    simp only [φ, dif_pos h]
    obtain ⟨hj, he⟩ := Nat.find_spec h
    set j := Nat.find h
    rw [fm i]
    congr 1
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := zeq _ _ h1; rw [Nat.mod_eq_of_lt hj] at this; exact this.symm
    · exfalso
      have e1 := zeq _ _ h1
      have e2 := zeq _ _ h2
      rw [mod_succ' (i := j) (show 2 ≤ k by omega), Nat.mod_eq_of_lt hj] at e1
      rw [mod_succ' (i := i) (show 2 ≤ k by omega), Nat.mod_eq_of_lt hj] at e2
      have hr := Nat.mod_lt i hk0
      split_ifs at e1 e2 <;> omega
  have φo : ∀ e, e ∉ CE → φ e = φ' e := by
    intro e he
    have h : ¬ ∃ i, i < k ∧ e = s(z i, z (i + 1)) := fun ⟨i, _, hi⟩ => he ⟨i, hi⟩
    simp only [φ, dif_neg h]
  -- a vertex on a cycle edge is some `z p`
  have onc : ∀ x y, s(x, y) ∈ CE → ∃ p, p < k ∧ x = z p := by
    intro x y ⟨i, hi⟩
    rcases Sym2.eq_iff.mp hi with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨i % k, Nat.mod_lt _ hk0, h1.trans (zm i)⟩
    · exact ⟨(i + 1) % k, Nat.mod_lt _ hk0, h1.trans (zm (i + 1))⟩
  -- colour of a cycle edge at `z p`
  have cyc_val : ∀ p, p < k → ∀ y, s(z p, y) ∈ CE →
      (y = z (p + 1) ∧ φ s(z p, y) = f p) ∨ (y = z (p + k - 1) ∧ φ s(z p, y) = f (p + k - 1)) := by
    intro p hp y hy
    rcases nb p hp y hy with rfl | rfl
    · exact Or.inl ⟨rfl, φc p⟩
    · refine Or.inr ⟨rfl, ?_⟩
      rw [Sym2.eq_swap, ← zk p, φc]
  -- members of `A`
  have memA : ∀ w y, H'.Adj w y → φ' s(w, y) ∈ A w := by
    intro w y hy
    simp only [hA, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨Or.inl ⟨y, hy, rfl⟩, (hφ'.1 w y hy).1⟩
  have memB : ∀ w, b w < q → b w ∈ A w := by
    intro w hw
    simp [hA, hw]
  -- the colour of a cycle edge at `x` avoids everything in `A x`
  have cav : ∀ p, p < k → ∀ y, s(z p, y) ∈ CE → ∀ c ∈ A (z p), φ s(z p, y) ≠ c := by
    intro p hp y hy c hc
    rcases cyc_val p hp y hy with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h, aa_eq p c hc]; exact (hf p).2.1
    · rw [h]
      have : c = aa (p + k - 1 + 1) := by rw [aa_eq _ c (by rw [zk]; exact hc)]
      rw [this]; exact (hf _).2.2.1
  refine ⟨φ, ?_, ?_⟩
  · intro x y hxy
    by_cases he : s(x, y) ∈ CE
    · obtain ⟨p, hp, rfl⟩ := onc x y he
      refine ⟨?_, ?_⟩
      · rcases cyc_val p hp y he with ⟨-, h⟩ | ⟨-, h⟩
        · rw [h]; exact (hf p).1
        · rw [h]; exact (hf (p + k - 1)).1
      · by_cases hbq : b (z p) < q
        · exact cav p hp y he _ (memB _ hbq)
        · intro h
          rcases cyc_val p hp y he with ⟨-, h'⟩ | ⟨-, h'⟩
          · have := (hf p).1; omega
          · have := (hf (p + k - 1)).1; omega
    · rw [φo _ he]; exact hφ'.1 x y ((adj' x y).mpr ⟨hxy, he⟩)
  · intro x y w hxy hxw hyw
    by_cases h1 : s(x, y) ∈ CE <;> by_cases h2 : s(x, w) ∈ CE
    · obtain ⟨p, hp, rfl⟩ := onc x y h1
      rcases cyc_val p hp y h1 with ⟨ry, cy⟩ | ⟨ry, cy⟩ <;>
        rcases cyc_val p hp w h2 with ⟨rw', cw⟩ | ⟨rw', cw⟩
      · exact absurd (ry.trans rw'.symm) hyw
      · rw [cy, cw]
        have := (hf (p + k - 1)).2.2.2
        rw [show p + k - 1 + 1 = p + k by omega, fm (p + k), Nat.add_mod_right, ← fm p] at this
        exact fun h => this h.symm
      · rw [cy, cw]
        have := (hf (p + k - 1)).2.2.2
        rw [show p + k - 1 + 1 = p + k by omega, fm (p + k), Nat.add_mod_right, ← fm p] at this
        exact this
      · exact absurd (ry.trans rw'.symm) hyw
    · obtain ⟨p, hp, rfl⟩ := onc x y h1
      rw [φo _ h2]
      exact cav p hp y h1 _ (memA _ _ ((adj' _ _).mpr ⟨hxw, h2⟩))
    · obtain ⟨p, hp, rfl⟩ := onc x w h2
      rw [φo _ h1]
      exact fun h => cav p hp w h2 _ (memA _ _ ((adj' _ _).mpr ⟨hxy, h1⟩)) h.symm
    · rw [φo _ h1, φo _ h2]
      exact hφ'.2 x y w ((adj' x y).mpr ⟨hxy, h1⟩) ((adj' x w).mpr ⟨hxw, h2⟩) hyw

/-- **Lemma 2.** For `q ∈ {3, 4}`, a graph with `deg z + [b z < q] ≤ q - 1` has a proper edge
colouring with `q` colours avoiding `b x` at each end `x`. -/
theorem lem2 {q : ℕ} (hq3 : 3 ≤ q) (hq4 : q ≤ 4) :
    ∀ (n : ℕ) (H : SimpleGraph V), em H = n → ∀ b : V → ℕ,
      (∀ z, dg H z + ind (b z) q + 1 ≤ q) → ∃ φ, GoodE H b q φ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H hn b hb
  by_cases hE : ∃ u v, H.Adj u v
  swap
  · push_neg at hE
    exact ⟨fun _ => 0, fun x y h => absurd h (hE x y), fun x y _ h => absurd h (hE x y)⟩
  obtain ⟨u, v, huv⟩ := hE
  rcases leaf_or_cycle H huv with ⟨l, x, hlx, hl⟩ | ⟨k, z, hk, hper, hinj, hadj⟩
  · have hlt : em (H.deleteEdges {s(l, x)}) < n := by
      rw [← hn]
      exact em_lt (deleteEdges_le _) hlx (by simp [deleteEdges_adj])
    obtain ⟨φ', hφ'⟩ := ih _ hlt _ rfl b (fun z =>
      (Nat.add_le_add_right (Nat.add_le_add_right (dg_mono (deleteEdges_le _) z) _) _).trans (hb z))
    exact leaf_step hb hlx hl hφ'
  · have hlt : em (H.deleteEdges {e | ∃ i, e = s(z i, z (i + 1))}) < n := by
      rw [← hn]
      exact em_lt (deleteEdges_le _) (hadj 0) (by simp only [deleteEdges_adj]; exact fun h => h.2 ⟨0, rfl⟩)
    obtain ⟨φ', hφ'⟩ := ih _ hlt _ rfl b (fun z =>
      (Nat.add_le_add_right (Nat.add_le_add_right (dg_mono (deleteEdges_le _) z) _) _).trans (hb z))
    exact cycle_step hq3 hq4 hb hk hper hinj hadj hφ'

end lem2

/-! ## Matching, greedy vertex colouring and the total colouring -/

section total

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Greedy vertex colouring with `q` colours when every degree is below `q`. -/
lemma greedy (G : SimpleGraph V) {q : ℕ} (hq : 1 ≤ q) (hd : ∀ v, dg G v + 1 ≤ q) :
    ∃ c : V → ℕ, (∀ v, c v < q) ∧ ∀ u v, G.Adj u v → c u ≠ c v := by
  classical
  have key : ∀ S : Finset V, ∃ c : V → ℕ, (∀ v, c v < q) ∧
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun _ => by show 0 < q; omega, by simp⟩
    | insert w S hw ih =>
      obtain ⟨c, hc, hcS⟩ := ih
      set T := (S.filter (G.Adj w)).image c with hT
      have hTc : (T.filter (· < q)).card < q := by
        have h1 := (Finset.card_filter_le T (· < q)).trans
          (Finset.card_image_le (s := S.filter (G.Adj w)) (f := c))
        have h2 : (S.filter (G.Adj w)).card ≤ dg G w := by
          unfold dg; apply Finset.card_le_card; intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
        have := hd w
        omega
      obtain ⟨col, hcol, hnot⟩ := exists_avoid T hTc
      have hne : ∀ x ∈ S, G.Adj w x → col ≠ c x := by
        intro x hx hwx h
        exact hnot (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hwx⟩, h.symm⟩)
      refine ⟨Function.update c w col, ?_, ?_⟩
      · intro v; by_cases h : v = w
        · subst h; simp [hcol]
        · simp [h, hc v]
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with hu1 | hu1 <;>
          rcases Finset.mem_insert.mp hv with hv1 | hv1
        · exact absurd (hu1.trans hv1.symm) (G.ne_of_adj huv)
        · subst hu1
          have hvw : v ≠ u := fun h => hw (h ▸ hv1)
          simp only [Function.update_self, Function.update_of_ne hvw]
          exact hne v hv1 huv
        · subst hv1
          have huw : u ≠ v := fun h => hw (h ▸ hu1)
          simp only [Function.update_self, Function.update_of_ne huw]
          exact (hne u hu1 huv.symm).symm
        · have huw : u ≠ w := fun h => hw (h ▸ hu1)
          have hvw : v ≠ w := fun h => hw (h ▸ hv1)
          simp only [Function.update_of_ne huw, Function.update_of_ne hvw]
          exact hcS u hu1 v hv1 huv
  obtain ⟨c, h1, h2⟩ := key Finset.univ
  exact ⟨c, h1, fun u v h => h2 u (Finset.mem_univ _) v (Finset.mem_univ _) h⟩

/-- An inclusion-maximal matching. -/
lemma max_matching (G : SimpleGraph V) :
    ∃ M : Finset (Sym2 V), (∀ e ∈ M, e ∈ G.edgeSet) ∧
      (∀ e ∈ M, ∀ e' ∈ M, ∀ v, v ∈ e → v ∈ e' → e = e') ∧
      (∀ u v, G.Adj u v → (∃ e ∈ M, u ∈ e) ∨ (∃ e ∈ M, v ∈ e)) := by
  classical
  let P : Finset (Finset (Sym2 V)) := Finset.univ.filter (fun M =>
    (∀ e ∈ M, e ∈ G.edgeSet) ∧ (∀ e ∈ M, ∀ e' ∈ M, ∀ v, v ∈ e → v ∈ e' → e = e'))
  have hne : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image P Finset.card hne
  simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hM
  refine ⟨M, hM.1, hM.2, ?_⟩
  intro u v huv
  by_contra hcon
  push_neg at hcon
  obtain ⟨hu, hv⟩ := hcon
  have hnot : s(u, v) ∉ M := fun h => hu _ h (Sym2.mem_mk_left u v)
  have hP : insert s(u, v) M ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact huv
      · exact hM.1 e he
    · intro e he e' he' w hw hw'
      rcases Finset.mem_insert.mp he with he1 | he1 <;>
        rcases Finset.mem_insert.mp he' with he2 | he2
      · rw [he1, he2]
      · exfalso
        rw [he1] at hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact hu e' he2 hw'
        · exact hv e' he2 hw'
      · exfalso
        rw [he2] at hw'
        rcases Sym2.mem_iff.mp hw' with rfl | rfl
        · exact hu e he1 hw
        · exact hv e he1 hw
      · exact hM.2 e he1 e' he2 w hw hw'
  have := hmax _ hP
  rw [Finset.card_insert_of_notMem hnot] at this
  omega

/-- **Total colouring.** `Δ ≤ q - 1` with `q ∈ {3, 4}` gives a total colouring with `q + 1`
colours: a maximal matching and the unmatched (independent) vertices get the extra colour `q`. -/
theorem total_col (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (hq3 : 3 ≤ q) (hq4 : q ≤ 4)
    (hd : ∀ v, G.degree v + 1 ≤ q) : G.TotalColorable (q + 1) := by
  classical
  have hdg : ∀ v, dg G v = G.degree v := by
    intro v; unfold dg
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    congr 1; ext; simp
  obtain ⟨M, hMe, hMd, hMmax⟩ := max_matching G
  obtain ⟨c, hc, hcp⟩ := greedy G (q := q) (by omega) (fun v => by rw [hdg]; exact hd v)
  set H := G.deleteEdges (M : Set (Sym2 V)) with hH
  have adjH : ∀ x y, H.Adj x y ↔ G.Adj x y ∧ s(x, y) ∉ M := by
    intro x y; simp [hH, deleteEdges_adj]
  set b : V → ℕ := fun v => if ∃ e ∈ M, v ∈ e then c v else q with hbdef
  have hb : ∀ z, dg H z + ind (b z) q + 1 ≤ q := by
    intro z
    by_cases hz : ∃ e ∈ M, z ∈ e
    · obtain ⟨e, heM, hze⟩ := hz
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hze
      have hzw : G.Adj z w := hMe _ heM
      have hlt : dg H z + 1 ≤ dg G z :=
        dg_erase_one (show H ≤ G from deleteEdges_le _) hzw (fun h => ((adjH z w).mp h).2 heM)
      have hi : ind (b z) q ≤ 1 := ind_le _ _
      have := hd z
      rw [← hdg] at this
      omega
    · have hi : ind (b z) q = 0 := by
        simp only [ind, hbdef, if_neg hz, lt_irrefl, if_false]
      have := dg_mono (show H ≤ G from deleteEdges_le _) z
      have := hd z
      rw [← hdg] at this
      omega
  obtain ⟨φ, hφ1, hφ2⟩ := lem2 hq3 hq4 _ H rfl b hb
  have hbq : ∀ v, b v ≤ q := by
    intro v; simp only [hbdef]; split_ifs
    · exact (hc v).le
    · exact le_rfl
  let col : V ⊕ G.edgeSet → ℕ := fun x => match x with
    | Sum.inl v => b v
    | Sum.inr e => if (e : Sym2 V) ∈ M then q else φ e
  have hφq : ∀ e : G.edgeSet, (e : Sym2 V) ∉ M → φ e < q := by
    rintro ⟨e, he⟩ hn
    induction e using Sym2.ind with
    | _ x y => exact (hφ1 x y ((adjH x y).mpr ⟨he, hn⟩)).1
  have hle : ∀ x, col x < q + 1 := by
    rintro (v | e)
    · simp only [col]; have := hbq v; omega
    · simp only [col]; split_ifs with h
      · omega
      · have := hφq e h; omega
  refine ⟨fun x => ⟨col x, hle x⟩, ?_, ?_, ?_⟩
  · intro u v huv h
    have h' : b u = b v := by simpa [col] using h
    simp only [hbdef] at h'
    split_ifs at h' with hu hv hv
    · exact hcp u v huv h'
    · have := hc u; omega
    · have := hc v; omega
    · rcases hMmax u v huv with h | h
      · exact hu h
      · exact hv h
  · rintro ⟨e, he⟩ ⟨f, hf⟩ hef ⟨v, hve, hvf⟩ h
    have h' : col (Sum.inr ⟨e, he⟩) = col (Sum.inr ⟨f, hf⟩) := by simpa using h
    simp only [col] at h' hve hvf
    have hef' : e ≠ f := fun h => hef (Subtype.ext h)
    by_cases heM : e ∈ M <;> by_cases hfM : f ∈ M
    · exact hef' (hMd e heM f hfM v hve hvf)
    · rw [if_pos heM, if_neg hfM] at h'
      have := hφq ⟨f, hf⟩ hfM; simp at this; omega
    · rw [if_neg heM, if_pos hfM] at h'
      have := hφq ⟨e, he⟩ heM; simp at this; omega
    · rw [if_neg heM, if_neg hfM] at h'
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hve
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hvf
      have hyw : y ≠ w := fun h => hef' (by rw [h])
      exact hφ2 v y w ((adjH v y).mpr ⟨he, heM⟩) ((adjH v w).mpr ⟨hf, hfM⟩) hyw h'
  · rintro v ⟨e, he⟩ hve h
    have h' : col (Sum.inl v) = col (Sum.inr ⟨e, he⟩) := by simpa using h
    simp only [col] at h' hve
    by_cases heM : e ∈ M
    · rw [if_pos heM] at h'
      have hm : ∃ e ∈ M, v ∈ e := ⟨e, heM, hve⟩
      simp only [hbdef, if_pos hm] at h'
      have := hc v; omega
    · rw [if_neg heM] at h'
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hve
      exact (hφ1 v y ((adjH v y).mpr ⟨he, heM⟩)).2 h'.symm

/-- Rosenfeld–Vijayaditya: maximum degree `2` or `3` gives `χ'' ≤ Δ + 2`. -/
theorem h1_main (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.maxDegree = 2 ∨ G.maxDegree = 3) : G.totalChromaticNumber ≤ G.maxDegree + 2 := by
  have h3 : 3 ≤ G.maxDegree + 1 := by omega
  have h4 : G.maxDegree + 1 ≤ 4 := by omega
  have hc := total_col G h3 h4 (fun v => by have := G.degree_le_maxDegree v; omega)
  exact Nat.sInf_le hc

end total

end OMA.TotalC3

namespace OMATC_H1

open scoped Classical

noncomputable def row {W : Type} (l : List W) (c : Bool) (x y : W) : ℕ :=
  if ∃ i : Fin l.length, (c = true ∨ i.val + 1 < l.length) ∧
    s(x, y) = s(l[i.val], l[(i.val + 1) % l.length]'(Nat.mod_lt _ (Fin.pos i)))
  then (if c = true ∧ l.length = 2 then 2 else 1) else 0

lemma eq_zero_of_sum_le_two_two {W : Type} [Fintype W] [DecidableEq W]
    (f : W → ℕ) (hsum : ∑ y, f y ≤ 2) {a b : W} (hab : a ≠ b)
    (ha : 1 ≤ f a) (hb : 1 ≤ f b) {z : W} (hza : z ≠ a) (hzb : z ≠ b) : f z = 0 := by
  have hsub : ({a, b, z} : Finset W) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset (f := f) hsub
  have hcard : ∑ y ∈ ({a, b, z} : Finset W), f y = f a + f b + f z := by
    rw [Finset.sum_insert (by simp [hab, hza.symm]), Finset.sum_insert (by simp [hzb.symm]),
      Finset.sum_singleton]
    omega
  omega

lemma eq_zero_of_sum_le_two_val_two {W : Type} [Fintype W] [DecidableEq W]
    (f : W → ℕ) (hsum : ∑ y, f y ≤ 2) {a : W} (ha : 2 ≤ f a) {z : W} (hza : z ≠ a) : f z = 0 := by
  have hsub : ({a, z} : Finset W) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset (f := f) hsub
  rw [Finset.sum_pair hza.symm] at hle
  omega

lemma eq_zero_of_sum_eq_one {W : Type} [Fintype W] [DecidableEq W]
    (f : W → ℕ) (hsum : ∑ y, f y = 1) {a : W} (ha : 1 ≤ f a) {z : W} (hza : z ≠ a) : f z = 0 := by
  have hsub : ({a, z} : Finset W) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset (f := f) hsub
  rw [Finset.sum_pair hza.symm] at hle
  omega

lemma exists_pos_of_sum_pos {W : Type} [Fintype W] (f : W → ℕ) (h : 0 < ∑ y, f y) :
    ∃ y, 0 < f y := by
  by_contra hno
  push Not at hno
  have : ∑ y, f y = 0 := Finset.sum_eq_zero (fun y _ => Nat.eq_zero_of_le_zero (hno y))
  omega

lemma exists_ne_pos_of_sum_eq_two {W : Type} [Fintype W] [DecidableEq W]
    (f : W → ℕ) (hsum : ∑ y, f y = 2) (h1 : ∀ y, f y ≤ 1) (a : W) :
    ∃ y, y ≠ a ∧ f y = 1 := by
  by_contra hno
  push Not at hno
  have hle : ∑ y, f y ≤ f a := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have h0 : ∑ y ∈ Finset.univ.erase a, f y = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      have hne : y ≠ a := (Finset.mem_erase.mp hy).1
      have hle1 := h1 y
      have hne1 := hno y hne
      omega
    omega
  have := h1 a
  omega

def IsPath {W : Type} (k : W → W → ℕ) (S : Finset W) (l : List W) : Prop :=
  l ≠ [] ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ S) ∧
    ∀ i (hi : i + 1 < l.length), k l[i] l[i + 1] = 1

lemma exists_max_path {W : Type} [Fintype W] [DecidableEq W] (k : W → W → ℕ)
    (S : Finset W) (hclosed : ∀ x ∈ S, ∀ y, 0 < k x y → y ∈ S) :
    ∀ n : ℕ, ∀ l : List W, IsPath k S l → S.card - l.length ≤ n →
      ∃ l' : List W, IsPath k S l' ∧ l.length ≤ l'.length ∧
        (∀ hne : l ≠ [], ∀ hne' : l' ≠ [],
          l[0]'(List.length_pos_of_ne_nil hne) = l'[0]'(List.length_pos_of_ne_nil hne')) ∧
        ∀ hne' : l' ≠ [], ∀ v, k (l'.getLast hne') v = 1 → v ∈ l' := by
  intro n
  induction n with
  | zero =>
    intro l hp hlen
    refine ⟨l, hp, le_rfl, fun _ _ => rfl, ?_⟩
    intro hne v hv
    by_contra hnot
    have hsub : insert v l.toFinset ⊆ S := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with hxv | hx
      · rw [hxv]
        exact hclosed _ (hp.2.2.1 _ (List.getLast_mem hne)) v (by omega)
      · exact hp.2.2.1 x (List.mem_toFinset.mp hx)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simpa using hnot), List.toFinset_card_of_nodup hp.2.1] at hcard
    omega
  | succ n ih =>
    intro l hp hlen
    by_cases hex : ∃ v, k (l.getLast hp.1) v = 1 ∧ v ∉ l
    · obtain ⟨v, hv, hvnot⟩ := hex
      let l1 := l ++ [v]
      have hvS : v ∈ S := hclosed _ (hp.2.2.1 _ (List.getLast_mem hp.1)) v (by omega)
      have hp1 : IsPath k S l1 := by
        refine ⟨by simp [l1], ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hp.2.1, List.nodup_singleton v, ?_⟩
          intro a ha b hb hab
          simp only [List.mem_singleton] at hb
          subst hb; subst hab
          exact hvnot ha
        · intro x hx
          simp only [l1, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hp.2.2.1 x hx
          · exact hvS
        · intro i hi
          have hlen1 : l1.length = l.length + 1 := by simp [l1]
          by_cases hil : i + 1 < l.length
          · have h1 : l1[i] = l[i] := List.getElem_append_left (by omega)
            have h2 : l1[i + 1] = l[i + 1] := List.getElem_append_left hil
            rw [h1, h2]
            exact hp.2.2.2 i hil
          · have hi_eq : i = l.length - 1 := by omega
            have h1 : l1[i] = l.getLast hp.1 := by
              rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
              congr 1
            have h2 : l1[i + 1] = v := by
              have : i + 1 = l.length := by omega
              simp only [l1, this, List.getElem_append_right le_rfl, Nat.sub_self,
                List.getElem_singleton]
            rw [h1, h2]
            exact hv
      have hlen_l1 : l1.length = l.length + 1 := by simp [l1]
      have hle1 : S.card - l1.length ≤ n := by omega
      obtain ⟨l', hp', hll', h0, hmax⟩ := ih l1 hp1 hle1
      refine ⟨l', hp', by omega, ?_, hmax⟩
      intro hne hne'
      have h0' := h0 hp1.1 hne'
      rw [← h0']
      exact (List.getElem_append_left (List.length_pos_of_ne_nil hne)).symm
    · push Not at hex
      exact ⟨l, hp, le_rfl, fun _ _ => rfl, fun _ v hv => hex v hv⟩

lemma internal_eq_zero {W : Type} [Fintype W] [DecidableEq W] (k : W → W → ℕ)
    (ks : ∀ x y, k x y = k y x) (kd : ∀ x, ∑ y, k x y ≤ 2)
    {l : List W} (hnodup : l.Nodup)
    (hadj : ∀ i (hi : i + 1 < l.length), k l[i] l[i + 1] = 1)
    {j : ℕ} (hj0 : 0 < j) (hjl : j + 1 < l.length)
    {z : W} (hz1 : z ≠ l[j - 1]) (hz2 : z ≠ l[j + 1]) : k l[j] z = 0 := by
  have hne : l[j - 1] ≠ l[j + 1] := by
    intro h
    have := (List.Nodup.getElem_inj_iff hnodup).mp h
    omega
  have ha : 1 ≤ k l[j] l[j - 1] := by
    rw [ks]
    have := hadj (j - 1) (by omega)
    have hidx : j - 1 + 1 = j := by omega
    simp only [hidx] at this
    omega
  have hb : 1 ≤ k l[j] l[j + 1] := by
    have := hadj j hjl
    omega
  exact eq_zero_of_sum_le_two_two (k l[j]) (kd l[j]) hne ha hb hz1 hz2

lemma row_path_eq {W : Type} [Fintype W] [DecidableEq W] (k : W → W → ℕ)
    (ks : ∀ x y, k x y = k y x) (kd : ∀ x, ∑ y, k x y ≤ 2)
    {l : List W} (hnodup : l.Nodup) (hlen : 2 ≤ l.length)
    (hadj : ∀ i (hi : i + 1 < l.length), k l[i] l[i + 1] = 1)
    (hd0 : ∑ y, k l[0] y = 1)
    (hdl : ∑ y, k l[l.length - 1] y = 1) :
    ∀ x ∈ l, ∀ y, k x y = row l false x y := by
  intro x hx y
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  unfold row
  simp only [Bool.false_eq_true, false_or, false_and, ↓reduceIte]
  by_cases hy : (∃ (h1 : j + 1 < l.length), y = l[j + 1]) ∨ (∃ (h0 : 0 < j), y = l[j - 1])
  · have hex : ∃ i : Fin l.length, i.val + 1 < l.length ∧
        s(l[j], y) = s(l[i.val], l[(i.val + 1) % l.length]'(Nat.mod_lt _ (Fin.pos i))) := by
      rcases hy with ⟨h1, rfl⟩ | ⟨h0, rfl⟩
      · refine ⟨⟨j, hj⟩, h1, ?_⟩
        simp only [Nat.mod_eq_of_lt h1]
      · refine ⟨⟨j - 1, by omega⟩, by dsimp; omega, ?_⟩
        have hmod : (j - 1 + 1) % l.length = j := by
          rw [show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj]
        simp only [hmod]
        exact Sym2.eq_swap
    rw [if_pos hex]
    rcases hy with ⟨h1, rfl⟩ | ⟨h0, rfl⟩
    · exact hadj j h1
    · rw [ks]
      have := hadj (j - 1) (by omega)
      have hidx : j - 1 + 1 = j := by omega
      simp only [hidx] at this
      exact this
  · have hno : ¬ ∃ i : Fin l.length, i.val + 1 < l.length ∧
        s(l[j], y) = s(l[i.val], l[(i.val + 1) % l.length]'(Nat.mod_lt _ (Fin.pos i))) := by
      rintro ⟨⟨i, hi⟩, hi1, heq⟩
      simp only [Nat.mod_eq_of_lt hi1, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hij : j = i := (List.Nodup.getElem_inj_iff hnodup).mp h1
        subst hij
        exact hy (Or.inl ⟨hi1, h2⟩)
      · have hij : j = i + 1 := (List.Nodup.getElem_inj_iff hnodup).mp h1
        subst hij
        exact hy (Or.inr ⟨Nat.succ_pos i, h2⟩)
    rw [if_neg hno]
    by_cases hj0 : j = 0
    · subst hj0
      have hyne : y ≠ l[1] := fun h => hy (Or.inl ⟨by omega, h⟩)
      have h01 : k l[0] l[1] = 1 := hadj 0 (by omega)
      exact eq_zero_of_sum_eq_one (k l[0]) hd0 (by omega) hyne
    · by_cases hjl : j + 1 < l.length
      · have hy1 : y ≠ l[j - 1] := fun h => hy (Or.inr ⟨by omega, h⟩)
        have hy2 : y ≠ l[j + 1] := fun h => hy (Or.inl ⟨hjl, h⟩)
        exact internal_eq_zero k ks kd hnodup hadj (by omega) hjl hy1 hy2
      · have hjeq : j = l.length - 1 := by omega
        subst hjeq
        have hpos : 0 < l.length - 1 := by omega
        have hyne : y ≠ l[l.length - 1 - 1] := fun h => hy (Or.inr ⟨hpos, h⟩)
        have ha : 1 ≤ k l[l.length - 1] l[l.length - 1 - 1] := by
          rw [ks]
          have hstep := hadj (l.length - 2) (by omega)
          have h1 : l.length - 1 - 1 = l.length - 2 := by omega
          have h2 : l.length - 1 = l.length - 2 + 1 := by omega
          have hcast : k l[l.length - 1 - 1] l[l.length - 1] = 1 := by
            simp only [h2]
            exact hstep
          omega
        exact eq_zero_of_sum_eq_one (k l[l.length - 1]) hdl ha hyne

lemma row_cycle_eq {W : Type} [Fintype W] [DecidableEq W] (k : W → W → ℕ)
    (ks : ∀ x y, k x y = k y x) (kd : ∀ x, ∑ y, k x y ≤ 2)
    {l : List W} (hnodup : l.Nodup) (hlen : 3 ≤ l.length)
    (hadj : ∀ i : Fin l.length,
      k l[i.val] (l[(i.val + 1) % l.length]'(Nat.mod_lt _ (Fin.pos i))) = 1) :
    ∀ x ∈ l, ∀ y, k x y = row l true x y := by
  intro x hx y
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  unfold row
  have hlen2 : l.length ≠ 2 := by omega
  simp only [true_or, true_and, hlen2, ↓reduceIte]
  let nxt := (j + 1) % l.length
  let prv := (j + l.length - 1) % l.length
  have hnxt : nxt < l.length := Nat.mod_lt _ (by omega)
  have hprv : prv < l.length := Nat.mod_lt _ (by omega)
  have hprv_next : (prv + 1) % l.length = j := by
    dsimp only [prv]
    by_cases hj0 : j = 0
    · subst hj0
      have h1 : (0 + l.length - 1) % l.length = l.length - 1 := by
        rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show l.length - 1 + 1 = l.length by omega, Nat.mod_self]
    · have : (j + l.length - 1) % l.length = j - 1 := by
        rw [show j + l.length - 1 = (j - 1) + l.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [this, show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj]
  by_cases hy : y = l[nxt] ∨ y = l[prv]
  · have hex : ∃ i : Fin l.length,
        s(l[j], y) = s(l[i.val], l[(i.val + 1) % l.length]'(Nat.mod_lt _ (Fin.pos i))) := by
      rcases hy with rfl | rfl
      · exact ⟨⟨j, hj⟩, rfl⟩
      · refine ⟨⟨prv, hprv⟩, ?_⟩
        simp only [hprv_next]
        exact Sym2.eq_swap
    rw [if_pos hex]
    rcases hy with rfl | rfl
    · exact hadj ⟨j, hj⟩
    · rw [ks]
      have h1 := hadj ⟨prv, hprv⟩
      simp only [hprv_next] at h1
      exact h1
  · push Not at hy
    have hno : ¬ ∃ i : Fin l.length,
        s(l[j], y) = s(l[i.val], l[(i.val + 1) % l.length]'(Nat.mod_lt _ (Fin.pos i))) := by
      rintro ⟨⟨i, hi⟩, heq⟩
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hij : j = i := (List.Nodup.getElem_inj_iff hnodup).mp h1
        subst hij
        exact hy.1 h2
      · have hij : j = (i + 1) % l.length := (List.Nodup.getElem_inj_iff hnodup).mp h1
        have hiprv : i = prv := by
          dsimp only [prv]
          by_cases hi1 : i + 1 < l.length
          · rw [Nat.mod_eq_of_lt hi1] at hij
            subst hij
            rw [show i + 1 + l.length - 1 = i + l.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hi]
          · have hi_eq : i = l.length - 1 := by omega
            have : (i + 1) % l.length = 0 := by
              rw [show i + 1 = l.length by omega, Nat.mod_self]
            rw [this] at hij; subst hij
            rw [zero_add, Nat.mod_eq_of_lt (by omega)]; exact hi_eq
        subst hiprv
        exact hy.2 h2
    rw [if_neg hno]
    have hne : l[nxt] ≠ l[prv] := by
      intro h
      have hidx : nxt = prv := (List.Nodup.getElem_inj_iff hnodup).mp h
      dsimp only [nxt, prv] at hidx
      by_cases hj0 : j = 0
      · subst hj0
        rw [zero_add, Nat.mod_eq_of_lt (by omega), zero_add, Nat.mod_eq_of_lt (by omega)] at hidx
        omega
      · by_cases hjl : j + 1 < l.length
        · rw [Nat.mod_eq_of_lt hjl, show j + l.length - 1 = (j - 1) + l.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hidx
          omega
        · have hjeq : j = l.length - 1 := by omega
          subst hjeq
          rw [show l.length - 1 + 1 = l.length by omega, Nat.mod_self,
            show l.length - 1 + l.length - 1 = (l.length - 2) + l.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hidx
          omega
    have ha : 1 ≤ k l[j] l[nxt] := by
      have h1 : k l[j] l[nxt] = 1 := hadj ⟨j, hj⟩
      omega
    have hb : 1 ≤ k l[j] l[prv] := by
      rw [ks]
      have h1 := hadj ⟨prv, hprv⟩
      simp only [hprv_next] at h1
      omega
    exact eq_zero_of_sum_le_two_two (k l[j]) (kd l[j]) hne ha hb hy.1 hy.2

lemma decomp_aux {W : Type} [Fintype W] [DecidableEq W] (k : W → W → ℕ)
    (ks : ∀ x y, k x y = k y x) (kl : ∀ x, k x x = 0) (kd : ∀ x, ∑ y, k x y ≤ 2) :
    ∀ S : Finset W, (∀ x ∈ S, ∀ y, 0 < k x y → y ∈ S) →
      ∃ P : List (List W × Bool),
        (P.map (fun p => p.1.toFinset)).Pairwise Disjoint ∧
        (∀ p ∈ P, p.1.toFinset ⊆ S) ∧
        (∀ x ∈ S, ∃ p ∈ P, x ∈ p.1) ∧
        ∀ p ∈ P, p.1.Nodup ∧ p.1 ≠ [] ∧ ∀ x ∈ p.1, ∀ y, k x y = row p.1 p.2 x y := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hclosed
    by_cases hne : S.Nonempty
    · have step_with : ∀ (l : List W) (c : Bool),
          l.Nodup → l ≠ [] → (∀ x ∈ l, x ∈ S) →
          (∀ x ∈ l, ∀ y, k x y = row l c x y) →
          (∀ x ∈ l, ∀ y, 0 < k x y → y ∈ l) →
          ∃ P : List (List W × Bool),
            (P.map (fun p => p.1.toFinset)).Pairwise Disjoint ∧
            (∀ p ∈ P, p.1.toFinset ⊆ S) ∧
            (∀ x ∈ S, ∃ p ∈ P, x ∈ p.1) ∧
            ∀ p ∈ P, p.1.Nodup ∧ p.1 ≠ [] ∧ ∀ x ∈ p.1, ∀ y, k x y = row p.1 p.2 x y := by
        intro l c hnodup hlne hlS hrow hlclosed
        let S' := S \ l.toFinset
        have hss : S' ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset, ?_⟩
          intro heq
          obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hlne
          have haS : a ∈ S := hlS a ha
          rw [← heq] at haS
          exact (Finset.mem_sdiff.mp haS).2 (List.mem_toFinset.mpr ha)
        have hclosed' : ∀ x ∈ S', ∀ y, 0 < k x y → y ∈ S' := by
          intro x hx y hxy
          rw [Finset.mem_sdiff] at hx ⊢
          refine ⟨hclosed x hx.1 y hxy, fun hy => hx.2 ?_⟩
          exact List.mem_toFinset.mpr (hlclosed y (List.mem_toFinset.mp hy) x (by rw [ks]; exact hxy))
        obtain ⟨P, hdisj, hsub, hcov, hprop⟩ := ih S' hss hclosed'
        refine ⟨(l, c) :: P, ?_, ?_, ?_, ?_⟩
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨?_, hdisj⟩
          intro A hA
          rw [List.mem_map] at hA
          obtain ⟨p, hp, rfl⟩ := hA
          rw [Finset.disjoint_left]
          intro x hxl hxp
          exact (Finset.mem_sdiff.mp (hsub p hp hxp)).2 hxl
        · intro p hp
          rw [List.mem_cons] at hp
          rcases hp with rfl | hp
          · intro x hx; exact hlS x (List.mem_toFinset.mp hx)
          · exact Finset.Subset.trans (hsub p hp) Finset.sdiff_subset
        · intro x hx
          by_cases hxl : x ∈ l
          · exact ⟨(l, c), List.mem_cons_self .., hxl⟩
          · obtain ⟨p, hp, hxp⟩ := hcov x (Finset.mem_sdiff.mpr ⟨hx, by simpa using hxl⟩)
            exact ⟨p, List.mem_cons_of_mem _ hp, hxp⟩
        · intro p hp
          rw [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact ⟨hnodup, hlne, hrow⟩
          · exact hprop p hp
      -- Case 1: isolated vertex in S
      by_cases h0 : ∃ x ∈ S, ∑ y, k x y = 0
      · obtain ⟨x, hxS, hxd⟩ := h0
        apply step_with [x] false (List.nodup_singleton x) (List.cons_ne_nil _ _)
        · intro a ha; simp only [List.mem_singleton] at ha; rw [ha]; exact hxS
        · intro a ha y
          simp only [List.mem_singleton] at ha; rw [ha]
          have hk0 : k x y = 0 := by
            have := Finset.single_le_sum (f := k x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
            omega
          rw [hk0]; unfold row; simp
        · intro a ha y hxy
          simp only [List.mem_singleton] at ha; rw [ha] at hxy
          have := Finset.single_le_sum (f := k x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
          omega
      push Not at h0
      -- Case 2: doubled edge in S
      by_cases h2 : ∃ x ∈ S, ∃ y, k x y = 2
      · obtain ⟨x, hxS, y, hxy⟩ := h2
        have hne_xy : x ≠ y := by rintro rfl; rw [kl] at hxy; omega
        have hyS : y ∈ S := hclosed x hxS y (by omega)
        have hkx : ∀ z, z ≠ y → k x z = 0 := fun z hz =>
          eq_zero_of_sum_le_two_val_two (k x) (kd x) (by omega) hz
        have hky : ∀ z, z ≠ x → k y z = 0 := fun z hz =>
          eq_zero_of_sum_le_two_val_two (k y) (kd y) (by rw [ks]; omega) hz
        apply step_with [x, y] true (by simp [hne_xy]) (List.cons_ne_nil _ _)
        · intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> assumption
        · intro a ha z
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with hax | hay
          · rw [hax]
            by_cases hzy : z = y
            · subst hzy; rw [hxy]; unfold row
              rw [if_pos ⟨⟨0, by simp⟩, Or.inl rfl, rfl⟩]; simp
            · rw [hkx z hzy]; unfold row
              rw [if_neg]
              rintro ⟨i, -, heq⟩
              fin_cases i
              · simp only [List.length_cons, List.length_nil,
                  List.getElem_cons_zero, List.getElem_cons_succ, Sym2.eq, Sym2.rel_iff',
                  Prod.mk.injEq, Prod.swap_prod_mk] at heq
                rcases heq with ⟨-, h1⟩ | ⟨h1, -⟩
                · exact hzy h1
                · exact hne_xy h1
              · simp only [List.length_cons, List.length_nil,
                  List.getElem_cons_zero, List.getElem_cons_succ, Sym2.eq, Sym2.rel_iff',
                  Prod.mk.injEq, Prod.swap_prod_mk] at heq
                rcases heq with ⟨h1, -⟩ | ⟨-, h1⟩
                · exact hne_xy h1
                · exact hzy h1
          · rw [hay]
            by_cases hzx : z = x
            · subst hzx; rw [ks, hxy]; unfold row
              rw [if_pos ⟨⟨0, by simp⟩, Or.inl rfl, Sym2.eq_swap⟩]; simp
            · rw [hky z hzx]; unfold row
              rw [if_neg]
              rintro ⟨i, -, heq⟩
              fin_cases i
              · simp only [List.length_cons, List.length_nil,
                  List.getElem_cons_zero, List.getElem_cons_succ, Sym2.eq, Sym2.rel_iff',
                  Prod.mk.injEq, Prod.swap_prod_mk] at heq
                rcases heq with ⟨h1, -⟩ | ⟨-, h1⟩
                · exact hne_xy h1.symm
                · exact hzx h1
              · simp only [List.length_cons, List.length_nil,
                  List.getElem_cons_zero, List.getElem_cons_succ, Sym2.eq, Sym2.rel_iff',
                  Prod.mk.injEq, Prod.swap_prod_mk] at heq
                rcases heq with ⟨-, h1⟩ | ⟨h1, -⟩
                · exact hzx h1
                · exact hne_xy h1.symm
        · intro a ha z haz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
          rcases ha with rfl | rfl
          · by_contra hnot; push Not at hnot; have := hkx z hnot.2; omega
          · by_contra hnot; push Not at hnot; have := hky z hnot.1; omega
      push Not at h2
      have hle1 : ∀ x ∈ S, ∀ y, k x y ≤ 1 := by
        intro x hx y
        have hle := Finset.single_le_sum (f := k x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
        have hd := kd x
        have hne2 := h2 x hx y
        omega
      -- Case 3a: vertex of degree 1 in S
      by_cases h1 : ∃ x ∈ S, ∑ y, k x y = 1
      · obtain ⟨x0, hx0S, hx0d⟩ := h1
        have hp0 : IsPath k S [x0] := ⟨List.cons_ne_nil _ _, List.nodup_singleton x0,
          fun a ha => by simp at ha; subst ha; exact hx0S, fun i hi => by simp at hi⟩
        obtain ⟨l, hp, -, h0eq, hmax⟩ := exists_max_path k S hclosed S.card [x0] hp0 (Nat.sub_le ..)
        have hl0 : l[0]'(List.length_pos_of_ne_nil hp.1) = x0 := (h0eq (List.cons_ne_nil _ _) hp.1).symm
        have hlen2 : 2 ≤ l.length := by
          by_contra hlt
          have hl1 : l.length = 1 := by have := List.length_pos_of_ne_nil hp.1; omega
          obtain ⟨y, hy⟩ := exists_pos_of_sum_pos (k x0) (by omega)
          have hky1 : k x0 y = 1 := by have := hle1 x0 hx0S y; omega
          have hlast : l.getLast hp.1 = x0 := by
            rw [List.getLast_eq_getElem]
            have : l.length - 1 = 0 := by omega
            simp only [this, hl0]
          have hymem : y ∈ l := hmax hp.1 y (by rw [hlast]; exact hky1)
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hymem
          have hj0 : j = 0 := by omega
          subst hj0
          rw [hl0, kl] at hky1; omega
        have hd0 : ∑ y, k l[0] y = 1 := by rw [hl0]; exact hx0d
        have hdl : ∑ y, k l[l.length - 1] y = 1 := by
          have hlast_adj : k l[l.length - 1] l[l.length - 2] = 1 := by
            rw [ks]
            have := hp.2.2.2 (l.length - 2) (by omega)
            have hidx : l.length - 2 + 1 = l.length - 1 := by omega
            simp only [hidx] at this
            exact this
          have hoth : ∀ v, v ≠ l[l.length - 2] → k l[l.length - 1] v = 0 := by
            intro v hvne
            by_contra hpos
            have hkv1 : k l[l.length - 1] v = 1 := by
              have := hle1 l[l.length - 1] (hp.2.2.1 _ (List.getElem_mem _)) v
              omega
            have hvmem : v ∈ l := hmax hp.1 v (by rw [List.getLast_eq_getElem]; exact hkv1)
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvmem
            by_cases hjlast : j = l.length - 1
            · subst hjlast; rw [kl] at hkv1; omega
            · by_cases hjprev : j = l.length - 2
              · subst hjprev; exact hvne rfl
              · by_cases hj0 : j = 0
                · subst hj0
                  have hne1 : l[l.length - 1] ≠ l[1] := by
                    intro h; have := (List.Nodup.getElem_inj_iff hp.2.1).mp h; omega
                  have h01 : k l[0] l[1] = 1 := hp.2.2.2 0 (by omega)
                  have := eq_zero_of_sum_eq_one (k l[0]) hd0 (by omega) hne1
                  rw [ks] at hkv1; omega
                · have hne1 : l[l.length - 1] ≠ l[j - 1] := by
                    intro h; have := (List.Nodup.getElem_inj_iff hp.2.1).mp h; omega
                  have hne2 : l[l.length - 1] ≠ l[j + 1] := by
                    intro h; have := (List.Nodup.getElem_inj_iff hp.2.1).mp h; omega
                  have := internal_eq_zero k ks kd hp.2.1 hp.2.2.2 (by omega) (by omega) hne1 hne2
                  rw [ks] at hkv1; omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l[l.length - 2])]
          have hsum0 : ∑ v ∈ Finset.univ.erase l[l.length - 2], k l[l.length - 1] v = 0 :=
            Finset.sum_eq_zero (fun v hv => hoth v (Finset.mem_erase.mp hv).1)
          rw [hlast_adj, hsum0]
        have hrow := row_path_eq k ks kd hp.2.1 hlen2 hp.2.2.2 hd0 hdl
        apply step_with l false hp.2.1 hp.1 hp.2.2.1 hrow
        intro a ha y hay
        rw [hrow a ha y] at hay
        unfold row at hay
        by_cases hex : ∃ i : Fin l.length, (false = true ∨ i.val + 1 < l.length) ∧
            s(a, y) = s(l[i.val], l[(i.val + 1) % l.length]'(Nat.mod_lt _ (Fin.pos i)))
        · obtain ⟨⟨i, hi⟩, hi1, heq⟩ := hex
          simp only [Bool.false_eq_true, false_or] at hi1
          simp only [Nat.mod_eq_of_lt hi1, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
            Prod.swap_prod_mk] at heq
          rcases heq with ⟨-, hy⟩ | ⟨-, hy⟩ <;> rw [hy] <;> exact List.getElem_mem _
        · rw [if_neg hex] at hay; omega
      -- Case 3b: every vertex in S has degree 2
      push Not at h1
      have hdeg2 : ∀ x ∈ S, ∑ y, k x y = 2 := by
        intro x hx
        have h0' := h0 x hx
        have h1' := h1 x hx
        have hd' := kd x
        omega
      obtain ⟨x0, hx0S⟩ := hne
      have hp0 : IsPath k S [x0] := ⟨List.cons_ne_nil _ _, List.nodup_singleton x0,
        fun a ha => by simp at ha; subst ha; exact hx0S, fun i hi => by simp at hi⟩
      obtain ⟨l, hp, -, -, hmax⟩ := exists_max_path k S hclosed S.card [x0] hp0 (Nat.sub_le ..)
      have hlen2 : 2 ≤ l.length := by
        by_contra hlt
        have hl1 : l.length = 1 := by have := List.length_pos_of_ne_nil hp.1; omega
        have hlastS : l.getLast hp.1 ∈ S := hp.2.2.1 _ (List.getLast_mem hp.1)
        obtain ⟨y, hyne, hky⟩ := exists_ne_pos_of_sum_eq_two (k (l.getLast hp.1))
          (hdeg2 _ hlastS) (hle1 _ hlastS) (l.getLast hp.1)
        have hymem : y ∈ l := hmax hp.1 y hky
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hymem
        have : l[j] = l.getLast hp.1 := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        exact hyne this
      have hlen3 : 3 ≤ l.length := by
        by_contra hlt
        have hl2 : l.length = 2 := by omega
        have hlastS : l.getLast hp.1 ∈ S := hp.2.2.1 _ (List.getLast_mem hp.1)
        obtain ⟨y, hyne, hky⟩ := exists_ne_pos_of_sum_eq_two (k (l.getLast hp.1))
          (hdeg2 _ hlastS) (hle1 _ hlastS) l[0]
        have hymem : y ∈ l := hmax hp.1 y hky
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hymem
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl
        · exact hyne rfl
        · have hjeq : l[1] = l.getLast hp.1 := by rw [List.getLast_eq_getElem]; congr 1; omega
          rw [hjeq, kl] at hky; omega
      have hwrap : k l[l.length - 1] l[0] = 1 := by
        have hlastS : l.getLast hp.1 ∈ S := hp.2.2.1 _ (List.getLast_mem hp.1)
        obtain ⟨y, hyne, hky⟩ := exists_ne_pos_of_sum_eq_two (k (l.getLast hp.1))
          (hdeg2 _ hlastS) (hle1 _ hlastS) l[l.length - 2]
        have hymem : y ∈ l := hmax hp.1 y hky
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hymem
        rw [List.getLast_eq_getElem] at hky
        by_cases hj0 : j = 0
        · subst hj0; exact hky
        · exfalso
          by_cases hjlast : j = l.length - 1
          · subst hjlast; rw [kl] at hky; omega
          · by_cases hjprev : j = l.length - 2
            · subst hjprev; exact hyne rfl
            · have hne1 : l[l.length - 1] ≠ l[j - 1] := by
                intro h; have := (List.Nodup.getElem_inj_iff hp.2.1).mp h; omega
              have hne2 : l[l.length - 1] ≠ l[j + 1] := by
                intro h; have := (List.Nodup.getElem_inj_iff hp.2.1).mp h; omega
              have := internal_eq_zero k ks kd hp.2.1 hp.2.2.2 (by omega) (by omega) hne1 hne2
              rw [ks] at hky; omega
      have hadj_cyc : ∀ i : Fin l.length,
          k l[i.val] (l[(i.val + 1) % l.length]'(Nat.mod_lt _ (Fin.pos i))) = 1 := by
        rintro ⟨i, hi⟩
        by_cases hi1 : i + 1 < l.length
        · simp only [Nat.mod_eq_of_lt hi1]; exact hp.2.2.2 i hi1
        · have hieq : i = l.length - 1 := by omega
          subst hieq
          simp only [show l.length - 1 + 1 = l.length by omega, Nat.mod_self]
          exact hwrap
      have hrow := row_cycle_eq k ks kd hp.2.1 hlen3 hadj_cyc
      apply step_with l true hp.2.1 hp.1 hp.2.2.1 hrow
      intro a ha y hay
      rw [hrow a ha y] at hay
      unfold row at hay
      by_cases hex : ∃ i : Fin l.length, (true = true ∨ i.val + 1 < l.length) ∧
          s(a, y) = s(l[i.val], l[(i.val + 1) % l.length]'(Nat.mod_lt _ (Fin.pos i)))
      · obtain ⟨⟨i, hi⟩, -, heq⟩ := hex
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨-, hy⟩ | ⟨-, hy⟩ <;> rw [hy] <;> exact List.getElem_mem _
      · rw [if_neg hex] at hay; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨[], List.Pairwise.nil, by simp, by simp, by simp⟩

theorem H1_proved :
    ∀ (W : Type) [Fintype W] [DecidableEq W] (k : W → W → ℕ),
    (∀ x y, k x y = k y x) → (∀ x, k x x = 0) → (∀ x, ∑ y, k x y ≤ 2) →
    let row (l : List W) (c : Bool) (x y : W) :=
      if ∃ i : Fin l.length, (c = true ∨ i.val + 1 < l.length) ∧
        s(x,y) = s(l[i.val],l[(i.val+1)%l.length]'(Nat.mod_lt _ (Fin.pos i)))
      then (if c = true ∧ l.length = 2 then 2 else 1) else 0
    ∃ P : List (List W × Bool), (P.map (fun p => p.1.toFinset)).Pairwise Disjoint ∧
      (∀ x, ∃ p ∈ P, x ∈ p.1) ∧ ∀ p ∈ P, p.1.Nodup ∧ p.1 ≠ [] ∧
        ∀ x ∈ p.1, ∀ y, k x y = row p.1 p.2 x y := by
  intro W _ _ k ks kl kd
  obtain ⟨P, hdisj, -, hcov, hprop⟩ := decomp_aux k ks kl kd Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  exact ⟨P, hdisj, fun x => hcov x (Finset.mem_univ x), fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hprop p hp
    exact ⟨h1, h2, fun x hx y => by simpa [OMATC_H1.row] using h3 x hx y⟩⟩

end OMATC_H1

theorem OMA.solution : type_of% @TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five := by
  intro V _ _ G _ hΔ
  rcases (show G.maxDegree = 0 ∨ G.maxDegree = 1 ∨ G.maxDegree = 2 ∨ G.maxDegree = 3 ∨ 4 ≤ G.maxDegree by omega)
    with h | h | h | h | h
  · apply OMATC.tcn_le; rw [h]; exact OMATC.case_zero G h
  · apply OMATC.tcn_le; rw [h]; exact OMATC.case_one G (by omega)
  · apply OMATC.tcn_le; rw [h]; exact OMATC.case_two G (by omega)
  · exact OMA.TotalC3.h1_main G (Or.inr h)
  · exact OMATC.tcn_le G (OMATC.case_high G hΔ h)
