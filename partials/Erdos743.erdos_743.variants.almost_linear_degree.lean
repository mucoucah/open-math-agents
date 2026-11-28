/-
CREDIT:
Adapted from upstream/sibling, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos743.erdos_743.variants.almost_linear_degree.R2.lean, license contestant work (credit the author).
Ported with credit instead of proving from scratch (no-duplicates rule, 28 Nov 11:08 CT).
-/

import FormalConjectures.ErdosProblems.«743»

/-!
The two perfect-packing inputs here correspond to the leaf case in Theorem 5 and
the bare-path case in Theorem 10 of Allen, Böttcher, Clemens, Hladký, Piguet and
Taraz, arXiv:2106.11720v3, specialized to the complete host and the prescribed
tree orders. In the second case the proof supplies a disjoint family of trees
carrying independent vertices of odd degree, as required by Definition 9.

The degree accounting and the twelve-vertex path extraction below are the
existing proofs from this project's bounded-degree reduction R2, whose source
blob is fec1a8dcc60f53909934949d3ad1f8de7dd19c15. Both work for arbitrary trees.
-/

namespace OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2

open Filter Finset SimpleGraph Erdos743
open scoped Classical

/-- Perfect packing when many nonspanning trees each have many leaves. -/
def H1 : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ (T : (k : ℕ) → SimpleGraph (Fin k))
    (J : Finset ℕ), (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
      ((T k).maxDegree:ℝ) ≤ c*n/Real.log n) →
    J ⊆ Icc ((n+3)/4) (n/2) →
    n^2 ≤ 4000000 * (∑ k ∈ J, (univ.filter (fun x : Fin k => (T k).degree x=1)).card) →
    IsPacking n (Set.Icc 2 n) T

/-- Perfect packing with vertex-disjoint bare paths and a separate parity family. -/
def H2 : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ (T : (k : ℕ) → SimpleGraph (Fin k))
    (J K : Finset ℕ), (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
      ((T k).maxDegree:ℝ) ≤ c*n/Real.log n) →
    J ⊆ Icc ((n+3)/4) (n/2) → J.card=n/1000 →
    (∀ k ∈ J, ∃ f : Fin (n/1000) × Fin 12 → Fin k, Function.Injective f ∧
      (∀ i (j : Fin 11), (T k).Adj (f (i,j.castSucc)) (f (i,j.succ))) ∧
      (∀ i j, (T k).degree (f (i,j))=2)) →
    K ⊆ Icc 3 (3*n/4) → Disjoint J K → 4*n ≤ 3*(2*K.card) → 2 ≤ c*n/Real.log n →
    (∀ k ∈ K, ∃ x y : Fin k, x ≠ y ∧ (T k).degree x=1 ∧
      (T k).degree y=1 ∧ ¬ (T k).Adj x y) → IsPacking n (Set.Icc 2 n) T

section StructuralLemmas

private lemma tree_degree_accounting {k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin k))
    (hT : G.IsTree) :
    let L := (Finset.univ.filter (fun v : Fin k => G.degree v = 1)).card
    let B := Finset.univ.filter (fun v : Fin k => G.degree v ≠ 2)
    B.card ≤ 2 * L ∧ ∑ v ∈ B, G.degree v ≤ 4 * L := by
  intro L B
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  have hmin : G.minDegree = 1 := hT.minDegree_eq_one_of_nontrivial
  have hdeg_pos : ∀ v : Fin k, 1 ≤ G.degree v := fun v => by
    rw [← hmin]
    exact G.minDegree_le_degree v
  have hedge : G.edgeFinset.card + 1 = k := by
    simpa only [Fintype.card_fin] using hT.card_edgeFinset
  have hsum_all : ∑ v : Fin k, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hsum_tot : ∑ v : Fin k, G.degree v + 2 = 2 * k := by omega
  let D2 := Finset.univ.filter (fun v : Fin k => G.degree v = 2)
  have hdisj_BD2 : Disjoint B D2 := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h2
    exact h1 h2
  have hunion_BD2 : B ∪ D2 = Finset.univ := by
    ext v
    simp only [B, D2, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact em' _
  have hcard_BD2 : B.card + D2.card = k := by
    rw [← Finset.card_union_of_disjoint hdisj_BD2, hunion_BD2, Finset.card_univ, Fintype.card_fin]
  have hsum_D2 : ∑ v ∈ D2, G.degree v = 2 * D2.card := by
    calc
      ∑ v ∈ D2, G.degree v = ∑ _v ∈ D2, 2 :=
        Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
      _ = 2 * D2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_split : ∑ v ∈ B, G.degree v + ∑ v ∈ D2, G.degree v = ∑ v : Fin k, G.degree v := by
    rw [← Finset.sum_union hdisj_BD2, hunion_BD2]
  have hsum_B_eq : ∑ v ∈ B, G.degree v + 2 = 2 * B.card := by omega
  let B1 := Finset.univ.filter (fun v : Fin k => G.degree v = 1)
  let B3 := Finset.univ.filter (fun v : Fin k => 3 ≤ G.degree v)
  have hdisj_13 : Disjoint B1 B3 := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h3
    omega
  have hunion_13 : B1 ∪ B3 = B := by
    ext v
    simp only [B, B1, B3, mem_union, mem_filter, mem_univ, true_and]
    have := hdeg_pos v
    omega
  have hcard_B : B.card = L + B3.card := by
    rw [← hunion_13, Finset.card_union_of_disjoint hdisj_13]
  have hsum_B1 : ∑ v ∈ B1, G.degree v = L := by
    calc
      ∑ v ∈ B1, G.degree v = ∑ _v ∈ B1, 1 :=
        Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
      _ = L := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_B3 : 3 * B3.card ≤ ∑ v ∈ B3, G.degree v := by
    calc
      3 * B3.card = ∑ _v ∈ B3, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ B3, G.degree v :=
        Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
  have hsum_B_split : ∑ v ∈ B, G.degree v = L + ∑ v ∈ B3, G.degree v := by
    rw [← hunion_13, Finset.sum_union hdisj_13, hsum_B1]
  have hB3_le : B3.card + 2 ≤ L := by omega
  constructor <;> omega

/-- Part 2: Bare-path extraction for a tree on `Fin k` (`k ≥ 2`).
If `12 * r + 24 * L ≤ k`, then `G` contains `r` vertex-disjoint paths of `12` vertices
all having degree `2` in `G`. -/
private lemma tree_extract_bare_paths {k r : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin k))
    (hT : G.IsTree)
    (hbound : 12 * r + 24 * (Finset.univ.filter (fun v : Fin k => G.degree v = 1)).card ≤ k) :
    ∃ f : Fin r × Fin 12 → Fin k,
      Function.Injective f ∧
      (∀ i (j : Fin 11), G.Adj (f (i, j.castSucc)) (f (i, j.succ))) ∧
      (∀ i j, G.degree (f (i, j)) = 2) := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨root, hroot_deg⟩ := hT.exists_vert_degree_one_of_nontrivial
  let B := Finset.univ.filter (fun v : Fin k => G.degree v ≠ 2)
  let D2 := Finset.univ.filter (fun v : Fin k => G.degree v = 2)
  have hB_le : B.card ≤ 2 * (Finset.univ.filter (fun v : Fin k => G.degree v = 1)).card :=
    (tree_degree_accounting hk G hT).1
  choose p hp hp_uniq using (fun v : Fin k => hT.existsUnique_path v root)
  let par : Fin k → Fin k := fun v => (p v).snd
  have hp_root : p root = Walk.nil := (hp_uniq root Walk.nil Walk.IsPath.nil).symm
  have hpar_adj : ∀ v : Fin k, v ≠ root → G.Adj v (par v) := fun v hv =>
    (p v).adj_snd (Walk.not_nil_of_ne hv)
  have hp_cons : ∀ (v : Fin k) (hv : v ≠ root),
      p v = Walk.cons (hpar_adj v hv) (p (par v)) := by
    intro v hv
    have hnil : ¬ (p v).Nil := Walk.not_nil_of_ne hv
    have htail_eq : Walk.cons ((p v).adj_snd hnil) (p v).tail = p v :=
      (p v).cons_tail_eq hnil
    have htail_path : (p v).tail.IsPath := by
      have h1 : (Walk.cons ((p v).adj_snd hnil) (p v).tail).IsPath := by
        rw [htail_eq]
        exact hp v
      exact (Walk.cons_isPath_iff _ _).mp h1 |>.1
    have htail_p : (p v).tail = p (par v) := hp_uniq (par v) (p v).tail htail_path
    rw [← htail_eq, htail_p]
  have hpar_len : ∀ v : Fin k, v ≠ root → (p v).length = (p (par v)).length + 1 := by
    intro v hv
    conv_lhs => rw [hp_cons v hv]
    simp only [Walk.length_cons]
  have hadj_other : ∀ {v u : Fin k}, G.Adj v u → u ≠ par v →
      u ≠ root ∧ par u = v ∧ (p u).length = (p v).length + 1 := by
    intro v u hadj hne
    have hu_not : u ∉ (p v).support := by
      intro hmem
      exact hne (hT.isAcyclic.eq_snd_of_adj_start (hp v) hadj hmem)
    have hq_path : (Walk.cons hadj.symm (p v)).IsPath :=
      (Walk.cons_isPath_iff hadj.symm (p v)).mpr ⟨hp v, hu_not⟩
    have hpu : p u = Walk.cons hadj.symm (p v) :=
      (hp_uniq u (Walk.cons hadj.symm (p v)) hq_path).symm
    have hu_ne : u ≠ root := by
      intro hEq
      have hlen : (p u).length = 0 := by rw [hEq, hp_root]; rfl
      rw [hpu] at hlen
      simp only [Walk.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hlen
    refine ⟨hu_ne, ?_, ?_⟩
    · simp only [par, hpu, Walk.snd_cons]
    · simp only [hpu, Walk.length_cons]
  -- Define child function on D2 (the unique neighbor of v other than par v)
  have hex_ch : ∀ v : Fin k, v ∈ D2 → ∃ u : Fin k, G.Adj v u ∧ u ≠ par v := by
    intro v hv
    have hv_deg : G.degree v = 2 := (Finset.mem_filter.mp hv).2
    have hv_ne : v ≠ root := by
      intro h; rw [h] at hv_deg; omega
    have hpar_mem : par v ∈ G.neighborFinset v := by
      rw [SimpleGraph.mem_neighborFinset]
      exact hpar_adj v hv_ne
    have hcard_erase : ((G.neighborFinset v).erase (par v)).card = 1 := by
      rw [Finset.card_erase_of_mem hpar_mem, SimpleGraph.card_neighborFinset_eq_degree, hv_deg]
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset v).erase (par v)).card)
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hu
    exact ⟨u, hu.2, hu.1⟩
  let ch : Fin k → Fin k := fun v =>
    if hv : v ∈ D2 then Classical.choose (hex_ch v hv) else root
  have hch_spec : ∀ {v : Fin k}, v ∈ D2 → G.Adj v (ch v) ∧ ch v ≠ par v := by
    intro v hv
    simp only [ch, dif_pos hv]
    exact Classical.choose_spec (hex_ch v hv)
  have hch_par : ∀ {v : Fin k}, v ∈ D2 → ch v ≠ root ∧ par (ch v) = v := by
    intro v hv
    have hs := hch_spec hv
    have ho := hadj_other hs.1 hs.2
    exact ⟨ho.1, ho.2.1⟩
  have hch_inj : ∀ {v₁ v₂ : Fin k}, v₁ ∈ D2 → v₂ ∈ D2 → ch v₁ = ch v₂ → v₁ = v₂ := by
    intro v₁ v₂ hv₁ hv₂ heq
    have h1 := (hch_par hv₁).2
    have h2 := (hch_par hv₂).2
    rw [← h1, heq, h2]
  have hpar_inj_D2 : ∀ {w₁ w₂ : Fin k}, w₁ ≠ root → w₂ ≠ root →
      par w₁ = par w₂ → par w₁ ∈ D2 → w₁ = w₂ := by
    intro w₁ w₂ hw₁ hw₂ heq hyD2
    let y := par w₁
    have hy_deg : G.degree y = 2 := (Finset.mem_filter.mp hyD2).2
    have hy_ne : y ≠ root := by
      intro h
      rw [h] at hy_deg
      omega
    have hadj1 : G.Adj y w₁ := (hpar_adj w₁ hw₁).symm
    have hadj2 : G.Adj y w₂ := by
      have h2 := (hpar_adj w₂ hw₂).symm
      rwa [← heq] at h2
    have hne1 : w₁ ≠ par y := by
      intro h
      have hl1 : (p w₁).length = (p y).length + 1 := hpar_len w₁ hw₁
      have hl2 : (p y).length = (p (par y)).length + 1 := hpar_len y hy_ne
      rw [h] at hl1
      omega
    have hne2 : w₂ ≠ par y := by
      intro h
      have hl1 : (p w₂).length = (p y).length + 1 := by
        have h2 := hpar_len w₂ hw₂
        rwa [← heq] at h2
      have hl2 : (p y).length = (p (par y)).length + 1 := hpar_len y hy_ne
      rw [h] at hl1
      omega
    have hmem1 : w₁ ∈ (G.neighborFinset y).erase (par y) := by
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      exact ⟨hne1, hadj1⟩
    have hmem2 : w₂ ∈ (G.neighborFinset y).erase (par y) := by
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      exact ⟨hne2, hadj2⟩
    have hpar_mem : par y ∈ G.neighborFinset y := by
      rw [SimpleGraph.mem_neighborFinset]
      exact hpar_adj y hy_ne
    have hcard_one : ((G.neighborFinset y).erase (par y)).card = 1 := by
      rw [Finset.card_erase_of_mem hpar_mem, SimpleGraph.card_neighborFinset_eq_degree, hy_deg]
    exact Finset.card_le_one.mp (le_of_eq hcard_one) w₁ hmem1 w₂ hmem2
  -- Define upward D2-chain length `d v` using `List.takeWhile` on `(p v).support.tail`
  let d : Fin k → ℕ := fun v =>
    ((p v).support.tail.takeWhile (fun x => decide (G.degree x = 2))).length
  have hsupp_cons : ∀ {a b : Fin k} (w : G.Walk a b), w.support = a :: w.support.tail := by
    intro a b w
    cases w <;> rfl
  have hd_step : ∀ {v : Fin k}, v ∈ D2 →
      (par v ∈ D2 → d v = d (par v) + 1) ∧ (par v ∉ D2 → d v = 0) := by
    intro v hv
    have hv_ne : v ≠ root := by
      intro h
      have hdeg := (Finset.mem_filter.mp hv).2
      rw [h] at hdeg
      omega
    have hsupp : (p v).support.tail = (p (par v)).support := by
      conv_lhs => rw [hp_cons v hv_ne]
      simp only [Walk.support_cons, List.tail_cons]
    constructor
    · intro hparD2
      have hdeg : G.degree (par v) = 2 := (Finset.mem_filter.mp hparD2).2
      change ((p v).support.tail.takeWhile (fun x => decide (G.degree x = 2))).length =
        ((p (par v)).support.tail.takeWhile (fun x => decide (G.degree x = 2))).length + 1
      rw [hsupp, hsupp_cons (p (par v)), List.takeWhile_cons]
      simp only [hdeg, decide_true, ↓reduceIte, List.length_cons, List.tail_cons]
    · intro hparND2
      have hdeg : G.degree (par v) ≠ 2 := fun h =>
        hparND2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      change ((p v).support.tail.takeWhile (fun x => decide (G.degree x = 2))).length = 0
      rw [hsupp, hsupp_cons (p (par v)), List.takeWhile_cons]
      simp only [hdeg, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil]
  -- Define Bot := {v ∈ D2 | ch v ∈ B}
  let Bot := D2.filter (fun v => ch v ∈ B)
  have hBot_le : Bot.card ≤ B.card := by
    have hmaps : ∀ v ∈ Bot, ch v ∈ B := fun v hv => (Finset.mem_filter.mp hv).2
    have hinj : Set.InjOn ch (Bot : Set (Fin k)) := by
      intro v₁ hv₁ v₂ hv₂ heq
      rw [Finset.mem_coe] at hv₁ hv₂
      exact hch_inj (Finset.mem_filter.mp hv₁).1 (Finset.mem_filter.mp hv₂).1 heq
    exact Finset.card_le_card_of_injOn ch hmaps hinj
  -- Residue classes C t := {v ∈ D2 | d v % 12 = t}
  let C : ℕ → Finset (Fin k) := fun t => D2.filter (fun v => d v % 12 = t)
  have hC_step : ∀ t < 11, (C t).card ≤ (C (t + 1)).card + (C t ∩ Bot).card := by
    intro t ht
    have hsplit : (C t).card = (C t \ Bot).card + (C t ∩ Bot).card := by
      rw [add_comm, Finset.card_inter_add_card_sdiff]
    rw [hsplit]
    have hle : (C t \ Bot).card ≤ (C (t + 1)).card := by
      refine Finset.card_le_card_of_injOn ch ?_ ?_
      · intro v hv
        rw [Finset.mem_coe, Finset.mem_sdiff] at hv
        rw [Finset.mem_coe]
        have hvD2 : v ∈ D2 := (Finset.mem_filter.mp hv.1).1
        have hmod : d v % 12 = t := (Finset.mem_filter.mp hv.1).2
        have hch_notB : ch v ∉ B := by
          intro hB
          exact hv.2 (Finset.mem_filter.mpr ⟨hvD2, hB⟩)
        have hchD2 : ch v ∈ D2 := by
          simp only [B, mem_filter, mem_univ, true_and, not_not] at hch_notB
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch_notB⟩
        have hpar_ch : par (ch v) = v := (hch_par hvD2).2
        have hd_ch : d (ch v) = d v + 1 := by
          have := (hd_step hchD2).1
          rw [hpar_ch] at this
          exact this hvD2
        refine Finset.mem_filter.mpr ⟨hchD2, ?_⟩
        rw [hd_ch]
        omega
      · intro v₁ hv₁ v₂ hv₂ heq
        rw [Finset.mem_coe, Finset.mem_sdiff] at hv₁ hv₂
        exact hch_inj (Finset.mem_filter.mp hv₁.1).1 (Finset.mem_filter.mp hv₂.1).1 heq
    omega
  have hC_chain : ∀ t ≤ 11, (C t).card ≤ (C 11).card + ∑ s ∈ Finset.Ico t 11, (C s ∩ Bot).card := by
    intro t ht
    have haux : ∀ m, m ≤ 11 →
        (C (11 - m)).card ≤ (C 11).card + ∑ s ∈ Finset.Ico (11 - m) 11, (C s ∩ Bot).card := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, add_zero, le_refl]
      | succ m ih =>
        intro hm
        have hm1 : 11 - (m + 1) < 11 := by omega
        have hm2 : 11 - (m + 1) + 1 = 11 - m := by omega
        have hstep := hC_step (11 - (m + 1)) hm1
        rw [hm2] at hstep
        have hih := ih (by omega)
        have hico : Finset.Ico (11 - (m + 1)) 11 =
            insert (11 - (m + 1)) (Finset.Ico (11 - m) 11) := by
          ext x
          simp only [mem_Ico, mem_insert]
          omega
        have hsum_ico :
            ∑ s ∈ Finset.Ico (11 - (m + 1)) 11, (C s ∩ Bot).card =
            (C (11 - (m + 1)) ∩ Bot).card + ∑ s ∈ Finset.Ico (11 - m) 11, (C s ∩ Bot).card := by
          rw [hico, Finset.sum_insert (by simp only [mem_Ico]; omega)]
        omega
    have := haux (11 - t) (by omega)
    have hsub : 11 - (11 - t) = t := by omega
    rwa [hsub] at this
  have hsum_Bot : ∑ s ∈ Finset.range 12, (C s ∩ Bot).card = Bot.card := by
    have hdisj : Set.PairwiseDisjoint (Finset.range 12 : Set ℕ) (fun s => C s ∩ Bot) := by
      intro s₁ _ s₂ _ hne
      show Disjoint (C s₁ ∩ Bot) (C s₂ ∩ Bot)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rw [Finset.mem_inter] at hv₁ hv₂
      have h1 := (Finset.mem_filter.mp hv₁.1).2
      have h2 := (Finset.mem_filter.mp hv₂.1).2
      omega
    rw [← Finset.card_biUnion hdisj]
    apply congrArg Finset.card
    ext v
    simp only [mem_biUnion, mem_range, mem_inter, C, mem_filter]
    constructor
    · rintro ⟨_, _, _, hv⟩; exact hv
    · intro hv
      exact ⟨d v % 12, Nat.mod_lt _ (by omega), ⟨(Finset.mem_filter.mp hv).1, rfl⟩, hv⟩
  have hC_le_11 : ∀ t ∈ Finset.range 11, (C t).card ≤ (C 11).card + Bot.card := by
    intro t ht
    rw [Finset.mem_range] at ht
    have h1 := hC_chain t (by omega)
    have hsub : Finset.Ico t 11 ⊆ Finset.range 12 := by
      intro s hs
      rw [Finset.mem_Ico] at hs
      rw [Finset.mem_range]
      omega
    have h2 : ∑ s ∈ Finset.Ico t 11, (C s ∩ Bot).card ≤ ∑ s ∈ Finset.range 12, (C s ∩ Bot).card :=
      Finset.sum_le_sum_of_subset hsub
    omega
  have hD2_sum : D2.card = ∑ t ∈ Finset.range 12, (C t).card := by
    have hdisj : Set.PairwiseDisjoint (Finset.range 12 : Set ℕ) C := by
      intro s₁ _ s₂ _ hne
      show Disjoint (C s₁) (C s₂)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have h1 := (Finset.mem_filter.mp hv₁).2
      have h2 := (Finset.mem_filter.mp hv₂).2
      omega
    rw [← Finset.card_biUnion hdisj]
    apply congrArg Finset.card
    ext v
    simp only [mem_biUnion, mem_range, C, mem_filter]
    constructor
    · intro hv; exact ⟨d v % 12, Nat.mod_lt _ (by omega), hv, rfl⟩
    · rintro ⟨_, _, hv, _⟩; exact hv
  have hD2_bound : D2.card ≤ 12 * (C 11).card + 11 * Bot.card := by
    rw [hD2_sum, Finset.sum_range_succ]
    have hsum11 : ∑ t ∈ Finset.range 11, (C t).card ≤ ∑ _t ∈ Finset.range 11, ((C 11).card + Bot.card) :=
      Finset.sum_le_sum hC_le_11
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum11
    omega
  have hcard_BD2 : B.card + D2.card = k := by
    have hdisj : Disjoint B D2 := by
      rw [Finset.disjoint_filter]
      intro v _ h1 h2; exact h1 h2
    have hunion : B ∪ D2 = Finset.univ := by
      ext v
      simp only [B, D2, mem_union, mem_filter, mem_univ, true_and, iff_true]
      exact em' _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hr_le : r ≤ (C 11).card := by omega
  -- Construct the r disjoint 12-bare-paths by walking UP from elements of C 11 via `par`
  have hiter_props : ∀ (v : Fin k), v ∈ D2 → ∀ j ≤ d v,
      par^[j] v ∈ D2 ∧ d (par^[j] v) = d v - j := by
    intro v hv j
    induction j with
    | zero =>
      intro _
      simp only [Function.iterate_zero, id_eq, Nat.sub_zero, hv, and_self]
    | succ j ih =>
      intro hj
      obtain ⟨hxD2, hdx⟩ := ih (by omega)
      have hparD2 : par (par^[j] v) ∈ D2 := by
        by_contra hnot
        have h0 := (hd_step hxD2).2 hnot
        omega
      have hdp := (hd_step hxD2).1 hparD2
      rw [Function.iterate_succ_apply']
      exact ⟨hparD2, by omega⟩
  have hiter_inj : ∀ (m : ℕ) (x₁ x₂ : Fin k), x₁ ∈ D2 → x₂ ∈ D2 →
      m ≤ d x₁ → m ≤ d x₂ → par^[m] x₁ = par^[m] x₂ → x₁ = x₂ := by
    intro m
    induction m with
    | zero =>
      intro x₁ x₂ _ _ _ _ h
      simpa only [Function.iterate_zero, id_eq] using h
    | succ m ih =>
      intro x₁ x₂ hx₁ hx₂ hm₁ hm₂ h
      have hpx₁_D2 : par x₁ ∈ D2 := by
        by_contra hnot
        have h0 := (hd_step hx₁).2 hnot
        omega
      have hpx₂_D2 : par x₂ ∈ D2 := by
        by_contra hnot
        have h0 := (hd_step hx₂).2 hnot
        omega
      have hdx₁ := (hd_step hx₁).1 hpx₁_D2
      have hdx₂ := (hd_step hx₂).1 hpx₂_D2
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
      have hpar_eq : par x₁ = par x₂ := ih (par x₁) (par x₂) hpx₁_D2 hpx₂_D2 (by omega) (by omega) h
      have hx₁_ne : x₁ ≠ root := by
        intro heq; have hdeg := (Finset.mem_filter.mp hx₁).2; rw [heq] at hdeg; omega
      have hx₂_ne : x₂ ≠ root := by
        intro heq; have hdeg := (Finset.mem_filter.mp hx₂).2; rw [heq] at hdeg; omega
      exact hpar_inj_D2 hx₁_ne hx₂_ne hpar_eq hpx₁_D2
  -- Pick an injection e : Fin r → Fin k with image in C 11
  let e_equiv := (C 11).equivFin.symm
  let e : Fin r → Fin k := fun i => (e_equiv ⟨i.val, lt_of_lt_of_le i.isLt hr_le⟩).val
  have he_mem : ∀ i : Fin r, e i ∈ C 11 := fun i =>
    (e_equiv ⟨i.val, lt_of_lt_of_le i.isLt hr_le⟩).property
  have he_inj : Function.Injective e := by
    intro i₁ i₂ h
    have hsub : e_equiv ⟨i₁.val, lt_of_lt_of_le i₁.isLt hr_le⟩ =
        e_equiv ⟨i₂.val, lt_of_lt_of_le i₂.isLt hr_le⟩ := Subtype.ext h
    have hfin := e_equiv.injective hsub
    exact Fin.ext (congrArg (fun x : Fin (C 11).card => x.val) hfin)
  refine ⟨fun p => par^[p.2.val] (e p.1), ?_, ?_, ?_⟩
  · -- Injectivity
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    dsimp only at h
    have h1D2 : e i₁ ∈ D2 := (Finset.mem_filter.mp (he_mem i₁)).1
    have h2D2 : e i₂ ∈ D2 := (Finset.mem_filter.mp (he_mem i₂)).1
    have h1mod : d (e i₁) % 12 = 11 := (Finset.mem_filter.mp (he_mem i₁)).2
    have h2mod : d (e i₂) % 12 = 11 := (Finset.mem_filter.mp (he_mem i₂)).2
    have h1ge : 11 ≤ d (e i₁) := by omega
    have h2ge : 11 ≤ d (e i₂) := by omega
    have hd1 := (hiter_props (e i₁) h1D2 j₁.val (by omega)).2
    have hd2 := (hiter_props (e i₂) h2D2 j₂.val (by omega)).2
    have hdeq : d (e i₁) - j₁.val = d (e i₂) - j₂.val := by
      rw [← hd1, h, hd2]
    have hj_eq : j₁ = j₂ := by
      apply Fin.ext
      have hj1 : j₁.val < 12 := j₁.isLt
      have hj2 : j₂.val < 12 := j₂.isLt
      omega
    subst hj_eq
    have hi_eq : e i₁ = e i₂ :=
      hiter_inj j₁.val (e i₁) (e i₂) h1D2 h2D2 (by omega) (by omega) h
    exact Prod.ext (he_inj hi_eq) rfl
  · -- Adjacency
    intro i j
    have hiD2 : e i ∈ D2 := (Finset.mem_filter.mp (he_mem i)).1
    have himod : d (e i) % 12 = 11 := (Finset.mem_filter.mp (he_mem i)).2
    have hjD2 : par^[j.val] (e i) ∈ D2 :=
      (hiter_props (e i) hiD2 j.val (by omega)).1
    have hj_ne : par^[j.val] (e i) ≠ root := by
      intro heq
      have hdeg := (Finset.mem_filter.mp hjD2).2
      rw [heq] at hdeg
      omega
    change G.Adj (par^[j.val] (e i)) (par^[j.val + 1] (e i))
    rw [Function.iterate_succ_apply']
    exact hpar_adj (par^[j.val] (e i)) hj_ne
  · -- Degree 2
    intro i j
    have hiD2 : e i ∈ D2 := (Finset.mem_filter.mp (he_mem i)).1
    have himod : d (e i) % 12 = 11 := (Finset.mem_filter.mp (he_mem i)).2
    have hjD2 : par^[j.val] (e i) ∈ D2 :=
      (hiter_props (e i) hiD2 j.val (by omega)).1
    exact (Finset.mem_filter.mp hjD2).2

theorem independent_leaf_pair {k : ℕ} (G : SimpleGraph (Fin k)) (hT : G.IsTree) (hk : 3 ≤ k) :
    ∃ x y : Fin k, x ≠ y ∧ G.degree x = 1 ∧ G.degree y = 1 ∧ ¬ G.Adj x y := by
  let : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨x,y,hxy,hx,hy⟩ := hT.exists_ne_and_degree_eq_one
  refine ⟨x,y,hxy,hx,hy,?_⟩
  intro adjacent
  obtain ⟨_,_,ux⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
  obtain ⟨_,_,uy⟩ := degree_eq_one_iff_existsUnique_adj.mp hy
  have closed {a b : Fin k} (hab : G.Adj a b) (ha : a=x ∨ a=y) : b=x ∨ b=y := by
    rcases ha with rfl | rfl
    · exact Or.inr ((ux _ hab).trans (ux _ adjacent).symm)
    · exact Or.inl ((uy _ hab).trans (uy _ adjacent.symm).symm)
  have stays {a b : Fin k} (w : G.Walk a b) : a=x ∨ a=y → b=x ∨ b=y := by
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun ha => ih (closed h ha)
  have cover : (univ : Finset (Fin k)) ⊆ {x,y} := by
    intro b _
    obtain ⟨w⟩ := hT.connected.preconnected x b
    simpa using stays w (Or.inl rfl)
  have hc := card_le_card cover
  simp [hxy] at hc
  omega

theorem odd_reservoir {n : ℕ} (hn : 1000 ≤ n) (J : Finset ℕ) (hJ : J.card ≤ n/16)
    (T : (k : ℕ) → SimpleGraph (Fin k)) (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree) :
    ∃ K : Finset ℕ, K ⊆ Icc 3 (3*n/4) ∧ Disjoint J K ∧
      4*n ≤ 3*(2*K.card) ∧ ∀ k ∈ K, ∃ x y : Fin k,
        x ≠ y ∧ (T k).degree x=1 ∧ (T k).degree y=1 ∧ ¬ (T k).Adj x y := by
  let S := Icc 3 (3*n/4)
  let K := S \ J
  have cover : S ⊆ K ∪ J := by
    intro k hk
    by_cases hj : k ∈ J
    · exact mem_union_right _ hj
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hk,hj⟩)
  have count := (card_le_card cover).trans (card_union_le K J)
  have size : S.card=3*n/4+1-3 := Nat.card_Icc _ _
  have sub : K ⊆ S := sdiff_subset
  refine ⟨K,sub,?_,by omega,?_⟩
  · rw [Finset.disjoint_left]
    intro k hj hk
    exact (mem_sdiff.mp hk).2 hj
  · intro k hk
    obtain ⟨lo,hi⟩ := mem_Icc.mp (sub hk)
    exact independent_leaf_pair (T k) (hT k ⟨by omega,by omega⟩) lo

theorem leaf_mass {n : ℕ} (hn : 1000 ≤ n) (J : Finset ℕ) (leafCount : ℕ → ℕ)
    (hJ : J.card = n/1000) (hl : ∀ k ∈ J, n/1000 ≤ leafCount k) :
    n^2 ≤ 4000000 * (∑ k ∈ J, leafCount k) := by
  have lower : (n/1000)^2 ≤ ∑ k ∈ J, leafCount k := by
    calc
      (n/1000)^2 = ∑ _k ∈ J, n/1000 := by simp [hJ,pow_two]
      _ ≤ _ := sum_le_sum hl
  have bound : n ≤ 2000*(n/1000) := by omega
  calc
    n^2 ≤ (2000*(n/1000))^2 := Nat.pow_le_pow_left bound 2
    _ = 4000000*(n/1000)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ lower

theorem two_le_tree_maxDegree {k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin k)) (hG : G.IsTree) :
    2 ≤ G.maxDegree := by
  by_contra! bad
  have hsum : ∑ v : Fin k, G.degree v ≤ k := by
    calc
      _ ≤ ∑ _v : Fin k, 1 := sum_le_sum (fun v _ => (G.degree_le_maxDegree v).trans (by omega))
      _ = k := by simp
  have ee := hG.card_edgeFinset
  simp only [Fintype.card_fin] at ee
  have tt := G.sum_degrees_eq_twice_card_edges
  omega

end StructuralLemmas

theorem main : H1 → H2 → type_of% @Erdos743.erdos_743.variants.almost_linear_degree := by
  rintro ⟨c₁, hc₁, hleaf⟩ ⟨c₂, hc₂, hbare⟩
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂,?_⟩
  filter_upwards [hleaf,hbare,eventually_ge_atTop 1000] with n h₁ h₂ hn
  intro T hT
  have logpos : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
  have weaken (d : ℝ) (hd : min c₁ c₂ ≤ d) (k : ℕ) (hk : k ∈ Set.Icc 2 n) :
      (T k).IsTree ∧ ((T k).maxDegree:ℝ) ≤ d*n/Real.log n :=
    ⟨(hT k hk).1, (hT k hk).2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n)) logpos)⟩
  let M := Icc ((n+3)/4) (n/2)
  let leaves (k : ℕ) := (univ.filter (fun x : Fin k => (T k).degree x=1)).card
  let L := M.filter (fun k => n/1000 ≤ leaves k)
  have ls : L ⊆ M := filter_subset _ _
  have big : 2*(n/1000) ≤ M.card := by dsimp [M]; rw [Nat.card_Icc]; omega
  by_cases many : n/1000 ≤ L.card
  · obtain ⟨J,hJ,card⟩ := exists_subset_card_eq many
    exact h₁ T J (weaken c₁ (min_le_left _ _)) (hJ.trans ls)
      (leaf_mass hn J leaves card (fun k hk => (mem_filter.mp (hJ hk)).2))
  · have enough : n/1000 ≤ (M \ L).card := by
      rw [card_sdiff_of_subset ls]
      omega
    obtain ⟨J,hJ,card⟩ := exists_subset_card_eq enough
    have jm : J ⊆ M := hJ.trans sdiff_subset
    obtain ⟨K,ks,dis,cap,oddpair⟩ := odd_reservoir hn J (by rw [card]; omega) T
      (fun k hk => (hT k hk).1)
    have tree3 := weaken c₂ (min_le_right _ _) 3 ⟨by omega,by omega⟩
    have limit : (2:ℝ) ≤ c₂*n/Real.log n := le_trans
      (by exact_mod_cast two_le_tree_maxDegree (k:=3) (by decide) (T 3) tree3.1) tree3.2
    apply h₂ T J K (weaken c₂ (min_le_right _ _)) jm card _ ks dis cap limit oddpair
    intro k hk
    obtain ⟨lo,hi⟩ := mem_Icc.mp (jm hk)
    have small : leaves k < n/1000 := by
      by_contra! bad
      exact (mem_sdiff.mp (hJ hk)).2 (mem_filter.mpr ⟨jm hk,bad⟩)
    refine tree_extract_bare_paths (by omega) (T k) (hT k ⟨by omega,by omega⟩).1 ?_
    change 12*(n/1000)+24*leaves k ≤ k
    omega

end OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2

namespace OMA.AlmostLinearHelpers

open Filter Finset SimpleGraph Erdos743
open scoped Classical

/- ### Section A: Leaf Trimming, Budget Selection, and Packing Extension -/

/-- In any tree on at least 3 vertices, no two leaves are adjacent. -/
private lemma no_adj_leaves_of_three_le {k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin k))
    (hT : G.IsTree) {x y : Fin k} (hx : G.degree x = 1) (hy : G.degree y = 1) :
    ¬ G.Adj x y := by
  intro hadj
  have hxy : x ≠ y := hadj.ne
  obtain ⟨_, _, ux⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hx
  obtain ⟨_, _, uy⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hy
  have closed {a b : Fin k} (hab : G.Adj a b) (ha : a = x ∨ a = y) : b = x ∨ b = y := by
    rcases ha with rfl | rfl
    · exact Or.inr ((ux _ hab).trans (ux _ hadj).symm)
    · exact Or.inl ((uy _ hab).trans (uy _ hadj.symm).symm)
  have stays {a b : Fin k} (w : G.Walk a b) : a = x ∨ a = y → b = x ∨ b = y := by
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun ha => ih (closed h ha)
  have cover : (Finset.univ : Finset (Fin k)) ⊆ {x, y} := by
    intro b _
    obtain ⟨w⟩ := hT.connected.preconnected x b
    simpa using stays w (Or.inl rfl)
  have hc := Finset.card_le_card cover
  simp [hxy] at hc
  omega

/-- A walk whose support lies entirely in `S` yields reachability in `G.induce S`. -/
private lemma walk_induce_of_mem {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : V} (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ S) :
    (G.induce S).Reachable ⟨u, hp u (Walk.start_mem_support p)⟩
      ⟨v, hp v (Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj p' ih =>
    rename_i a b c
    have ha : a ∈ S := hp a (by simp)
    have hb : b ∈ S := hp b (by simp)
    have hp' : ∀ z ∈ p'.support, z ∈ S := fun z hz => hp z (by simp [hz])
    exact Reachable.trans
      (Adj.reachable (show (G.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hadj)) (ih hp')

/-- Removing any subset `U` of leaves from a tree on `Fin k` (`k ≥ 3`) leaves a nonempty tree. -/
private lemma trim_leaves_isTree {k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin k))
    (hT : G.IsTree) (U : Finset (Fin k)) (hU : ∀ x ∈ U, G.degree x = 1) :
    (Uᶜ : Finset (Fin k)).Nonempty ∧
    (G.induce ((Uᶜ : Finset (Fin k)) : Set (Fin k))).IsTree := by
  let S : Set (Fin k) := ((Uᶜ : Finset (Fin k)) : Set (Fin k))
  have hS_ne : (Uᶜ : Finset (Fin k)).Nonempty := by
    let u0 : Fin k := ⟨0, by omega⟩
    let u1 : Fin k := ⟨1, by omega⟩
    have h01 : u0 ≠ u1 := by
      intro h
      have hv := congrArg Fin.val h
      simp [u0, u1] at hv
    obtain ⟨w⟩ := hT.connected.preconnected u0 u1
    have hadj : G.Adj u0 w.snd := w.adj_snd (Walk.not_nil_of_ne h01)
    by_cases hu : u0 ∈ U
    · refine ⟨w.snd, Finset.mem_compl.mpr ?_⟩
      intro hv
      exact no_adj_leaves_of_three_le hk G hT (hU u0 hu) (hU w.snd hv) hadj
    · exact ⟨u0, Finset.mem_compl.mpr hu⟩
  refine ⟨hS_ne, ?_⟩
  have hnonempty : Nonempty S := by
    obtain ⟨v, hv⟩ := hS_ne
    exact ⟨⟨v, hv⟩⟩
  refine ⟨SimpleGraph.Connected.mk ?_, ?_⟩
  · rintro ⟨xv, hxv⟩ ⟨yv, hyv⟩
    obtain ⟨P, hP, _⟩ := (hT.connected xv yv).exists_path_of_dist
    have hmem : ∀ z ∈ P.support, z ∈ S := by
      intro z hz
      change z ∈ Uᶜ
      rw [Finset.mem_compl]
      intro hzU
      obtain ⟨p, _, hp_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (hU z hzU)
      let P₁ := P.takeUntil z hz
      let P₂ := P.dropUntil z hz
      have hP12 : P₁.append P₂ = P := Walk.take_spec P hz
      generalize hR1 : P₁.reverse = R1
      cases R1 with
      | nil => exact (Finset.mem_compl.mp hxv) hzU
      | cons hadj1 Q1 =>
        rename_i a
        generalize hP2eq : P₂ = P2
        cases P2 with
        | nil => exact (Finset.mem_compl.mp hyv) hzU
        | cons hadj2 Q2 =>
          rename_i b
          have ha : a = p := hp_uniq a hadj1
          have hb : b = p := hp_uniq b hadj2
          subst a; subst b
          have hnd : P.support.Nodup := hP.support_nodup
          rw [← hP12, Walk.support_append] at hnd
          have hp1 : p ∈ P₁.support := by
            have hmem_rev : p ∈ P₁.reverse.support := by rw [hR1]; simp
            rw [Walk.support_reverse] at hmem_rev
            exact List.mem_reverse.mp hmem_rev
          have hp2 : p ∈ P₂.support.tail := by
            rw [hP2eq]
            simp [Walk.support_cons]
          exact (List.nodup_append.mp hnd).2.2 p hp1 p hp2 rfl
    exact walk_induce_of_mem P hmem
  · intro u c hc
    have hmap := hc.map (f := (SimpleGraph.Embedding.induce (G := G) S).toHom)
      (SimpleGraph.Embedding.induce (G := G) S).injective
    exact hT.isAcyclic _ hmap

/-- Every leaf in a trimmed leaf set `U` of a tree on `k ≥ 3` vertices has a unique neighbor,
which lies in `Uᶜ`. -/
private lemma leaf_unique_parent_in_compl {k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin k))
    (hT : G.IsTree) (U : Finset (Fin k)) (hU : ∀ x ∈ U, G.degree x = 1)
    {x : Fin k} (hx : x ∈ U) :
    ∃! p : Fin k, G.Adj x p ∧ p ∉ U := by
  obtain ⟨p, hp_adj, hp_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (hU x hx)
  have hp_notU : p ∉ U := fun hpU =>
    no_adj_leaves_of_three_le hk G hT (hU x hx) (hU p hpU) hp_adj
  exact ⟨p, ⟨hp_adj, hp_notU⟩, fun q ⟨hq, _⟩ => hp_uniq q hq⟩

/-- Given leaf sets `L k` for `k ∈ J` and any budget `M ≤ ∑ k ∈ J, (L k).card`,
there exist subsets `U k ⊆ L k` whose cardinalities sum to exactly `M`. -/
private lemma select_leaf_budget (J : Finset ℕ) (L : (k : ℕ) → Finset (Fin k))
    (M : ℕ) (hM : M ≤ ∑ k ∈ J, (L k).card) :
    ∃ U : (k : ℕ) → Finset (Fin k),
      (∀ k ∈ J, U k ⊆ L k) ∧ ∑ k ∈ J, (U k).card = M := by
  induction J using Finset.induction_on generalizing M with
  | empty =>
    simp only [Finset.sum_empty, Nat.le_zero] at hM
    exact ⟨fun _ => ∅, by simp, by simp [hM]⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hM
    let take := min M (L a).card
    have htake : take ≤ (L a).card := min_le_right _ _
    obtain ⟨Ua, hUa_sub, hUa_card⟩ := Finset.exists_subset_card_eq htake
    have hrem : M - take ≤ ∑ k ∈ s, (L k).card := by omega
    obtain ⟨Us, hUs_sub, hUs_card⟩ := ih (M - take) hrem
    refine ⟨fun k => if h : k = a then h ▸ Ua else Us k, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hks
      · simpa using hUa_sub
      · have hne : k ≠ a := fun heq => ha (heq ▸ hks)
        simpa [hne] using hUs_sub k hks
    · rw [Finset.sum_insert ha]
      have hsum_s : ∑ k ∈ s, (if h : k = a then h ▸ Ua else Us k).card = ∑ k ∈ s, (Us k).card := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hne : k ≠ a := fun heq => ha (heq ▸ hk)
        simp [hne]
      dsimp only
      rw [hsum_s, dif_pos rfl, hUa_card, hUs_card]
      omega

/-- Gluing a packing of trimmed trees `{T_k : k ∉ J} ∪ {T_k \ U_k : k ∈ J}` with a conflict-free
leaf-edge assignment in the leftover graph yields a full `IsPacking n (Set.Icc 2 n) T`. -/
private lemma extend_packing_with_leaves {n : ℕ}
    (T : (k : ℕ) → SimpleGraph (Fin k))
    (J : Finset ℕ) (_hJ : J ⊆ Finset.Icc 3 n)
    (U : (k : ℕ) → Finset (Fin k))
    (hU : ∀ k ∈ J, ∀ x ∈ U k, (T k).degree x = 1)
    (par : (k : ℕ) → Fin k → Fin k)
    (hpar : ∀ k ∈ J, ∀ x ∈ U k, (T k).Adj x (par k x) ∧ par k x ∉ U k)
    (φ_out : (k : ℕ) → Fin k → Fin n)
    (hφ_out_inj : ∀ k ∈ Finset.Icc 2 n \ J, Function.Injective (φ_out k))
    (φ_in : (k : ℕ) → {x : Fin k // x ∉ U k} → Fin n)
    (hφ_in_inj : ∀ k ∈ J, Function.Injective (φ_in k))
    (H : SimpleGraph (Fin n))
    (hdisj_out_out : ∀ k₁ ∈ Finset.Icc 2 n \ J, ∀ k₂ ∈ Finset.Icc 2 n \ J, k₁ < k₂ →
      Disjoint ((T k₁).map (φ_out k₁)).edgeSet ((T k₂).map (φ_out k₂)).edgeSet)
    (hdisj_in_in : ∀ k₁ ∈ J, ∀ k₂ ∈ J, k₁ < k₂ →
      Disjoint (((T k₁).induce {x : Fin k₁ | x ∉ U k₁}).map (φ_in k₁)).edgeSet
        (((T k₂).induce {x : Fin k₂ | x ∉ U k₂}).map (φ_in k₂)).edgeSet)
    (hdisj_out_in : ∀ k₁ ∈ Finset.Icc 2 n \ J, ∀ k₂ ∈ J,
      Disjoint ((T k₁).map (φ_out k₁)).edgeSet
        (((T k₂).induce {x : Fin k₂ | x ∉ U k₂}).map (φ_in k₂)).edgeSet)
    (hH_out : ∀ k ∈ Finset.Icc 2 n \ J, Disjoint ((T k).map (φ_out k)).edgeSet H.edgeSet)
    (hH_in : ∀ k ∈ J,
      Disjoint (((T k).induce {x : Fin k | x ∉ U k}).map (φ_in k)).edgeSet H.edgeSet)
    (ψ : (k : ℕ) → {x : Fin k // x ∈ U k} → Fin n)
    (hψ_inj : ∀ k ∈ J, Function.Injective (ψ k))
    (hψ_disj : ∀ k ∈ J, ∀ (x : {x : Fin k // x ∈ U k}) (y : {y : Fin k // y ∉ U k}),
      ψ k x ≠ φ_in k y)
    (hψ_in_H : ∀ k (hk : k ∈ J) (x : {x : Fin k // x ∈ U k}),
      H.Adj (φ_in k ⟨par k x.1, (hpar k hk x.1 x.2).2⟩) (ψ k x))
    (hψ_edges_disj : ∀ k₁ (hk₁ : k₁ ∈ J) k₂ (hk₂ : k₂ ∈ J)
      (x₁ : {x : Fin k₁ // x ∈ U k₁}) (x₂ : {x : Fin k₂ // x ∈ U k₂}),
      s(φ_in k₁ ⟨par k₁ x₁.1, (hpar k₁ hk₁ x₁.1 x₁.2).2⟩, ψ k₁ x₁) =
        s(φ_in k₂ ⟨par k₂ x₂.1, (hpar k₂ hk₂ x₂.1 x₂.2).2⟩, ψ k₂ x₂) →
      k₁ = k₂) :
    IsPacking n (Set.Icc 2 n) T := by
  let f : (k : Set.Icc 2 n) → Fin k → Fin n := fun k x =>
    if k.1 ∈ J then
      if hx : x ∈ U k.1 then ψ k.1 ⟨x, hx⟩ else φ_in k.1 ⟨x, hx⟩
    else φ_out k.1 x
  have hmem_Icc : ∀ k : Set.Icc 2 n, k.1 ∈ Finset.Icc 2 n := fun k =>
    Finset.mem_Icc.mpr k.2
  have hleaf_adj_eq : ∀ k (hk : k ∈ J) (x y : Fin k), x ∈ U k → (T k).Adj x y → y = par k x := by
    intro k hk x y hx hadj
    obtain ⟨_, _, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (hU k hk x hx)
    exact (huniq y hadj).trans (huniq (par k x) (hpar k hk x hx).1).symm
  have hedge_classify : ∀ (k : Set.Icc 2 n) (hkJ : k.1 ∈ J) (e : Sym2 (Fin n)),
      e ∈ ((T k.1).map (f k)).edgeSet →
      e ∈ (((T k.1).induce {x : Fin k.1 | x ∉ U k.1}).map (φ_in k.1)).edgeSet ∨
      ∃ x : {x : Fin k.1 // x ∈ U k.1},
        e = s(φ_in k.1 ⟨par k.1 x.1, (hpar k.1 hkJ x.1 x.2).2⟩, ψ k.1 x) := by
    intro k hkJ e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨huv, a, b, hab, rfl, rfl⟩
      have hfa : f k a = if ha : a ∈ U k.1 then ψ k.1 ⟨a, ha⟩ else φ_in k.1 ⟨a, ha⟩ := by
        simp [f, hkJ]
      have hfb : f k b = if hb : b ∈ U k.1 then ψ k.1 ⟨b, hb⟩ else φ_in k.1 ⟨b, hb⟩ := by
        simp [f, hkJ]
      by_cases ha : a ∈ U k.1
      · have hb_eq : b = par k.1 a := hleaf_adj_eq k.1 hkJ a b ha hab
        have hb : b ∉ U k.1 := hb_eq ▸ (hpar k.1 hkJ a ha).2
        right
        refine ⟨⟨a, ha⟩, ?_⟩
        rw [hfa, hfb, dif_pos ha, dif_neg hb]
        subst hb_eq
        exact Sym2.eq_swap
      · by_cases hb : b ∈ U k.1
        · have ha_eq : a = par k.1 b := hleaf_adj_eq k.1 hkJ b a hb hab.symm
          right
          refine ⟨⟨b, hb⟩, ?_⟩
          rw [hfa, hfb, dif_neg ha, dif_pos hb]
          subst ha_eq
          rfl
        · left
          rw [hfa, hfb, dif_neg ha, dif_neg hb, SimpleGraph.mem_edgeSet]
          refine ⟨?_, ⟨a, ha⟩, ⟨b, hb⟩, hab, rfl, rfl⟩
          rw [hfa, hfb, dif_neg ha, dif_neg hb] at huv
          exact huv
  refine ⟨f, ?_, ?_⟩
  · intro k a b hfab
    by_cases hkJ : k.1 ∈ J
    · simp only [f, if_pos hkJ] at hfab
      by_cases ha : a ∈ U k.1 <;> by_cases hb : b ∈ U k.1
      · simp only [dif_pos ha, dif_pos hb] at hfab
        exact congrArg Subtype.val (hψ_inj k.1 hkJ hfab)
      · simp only [dif_pos ha, dif_neg hb] at hfab
        exact (hψ_disj k.1 hkJ ⟨a, ha⟩ ⟨b, hb⟩ hfab).elim
      · simp only [dif_neg ha, dif_pos hb] at hfab
        exact (hψ_disj k.1 hkJ ⟨b, hb⟩ ⟨a, ha⟩ hfab.symm).elim
      · simp only [dif_neg ha, dif_neg hb] at hfab
        exact congrArg Subtype.val (hφ_in_inj k.1 hkJ hfab)
    · simp only [f, if_neg hkJ] at hfab
      exact hφ_out_inj k.1 (Finset.mem_sdiff.mpr ⟨hmem_Icc k, hkJ⟩) hfab
  · intro k l hkl
    rw [Set.disjoint_left]
    intro e hek hel
    by_cases hkJ : k.1 ∈ J <;> by_cases hlJ : l.1 ∈ J
    · rcases hedge_classify k hkJ e hek with hk_in | ⟨xk, rfl⟩
      · rcases hedge_classify l hlJ e hel with hl_in | ⟨xl, he_eq⟩
        · exact Set.disjoint_left.mp (hdisj_in_in k.1 hkJ l.1 hlJ hkl) hk_in hl_in
        · have heH : e ∈ H.edgeSet := by
            rw [he_eq, SimpleGraph.mem_edgeSet]
            exact hψ_in_H l.1 hlJ xl
          exact Set.disjoint_left.mp (hH_in k.1 hkJ) hk_in heH
      · rcases hedge_classify l hlJ _ hel with hl_in | ⟨xl, he_eq⟩
        · have heH : s(φ_in k.1 ⟨par k.1 xk.1, (hpar k.1 hkJ xk.1 xk.2).2⟩, ψ k.1 xk) ∈ H.edgeSet := by
            rw [SimpleGraph.mem_edgeSet]
            exact hψ_in_H k.1 hkJ xk
          exact Set.disjoint_left.mp (hH_in l.1 hlJ) hl_in heH
        · have heq := hψ_edges_disj k.1 hkJ l.1 hlJ xk xl he_eq
          omega
    · have hl_out : l.1 ∈ Finset.Icc 2 n \ J := Finset.mem_sdiff.mpr ⟨hmem_Icc l, hlJ⟩
      have hel' : e ∈ ((T l.1).map (φ_out l.1)).edgeSet := by
        simpa [f, hlJ] using hel
      rcases hedge_classify k hkJ e hek with hk_in | ⟨xk, rfl⟩
      · exact Set.disjoint_left.mp (hdisj_out_in l.1 hl_out k.1 hkJ) hel' hk_in
      · have heH : s(φ_in k.1 ⟨par k.1 xk.1, (hpar k.1 hkJ xk.1 xk.2).2⟩, ψ k.1 xk) ∈ H.edgeSet := by
          rw [SimpleGraph.mem_edgeSet]
          exact hψ_in_H k.1 hkJ xk
        exact Set.disjoint_left.mp (hH_out l.1 hl_out) hel' heH
    · have hk_out : k.1 ∈ Finset.Icc 2 n \ J := Finset.mem_sdiff.mpr ⟨hmem_Icc k, hkJ⟩
      have hek' : e ∈ ((T k.1).map (φ_out k.1)).edgeSet := by
        simpa [f, hkJ] using hek
      rcases hedge_classify l hlJ e hel with hl_in | ⟨xl, rfl⟩
      · exact Set.disjoint_left.mp (hdisj_out_in k.1 hk_out l.1 hlJ) hek' hl_in
      · have heH : s(φ_in l.1 ⟨par l.1 xl.1, (hpar l.1 hlJ xl.1 xl.2).2⟩, ψ l.1 xl) ∈ H.edgeSet := by
          rw [SimpleGraph.mem_edgeSet]
          exact hψ_in_H l.1 hlJ xl
        exact Set.disjoint_left.mp (hH_out k.1 hk_out) hek' heH
    · have hk_out : k.1 ∈ Finset.Icc 2 n \ J := Finset.mem_sdiff.mpr ⟨hmem_Icc k, hkJ⟩
      have hl_out : l.1 ∈ Finset.Icc 2 n \ J := Finset.mem_sdiff.mpr ⟨hmem_Icc l, hlJ⟩
      have hek' : e ∈ ((T k.1).map (φ_out k.1)).edgeSet := by simpa [f, hkJ] using hek
      have hel' : e ∈ ((T l.1).map (φ_out l.1)).edgeSet := by simpa [f, hlJ] using hel
      exact Set.disjoint_left.mp (hdisj_out_out k.1 hk_out l.1 hl_out hkl) hek' hel'

/- ### Section B: Hakimi Exact Orientation Theorem and Quasirandom Orientation -/

/-- Hakimi orientation theorem via Hall's Marriage Theorem:
A graph `H` on `Fin n` admits an orientation with prescribed out-degrees `d : Fin n → ℕ`
whenever `∑ v, d v = H.edgeFinset.card` and every subset `S` spans at most `∑ v ∈ S, d v` edges. -/
private lemma exists_orientation_with_outdegrees {n : ℕ} (H : SimpleGraph (Fin n))
    (d : Fin n → ℕ)
    (hsum : ∑ v : Fin n, d v = H.edgeFinset.card)
    (hsub : ∀ S : Finset (Fin n),
      (H.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)).card ≤ ∑ v ∈ S, d v) :
    ∃ orient : (Σ v : Fin n, Fin (d v)) ≃ H.edgeFinset,
      ∀ p : Σ v : Fin n, Fin (d v), p.1 ∈ (orient p).1 := by
  let ι := Σ v : Fin n, Fin (d v)
  let t : ι → Finset (Sym2 (Fin n)) := fun p => H.incidenceFinset p.1
  have hHall : ∀ A : Finset ι, A.card ≤ (A.biUnion t).card := by
    intro A
    let S : Finset (Fin n) := A.image Sigma.fst
    have hA_le : A.card ≤ ∑ v ∈ S, d v := by
      have hA_sub : A ⊆ S.sigma (fun v => (Finset.univ : Finset (Fin (d v)))) := by
        intro p hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
      calc
        A.card ≤ (S.sigma (fun v => (Finset.univ : Finset (Fin (d v))))).card :=
          Finset.card_le_card hA_sub
        _ = ∑ v ∈ S, d v := by simp [Finset.card_sigma]
    let Inside := H.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ Sᶜ)
    have hdisj : Disjoint (A.biUnion t) Inside := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_biUnion.mp he1 with ⟨p, hpA, hpe⟩
      have hp_mem : p.1 ∈ e := (SimpleGraph.mem_incidenceFinset H p.1 e).mp hpe |>.2
      have hp_S : p.1 ∈ S := Finset.mem_image_of_mem _ hpA
      have hp_Sc : p.1 ∈ Sᶜ := (Finset.mem_filter.mp he2).2 p.1 hp_mem
      exact (Finset.mem_compl.mp hp_Sc) hp_S
    have hunion : A.biUnion t ∪ Inside = H.edgeFinset := by
      ext e
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Inside, t]
      constructor
      · rintro (⟨p, _, hpe⟩ | ⟨he, _⟩)
        · exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_incidenceFinset H p.1 e).mp hpe).1
        · exact he
      · intro he
        by_cases hex : ∃ u ∈ e, u ∈ S
        · rcases hex with ⟨u, hue, huS⟩
          rcases Finset.mem_image.mp huS with ⟨p, hpA, rfl⟩
          left
          exact ⟨p, hpA, (SimpleGraph.mem_incidenceFinset H p.1 e).mpr
            ⟨SimpleGraph.mem_edgeFinset.mp he, hue⟩⟩
        · right
          refine ⟨he, fun u hue => Finset.mem_compl.mpr fun huS => hex ⟨u, hue, huS⟩⟩
    have hcard_eq : (A.biUnion t).card + Inside.card = H.edgeFinset.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hInside_le : Inside.card ≤ ∑ v ∈ Sᶜ, d v := hsub Sᶜ
    have hsum_split : ∑ v ∈ S, d v + ∑ v ∈ Sᶜ, d v = H.edgeFinset.card := by
      rw [Finset.sum_add_sum_compl, hsum]
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (t := t)).mp hHall
  let f' : ι → H.edgeFinset := fun p =>
    ⟨f p, SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_incidenceFinset H p.1 (f p)).mp (hf_mem p)).1⟩
  have hf'_inj : Function.Injective f' := fun p₁ p₂ h => hf_inj (congrArg Subtype.val h)
  have hcard_ι : Fintype.card ι = Fintype.card H.edgeFinset := by
    simp only [ι, Fintype.card_sigma, Fintype.card_fin, Fintype.card_coe, hsum]
  have hf'_bij : Function.Bijective f' :=
    (Fintype.bijective_iff_injective_and_card f').mpr ⟨hf'_inj, hcard_ι⟩
  refine ⟨Equiv.ofBijective f' hf'_bij, fun p => ?_⟩
  exact ((SimpleGraph.mem_incidenceFinset H p.1 (f p)).mp (hf_mem p)).2

/-- Double counting of induced edges inside `S : Finset (Fin n)`. -/
private lemma sum_deg_in_subset_eq_twice_edges {n : ℕ} (H : SimpleGraph (Fin n))
    (S : Finset (Fin n)) :
    ∑ w ∈ S, (S.filter (fun u => H.Adj u w)).card =
      2 * (H.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)).card := by
  let G' := H.induce (S : Set (Fin n))
  have hhand := G'.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ x : S, G'.degree x = ∑ w ∈ S, (S.filter (fun u => H.Adj u w)).card := by
    rw [← Finset.sum_attach S (fun w => (S.filter (fun u => H.Adj u w)).card)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun (y : S) _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact Finset.mem_filter.mpr ⟨y.2, hy.symm⟩
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huS, hadj⟩
      refine ⟨⟨u, huS⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hadj.symm
  have hedges : G'.edgeFinset.card = (H.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)).card := by
    refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset]
        induction e using Sym2.ind with
        | _ a b => exact he
      · intro u hu
        rcases Sym2.mem_map.mp hu with ⟨x, _, rfl⟩
        exact x.2
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heH, hall⟩
      rw [SimpleGraph.mem_edgeFinset] at heH
      induction e using Sym2.ind with
      | _ a b =>
        have ha : a ∈ S := hall a (by simp)
        have hb : b ∈ S := hall b (by simp)
        refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset]
        exact heH
  rw [← hdeg, ← hedges]
  convert hhand

/-- Edge-incidence identity separating edges inside `S` from edges touching `Sᶜ`. -/
private lemma card_edges_compl_identity {n : ℕ} (H : SimpleGraph (Fin n))
    (S : Finset (Fin n)) :
    (H.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)).card + ∑ v ∈ Sᶜ, H.degree v =
      H.edgeFinset.card + (H.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ Sᶜ)).card := by
  have h1 := sum_deg_in_subset_eq_twice_edges H S
  have h2 := sum_deg_in_subset_eq_twice_edges H Sᶜ
  have htot := H.sum_degrees_eq_twice_card_edges
  have hsplit_deg : ∑ v ∈ S, H.degree v + ∑ v ∈ Sᶜ, H.degree v = ∑ v : Fin n, H.degree v :=
    Finset.sum_add_sum_compl S _
  have hcross : ∑ v ∈ S, (Sᶜ.filter (fun u => H.Adj u v)).card =
      ∑ v ∈ Sᶜ, (S.filter (fun u => H.Adj u v)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
    simp [H.adj_comm]
  have hdeg_split_S : ∀ v ∈ S, H.degree v =
      (S.filter (fun u => H.Adj u v)).card + (Sᶜ.filter (fun u => H.Adj u v)).card := by
    intro v _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (S.filter (fun u => H.Adj u v)) (Sᶜ.filter (fun u => H.Adj u v)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp hu2).1) (Finset.mem_filter.mp hu1).1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
      Finset.mem_compl, H.adj_comm]
    tauto
  have hdeg_split_Sc : ∀ v ∈ Sᶜ, H.degree v =
      (S.filter (fun u => H.Adj u v)).card + (Sᶜ.filter (fun u => H.Adj u v)).card := by
    intro v _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (S.filter (fun u => H.Adj u v)) (Sᶜ.filter (fun u => H.Adj u v)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp hu2).1) (Finset.mem_filter.mp hu1).1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
      Finset.mem_compl, H.adj_comm]
    tauto
  have hsumS : ∑ v ∈ S, H.degree v =
      ∑ v ∈ S, (S.filter (fun u => H.Adj u v)).card +
      ∑ v ∈ S, (Sᶜ.filter (fun u => H.Adj u v)).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hdeg_split_S
  have hsumSc : ∑ v ∈ Sᶜ, H.degree v =
      ∑ v ∈ Sᶜ, (S.filter (fun u => H.Adj u v)).card +
      ∑ v ∈ Sᶜ, (Sᶜ.filter (fun u => H.Adj u v)).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hdeg_split_Sc
  omega

/-- Variance / Cauchy-Schwarz bound on induced edges in a quasirandom graph. -/
private lemma quasirandom_subset_edges_bound {n : ℕ} (H : SimpleGraph (Fin n))
    (p δ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 ≤ δ)
    (hdeg : ∀ v : Fin n, |(H.degree v : ℝ) - p * n| ≤ δ * n)
    (hcodeg : ∀ u v : Fin n, u ≠ v →
      |((Finset.univ.filter (fun w : Fin n => H.Adj u w ∧ H.Adj v w)).card : ℝ) - p ^ 2 * n| ≤
        δ * n)
    (S : Finset (Fin n)) :
    let eS : ℝ := ((H.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)).card : ℝ)
    let s : ℝ := (S.card : ℝ)
    (2 * eS - p * s ^ 2) ^ 2 ≤ s ^ 2 * (n : ℝ) * (p + 3 * δ * s) := by
  intro eS s
  let dS : Fin n → ℕ := fun w => (S.filter (fun u => H.Adj u w)).card
  have hsum_dS_nat : ∑ w : Fin n, dS w = ∑ u ∈ S, H.degree u := by
    calc
      ∑ w : Fin n, dS w = ∑ w : Fin n, ∑ u ∈ S, if H.Adj u w then 1 else 0 := by
        simp_rw [dS, Finset.card_filter]
      _ = ∑ u ∈ S, ∑ w : Fin n, if H.Adj u w then 1 else 0 := Finset.sum_comm
      _ = ∑ u ∈ S, H.degree u := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
        simp [SimpleGraph.neighborFinset]
  have hsum_dS_sq_nat : ∑ w : Fin n, (dS w) ^ 2 =
      ∑ u ∈ S, ∑ v ∈ S, (Finset.univ.filter (fun w : Fin n => H.Adj u w ∧ H.Adj v w)).card := by
    have hsq : ∀ w : Fin n, (dS w) ^ 2 =
        ∑ u ∈ S, ∑ v ∈ S, if H.Adj u w ∧ H.Adj v w then 1 else 0 := by
      intro w
      rw [pow_two]
      simp only [dS, Finset.card_filter, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
      by_cases hu : H.Adj u w <;> by_cases hv : H.Adj v w <;> simp [hu, hv]
    calc
      ∑ w : Fin n, (dS w) ^ 2
          = ∑ w : Fin n, ∑ u ∈ S, ∑ v ∈ S, if H.Adj u w ∧ H.Adj v w then 1 else 0 :=
        Finset.sum_congr rfl (fun w _ => hsq w)
      _ = ∑ u ∈ S, ∑ w : Fin n, ∑ v ∈ S, if H.Adj u w ∧ H.Adj v w then 1 else 0 := Finset.sum_comm
      _ = ∑ u ∈ S, ∑ v ∈ S, ∑ w : Fin n, if H.Adj u w ∧ H.Adj v w then 1 else 0 :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ u ∈ S, ∑ v ∈ S, (Finset.univ.filter (fun w : Fin n => H.Adj u w ∧ H.Adj v w)).card := by
        simp_rw [Finset.card_filter]
  have hsum_S_eq : ∑ w ∈ S, (dS w : ℝ) = 2 * eS := by
    dsimp only [dS, eS]
    exact_mod_cast sum_deg_in_subset_eq_twice_edges H S
  have hdeg_lo : s * ((p - δ) * n) ≤ ∑ w : Fin n, (dS w : ℝ) := by
    have : ∑ w : Fin n, (dS w : ℝ) = ∑ u ∈ S, (H.degree u : ℝ) := by exact_mod_cast hsum_dS_nat
    rw [this]
    calc
      s * ((p - δ) * n) = ∑ _u ∈ S, ((p - δ) * n) := by simp [s]
      _ ≤ ∑ u ∈ S, (H.degree u : ℝ) := by
        refine Finset.sum_le_sum (fun u _ => ?_)
        have := (abs_le.mp (hdeg u)).1
        linarith
  have hsum_sq_hi : ∑ w : Fin n, (dS w : ℝ) ^ 2 ≤
      s * ((p + δ) * n) + s * (s - 1) * ((p ^ 2 + δ) * n) := by
    have hcast : ∑ w : Fin n, (dS w : ℝ) ^ 2 =
        ∑ u ∈ S, ∑ v ∈ S,
          ((Finset.univ.filter (fun w : Fin n => H.Adj u w ∧ H.Adj v w)).card : ℝ) := by
      exact_mod_cast hsum_dS_sq_nat
    rw [hcast]
    have hinner : ∀ u ∈ S,
        ∑ v ∈ S, ((Finset.univ.filter (fun w : Fin n => H.Adj u w ∧ H.Adj v w)).card : ℝ) ≤
          (p + δ) * n + (s - 1) * ((p ^ 2 + δ) * n) := by
      intro u hu
      rw [← Finset.add_sum_erase S _ hu]
      have hdiag : ((Finset.univ.filter (fun w : Fin n => H.Adj u w ∧ H.Adj u w)).card : ℝ) ≤
          (p + δ) * n := by
        have heq : (Finset.univ.filter (fun w : Fin n => H.Adj u w ∧ H.Adj u w)).card = H.degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1
          ext w
          simp [SimpleGraph.mem_neighborFinset]
        rw [heq]
        have := (abs_le.mp (hdeg u)).2
        linarith
      have hoff : ∑ v ∈ S.erase u,
          ((Finset.univ.filter (fun w : Fin n => H.Adj u w ∧ H.Adj v w)).card : ℝ) ≤
          (s - 1) * ((p ^ 2 + δ) * n) := by
        have hcard_er : ((S.erase u).card : ℝ) = s - 1 := by
          have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, hu⟩
          rw [Finset.card_erase_of_mem hu, Nat.cast_sub h1]
          simp [s]
        calc
          ∑ v ∈ S.erase u,
              ((Finset.univ.filter (fun w : Fin n => H.Adj u w ∧ H.Adj v w)).card : ℝ)
              ≤ ∑ _v ∈ S.erase u, ((p ^ 2 + δ) * n) := by
            refine Finset.sum_le_sum (fun v hv => ?_)
            have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
            have := (abs_le.mp (hcodeg u v hne)).2
            linarith
          _ = (s - 1) * ((p ^ 2 + δ) * n) := by simp [hcard_er]
      linarith
    calc
      ∑ u ∈ S, ∑ v ∈ S, ((Finset.univ.filter (fun w : Fin n => H.Adj u w ∧ H.Adj v w)).card : ℝ)
          ≤ ∑ _u ∈ S, ((p + δ) * n + (s - 1) * ((p ^ 2 + δ) * n)) := Finset.sum_le_sum hinner
      _ = s * ((p + δ) * n) + s * (s - 1) * ((p ^ 2 + δ) * n) := by simp [s]; ring
  have hvar : ∑ w : Fin n, ((dS w : ℝ) - p * s) ^ 2 ≤
      s * (n : ℝ) * (p + 3 * δ * s) := by
    have hexpand : ∑ w : Fin n, ((dS w : ℝ) - p * s) ^ 2 =
        ∑ w : Fin n, (dS w : ℝ) ^ 2 - 2 * p * s * ∑ w : Fin n, (dS w : ℝ) +
          (n : ℝ) * (p * s) ^ 2 := by
      have h1 : ∀ w : Fin n, ((dS w : ℝ) - p * s) ^ 2 =
          (dS w : ℝ) ^ 2 - 2 * p * s * (dS w : ℝ) + (p * s) ^ 2 := fun w => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexpand]
    have hs0 : 0 ≤ s := Nat.cast_nonneg _
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hps0 : 0 ≤ 2 * p * s := by positivity
    have hmid : 2 * p * s * (s * ((p - δ) * n)) ≤ 2 * p * s * ∑ w : Fin n, (dS w : ℝ) :=
      mul_le_mul_of_nonneg_left hdeg_lo hps0
    have halg : s * ((p + δ) * n) + s * (s - 1) * ((p ^ 2 + δ) * n) -
        2 * p * s * (s * ((p - δ) * n)) + (n : ℝ) * (p * s) ^ 2 =
        s * (n : ℝ) * (p * (1 - p) + (1 + 2 * p) * δ * s) := by ring
    have hds0 : 0 ≤ δ * s := mul_nonneg hδ hs0
    have hcomp : p * (1 - p) + (1 + 2 * p) * δ * s ≤ p + 3 * δ * s := by
      nlinarith [sq_nonneg p]
    have hsn0 : 0 ≤ s * (n : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hcomp hsn0]
  have hCS : (∑ w ∈ S, ((dS w : ℝ) - p * s)) ^ 2 ≤
      s * ∑ w ∈ S, ((dS w : ℝ) - p * s) ^ 2 := by
    simpa [s] using sq_sum_le_card_mul_sum_sq (s := S) (f := fun w => (dS w : ℝ) - p * s)
  have hsub_sum : ∑ w ∈ S, ((dS w : ℝ) - p * s) ^ 2 ≤
      ∑ w : Fin n, ((dS w : ℝ) - p * s) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun w => sq_nonneg _)
  have hlhs : ∑ w ∈ S, ((dS w : ℝ) - p * s) = 2 * eS - p * s ^ 2 := by
    rw [Finset.sum_sub_distrib, hsum_S_eq, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hlhs] at hCS
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left (hsub_sum.trans hvar) hs0]

/-- Quasirandom orientation theorem: any `(p, δ)`-quasirandom graph `H` on `Fin n` can be oriented
to match any target out-degree sequence `d` summing to `H.edgeFinset.card` with all
`d v ∈ [(p/2 - ε) n, (p/2 + ε) n]`. -/
private lemma exists_orientation_of_quasirandom {n : ℕ} (H : SimpleGraph (Fin n))
    (p δ ε : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (_hε0 : 0 ≤ ε)
    (hδ : δ ≤ p ^ 4 / 1000) (hε : ε ≤ p ^ 2 / 100) (hn : (1000 : ℝ) ≤ p ^ 3 * n)
    (hdeg : ∀ v : Fin n, |(H.degree v : ℝ) - p * n| ≤ δ * n)
    (hcodeg : ∀ u v : Fin n, u ≠ v →
      |((Finset.univ.filter (fun w : Fin n => H.Adj u w ∧ H.Adj v w)).card : ℝ) - p ^ 2 * n| ≤
        δ * n)
    (d : Fin n → ℕ)
    (hsum : ∑ v : Fin n, d v = H.edgeFinset.card)
    (hd_lo : ∀ v : Fin n, (p / 2 - ε) * n ≤ (d v : ℝ))
    (hd_hi : ∀ v : Fin n, (d v : ℝ) ≤ (p / 2 + ε) * n) :
    ∃ orient : (Σ v : Fin n, Fin (d v)) ≃ H.edgeFinset,
      ∀ p : Σ v : Fin n, Fin (d v), p.1 ∈ (orient p).1 := by
  refine exists_orientation_with_outdegrees H d hsum ?_
  intro S
  let eS_nat := (H.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)).card
  change eS_nat ≤ ∑ v ∈ S, d v
  suffices hreal : (eS_nat : ℝ) ≤ ∑ v ∈ S, (d v : ℝ) by exact_mod_cast hreal
  let s : ℝ := (S.card : ℝ)
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hsn : s ≤ (n : ℝ) := by
    dsimp only [s]
    have hcard : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
    exact_mod_cast hcard
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  by_cases hsmall : s ≤ (1 - p / 4) * n
  · have hbound := quasirandom_subset_edges_bound H p δ (le_of_lt hp0) hp1 hδ0 hdeg hcodeg S
    dsimp only at hbound
    have h1 : p + 3 * δ * s ≤ (p ^ 2 / 10) ^ 2 * n := by
      have hpn : p ≤ p ^ 4 * n / 1000 := by
        have : p * 1000 ≤ p * (p ^ 3 * n) := mul_le_mul_of_nonneg_left hn (le_of_lt hp0)
        linarith
      have hds : 3 * δ * s ≤ 3 * (p ^ 4 / 1000) * n := by
        have h1' : δ * s ≤ (p ^ 4 / 1000) * n := mul_le_mul hδ hsn hs0 (by positivity)
        linarith
      nlinarith
    have hsq : (2 * (eS_nat : ℝ) - p * s ^ 2) ^ 2 ≤ ((p ^ 2 / 10) * s * n) ^ 2 := by
      calc
        (2 * (eS_nat : ℝ) - p * s ^ 2) ^ 2
            ≤ s ^ 2 * (n : ℝ) * (p + 3 * δ * s) := hbound
        _ ≤ s ^ 2 * (n : ℝ) * ((p ^ 2 / 10) ^ 2 * n) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((p ^ 2 / 10) * s * n) ^ 2 := by ring
    have hlin : 2 * (eS_nat : ℝ) - p * s ^ 2 ≤ (p ^ 2 / 10) * s * n := by
      have hpos : 0 ≤ (p ^ 2 / 10) * s * n := by positivity
      nlinarith
    have hsum_lo : s * ((p / 2 - ε) * n) ≤ ∑ v ∈ S, (d v : ℝ) := by
      calc
        s * ((p / 2 - ε) * n) = ∑ _v ∈ S, ((p / 2 - ε) * n) := by simp [s]
        _ ≤ ∑ v ∈ S, (d v : ℝ) := Finset.sum_le_sum (fun v _ => hd_lo v)
    have hps2 : p * s ^ 2 ≤ p * ((1 - p / 4) * n) * s := by
      have : s ^ 2 ≤ ((1 - p / 4) * n) * s := by nlinarith
      nlinarith
    have hsn0 : 0 ≤ s * (n : ℝ) := by positivity
    have hε_mul : ε * (s * n) ≤ (p ^ 2 / 100) * (s * n) :=
      mul_le_mul_of_nonneg_right hε hsn0
    have hp2_mul : 0 ≤ p ^ 2 * (s * n) := by positivity
    nlinarith
  · push Not at hsmall
    let T := Sᶜ
    let t : ℝ := (T.card : ℝ)
    have hst : s + t = (n : ℝ) := by
      dsimp only [s, t, T]
      have hcard : S.card + Sᶜ.card = n := (Finset.card_add_card_compl S).trans (by simp)
      exact_mod_cast hcard
    have ht0 : 0 ≤ t := Nat.cast_nonneg _
    have ht_lt : t < (p / 4) * n := by linarith
    let eT_nat := (H.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ T)).card
    have hid : (eS_nat : ℝ) + ∑ v ∈ T, (H.degree v : ℝ) =
        (H.edgeFinset.card : ℝ) + (eT_nat : ℝ) := by
      exact_mod_cast card_edges_compl_identity H S
    have heT_le : 2 * (eT_nat : ℝ) ≤ t ^ 2 := by
      have h2eT := sum_deg_in_subset_eq_twice_edges H T
      have hle_nat : ∑ w ∈ T, (T.filter (fun u => H.Adj u w)).card ≤ T.card * T.card := by
        calc
          ∑ w ∈ T, (T.filter (fun u => H.Adj u w)).card
              ≤ ∑ _w ∈ T, T.card := Finset.sum_le_sum (fun _ _ => Finset.card_filter_le _ _)
          _ = T.card * T.card := by simp
      have hle_nat' : 2 * eT_nat ≤ T.card * T.card := by omega
      have hcast : (2 * eT_nat : ℝ) ≤ (T.card * T.card : ℝ) := by exact_mod_cast hle_nat'
      linarith [sq t]
    have hdegT : t * ((p - δ) * n) ≤ ∑ v ∈ T, (H.degree v : ℝ) := by
      calc
        t * ((p - δ) * n) = ∑ _v ∈ T, ((p - δ) * n) := by simp [t]
        _ ≤ ∑ v ∈ T, (H.degree v : ℝ) := by
          refine Finset.sum_le_sum (fun v _ => ?_)
          have := (abs_le.mp (hdeg v)).1
          linarith
    have hdT_hi : ∑ v ∈ T, (d v : ℝ) ≤ t * ((p / 2 + ε) * n) := by
      calc
        ∑ v ∈ T, (d v : ℝ) ≤ ∑ _v ∈ T, ((p / 2 + ε) * n) :=
          Finset.sum_le_sum (fun v _ => hd_hi v)
        _ = t * ((p / 2 + ε) * n) := by simp [t]
    have hsum_split : ∑ v ∈ S, (d v : ℝ) + ∑ v ∈ T, (d v : ℝ) = (H.edgeFinset.card : ℝ) := by
      exact_mod_cast (Finset.sum_add_sum_compl S d).trans hsum
    have hp2_le_p : p ^ 2 ≤ p := by nlinarith
    have hp3_le_p : p ^ 3 ≤ p := by nlinarith
    have hp4_le_p : p ^ 4 ≤ p := by nlinarith
    have ht_sq : t ^ 2 ≤ (p / 4) * n * t := by nlinarith
    have htn0 : 0 ≤ t * (n : ℝ) := by positivity
    have hδ_mul : δ * (t * n) ≤ (p / 1000) * (t * n) :=
      mul_le_mul_of_nonneg_right (by linarith) htn0
    have hε_mul : ε * (t * n) ≤ (p / 100) * (t * n) :=
      mul_le_mul_of_nonneg_right (by linarith) htn0
    nlinarith

/- ### Section C: Parity-Fixing Primitives for Bare-Path Absorption -/

/-- In any finite simple graph, the set of odd-degree vertices has even cardinality. -/
private lemma even_card_odd_degree {n : ℕ} (G : SimpleGraph (Fin n)) :
    Even (Finset.univ.filter (fun v : Fin n => Odd (G.degree v))).card := by
  let O := Finset.univ.filter (fun v : Fin n => Odd (G.degree v))
  let E := Finset.univ.filter (fun v : Fin n => Even (G.degree v))
  have hdisj : Disjoint O E := by
    rw [Finset.disjoint_filter]
    intro v _ ho he
    exact (Nat.not_odd_iff_even.mpr he) ho
  have hunion : O ∪ E = Finset.univ := by
    ext v
    simp only [O, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (Nat.even_or_odd (G.degree v)).symm
  have hsum_even : Even (∑ v : Fin n, G.degree v) := by
    rw [G.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  have hsum_E : Even (∑ v ∈ E, G.degree v) :=
    Finset.even_sum _ (fun v hv => (Finset.mem_filter.mp hv).2)
  have hsum_O : Even (∑ v ∈ O, G.degree v) := by
    have hsplit_even : Even (∑ v ∈ O, G.degree v + ∑ v ∈ E, G.degree v) := by
      rw [← Finset.sum_union hdisj, hunion]
      exact hsum_even
    exact (Nat.even_add.mp hsplit_even).mpr hsum_E
  have hmod : (∑ v ∈ O, G.degree v) % 2 = O.card % 2 := by
    have : ∑ v ∈ O, (G.degree v % 2) = O.card := by
      calc
        ∑ v ∈ O, (G.degree v % 2) = ∑ _v ∈ O, 1 :=
          Finset.sum_congr rfl (fun v hv => Nat.odd_iff.mp (Finset.mem_filter.mp hv).2)
        _ = O.card := by simp
    rw [← this, Finset.sum_nat_mod]
  change Even O.card
  rw [Nat.even_iff] at hsum_O ⊢
  omega

/-- Switching a single leaf edge `s(a, u)` to `s(a, v)` in a graph `G` flips the degree parity
of `u` and `v` while preserving the degree parity of all other vertices (including `a`). -/
private lemma leaf_switch_parity {n : ℕ} (G G' : SimpleGraph (Fin n))
    (a u v : Fin n) (huv : u ≠ v) (hau : a ≠ u) (hav : a ≠ v)
    (hG_au : G.Adj a u) (hG_av : ¬ G.Adj a v)
    (hG' : G' = (G \ SimpleGraph.fromEdgeSet {s(a, u)}) ⊔ SimpleGraph.fromEdgeSet {s(a, v)}) :
    (∀ w : Fin n, w ≠ u → w ≠ v → (Even (G'.degree w) ↔ Even (G.degree w))) ∧
    (Even (G'.degree u) ↔ ¬ Even (G.degree u)) ∧
    (Even (G'.degree v) ↔ ¬ Even (G.degree v)) := by
  have hG'_adj : ∀ x y : Fin n, G'.Adj x y ↔
      (G.Adj x y ∧ s(x, y) ≠ s(a, u)) ∨ (s(x, y) = s(a, v) ∧ x ≠ y) := by
    intro x y
    rw [hG']
    simp only [SimpleGraph.sup_adj, SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj,
      Set.mem_singleton_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; exact ⟨h1, fun hs => h2 ⟨hs, h1.ne⟩⟩
      · right; exact ⟨h1, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; exact ⟨h1, fun h => h2 h.1⟩
      · right; exact ⟨h1, h2⟩
  have hdeg_a : G'.degree a = G.degree a := by
    have hmem_u : u ∈ G.neighborFinset a := by rw [SimpleGraph.mem_neighborFinset]; exact hG_au
    have hnmem_v : v ∉ G.neighborFinset a := by rw [SimpleGraph.mem_neighborFinset]; exact hG_av
    have hnb : G'.neighborFinset a = insert v ((G.neighborFinset a).erase u) := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, hG'_adj]
      constructor
      · rintro (⟨hay, hne⟩ | ⟨heq, _⟩)
        · right
          refine ⟨fun hyu => hne (by rw [hyu]), hay⟩
        · left
          rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact (hav rfl).elim
      · rintro (rfl | ⟨hyu, hay⟩)
        · right; exact ⟨rfl, hav⟩
        · left
          refine ⟨hay, fun hs => ?_⟩
          rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · exact hyu rfl
          · exact hay.ne rfl
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      hnb, Finset.card_insert_of_notMem (fun h => hnmem_v (Finset.mem_of_mem_erase h)),
      Finset.card_erase_add_one hmem_u]
  have hdeg_u : G'.degree u + 1 = G.degree u := by
    have hmem_a : a ∈ G.neighborFinset u := by rw [SimpleGraph.mem_neighborFinset]; exact hG_au.symm
    have hnb : G'.neighborFinset u = (G.neighborFinset u).erase a := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, hG'_adj]
      constructor
      · rintro (⟨huy, hne⟩ | ⟨heq, _⟩)
        · refine ⟨fun hya => hne (by rw [hya, Sym2.eq_swap]), huy⟩
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact (hau rfl).elim
          · exact (huv rfl).elim
      · rintro ⟨hya, huy⟩
        left
        refine ⟨huy, fun hs => ?_⟩
        rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hau rfl
        · exact hya rfl
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      hnb, Finset.card_erase_add_one hmem_a]
  have hdeg_v : G'.degree v = G.degree v + 1 := by
    have hnmem_a : a ∉ G.neighborFinset v := by
      rw [SimpleGraph.mem_neighborFinset]
      exact fun ha => hG_av ha.symm
    have hnb : G'.neighborFinset v = insert a (G.neighborFinset v) := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hG'_adj]
      constructor
      · rintro (⟨hvy, _⟩ | ⟨heq, _⟩)
        · exact Or.inr hvy
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact (hav rfl).elim
          · exact Or.inl rfl
      · rintro (rfl | hvy)
        · right; exact ⟨Sym2.eq_swap, hav.symm⟩
        · left
          refine ⟨hvy, fun hs => ?_⟩
          rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hav rfl
          · exact huv.symm rfl
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      hnb, Finset.card_insert_of_notMem hnmem_a]
  have hdeg_other : ∀ w : Fin n, w ≠ a → w ≠ u → w ≠ v → G'.degree w = G.degree w := by
    intro w hwa hwu hwv
    have hnb : G'.neighborFinset w = G.neighborFinset w := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, hG'_adj]
      constructor
      · rintro (⟨hwy, _⟩ | ⟨heq, _⟩)
        · exact hwy
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact (hwa rfl).elim
          · exact (hwv rfl).elim
      · intro hwy
        left
        refine ⟨hwy, fun hs => ?_⟩
        rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hwa rfl
        · exact hwu rfl
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree, hnb]
  refine ⟨?_, ?_, ?_⟩
  · intro w hwu hwv
    by_cases hwa : w = a
    · subst hwa; rw [hdeg_a]
    · rw [hdeg_other w hwa hwu hwv]
  · rw [← hdeg_u, Nat.even_add_one, not_not]
  · rw [hdeg_v, Nat.even_add_one]

/- ### Section D: Quasirandom Transfer, Trimmed Edge Budget, and Bare-Path Rerouting -/

/-- Adding a sparse edge-disjoint leftover graph `L` (with max degree `≤ η n`) to a
`(p, δ)`-quasirandom reservoir `R` produces a `(p, δ + 2 η)`-quasirandom graph `H = R ⊔ L`. -/
private lemma quasirandom_add_sparse_leftover {n : ℕ} (R L H : SimpleGraph (Fin n))
    (hH : H = R ⊔ L) (hdisj : Disjoint R L)
    (p δ η : ℝ) (_hη : 0 ≤ η)
    (hR_deg : ∀ v : Fin n, |(R.degree v : ℝ) - p * n| ≤ δ * n)
    (hR_codeg : ∀ u v : Fin n, u ≠ v →
      |((Finset.univ.filter (fun w : Fin n => R.Adj u w ∧ R.Adj v w)).card : ℝ) - p ^ 2 * n| ≤
        δ * n)
    (hL_deg : ∀ v : Fin n, (L.degree v : ℝ) ≤ η * n) :
    (∀ v : Fin n, |(H.degree v : ℝ) - p * n| ≤ (δ + η) * n) ∧
    (∀ u v : Fin n, u ≠ v →
      |((Finset.univ.filter (fun w : Fin n => H.Adj u w ∧ H.Adj v w)).card : ℝ) - p ^ 2 * n| ≤
        (δ + 2 * η) * n) := by
  have hRL_not : ∀ x y : Fin n, ¬ (R.Adj x y ∧ L.Adj x y) := by
    intro x y ⟨hr, hl⟩
    have hbot : (R ⊓ L).Adj x y := ⟨hr, hl⟩
    rw [disjoint_iff.mp hdisj] at hbot
    exact hbot
  constructor
  · intro v
    have hnb_disj : Disjoint (R.neighborFinset v) (L.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro w hwr hwl
      rw [SimpleGraph.mem_neighborFinset] at hwr hwl
      exact hRL_not v w ⟨hwr, hwl⟩
    have hnb_union : H.neighborFinset v = R.neighborFinset v ∪ L.neighborFinset v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, hH, SimpleGraph.sup_adj]
    have hdeg_eq : H.degree v = R.degree v + L.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree, hnb_union,
        Finset.card_union_of_disjoint hnb_disj]
    have hcast : (H.degree v : ℝ) = (R.degree v : ℝ) + (L.degree v : ℝ) := by exact_mod_cast hdeg_eq
    have h1 := abs_le.mp (hR_deg v)
    have h2 := hL_deg v
    have hL0 : 0 ≤ (L.degree v : ℝ) := Nat.cast_nonneg _
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> nlinarith
  · intro u v huv
    let CR := Finset.univ.filter (fun w : Fin n => R.Adj u w ∧ R.Adj v w)
    let CH := Finset.univ.filter (fun w : Fin n => H.Adj u w ∧ H.Adj v w)
    have hCR_sub : CR ⊆ CH := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨_, hru, hrv⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩ <;>
        (rw [hH]; exact Or.inl ‹_›)
    have hCH_sub : CH ⊆ CR ∪ (L.neighborFinset u ∪ L.neighborFinset v) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨_, hhu, hhv⟩
      rw [hH] at hhu hhv
      rcases hhu with hru | hlu
      · rcases hhv with hrv | hlv
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hru, hrv⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (by rw [SimpleGraph.mem_neighborFinset]; exact hlv))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (by rw [SimpleGraph.mem_neighborFinset]; exact hlu))
    have hlo_nat : CR.card ≤ CH.card := Finset.card_le_card hCR_sub
    have hhi_nat : CH.card ≤ CR.card + L.degree u + L.degree v := by
      have h1 := (Finset.card_le_card hCH_sub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le (L.neighborFinset u) (L.neighborFinset v)
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at h2
      omega
    have hlo : (CR.card : ℝ) ≤ (CH.card : ℝ) := by exact_mod_cast hlo_nat
    have hhi : (CH.card : ℝ) ≤ (CR.card : ℝ) + (L.degree u : ℝ) + (L.degree v : ℝ) := by
      exact_mod_cast hhi_nat
    have h1 := abs_le.mp (hR_codeg u v huv)
    have hlu := hL_deg u
    have hlv := hL_deg v
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> nlinarith

/-- Trimming `U.card` leaves from a tree on `Fin k` (`k ≥ 3`) leaves a tree with exactly
`k - 1 - U.card` edges. -/
private lemma card_edgeFinset_trim_leaves {k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin k))
    (hT : G.IsTree) (U : Finset (Fin k)) (hU : ∀ x ∈ U, G.degree x = 1) :
    (G.induce ((Uᶜ : Finset (Fin k)) : Set (Fin k))).edgeFinset.card + U.card = k - 1 := by
  obtain ⟨hne, hT'⟩ := trim_leaves_isTree hk G hT U hU
  have he := hT'.card_edgeFinset
  have hcard : Fintype.card ((Uᶜ : Finset (Fin k)) : Set (Fin k)) = k - U.card := by
    have h1 : Fintype.card ((Uᶜ : Finset (Fin k)) : Set (Fin k)) = (Uᶜ : Finset (Fin k)).card := by
      rw [Fintype.card_coe]
    rw [h1, Finset.card_compl, Fintype.card_fin]
  have hpos : 0 < (Uᶜ : Finset (Fin k)).card := Finset.card_pos.mpr hne
  have hU_lt : U.card < k := by
    have := Finset.card_compl U
    rw [Fintype.card_fin] at this
    omega
  omega

/-- Total parent-vertex leaf demand across all host vertices equals the total trimmed leaf budget. -/
private lemma sum_leaf_demand_eq_budget {n : ℕ} (J : Finset ℕ)
    (U : (k : ℕ) → Finset (Fin k)) (center : (k : ℕ) → Fin k → Fin n) :
    ∑ v : Fin n, ∑ k ∈ J, ((U k).filter (fun x => center k x = v)).card =
      ∑ k ∈ J, (U k).card := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact (Finset.card_eq_sum_card_fiberwise (f := center k) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)).symm

/-- Total edge count of trees of orders `2, ..., n` equals `n.choose 2`. -/
private lemma sum_Icc_two_sub_one_eq_choose_two (n : ℕ) :
    ∑ k ∈ Finset.Icc 2 n, (k - 1) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      have hsub : Finset.Icc 2 (r + 2) = insert (r + 2) (Finset.Icc 2 (r + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : r + 2 ∉ Finset.Icc 2 (r + 1) := by simp
      rw [hsub, Finset.sum_insert hnot, ih, Nat.choose_succ_succ, Nat.choose_one_right]
      omega

/-- An injective map preserves the number of edges of a finite simple graph. -/
private lemma card_edgeFinset_map_inj {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (G : SimpleGraph α) {f : α → β}
    (hf : Function.Injective f) :
    (G.map f).edgeFinset.card = G.edgeFinset.card := by
  refine Finset.card_bij (fun e _ => Sym2.map f e) ?_ ?_ ?_ |>.symm
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_pair_eq, SimpleGraph.mem_edgeSet] at he ⊢
      exact ⟨hf.ne he.ne, a, b, he, rfl, rfl⟩
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective hf h
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨_, a, b, hab, rfl, rfl⟩
      exact ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab, rfl⟩

/-- Subtracting any even-degree subgraph from an Eulerian graph preserves even degrees. -/
private lemma even_sdiff_of_even_sub {n : ℕ} (H F : SimpleGraph (Fin n)) (hFH : F ≤ H)
    (hH : ∀ v : Fin n, Even (H.degree v)) (hF : ∀ v : Fin n, Even (F.degree v)) :
    ∀ v : Fin n, Even ((H \ F).degree v) := by
  intro v
  have hsub : F.neighborFinset v ⊆ H.neighborFinset v := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hFH hw
  have hnb : (H \ F).neighborFinset v = H.neighborFinset v \ F.neighborFinset v := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, SimpleGraph.sdiff_adj]
  have hdeg : (H \ F).degree v + F.degree v = H.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_sdiff_add_card_eq_card hsub]
  have hsum : Even ((H \ F).degree v + F.degree v) := hdeg ▸ hH v
  exact (Nat.even_add.mp hsum).mpr (hF v)

/-- Rerouting the 10 interior vertices of a 12-vertex bare path inside an embedded graph `G`
preserves injectivity of the embedding, leaves all edges outside the bare path unchanged,
and replaces the 11 bare-path edges by the new path `φ (g 0) - w 0 - ... - w 9 - φ (g 11)`. -/
private lemma bare_path_reroute_interior {k n : ℕ} (G : SimpleGraph (Fin k))
    (φ : Fin k → Fin n) (hφ_inj : Function.Injective φ)
    (g : Fin 12 → Fin k) (hg_inj : Function.Injective g)
    (hg_adj : ∀ j : Fin 11, G.Adj (g j.castSucc) (g j.succ))
    (hg_deg : ∀ j : Fin 12, G.degree (g j) = 2)
    (w : Fin 10 → Fin n) (hw_inj : Function.Injective w)
    (hw_disj : ∀ (t : Fin 10) (x : Fin k),
      (∀ s : Fin 10, x ≠ g ⟨s.1 + 1, by omega⟩) → w t ≠ φ x) :
    let interior : Finset (Fin k) :=
      Finset.univ.image (fun s : Fin 10 => g ⟨s.1 + 1, by omega⟩)
    let pathVert : Fin 12 → Fin n := fun j =>
      if h0 : j.1 = 0 then φ (g 0)
      else if h11 : j.1 = 11 then φ (g 11)
      else w ⟨j.1 - 1, by omega⟩
    ∃ φ' : Fin k → Fin n,
      Function.Injective φ' ∧
      (∀ x : Fin k, x ∉ interior → φ' x = φ x) ∧
      (∀ t : Fin 10, φ' (g ⟨t.1 + 1, by omega⟩) = w t) ∧
      (∀ e : Sym2 (Fin n), e ∈ (G.map φ').edgeSet →
        (e ∈ (G.map φ).edgeSet ∧ ∀ x ∈ interior, φ x ∉ e) ∨
        ∃ j : Fin 11, e = s(pathVert j.castSucc, pathVert j.succ)) := by
  intro interior pathVert
  have hmem_int : ∀ x : Fin k, x ∈ interior ↔ ∃ s : Fin 10, x = g ⟨s.1 + 1, by omega⟩ := by
    intro x
    simp only [interior, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨s, hs⟩ => ⟨s, hs.symm⟩, fun ⟨s, hs⟩ => ⟨s, hs.symm⟩⟩
  have hidx_uniq : ∀ (s₁ s₂ : Fin 10),
      g ⟨s₁.1 + 1, by omega⟩ = g ⟨s₂.1 + 1, by omega⟩ → s₁ = s₂ := by
    intro s₁ s₂ h
    have := hg_inj h
    exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
  let φ' : Fin k → Fin n := fun x =>
    if hx : ∃ s : Fin 10, x = g ⟨s.1 + 1, by omega⟩ then w (Classical.choose hx) else φ x
  have hφ'_out : ∀ x : Fin k, x ∉ interior → φ' x = φ x := by
    intro x hx
    have hnot : ¬ ∃ s : Fin 10, x = g ⟨s.1 + 1, by omega⟩ := fun h => hx ((hmem_int x).mpr h)
    simp [φ', hnot]
  have hφ'_in : ∀ t : Fin 10, φ' (g ⟨t.1 + 1, by omega⟩) = w t := by
    intro t
    have hex : ∃ s : Fin 10, g ⟨t.1 + 1, by omega⟩ = g ⟨s.1 + 1, by omega⟩ := ⟨t, rfl⟩
    simp only [φ', dif_pos hex]
    have hspec : g ⟨t.1 + 1, by omega⟩ = g ⟨(Classical.choose hex).1 + 1, by omega⟩ :=
      Classical.choose_spec hex
    exact congrArg w (hidx_uniq t (Classical.choose hex) hspec).symm
  have hφ'_g : ∀ j : Fin 12, φ' (g j) = pathVert j := by
    intro j
    by_cases h0 : j.1 = 0
    · have hj : j = 0 := Fin.ext h0
      subst hj
      have hnot : g 0 ∉ interior := by
        rw [hmem_int]
        rintro ⟨s, hs⟩
        have := congrArg Fin.val (hg_inj hs)
        dsimp at this; omega
      simp [pathVert, hφ'_out (g 0) hnot]
    · by_cases h11 : j.1 = 11
      · have hj : j = 11 := Fin.ext h11
        subst hj
        have hnot : g 11 ∉ interior := by
          rw [hmem_int]
          rintro ⟨s, hs⟩
          have := congrArg Fin.val (hg_inj hs)
          dsimp at this; omega
        simp [pathVert, hφ'_out (g 11) hnot]
      · have hjeq : j = ⟨(⟨j.1 - 1, by omega⟩ : Fin 10).1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        conv_lhs => rw [hjeq]
        rw [hφ'_in ⟨j.1 - 1, by omega⟩]
        dsimp only [pathVert]
        rw [dif_neg h0, dif_neg h11]
  -- Each interior vertex g(t+1) has only g(t) and g(t+2) as neighbors in G
  have hint_adj : ∀ (t : Fin 10) (y : Fin k), G.Adj (g ⟨t.1 + 1, by omega⟩) y →
      y = g ⟨t.1, by omega⟩ ∨ y = g ⟨t.1 + 2, by omega⟩ := by
    intro t y hadj
    let v := g ⟨t.1 + 1, by omega⟩
    let p₁ := g ⟨t.1, by omega⟩
    let p₂ := g ⟨t.1 + 2, by omega⟩
    have hp₁_adj : G.Adj v p₁ := (hg_adj ⟨t.1, by omega⟩).symm
    have hp₂_adj : G.Adj v p₂ := hg_adj ⟨t.1 + 1, by omega⟩
    have hp₁₂ : p₁ ≠ p₂ := fun h => by
      have := congrArg Fin.val (hg_inj h); dsimp at this; omega
    have hsub : ({p₁, p₂} : Finset (Fin k)) ⊆ G.neighborFinset v := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hp₁_adj
      · rw [Finset.mem_singleton.mp hz]; exact hp₂_adj
    have hcard_eq : ({p₁, p₂} : Finset (Fin k)).card = (G.neighborFinset v).card := by
      rw [Finset.card_pair hp₁₂, SimpleGraph.card_neighborFinset_eq_degree, hg_deg]
    have heq : ({p₁, p₂} : Finset (Fin k)) = G.neighborFinset v :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    have hy : y ∈ ({p₁, p₂} : Finset (Fin k)) := by
      rw [heq, SimpleGraph.mem_neighborFinset]; exact hadj
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hy
  refine ⟨φ', ?_, hφ'_out, hφ'_in, ?_⟩
  · intro x₁ x₂ hx
    by_cases h1 : ∃ s : Fin 10, x₁ = g ⟨s.1 + 1, by omega⟩ <;>
    by_cases h2 : ∃ s : Fin 10, x₂ = g ⟨s.1 + 1, by omega⟩
    · simp only [φ', dif_pos h1, dif_pos h2] at hx
      have hch := hw_inj hx
      rw [Classical.choose_spec h1, Classical.choose_spec h2, hch]
    · simp only [φ', dif_pos h1, dif_neg h2] at hx
      exact (hw_disj (Classical.choose h1) x₂ (fun s hs => h2 ⟨s, hs⟩) hx).elim
    · simp only [φ', dif_neg h1, dif_pos h2] at hx
      exact (hw_disj (Classical.choose h2) x₁ (fun s hs => h1 ⟨s, hs⟩) hx.symm).elim
    · simp only [φ', dif_neg h1, dif_neg h2] at hx
      exact hφ_inj hx
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨huv, a, b, hab, rfl, rfl⟩
      by_cases ha : a ∈ interior
      · rcases (hmem_int a).mp ha with ⟨t, rfl⟩
        rcases hint_adj t b hab with rfl | rfl
        · right
          refine ⟨⟨t.1, by omega⟩, ?_⟩
          have h1 : (⟨t.1, by omega⟩ : Fin 11).castSucc = ⟨t.1, by omega⟩ := rfl
          have h2 : (⟨t.1, by omega⟩ : Fin 11).succ = ⟨t.1 + 1, by omega⟩ := rfl
          rw [h1, h2, hφ'_g, hφ'_g]
          exact Sym2.eq_swap
        · right
          refine ⟨⟨t.1 + 1, by omega⟩, ?_⟩
          have h1 : (⟨t.1 + 1, by omega⟩ : Fin 11).castSucc = ⟨t.1 + 1, by omega⟩ := rfl
          have h2 : (⟨t.1 + 1, by omega⟩ : Fin 11).succ = ⟨t.1 + 2, by omega⟩ := rfl
          rw [h1, h2, hφ'_g, hφ'_g]
      · by_cases hb : b ∈ interior
        · rcases (hmem_int b).mp hb with ⟨t, rfl⟩
          rcases hint_adj t a hab.symm with rfl | rfl
          · right
            refine ⟨⟨t.1, by omega⟩, ?_⟩
            have h1 : (⟨t.1, by omega⟩ : Fin 11).castSucc = ⟨t.1, by omega⟩ := rfl
            have h2 : (⟨t.1, by omega⟩ : Fin 11).succ = ⟨t.1 + 1, by omega⟩ := rfl
            rw [h1, h2, hφ'_g, hφ'_g]
          · right
            refine ⟨⟨t.1 + 1, by omega⟩, ?_⟩
            have h1 : (⟨t.1 + 1, by omega⟩ : Fin 11).castSucc = ⟨t.1 + 1, by omega⟩ := rfl
            have h2 : (⟨t.1 + 1, by omega⟩ : Fin 11).succ = ⟨t.1 + 2, by omega⟩ := rfl
            rw [h1, h2, hφ'_g, hφ'_g]
            exact Sym2.eq_swap
        · left
          rw [hφ'_out a ha, hφ'_out b hb] at huv ⊢
          refine ⟨?_, ?_⟩
          · rw [SimpleGraph.mem_edgeSet]
            exact ⟨huv, a, b, hab, rfl, rfl⟩
          · intro x hx hmem
            rcases Sym2.mem_iff.mp hmem with hxa | hxb
            · exact ha (hφ_inj hxa ▸ hx)
            · exact hb (hφ_inj hxb ▸ hx)

/- ### Remaining Analytic / Probabilistic Subgoals (ABCHPT21 Theorems 5 & 10) -/

private lemma prove_H1 :
    OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2.H1 := by
  sorry

private lemma prove_H2 :
    OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2.H2 := by
  sorry

end OMA.AlmostLinearHelpers

theorem OMA.solution : type_of% @Erdos743.erdos_743.variants.almost_linear_degree :=
  OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2.main
    OMA.AlmostLinearHelpers.prove_H1 OMA.AlmostLinearHelpers.prove_H2
