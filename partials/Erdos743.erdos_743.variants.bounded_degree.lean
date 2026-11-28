import FormalConjectures.ErdosProblems.«743»

namespace OMA.Erdos743BoundedDegree
open Finset SimpleGraph
open scoped Classical

-- ============================================================================
-- MODULE 5: Tree leaf peeling, greedy embedding, and bounded-degree packing
-- ============================================================================

private lemma isTree_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (e : G ≃g H) : H.IsTree := by
  have : Nonempty W := ⟨e hG.connected.nonempty.some⟩
  refine ⟨SimpleGraph.Connected.mk ?_, ?_⟩
  · intro x y
    obtain ⟨p⟩ := hG.connected (e.symm x) (e.symm y)
    have hp : H.Reachable (e (e.symm x)) (e (e.symm y)) := (p.map e.toHom).reachable
    simpa using hp
  · intro u c hc
    have hmap := hc.map (f := e.symm.toHom) e.symm.injective
    exact hG.isAcyclic _ hmap

private lemma tree_exists_two_leaves {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∃ u v : V, u ≠ v ∧ T.degree u = 1 ∧ T.degree v = 1 := by
  have hdeg_pos : ∀ w : V, 1 ≤ T.degree w := by
    intro w
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨z, hzw⟩ := exists_ne w
    obtain ⟨p⟩ := hT.connected.preconnected w z
    rcases p with _ | ⟨hadj, _⟩
    · exact absurd rfl hzw
    · rw [← T.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (T.mem_neighborFinset w _).mpr hadj⟩
  have hsum : ∑ w : V, T.degree w + 2 = 2 * Fintype.card V := by
    have h1 := T.sum_degrees_eq_twice_card_edges
    have h2 := hT.card_edgeFinset
    omega
  let L := Finset.univ.filter (fun w : V => T.degree w = 1)
  have hL : 2 ≤ L.card := by
    by_contra hlt
    push_neg at hlt
    have hge : ∀ w ∈ Finset.univ \ L, 2 ≤ T.degree w := by
      intro w hw
      have h1 := hdeg_pos w
      have hne : T.degree w ≠ 1 := by
        intro heq
        exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ w, heq⟩)
      omega
    have hsplit : ∑ w : V, T.degree w = (∑ w ∈ L, T.degree w) + ∑ w ∈ Finset.univ \ L, T.degree w := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have hsumL : ∑ w ∈ L, T.degree w = L.card := by
      calc ∑ w ∈ L, T.degree w = ∑ _w ∈ L, 1 := Finset.sum_congr rfl (fun w hw => (Finset.mem_filter.mp hw).2)
        _ = L.card := by simp
    have hsumC : 2 * (Finset.univ \ L).card ≤ ∑ w ∈ Finset.univ \ L, T.degree w := by
      calc 2 * (Finset.univ \ L).card = ∑ _w ∈ Finset.univ \ L, 2 := by simp [mul_comm]
        _ ≤ ∑ w ∈ Finset.univ \ L, T.degree w := Finset.sum_le_sum hge
    have hcardC : (Finset.univ \ L).card + L.card = Fintype.card V := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have : L.card ≤ Fintype.card V := Finset.card_le_univ L
      omega
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
  exact ⟨u, v, huv, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩

private lemma tree_exists_leaf_ne {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) (r : V) :
    ∃ l : V, l ≠ r ∧ T.degree l = 1 := by
  obtain ⟨u, v, huv, hu, hv⟩ := tree_exists_two_leaves T hT hcard
  by_cases hur : u = r
  · exact ⟨v, fun h => huv (hur.trans h.symm), hv⟩
  · exact ⟨u, hur, hu⟩

private lemma tree_delete_leaf_isTree {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) {l : V} (hl : T.degree l = 1) :
    (T.induce ({l}ᶜ : Set V)).IsTree :=
  ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl, hT.isAcyclic.induce _⟩

private lemma tree_not_adj_leaves {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V)
    {u v : V} (hu : T.degree u = 1) (hv : T.degree v = 1) : ¬ T.Adj u v := by
  intro huv
  obtain ⟨u', _, hu'_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hu
  obtain ⟨v', _, hv'_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  have h_all_u : ∀ x, T.Adj u x → x = v := fun x hx => (hu'_uniq x hx).trans (hu'_uniq v huv).symm
  have h_all_v : ∀ x, T.Adj v x → x = u := fun x hx => (hv'_uniq x hx).trans (hv'_uniq u huv.symm).symm
  have hex : ∃ w : V, w ≠ u ∧ w ≠ v := by
    have hle : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
    have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact ⟨w, hw.1, hw.2⟩
  obtain ⟨w, hwu, hwv⟩ := hex
  obtain ⟨p0⟩ := hT.connected.preconnected u w
  obtain ⟨p, hp⟩ : ∃ p : T.Walk u w, p.IsPath := ⟨p0.toPath.1, p0.toPath.2⟩
  cases p with
  | nil => exact hwu rfl
  | cons h1 q =>
    rename_i x
    have hx : x = v := h_all_u x h1
    subst hx
    cases q with
    | nil => exact hwv rfl
    | cons h2 r =>
      rename_i y
      have hy : y = u := h_all_v y h2
      subst hy
      have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
      exact hnd.1 (Or.inr (Or.inl rfl))

private lemma tree_remove_leaves_isTree {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V)
    (A : Finset V) (hA : ∀ v ∈ A, T.degree v = 1) :
    (T.induce {v : V | v ∉ A}).IsTree := by
  have hno_adj : ∀ u ∈ A, ∀ v ∈ A, ¬ T.Adj u v :=
    fun u hu v hv => tree_not_adj_leaves T hT hcard (hA u hu) (hA v hv)
  have hgen : ∀ (B : Finset V), B ⊆ A → (T.induce {v : V | v ∉ B}).IsTree := by
    intro B
    induction B using Finset.induction_on with
    | empty =>
      intro _
      let e : {v : V | v ∉ (∅ : Finset V)} ≃ V :=
        ⟨Subtype.val, fun v => ⟨v, by simp⟩, fun _ => rfl, fun _ => rfl⟩
      let iso : (T.induce {v : V | v ∉ (∅ : Finset V)}) ≃g T :=
        ⟨e, fun {_ _} => Iff.rfl⟩
      exact isTree_of_iso hT iso.symm
    | @insert a B ha ih =>
      intro hsub
      have hBsub : B ⊆ A := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      have hTreeB : (T.induce {v : V | v ∉ B}).IsTree := ih hBsub
      let a' : {v : V | v ∉ B} := ⟨a, ha⟩
      have ha_in_A : a ∈ A := hsub (Finset.mem_insert_self a B)
      have ha_deg : (T.induce {v : V | v ∉ B}).degree a' = 1 := by
        obtain ⟨p, hap, hp_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (hA a ha_in_A)
        have hp_not_B : p ∉ B := fun hpB => hno_adj a ha_in_A p (hBsub hpB) hap
        rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
        refine ⟨⟨p, hp_not_B⟩, hap, fun y hy => Subtype.ext (hp_uniq y.1 hy)⟩
      have hTree_del := tree_delete_leaf_isTree (T.induce {v : V | v ∉ B}) hTreeB ha_deg
      let e : ({v : V | v ∉ insert a B}) ≃ ({a'}ᶜ : Set {v : V | v ∉ B}) :=
        ⟨fun x => ⟨⟨x.1, fun hxB => x.2 (Finset.mem_insert_of_mem hxB)⟩,
            fun h => x.2 (by
              have hval : x.1 = a := congrArg Subtype.val h
              rw [hval]; exact Finset.mem_insert_self a B)⟩,
         fun x => ⟨x.1.1, fun hx => by
            rcases Finset.mem_insert.mp hx with rfl | hxB
            · exact x.2 (Subtype.ext rfl)
            · exact x.1.2 hxB⟩,
         fun _ => rfl, fun _ => rfl⟩
      let iso : (T.induce {v : V | v ∉ insert a B}) ≃g
          ((T.induce {v : V | v ∉ B}).induce ({a'}ᶜ : Set {v : V | v ∉ B})) :=
        ⟨e, fun {_ _} => Iff.rfl⟩
      exact isTree_of_iso hTree_del iso.symm
  exact hgen A (Finset.Subset.refl A)

private lemma greedy_embed_tree_avoiding :
    ∀ (m : ℕ) {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V),
      T.IsTree → Fintype.card V = m + 1 →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
        (F : Finset W) (r : V) (v₀ : W),
        v₀ ∉ F →
        (∀ w : W, m + F.card ≤ H.degree w) →
        ∃ f : V → W, Function.Injective f ∧ f r = v₀ ∧
          (∀ v : V, f v ∉ F) ∧ T.map f ≤ H := by
  intro m
  induction m with
  | zero =>
    intro V _ _ T _ hcard W _ _ H F r v₀ hv₀ _
    have hss : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨fun _ => v₀, fun a b _ => Subsingleton.elim a b, rfl, fun _ => hv₀, ?_⟩
    intro u v huv
    rcases huv with ⟨hne, a, b, hab, rfl, rfl⟩
    exact absurd rfl hne
  | succ m ih =>
    intro V _ _ T hT hcard W _ _ H F r v₀ hv₀ hdeg
    obtain ⟨l, hlr, hl_deg⟩ := tree_exists_leaf_ne T hT (by omega) r
    obtain ⟨p, hlp, hp_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl_deg
    have hpl : p ≠ l := hlp.ne.symm
    let V' := ({l}ᶜ : Set V)
    let T' := T.induce V'
    have hT' : T'.IsTree := tree_delete_leaf_isTree T hT hl_deg
    have hcard' : Fintype.card V' = m + 1 := by
      have eV' : V' ≃ ↥(Finset.univ.erase l) :=
        ⟨fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩,
         fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩,
         fun _ => rfl, fun _ => rfl⟩
      rw [Fintype.card_congr eV', Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ l),
        Finset.card_univ, hcard]
      omega
    have hr' : r ∈ V' := hlr.symm
    have hp' : p ∈ V' := hpl
    obtain ⟨f', hf'_inj, hf'_r, hf'_F, hf'_le⟩ :=
      ih T' hT' hcard' H F ⟨r, hr'⟩ v₀ hv₀ (fun w => by have := hdeg w; omega)
    let vp : W := f' ⟨p, hp'⟩
    let U : Finset W := F ∪ Finset.univ.image f'
    have hvp_in_U : vp ∈ U := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hvp_not_N : vp ∉ H.neighborFinset vp := by
      rw [SimpleGraph.mem_neighborFinset]
      exact H.loopless vp
    have hU_card : U.card ≤ F.card + (m + 1) := by
      calc U.card ≤ F.card + (Finset.univ.image f').card := Finset.card_union_le _ _
        _ ≤ F.card + (Finset.univ : Finset V').card := Nat.add_le_add_left Finset.card_image_le _
        _ = F.card + (m + 1) := by rw [Finset.card_univ, hcard']
    have hN_card : m + 1 + F.card ≤ (H.neighborFinset vp).card := by
      rw [H.card_neighborFinset_eq_degree]
      exact hdeg vp
    have hex_w : (H.neighborFinset vp \ U).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hsub_erase : H.neighborFinset vp ⊆ U.erase vp := by
        intro z hz
        exact Finset.mem_erase.mpr ⟨fun h => hvp_not_N (h ▸ hz), hempty hz⟩
      have hc := Finset.card_le_card hsub_erase
      rw [Finset.card_erase_of_mem hvp_in_U] at hc
      omega
    obtain ⟨wl, hwl⟩ := hex_w
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hwl
    obtain ⟨hwl_adj, hwl_notU⟩ := hwl
    have hwl_notF : wl ∉ F := fun h => hwl_notU (Finset.mem_union_left _ h)
    have hwl_notIm : ∀ x : V', f' x ≠ wl := fun x hx =>
      hwl_notU (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩))
    let f : V → W := fun v => if hv : v = l then wl else f' ⟨v, hv⟩
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      dsimp only [f] at hab
      by_cases ha : a = l <;> by_cases hb : b = l
      · exact ha.trans hb.symm
      · rw [dif_pos ha, dif_neg hb] at hab
        exact absurd hab.symm (hwl_notIm ⟨b, hb⟩)
      · rw [dif_neg ha, dif_pos hb] at hab
        exact absurd hab (hwl_notIm ⟨a, ha⟩)
      · rw [dif_neg ha, dif_neg hb] at hab
        exact congrArg Subtype.val (hf'_inj hab)
    · dsimp only [f]
      rw [dif_neg hlr.symm]
      exact hf'_r
    · intro v
      dsimp only [f]
      by_cases hv : v = l
      · rw [dif_pos hv]; exact hwl_notF
      · rw [dif_neg hv]; exact hf'_F ⟨v, hv⟩
    · intro u v huv
      rcases huv with ⟨_, a, b, hab, rfl, rfl⟩
      dsimp only [f]
      by_cases ha : a = l
      · subst ha
        have hbp : b = p := hp_uniq b hab
        subst hbp
        rw [dif_pos rfl, dif_neg hpl]
        exact hwl_adj.symm
      · by_cases hb : b = l
        · subst hb
          have hap : a = p := hp_uniq a hab.symm
          subst hap
          rw [dif_neg hpl, dif_pos rfl]
          exact hwl_adj
        · rw [dif_neg ha, dif_neg hb]
          exact hf'_le ⟨hf'_inj.ne (fun h => hab.ne (congrArg Subtype.val h)),
            ⟨a, ha⟩, ⟨b, hb⟩, hab, rfl, rfl⟩

private lemma degree_map_le_maxDegree {k n : ℕ} (G : SimpleGraph (Fin k))
    {f : Fin k → Fin n} (hf : Function.Injective f) (v : Fin n) :
    (G.map f).degree v ≤ G.maxDegree := by
  by_cases hv : ∃ x : Fin k, f x = v
  · obtain ⟨x, rfl⟩ := hv
    have hsub : (G.map f).neighborFinset (f x) ⊆ (G.neighborFinset x).image f := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      rcases hw with ⟨_, a, b, hab, ha, hb⟩
      have hax : a = x := hf ha
      subst hax
      exact Finset.mem_image.mpr ⟨b, (G.mem_neighborFinset x b).mpr hab, hb⟩
    have hc := Finset.card_le_card hsub
    rw [(G.map f).card_neighborFinset_eq_degree] at hc
    calc (G.map f).degree (f x) ≤ ((G.neighborFinset x).image f).card := hc
      _ ≤ (G.neighborFinset x).card := Finset.card_image_le
      _ = G.degree x := G.card_neighborFinset_eq_degree x
      _ ≤ G.maxDegree := G.degree_le_maxDegree x
  · push_neg at hv
    have hempty : (G.map f).neighborFinset v = ∅ := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
      rintro ⟨_, a, b, _, ha, _⟩
      exact hv a ha
    rw [← (G.map f).card_neighborFinset_eq_degree, hempty, Finset.card_empty]
    exact Nat.zero_le _

private lemma degree_sup_le {V : Type*} [Fintype V] [DecidableEq V]
    (G₁ G₂ : SimpleGraph V) (v : V) :
    (G₁ ⊔ G₂).degree v ≤ G₁.degree v + G₂.degree v := by
  rw [← (G₁ ⊔ G₂).card_neighborFinset_eq_degree, ← G₁.card_neighborFinset_eq_degree,
    ← G₂.card_neighborFinset_eq_degree]
  have hsub : (G₁ ⊔ G₂).neighborFinset v ⊆ G₁.neighborFinset v ∪ G₂.neighborFinset v := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj] at hw
    rw [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    exact hw
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma degree_sdiff_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G P : SimpleGraph V) (hPG : P ≤ G) (v : V) :
    (G \ P).degree v + P.degree v = G.degree v := by
  rw [← (G \ P).card_neighborFinset_eq_degree, ← P.card_neighborFinset_eq_degree,
    ← G.card_neighborFinset_eq_degree]
  have hdisj : Disjoint ((G \ P).neighborFinset v) (P.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.sdiff_adj] at h1
    rw [SimpleGraph.mem_neighborFinset] at h2
    exact h1.2 h2
  have hunion : (G \ P).neighborFinset v ∪ P.neighborFinset v = G.neighborFinset v := by
    ext w
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.sdiff_adj]
    constructor
    · rintro (⟨hg, _⟩ | hp)
      · exact hg
      · exact hPG hp
    · intro hg
      by_cases hp : P.Adj v w
      · exact Or.inr hp
      · exact Or.inl ⟨hg, hp⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma greedy_pack_bounded_degree {n d m : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (S₀ : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hS : S₀ ⊆ Finset.Icc 2 m)
    (hT : ∀ k ∈ S₀, (T k).IsTree ∧ (T k).maxDegree ≤ d)
    (hdeg : ∀ v : Fin n, d * S₀.card + m ≤ G.degree v) :
    ∃ f : (k : S₀) → Fin k → Fin n,
      (∀ k : S₀, Function.Injective (f k)) ∧
      (∀ k l : S₀, (k : ℕ) < (l : ℕ) →
        Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) ∧
      (⨆ k : S₀, (T k).map (f k)) ≤ G ∧
      (∀ v : Fin n, (⨆ k : S₀, (T k).map (f k)).degree v ≤ d * S₀.card) := by
  induction S₀ using Finset.induction_on with
  | empty =>
    refine ⟨fun k => False.elim (Finset.notMem_empty k.1 k.2),
      fun k => False.elim (Finset.notMem_empty k.1 k.2),
      fun k => False.elim (Finset.notMem_empty k.1 k.2), ?_, ?_⟩
    · intro u v huv
      rw [SimpleGraph.iSup_adj] at huv
      obtain ⟨k, _⟩ := huv
      exact False.elim (Finset.notMem_empty k.1 k.2)
    · intro v
      have hempty : (⨆ k : (∅ : Finset ℕ), (T k).map (fun x => (False.elim (Finset.notMem_empty k.1 k.2) : Fin n))).neighborFinset v = ∅ := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.iSup_adj, Finset.notMem_empty, iff_false, not_exists]
        intro k
        exact False.elim (Finset.notMem_empty k.1 k.2)
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hempty, Finset.card_empty]
      exact Nat.zero_le _
  | @insert k₀ S' hk₀ ih =>
    have hS' : S' ⊆ Finset.Icc 2 m := fun k hk => hS (Finset.mem_insert_of_mem hk)
    have hT' : ∀ k ∈ S', (T k).IsTree ∧ (T k).maxDegree ≤ d := fun k hk =>
      hT k (Finset.mem_insert_of_mem hk)
    have hcard_ins : (insert k₀ S').card = S'.card + 1 := Finset.card_insert_of_notMem hk₀
    have hdeg' : ∀ v : Fin n, d * S'.card + m ≤ G.degree v := fun v => by
      have := hdeg v; rw [hcard_ins] at this
      have : d * (S'.card + 1) = d * S'.card + d := by ring
      omega
    obtain ⟨f', hf'_inj, hf'_disj, hf'_le, hf'_deg⟩ := ih hS' hT' hdeg'
    let P' : SimpleGraph (Fin n) := ⨆ k : S', (T k).map (f' k)
    let H : SimpleGraph (Fin n) := G \ P'
    have hk₀_Icc := Finset.mem_Icc.mp (hS (Finset.mem_insert_self k₀ S'))
    have hk₀_T := hT k₀ (Finset.mem_insert_self k₀ S')
    have hH_deg : ∀ v : Fin n, (k₀ - 1) + (∅ : Finset (Fin n)).card ≤ H.degree v := by
      intro v
      have h1 := degree_sdiff_eq G P' hf'_le v
      have h2 := hf'_deg v
      have h3 := hdeg v
      rw [hcard_ins] at h3
      simp only [Finset.card_empty, add_zero]
      have : d * (S'.card + 1) = d * S'.card + d := by ring
      omega
    have hk₀_pos : 0 < k₀ := by omega
    obtain ⟨fk₀, hfk₀_inj, _, _, hfk₀_le⟩ :=
      greedy_embed_tree_avoiding (k₀ - 1) (T k₀) hk₀_T.1
        (by rw [Fintype.card_fin]; omega) H ∅ ⟨0, hk₀_pos⟩ ⟨0, hn⟩
        (Finset.notMem_empty _) hH_deg
    let f : (k : insert k₀ S') → Fin k → Fin n := fun k =>
      if h : k.1 = k₀ then h ▸ fk₀ else f' ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left h⟩
    have hf_eq_k₀ : ∀ (k : insert k₀ S') (h : k.1 = k₀),
        (T k.1).map (f k) = (T k₀).map fk₀ := by
      rintro ⟨k, hk⟩ rfl
      simp only [f, ↓reduceDIte]
    have hf_eq_S' : ∀ (k : insert k₀ S') (h : k.1 ≠ k₀),
        (T k.1).map (f k) = (T k.1).map (f' ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left h⟩) := by
      rintro ⟨k, hk⟩ h
      simp only [f, dif_neg h]
    have hsup_eq : (⨆ k : insert k₀ S', (T k).map (f k)) = P' ⊔ (T k₀).map fk₀ := by
      ext u v
      simp only [SimpleGraph.iSup_adj, SimpleGraph.sup_adj]
      constructor
      · rintro ⟨k, hk⟩
        by_cases h : k.1 = k₀
        · rw [hf_eq_k₀ k h] at hk; exact Or.inr hk
        · rw [hf_eq_S' k h] at hk
          exact Or.inl ⟨⟨k.1, (Finset.mem_insert.mp k.2).resolve_left h⟩, hk⟩
      · rintro (⟨k, hk⟩ | hk)
        · refine ⟨⟨k.1, Finset.mem_insert_of_mem k.2⟩, ?_⟩
          have hne : k.1 ≠ k₀ := fun h => hk₀ (h ▸ k.2)
          rw [hf_eq_S' ⟨k.1, Finset.mem_insert_of_mem k.2⟩ hne]
          exact hk
        · refine ⟨⟨k₀, Finset.mem_insert_self k₀ S'⟩, ?_⟩
          rw [hf_eq_k₀ ⟨k₀, Finset.mem_insert_self k₀ S'⟩ rfl]
          exact hk
    have hdisj_k₀ : ∀ l : S', Disjoint ((T k₀).map fk₀).edgeSet ((T l).map (f' l)).edgeSet := by
      intro l
      rw [Set.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeSet] at he1 he2
        have hH := hfk₀_le he1
        rw [SimpleGraph.sdiff_adj] at hH
        exact hH.2 (SimpleGraph.iSup_adj.mpr ⟨l, he2⟩)
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro k
      by_cases h : k.1 = k₀
      · rcases k with ⟨k, hk⟩
        subst h
        simpa only [f, ↓reduceDIte] using hfk₀_inj
      · simpa only [f, dif_neg h] using hf'_inj ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left h⟩
    · intro k l hkl
      by_cases hk : k.1 = k₀
      · have hl : l.1 ≠ k₀ := by omega
        rw [hf_eq_k₀ k hk, hf_eq_S' l hl]
        exact hdisj_k₀ ⟨l.1, (Finset.mem_insert.mp l.2).resolve_left hl⟩
      · by_cases hl : l.1 = k₀
        · rw [hf_eq_S' k hk, hf_eq_k₀ l hl]
          exact (hdisj_k₀ ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left hk⟩).symm
        · rw [hf_eq_S' k hk, hf_eq_S' l hl]
          exact hf'_disj ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left hk⟩
            ⟨l.1, (Finset.mem_insert.mp l.2).resolve_left hl⟩ hkl
    · rw [hsup_eq]
      intro u v huv
      rcases SimpleGraph.sup_adj.mp huv with h1 | h2
      · exact hf'_le h1
      · exact (SimpleGraph.sdiff_adj.mp (hfk₀_le h2)).1
    · intro v
      rw [hsup_eq, hcard_ins]
      calc (P' ⊔ (T k₀).map fk₀).degree v
          ≤ P'.degree v + ((T k₀).map fk₀).degree v := degree_sup_le P' _ v
        _ ≤ d * S'.card + (T k₀).maxDegree := Nat.add_le_add (hf'_deg v) (degree_map_le_maxDegree (T k₀) hfk₀_inj v)
        _ ≤ d * S'.card + d := Nat.add_le_add_left hk₀_T.2 _
        _ = d * (S'.card + 1) := by ring

-- ============================================================================
-- MODULE 6: Parity handshaking and single-leaf shift parity flipping
-- ============================================================================

private lemma even_card_odd_degree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Even (Finset.univ.filter (fun v : V => Odd (G.degree v))).card := by
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hmod : (∑ v : V, G.degree v) % 2 = 0 := by omega
  have hsum_mod : (∑ v : V, G.degree v) % 2 =
      ((Finset.univ.filter (fun v : V => Odd (G.degree v))).card) % 2 := by
    have hsplit : ∑ v : V, G.degree v =
        (∑ v ∈ Finset.univ.filter (fun v : V => Odd (G.degree v)), G.degree v) +
        (∑ v ∈ Finset.univ.filter (fun v : V => ¬ Odd (G.degree v)), G.degree v) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V => Odd (G.degree v)) _).symm
    have heven_sum : 2 ∣ ∑ v ∈ Finset.univ.filter (fun v : V => ¬ Odd (G.degree v)), G.degree v := by
      apply Finset.dvd_sum
      intro v hv
      have hne := (Finset.mem_filter.mp hv).2
      rcases Nat.even_or_odd (G.degree v) with ⟨q, hq⟩ | ho
      · exact ⟨q, by omega⟩
      · exact absurd ho hne
    have hodd_sum : (∑ v ∈ Finset.univ.filter (fun v : V => Odd (G.degree v)), G.degree v) % 2 =
        (Finset.univ.filter (fun v : V => Odd (G.degree v))).card % 2 := by
      have h1 : ∀ s : Finset V, (∀ v ∈ s, Odd (G.degree v)) →
          (∑ v ∈ s, G.degree v) % 2 = s.card % 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hs
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
          have ha_odd := hs a (Finset.mem_insert_self a s)
          have hs_odd : ∀ v ∈ s, Odd (G.degree v) := fun v hv => hs v (Finset.mem_insert_of_mem hv)
          have hih := ih hs_odd
          rcases ha_odd with ⟨q, hq⟩
          omega
      exact h1 _ (fun v hv => (Finset.mem_filter.mp hv).2)
    obtain ⟨q, hq⟩ := heven_sum
    omega
  rw [even_iff_two_dvd]
  omega

private lemma leaf_shift_packing {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset ℕ)
    (T : (k : ℕ) → SimpleGraph (Fin k))
    (f : (k : S) → Fin k → Fin n)
    (hf_inj : ∀ k : S, Function.Injective (f k))
    (hf_disj : ∀ k l : S, (k : ℕ) < (l : ℕ) →
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet)
    (hP_le : (⨆ k : S, (T k).map (f k)) ≤ G)
    (k₀ : S) (l p : Fin k₀.1) (hl_deg : (T k₀.1).degree l = 1) (hlp : (T k₀.1).Adj l p)
    (w : Fin n) (hw_range : w ∉ Set.range (f k₀))
    (hw_adj : (G \ (⨆ k : S, (T k).map (f k))).Adj (f k₀ p) w) :
    ∃ f' : (k : S) → Fin k → Fin n,
      (∀ k : S, Function.Injective (f' k)) ∧
      (∀ k l : S, (k : ℕ) < (l : ℕ) →
        Disjoint ((T k).map (f' k)).edgeSet ((T l).map (f' l)).edgeSet) ∧
      let P := ⨆ k : S, (T k).map (f k)
      let P' := ⨆ k : S, (T k).map (f' k)
      P' ≤ G ∧
      P'.degree (f k₀ l) + 1 = P.degree (f k₀ l) ∧
      P'.degree w = P.degree w + 1 ∧
      (∀ v : Fin n, v ≠ f k₀ l → v ≠ w → P'.degree v = P.degree v) ∧
      (∀ v : Fin n, (G \ P').degree v ≤ (G \ P).degree v + 1) := by
  let P : SimpleGraph (Fin n) := ⨆ k : S, (T k).map (f k)
  obtain ⟨p', _, hp'_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl_deg
  have huniq : ∀ x : Fin k₀.1, (T k₀.1).Adj l x → x = p :=
    fun x hx => (hp'_uniq x hx).trans (hp'_uniq p hlp).symm
  have hpl : p ≠ l := hlp.ne.symm
  let fk₀' : Fin k₀.1 → Fin n := fun x => if x = l then w else f k₀ x
  have hfk₀'_inj : Function.Injective fk₀' := by
    intro a b hab
    dsimp only [fk₀'] at hab
    by_cases ha : a = l <;> by_cases hb : b = l
    · exact ha.trans hb.symm
    · rw [if_pos ha, if_neg hb] at hab
      exact absurd ⟨b, hab.symm⟩ hw_range
    · rw [if_neg ha, if_pos hb] at hab
      exact absurd ⟨a, hab⟩ hw_range
    · rw [if_neg ha, if_neg hb] at hab
      exact hf_inj k₀ hab
  have hfk₀'_adj_iff : ∀ u v : Fin n,
      ((T k₀.1).map fk₀').Adj u v ↔
        (((T k₀.1).map (f k₀)).Adj u v ∧ s(u, v) ≠ s(f k₀ p, f k₀ l)) ∨
        s(u, v) = s(f k₀ p, w) := by
    intro u v
    constructor
    · rintro ⟨_, a, b, hab, rfl, rfl⟩
      by_cases ha : a = l
      · subst ha
        have hbp : b = p := huniq b hab
        subst hbp
        right
        simp only [fk₀', ↓reduceIte, if_neg hpl, Sym2.eq_swap]
      · by_cases hb : b = l
        · subst hb
          have hap : a = p := huniq a hab.symm
          subst hap
          right
          simp only [fk₀', if_neg hpl, ↓reduceIte]
        · left
          simp only [fk₀', if_neg ha, if_neg hb]
          refine ⟨⟨(hf_inj k₀).ne hab.ne, a, b, hab, rfl, rfl⟩, ?_⟩
          intro hsym
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hb (hf_inj k₀ h2)
          · exact ha (hf_inj k₀ h1)
    · rintro (⟨⟨_, a, b, hab, rfl, rfl⟩, hne⟩ | hsym)
      · have ha : a ≠ l := by
          intro hal; subst hal
          have hbp := huniq b hab; subst hbp
          exact hne Sym2.eq_swap
        have hb : b ≠ l := by
          intro hbl; subst hbl
          have hap := huniq a hab.symm; subst hap
          exact hne rfl
        refine ⟨(hf_inj k₀).ne hab.ne, a, b, hab, ?_, ?_⟩
        · simp only [fk₀', if_neg ha]
        · simp only [fk₀', if_neg hb]
      · rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨hw_adj.ne, p, l, hlp.symm, ?_, ?_⟩
          · simp only [fk₀', if_neg hpl]
          · simp only [fk₀', ↓reduceIte]
        · refine ⟨hw_adj.ne.symm, l, p, hlp, ?_, ?_⟩
          · simp only [fk₀', ↓reduceIte]
          · simp only [fk₀', if_neg hpl]
  let f' : (k : S) → Fin k → Fin n := fun k =>
    if h : k = k₀ then h ▸ fk₀' else f k
  have hf'_k₀ : (T k₀.1).map (f' k₀) = (T k₀.1).map fk₀' := by
    simp only [f', ↓reduceDIte]
  have hf'_ne : ∀ k : S, k ≠ k₀ → (T k.1).map (f' k) = (T k.1).map (f k) := by
    intro k hk
    simp only [f', dif_neg hk]
  have hf'_inj : ∀ k : S, Function.Injective (f' k) := by
    intro k
    by_cases h : k = k₀
    · subst h; simpa only [f', ↓reduceDIte] using hfk₀'_inj
    · simpa only [f', dif_neg h] using hf_inj k
  have hdisj_sym : ∀ k l : S, k ≠ l →
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet := by
    intro k l hne
    rcases lt_or_gt_of_ne (fun h => hne (Subtype.ext h)) with hlt | hgt
    · exact hf_disj k l hlt
    · exact (hf_disj l k hgt).symm
  have hnot_in_other : ∀ k : S, k ≠ k₀ → ¬ ((T k).map (f k)).Adj (f k₀ p) w := by
    intro k _ hadj
    exact (SimpleGraph.sdiff_adj.mp hw_adj).2 (SimpleGraph.iSup_adj.mpr ⟨k, hadj⟩)
  have hdisj' : ∀ k l : S, (k : ℕ) < (l : ℕ) →
      Disjoint ((T k).map (f' k)).edgeSet ((T l).map (f' l)).edgeSet := by
    intro k l hkl
    have hne : k ≠ l := fun h => by subst h; omega
    by_cases hk : k = k₀
    · subst hk
      rw [hf'_k₀, hf'_ne l hne.symm, Set.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeSet] at he1 he2
        rw [hfk₀'_adj_iff] at he1
        rcases he1 with ⟨he1', _⟩ | hsym
        · exact Set.disjoint_left.mp (hdisj_sym k l hne)
            (SimpleGraph.mem_edgeSet.mpr he1') (SimpleGraph.mem_edgeSet.mpr he2)
        · rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnot_in_other l hne.symm he2
          · exact hnot_in_other l hne.symm he2.symm
    · by_cases hl : l = k₀
      · subst hl
        rw [hf'_ne k hk, hf'_k₀, Set.disjoint_left]
        intro e he1 he2
        induction e using Sym2.ind with
        | _ u v =>
          simp only [SimpleGraph.mem_edgeSet] at he1 he2
          rw [hfk₀'_adj_iff] at he2
          rcases he2 with ⟨he2', _⟩ | hsym
          · exact Set.disjoint_left.mp (hdisj_sym k l hne)
              (SimpleGraph.mem_edgeSet.mpr he1) (SimpleGraph.mem_edgeSet.mpr he2')
          · rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnot_in_other k hk he1
            · exact hnot_in_other k hk he1.symm
      · rw [hf'_ne k hk, hf'_ne l hl]
        exact hf_disj k l hkl
  let P' : SimpleGraph (Fin n) := ⨆ k : S, (T k).map (f' k)
  have hP'_adj_iff : ∀ u v : Fin n,
      P'.Adj u v ↔ (P.Adj u v ∧ s(u, v) ≠ s(f k₀ p, f k₀ l)) ∨ s(u, v) = s(f k₀ p, w) := by
    intro u v
    simp only [P', P, SimpleGraph.iSup_adj]
    constructor
    · rintro ⟨k, hk⟩
      by_cases h : k = k₀
      · subst h
        rw [hf'_k₀, hfk₀'_adj_iff] at hk
        rcases hk with ⟨h1, h2⟩ | hsym
        · exact Or.inl ⟨⟨k, h1⟩, h2⟩
        · exact Or.inr hsym
      · rw [hf'_ne k h] at hk
        left
        refine ⟨⟨k, hk⟩, ?_⟩
        intro hsym
        have hk₀_adj : ((T k₀.1).map (f k₀)).Adj (f k₀ p) (f k₀ l) :=
          ⟨(hf_inj k₀).ne hpl, p, l, hlp.symm, rfl, rfl⟩
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Set.disjoint_left.mp (hdisj_sym k k₀ h)
            (SimpleGraph.mem_edgeSet.mpr hk) (SimpleGraph.mem_edgeSet.mpr hk₀_adj)
        · exact Set.disjoint_left.mp (hdisj_sym k k₀ h)
            (SimpleGraph.mem_edgeSet.mpr hk.symm) (SimpleGraph.mem_edgeSet.mpr hk₀_adj)
    · rintro (⟨⟨k, hk⟩, hne⟩ | hsym)
      · by_cases h : k = k₀
        · subst h
          refine ⟨k, ?_⟩
          rw [hf'_k₀, hfk₀'_adj_iff]
          exact Or.inl ⟨hk, hne⟩
        · refine ⟨k, ?_⟩
          rw [hf'_ne k h]
          exact hk
      · refine ⟨k₀, ?_⟩
        rw [hf'_k₀, hfk₀'_adj_iff]
        exact Or.inr hsym
  have hP'_le : P' ≤ G := by
    intro u v huv
    rw [hP'_adj_iff] at huv
    rcases huv with ⟨h1, _⟩ | hsym
    · exact hP_le h1
    · rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (SimpleGraph.sdiff_adj.mp hw_adj).1
      · exact (SimpleGraph.sdiff_adj.mp hw_adj).1.symm
  have hfl_ne_w : f k₀ l ≠ w := fun h => hw_range ⟨l, h⟩
  have hfp_ne_w : f k₀ p ≠ w := fun h => hw_range ⟨p, h⟩
  have hfp_ne_fl : f k₀ p ≠ f k₀ l := (hf_inj k₀).ne hpl
  have hP_fl_fp : P.Adj (f k₀ l) (f k₀ p) :=
    SimpleGraph.iSup_adj.mpr ⟨k₀, (hf_inj k₀).ne hlp.ne, l, p, hlp, rfl, rfl⟩
  have hnot_P_w_fp : ¬ P.Adj w (f k₀ p) :=
    fun h => (SimpleGraph.sdiff_adj.mp hw_adj).2 h.symm
  have hdeg_fl : P'.degree (f k₀ l) + 1 = P.degree (f k₀ l) := by
    have hnb : P'.neighborFinset (f k₀ l) = (P.neighborFinset (f k₀ l)).erase (f k₀ p) := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, hP'_adj_iff]
      constructor
      · rintro (⟨hP, hne⟩ | hsym)
        · refine ⟨fun hz => hne (by rw [hz, Sym2.eq_swap]), hP⟩
        · rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1.symm hfp_ne_fl
          · exact absurd h1 hfl_ne_w
      · rintro ⟨hz, hP⟩
        left
        refine ⟨hP, fun hsym => ?_⟩
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hfp_ne_fl h1.symm
        · exact hz h2
    rw [← P'.card_neighborFinset_eq_degree, hnb,
      Finset.card_erase_of_mem ((P.mem_neighborFinset _ _).mpr hP_fl_fp),
      P.card_neighborFinset_eq_degree]
    have hpos : 0 < P.degree (f k₀ l) := by
      rw [← P.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨f k₀ p, (P.mem_neighborFinset _ _).mpr hP_fl_fp⟩
    omega
  have hdeg_w : P'.degree w = P.degree w + 1 := by
    have hnb : P'.neighborFinset w = insert (f k₀ p) (P.neighborFinset w) := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hP'_adj_iff]
      constructor
      · rintro (⟨hP, _⟩ | hsym)
        · exact Or.inr hP
        · rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd h1.symm hfp_ne_w
          · exact Or.inl h2
      · rintro (rfl | hP)
        · right; exact Sym2.eq_swap
        · left
          refine ⟨hP, fun hsym => ?_⟩
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hfp_ne_w h1.symm
          · exact hfl_ne_w h1.symm
    rw [← P'.card_neighborFinset_eq_degree, hnb,
      Finset.card_insert_of_notMem (by rw [SimpleGraph.mem_neighborFinset]; exact hnot_P_w_fp),
      P.card_neighborFinset_eq_degree]
  have hdeg_other : ∀ v : Fin n, v ≠ f k₀ l → v ≠ w → P'.degree v = P.degree v := by
    intro v hv_fl hv_w
    by_cases hv_fp : v = f k₀ p
    · subst hv_fp
      have hnb : P'.neighborFinset (f k₀ p) =
          insert w ((P.neighborFinset (f k₀ p)).erase (f k₀ l)) := by
        ext z
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, hP'_adj_iff]
        constructor
        · rintro (⟨hP, hne⟩ | hsym)
          · right
            refine ⟨fun hz => hne (by rw [hz]), hP⟩
          · rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Or.inl h2
            · exact absurd h1 hfp_ne_w
        · rintro (rfl | ⟨hz, hP⟩)
          · right; rfl
          · left
            refine ⟨hP, fun hsym => ?_⟩
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hz h2
            · exact hfp_ne_fl h1
      have hw_not_er : w ∉ (P.neighborFinset (f k₀ p)).erase (f k₀ l) := by
        intro h
        have hP := (P.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase h)
        exact (SimpleGraph.sdiff_adj.mp hw_adj).2 hP
      rw [← P'.card_neighborFinset_eq_degree, hnb,
        Finset.card_insert_of_notMem hw_not_er,
        Finset.card_erase_of_mem ((P.mem_neighborFinset _ _).mpr hP_fl_fp.symm),
        P.card_neighborFinset_eq_degree]
      have hpos : 0 < P.degree (f k₀ p) := by
        rw [← P.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨f k₀ l, (P.mem_neighborFinset _ _).mpr hP_fl_fp.symm⟩
      omega
    · have hnb : P'.neighborFinset v = P.neighborFinset v := by
        ext z
        simp only [SimpleGraph.mem_neighborFinset, hP'_adj_iff]
        constructor
        · rintro (⟨hP, _⟩ | hsym)
          · exact hP
          · rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1 hv_fp
            · exact absurd h1 hv_w
        · intro hP
          left
          refine ⟨hP, fun hsym => ?_⟩
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hv_fp h1
          · exact hv_fl h1
      rw [← P'.card_neighborFinset_eq_degree, hnb, P.card_neighborFinset_eq_degree]
  refine ⟨f', hf'_inj, hdisj', hP'_le, hdeg_fl, hdeg_w, hdeg_other, ?_⟩
  intro v
  have h1 := degree_sdiff_eq G P hP_le v
  have h2 := degree_sdiff_eq G P' hP'_le v
  by_cases hfl : v = f k₀ l
  · subst hfl; omega
  · by_cases hw : v = w
    · subst hw; omega
    · have := hdeg_other v hfl hw; omega

end OMA.Erdos743BoundedDegree

theorem OMA.solution : type_of% @Erdos743.erdos_743.variants.bounded_degree := by
  exact h_todo
