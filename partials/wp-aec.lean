import OMAStatements.S_wp_aec
import Mathlib
-- Problem: Shelah's eventual categoricity conjecture for abstract elementary classes
-- Upstream: formal-conjectures :0 (declaration OMA.S_wp_aec.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.WpAec

universe w

open OMA.S_wp_aec FirstOrder Language Cardinal

lemma lsLe_aleph0_le {L : FirstOrder.Language.{w, w}} {K : AEC L} {lam : Cardinal.{w}}
    (h : K.LSLe lam) : ℵ₀ ≤ lam :=
  le_trans le_add_self h.1

lemma lsLe_card_le {L : FirstOrder.Language.{w, w}} {K : AEC L} {lam : Cardinal.{w}}
    (h : K.LSLe lam) : L.card ≤ lam :=
  le_trans le_self_add h.1

lemma vacuous_lt_aleph0 {lam : Cardinal.{w}} (hlam : lam < ℵ₀) :
    ∃ μ : Cardinal.{w},
      ∀ (L : FirstOrder.Language.{w, w}) (K : AEC L), K.LSLe lam →
      (∃ κ, μ < κ ∧ K.Categorical κ) → ∀ κ, μ < κ → K.Categorical κ := by
  refine ⟨0, fun L K hLS => ?_⟩
  exact False.elim ((not_le_of_gt hlam) (lsLe_aleph0_le hLS))

lemma strong_refl {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {M : Type w} [L.Structure M] (hM : K.mem M) :
    K.strong (Embedding.refl L M) :=
  K.strong_equiv (FirstOrder.Language.Equiv.refl L M) hM

lemma strong_comp_equiv_left {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {M₁ M₂ N : Type w} [L.Structure M₁] [L.Structure M₂] [L.Structure N]
    (e : M₁ ≃[L] M₂) (f : M₂ ↪[L] N) :
    K.strong (f.comp e.toEmbedding) ↔ K.strong f := by
  constructor
  · intro h
    have hM₁ : K.mem M₁ := (K.mem_of_strong _ h).1
    have hM₂ : K.mem M₂ := K.mem_of_equiv hM₁ e
    have hinv : K.strong e.symm.toEmbedding := K.strong_equiv e.symm hM₂
    have hcomp := K.strong_comp e.symm.toEmbedding (f.comp e.toEmbedding) hinv h
    convert hcomp using 1
    ext x
    simp
  · intro h
    have hM₂ : K.mem M₂ := (K.mem_of_strong _ h).1
    have hM₁ : K.mem M₁ := K.mem_of_equiv hM₂ e.symm
    exact K.strong_comp e.toEmbedding f (K.strong_equiv e hM₁) h

lemma strong_comp_equiv_right {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {M N₁ N₂ : Type w} [L.Structure M] [L.Structure N₁] [L.Structure N₂]
    (f : M ↪[L] N₁) (e : N₁ ≃[L] N₂) :
    K.strong (e.toEmbedding.comp f) ↔ K.strong f := by
  constructor
  · intro h
    have hN₂ : K.mem N₂ := (K.mem_of_strong _ h).2
    have hinv : K.strong e.symm.toEmbedding := K.strong_equiv e.symm hN₂
    have hcomp := K.strong_comp (e.toEmbedding.comp f) e.symm.toEmbedding h hinv
    convert hcomp using 1
    ext x
    simp
  · intro h
    have hN₁ : K.mem N₁ := (K.mem_of_strong _ h).2
    exact K.strong_comp f e.toEmbedding h (K.strong_equiv e hN₁)

lemma strong_iff_of_square {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {M M' N N' : Type w} [L.Structure M] [L.Structure M'] [L.Structure N] [L.Structure N']
    (f : M ↪[L] N) (g : M' ↪[L] N') (eM : M ≃[L] M') (eN : N ≃[L] N')
    (hsq : g.comp eM.toEmbedding = eN.toEmbedding.comp f) :
    K.strong f ↔ K.strong g := by
  rw [← strong_comp_equiv_right K f eN, ← hsq, strong_comp_equiv_left K eM g]

lemma mem_top_iff {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {N : Type w} [L.Structure N] :
    K.mem ↥(⊤ : L.Substructure N) ↔ K.mem N :=
  ⟨fun h => K.mem_of_equiv h Substructure.topEquiv,
   fun h => K.mem_of_equiv h Substructure.topEquiv.symm⟩

lemma strong_top_subtype {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {N : Type w} [L.Structure N] (hN : K.mem N) :
    K.strong (⊤ : L.Substructure N).subtype := by
  have htop : K.mem ↥(⊤ : L.Substructure N) := (mem_top_iff K).2 hN
  have heq : (⊤ : L.Substructure N).subtype = Substructure.topEquiv.toEmbedding := by
    ext x; rfl
  rw [heq]
  exact K.strong_equiv Substructure.topEquiv htop

lemma strong_inclusion_of_subtype {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {N : Type w} [L.Structure N] {S T : L.Substructure N} (hST : S ≤ T)
    (hS : K.strong S.subtype) (hT : K.strong T.subtype) :
    K.strong (Substructure.inclusion hST) := by
  apply K.coherence (Substructure.inclusion hST) T.subtype
    (K.mem_of_strong _ hS).1 (K.mem_of_strong _ hT).1 hT
  have hcomp : T.subtype.comp (Substructure.inclusion hST) = S.subtype := by
    ext x; rfl
  rw [hcomp]
  exact hS

lemma strong_inclusion_top_iff {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {N : Type w} [L.Structure N] {S : L.Substructure N} :
    K.strong (Substructure.inclusion (le_top : S ≤ ⊤)) ↔ K.strong S.subtype := by
  have heq : S.subtype = Substructure.topEquiv.toEmbedding.comp (Substructure.inclusion le_top) := by
    ext x; rfl
  rw [heq, strong_comp_equiv_right]

lemma coe_iSup_of_monotone {L : FirstOrder.Language.{w, w}}
    {U : Type w} [L.Structure U] {I : Type w} [LinearOrder I] [Nonempty I]
    (S : I → L.Substructure U) (hS : Monotone S) :
    ((⨆ i, S i : L.Substructure U) : Set U) = ⋃ i, (S i : Set U) := by
  let M : L.Substructure U :=
    { carrier := ⋃ i, (S i : Set U)
      fun_mem := by
        intro n f x hx
        cases n with
        | zero =>
          obtain ⟨i₀⟩ := ‹Nonempty I›
          refine Set.mem_iUnion.2 ⟨i₀, (S i₀).fun_mem f x ?_⟩
          intro k; exact Fin.elim0 k
        | succ m =>
          have hex : ∀ k : Fin (m + 1), ∃ i : I, x k ∈ S i := fun k => Set.mem_iUnion.1 (hx k)
          choose idx hidx using hex
          let imax : I := Finset.univ.sup' Finset.univ_nonempty idx
          refine Set.mem_iUnion.2 ⟨imax, (S imax).fun_mem f x ?_⟩
          intro k
          exact hS (Finset.le_sup' idx (Finset.mem_univ k)) (hidx k) }
  have hle : (⨆ i, S i) ≤ M := iSup_le (fun i x hx => Set.mem_iUnion.2 ⟨i, hx⟩)
  have hge : M ≤ ⨆ i, S i := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    exact le_iSup S i hi
  exact congrArg (fun T : L.Substructure U => (T : Set U)) (le_antisymm hle hge)

noncomputable def linearOrderOfWellOrder {α : Type w} (r : α → α → Prop) [hr : IsWellOrder α r] :
    LinearOrder α where
  le x y := r x y ∨ x = y
  lt x y := r x y
  le_refl x := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with hab | rfl
    · rcases hbc with hbc | rfl
      · exact Or.inl (trans_of r hab hbc)
      · exact Or.inl hab
    · exact hbc
  lt_iff_le_not_ge a b := by
    constructor
    · intro hab
      refine ⟨Or.inl hab, ?_⟩
      rintro (hba | rfl)
      · exact irrefl_of r _ (trans_of r hab hba)
      · exact irrefl_of r _ hab
    · rintro ⟨hab | rfl, hnot⟩
      · exact hab
      · exact False.elim (hnot (Or.inr rfl))
  le_antisymm a b hab hba := by
    rcases hab with hab | rfl
    · rcases hba with hba | rfl
      · exact False.elim (irrefl_of r a (trans_of r hab hba))
      · rfl
    · rfl
  le_total a b := by
    by_cases h1 : r a b
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : r b a
      · exact Or.inr (Or.inl h2)
      · exact Or.inl (Or.inr (hr.trichotomous a b h1 h2))
  toDecidableLE := Classical.decRel _

lemma exists_strong_chain {L : FirstOrder.Language.{w, w}} (K : AEC L) {lam : Cardinal.{w}}
    (hLS : K.LSLe lam) {N : Type w} [L.Structure N] (hN : K.mem N)
    (hlam : lam < #N) (A : Set N) (hA : #A < #N) :
    ∃ (inst : LinearOrder N) (_ : Nonempty N) (S : N → L.Substructure N),
      Monotone S ∧
      (⨆ i, S i) = ⊤ ∧
      (∀ i, A ⊆ S i) ∧
      (∀ i, K.strong (S i).subtype) ∧
      (∀ i, #(S i) < #N) := by
  have hinfN : ℵ₀ ≤ #N := le_trans (lsLe_aleph0_le hLS) (le_of_lt hlam)
  have hposN : (0 : Cardinal.{w}) < #N := lt_of_lt_of_le Cardinal.aleph0_pos hinfN
  have hneN : Nonempty N := Cardinal.mk_ne_zero_iff.1 (ne_of_gt hposN)
  obtain ⟨r, hr, htype⟩ := Cardinal.exists_ord_eq N
  let instWO : IsWellOrder N r := hr
  let instLO : LinearOrder N := @linearOrderOfWellOrder N r instWO
  let cap : N → Cardinal.{w} := fun i => #A + lam + #{k : N // instLO.le k i}
  have hcap_inf : ∀ i : N, ℵ₀ ≤ cap i := fun i =>
    le_trans (lsLe_aleph0_le hLS) (le_trans le_add_self le_self_add)
  have hcap_mono : ∀ {j i : N}, instLO.le j i → cap j ≤ cap i := by
    intro j i hji
    exact add_le_add le_rfl (Cardinal.mk_le_mk_of_subset (fun k hk => instLO.le_trans k j i hk hji))
  let step : ∀ i : N, (∀ j : N, r j i →
      { S : L.Substructure N // A ⊆ S ∧ j ∈ S ∧ K.strong S.subtype ∧ #S ≤ cap j }) →
      { S : L.Substructure N // A ⊆ S ∧ i ∈ S ∧ K.strong S.subtype ∧ #S ≤ cap i } :=
    fun i rec => by
      let B : Set N := A ∪ {i} ∪ ⋃ (j : {j : N // r j i}), ((rec j.1 j.2).1 : Set N)
      have hex := hLS.2 N hN B
      refine ⟨Classical.choose hex, ?_, ?_, ?_, ?_⟩
      · intro x hx
        exact (Classical.choose_spec hex).1 (Or.inl (Or.inl hx))
      · exact (Classical.choose_spec hex).1 (Or.inl (Or.inr rfl))
      · exact (Classical.choose_spec hex).2.1
      · have hcard := (Classical.choose_spec hex).2.2
        have hinf : ℵ₀ ≤ cap i := hcap_inf i
        have hA_le : #A ≤ cap i := le_trans le_self_add le_self_add
        have hlam_le : lam ≤ cap i := le_trans le_add_self le_self_add
        have hsing_le : #({i} : Set N) ≤ cap i := by
          rw [Cardinal.mk_singleton]
          exact le_trans (le_of_lt Cardinal.one_lt_aleph0) hinf
        have hlt_le : #{j : N // r j i} ≤ cap i :=
          le_trans (Cardinal.mk_le_mk_of_subset (fun j hj => Or.inl hj)) le_add_self
        have hU_le : #(⋃ (j : {j : N // r j i}), ((rec j.1 j.2).1 : Set N)) ≤ cap i := by
          refine le_trans (Cardinal.mk_iUnion_le_sum_mk) ?_
          have hsum : Cardinal.sum (fun j : {j : N // r j i} => #((rec j.1 j.2).1 : Set N)) ≤
              Cardinal.sum (fun _ : {j : N // r j i} => cap i) :=
            Cardinal.sum_le_sum _ _ (fun j =>
              le_trans (rec j.1 j.2).2.2.2.2 (hcap_mono (Or.inl j.2)))
          refine le_trans hsum ?_
          rw [Cardinal.sum_const']
          exact le_trans (mul_le_mul' hlt_le le_rfl) (le_of_eq (Cardinal.mul_eq_self hinf))
        have hB_le : #B ≤ cap i := by
          have h1 : #((A ∪ {i} : Set N)) ≤ cap i :=
            le_trans (Cardinal.mk_union_le A ({i} : Set N))
              (le_trans (add_le_add hA_le hsing_le) (le_of_eq (Cardinal.add_eq_self hinf)))
          exact le_trans (Cardinal.mk_union_le (A ∪ {i}) _)
            (le_trans (add_le_add h1 hU_le) (le_of_eq (Cardinal.add_eq_self hinf)))
        exact le_trans hcard
          (le_trans (add_le_add hB_le hlam_le) (le_of_eq (Cardinal.add_eq_self hinf)))
  let F := hr.wf.fix step
  let S : N → L.Substructure N := fun i => (F i).1
  have hS_mono : ∀ {j i : N}, instLO.le j i → S j ≤ S i := by
    intro j i hji
    rcases hji with hlt | rfl
    · intro x hx
      have hfix : F i = step i (fun y _ => F y) := WellFounded.fix_eq hr.wf step i
      change x ∈ (F i).1
      rw [hfix]
      have hB := Classical.choose_spec (hLS.2 N hN
        (A ∪ {i} ∪ ⋃ (j : {j : N // r j i}), ((F j.1).1 : Set N)))
      exact hB.1 (Or.inr (Set.mem_iUnion.2 ⟨⟨j, hlt⟩, hx⟩))
    · exact le_rfl
  have hS_top : (⨆ i, S i) = ⊤ := by
    refine top_unique (fun x _ => ?_)
    exact le_iSup S x (F x).2.2.1
  have hS_card : ∀ i, #(S i) < #N := by
    intro i
    refine lt_of_le_of_lt (F i).2.2.2.2 ?_
    have hseg_lt : #{j : N // r j i} < #N := by
      have hord_lt : Ordinal.typein r i < (#N).ord := by
        rw [htype]
        exact Ordinal.typein_lt_type r i
      have hcard_lt : (Ordinal.typein r i).card < #N := Cardinal.lt_ord.1 hord_lt
      simpa [Ordinal.card_typein] using hcard_lt
    have hle_lt : #{k : N // instLO.le k i} < #N := by
      have hsub : {k : N | instLO.le k i} ⊆ {k : N | r k i} ∪ {i} := by
        intro k hk
        rcases hk with hlt | rfl
        · exact Or.inl hlt
        · exact Or.inr rfl
      refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) ?_
      refine lt_of_le_of_lt (Cardinal.mk_union_le _ _) ?_
      rw [Cardinal.mk_singleton]
      exact Cardinal.add_lt_of_lt hinfN hseg_lt (lt_of_lt_of_le Cardinal.one_lt_aleph0 hinfN)
    exact Cardinal.add_lt_of_lt hinfN (Cardinal.add_lt_of_lt hinfN hA hlam) hle_lt
  exact ⟨instLO, hneN, S, fun _ _ h => hS_mono h, hS_top, fun i => (F i).2.1, fun i => (F i).2.2.2.1, hS_card⟩

lemma embedding_corestrict {L : FirstOrder.Language.{w, w}} {M N : Type w}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) (S : L.Substructure N)
    (hS : Set.range f ⊆ S) :
    ∃ f₀ : M ↪[L] ↥S, S.subtype.comp f₀ = f := by
  refine ⟨{
    toFun := fun x => ⟨f x, hS ⟨x, rfl⟩⟩
    inj' := fun a b h => f.injective (congrArg Subtype.val h)
    map_fun' := fun fn x => by
      apply Subtype.ext
      exact f.map_fun fn x
    map_rel' := fun rel x => f.map_rel rel x }, ?_⟩
  ext x
  rfl

def mapSubstructure {L : FirstOrder.Language.{w, w}} {M N : Type w}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) (R : L.Substructure M) :
    L.Substructure N where
  carrier := f '' (R : Set M)
  fun_mem := by
    intro n fn x hx
    choose a ha hfa using hx
    refine ⟨FirstOrder.Language.Structure.funMap fn a, R.fun_mem fn a ha, ?_⟩
    rw [f.map_fun fn a]
    congr 1
    funext k
    exact hfa k

noncomputable def equivMapSubstructure {L : FirstOrder.Language.{w, w}} {M N : Type w}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) (R : L.Substructure M) :
    ↥R ≃[L] ↥(mapSubstructure f R) where
  toFun x := ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
  left_inv x := Subtype.ext (f.injective (Classical.choose_spec (⟨x.1, x.2, rfl⟩ : f x.1 ∈ mapSubstructure f R)).2)
  right_inv y := Subtype.ext (Classical.choose_spec y.2).2
  map_fun' fn x := Subtype.ext (f.map_fun fn (fun k => (x k).1))
  map_rel' rel x := f.map_rel rel (fun k => (x k).1)

lemma mapSubstructure_mono {L : FirstOrder.Language.{w, w}} {M N : Type w}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) {R₁ R₂ : L.Substructure M} (h : R₁ ≤ R₂) :
    mapSubstructure f R₁ ≤ mapSubstructure f R₂ :=
  Set.image_mono h

lemma mapSubstructure_subtype_comp {L : FirstOrder.Language.{w, w}} {M N : Type w}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) (R : L.Substructure M) :
    (mapSubstructure f R).subtype.comp (equivMapSubstructure f R).toEmbedding = f.comp R.subtype := by
  ext x
  rfl

/-- Shelah's small-determination theorem: an AEC with `LS(K) ≤ λ` is uniquely determined by its
membership and strong embeddings on structures of cardinality at most `λ`. -/
theorem aec_eq_of_small_eq {L : FirstOrder.Language.{w, w}} {K₁ K₂ : AEC L} {lam : Cardinal.{w}}
    (hLS₁ : K₁.LSLe lam) (hLS₂ : K₂.LSLe lam)
    (hmem : ∀ (M : Type w) [L.Structure M], #M ≤ lam → (K₁.mem M ↔ K₂.mem M))
    (hstr : ∀ {M N : Type w} [L.Structure M] [L.Structure N] (f : M ↪[L] N),
      #M ≤ lam → #N ≤ lam → (K₁.strong f ↔ K₂.strong f)) :
    (∀ (N : Type w) [L.Structure N], K₁.mem N ↔ K₂.mem N) ∧
    (∀ {M N : Type w} [L.Structure M] [L.Structure N] (f : M ↪[L] N), K₁.strong f ↔ K₂.strong f) := by
  have hind : ∀ κ : Cardinal.{w},
      (∀ (N : Type w) [L.Structure N], #N = κ → (K₁.mem N ↔ K₂.mem N)) ∧
      (∀ {M N : Type w} [L.Structure M] [L.Structure N] (f : M ↪[L] N), #N = κ →
        (K₁.strong f ↔ K₂.strong f)) := by
    intro κ
    induction κ using WellFoundedLT.induction with
    | _ κ ih =>
    by_cases hκ : κ ≤ lam
    · refine ⟨fun N _ hN => hmem N (hN ▸ hκ), fun f hN => ?_⟩
      have hM : #_ ≤ lam := le_trans (Cardinal.mk_le_of_injective f.injective) (hN ▸ hκ)
      exact hstr f hM (hN ▸ hκ)
    · push_neg at hκ
      have hmem_dir : ∀ {A B : AEC L}, A.LSLe lam →
          (∀ (N : Type w) [L.Structure N], #N < κ → (A.mem N → B.mem N)) →
          (∀ {M N : Type w} [L.Structure M] [L.Structure N] (f : M ↪[L] N), #N < κ →
            (A.strong f → B.strong f)) →
          ∀ (N : Type w) [L.Structure N], #N = κ → A.mem N → B.mem N := by
        intro A B hLSA ihM ihS N _ hN hAN
        have hpos : (0 : Cardinal.{w}) < #N := by
          rw [hN]
          exact lt_of_le_of_lt (lsLe_aleph0_le hLSA) hκ |>.trans_le' (le_of_lt Cardinal.aleph0_pos)
        obtain ⟨instLO, hneN, S, hSmono, hStop, _, hSstr, hScard⟩ :=
          exists_strong_chain A hLSA hAN (hN ▸ hκ) ∅ (by simpa using hpos)
        letI : LinearOrder N := instLO
        letI : Nonempty N := hneN
        have hBS : ∀ i, B.mem (S i) := fun i =>
          ihM (S i) (hN ▸ hScard i) (A.mem_of_strong _ (hSstr i)).1
        have hBinc : ∀ i j (h : i ≤ j), B.strong (Substructure.inclusion (hSmono h)) := fun i j h =>
          ihS _ (hN ▸ hScard j) (strong_inclusion_of_subtype A (hSmono h) (hSstr i) (hSstr j))
        have hch := B.chain N N S hSmono hBS hBinc
        have hBtop : B.mem ↥(⊤ : L.Substructure N) := by
          rw [← hStop]
          exact hch.1
        exact (mem_top_iff B).1 hBtop
      have hmem_κ : ∀ (N : Type w) [L.Structure N], #N = κ → (K₁.mem N ↔ K₂.mem N) := by
        intro N _ hN
        exact ⟨hmem_dir hLS₁ (fun _ _ h => ((ih _ h).1 _ rfl).1) (fun f h => ((ih _ h).2 f rfl).1) N hN,
               hmem_dir hLS₂ (fun _ _ h => ((ih _ h).1 _ rfl).2) (fun f h => ((ih _ h).2 f rfl).2) N hN⟩
      have hstr_lt_dir : ∀ {A B : AEC L}, A.LSLe lam →
          (∀ (N : Type w) [L.Structure N], #N < κ → (A.mem N → B.mem N)) →
          (∀ {M N : Type w} [L.Structure M] [L.Structure N] (f : M ↪[L] N), #N < κ →
            (A.strong f → B.strong f)) →
          ∀ {M N : Type w} [L.Structure M] [L.Structure N] (f : M ↪[L] N),
            #M < κ → #N = κ → A.strong f → B.strong f := by
        intro A B hLSA ihM ihS M N _ _ f hM hN hAf
        have hAN : A.mem N := (A.mem_of_strong f hAf).2
        have hAM : A.mem M := (A.mem_of_strong f hAf).1
        have hrg : #(Set.range f) < #N := by
          rw [Cardinal.mk_range_eq f f.injective, hN]
          exact hM
        obtain ⟨instLO, hneN, S, hSmono, hStop, hSA, hSstr, hScard⟩ :=
          exists_strong_chain A hLSA hAN (hN ▸ hκ) (Set.range f) hrg
        letI : LinearOrder N := instLO
        letI : Nonempty N := hneN
        obtain ⟨i₀⟩ := hneN
        obtain ⟨f₀, hf₀⟩ := embedding_corestrict f (S i₀) (hSA i₀)
        have hAf₀ : A.strong f₀ :=
          A.coherence f₀ (S i₀).subtype hAM (A.mem_of_strong _ (hSstr i₀)).1 (hSstr i₀)
            (hf₀ ▸ hAf)
        have hBf₀ : B.strong f₀ := ihS f₀ (hN ▸ hScard i₀) hAf₀
        have hBS : ∀ i, B.mem (S i) := fun i =>
          ihM (S i) (hN ▸ hScard i) (A.mem_of_strong _ (hSstr i)).1
        have hBinc : ∀ i j (h : i ≤ j), B.strong (Substructure.inclusion (hSmono h)) := fun i j h =>
          ihS _ (hN ▸ hScard j) (strong_inclusion_of_subtype A (hSmono h) (hSstr i) (hSstr j))
        have hch := B.chain N N S hSmono hBS hBinc
        have hBtop : B.strong (Substructure.inclusion (le_top : S i₀ ≤ ⊤)) := by
          have hi := hch.2.1 i₀
          have key : ∀ (T : L.Substructure N) (_ : T = ⊤) (h : S i₀ ≤ T),
              B.strong (Substructure.inclusion h) →
              B.strong (Substructure.inclusion (le_top : S i₀ ≤ ⊤)) := by
            intro T hT h hs
            subst hT
            exact hs
          exact key _ hStop _ hi
        have hBsub : B.strong (S i₀).subtype := (strong_inclusion_top_iff B).1 hBtop
        rw [← hf₀]
        exact B.strong_comp f₀ (S i₀).subtype hBf₀ hBsub
      have hstr_dir : ∀ {A B : AEC L}, A.LSLe lam →
          (∀ (N : Type w) [L.Structure N], #N = κ → (A.mem N → B.mem N)) →
          (∀ (N : Type w) [L.Structure N], #N < κ → (A.mem N → B.mem N)) →
          (∀ {M N : Type w} [L.Structure M] [L.Structure N] (f : M ↪[L] N), #N < κ →
            (A.strong f → B.strong f)) →
          ∀ {M N : Type w} [L.Structure M] [L.Structure N] (f : M ↪[L] N),
            #N = κ → A.strong f → B.strong f := by
        intro A B hLSA hMeq ihM ihS M N _ _ f hN hAf
        have hMle : #M ≤ κ := hN ▸ Cardinal.mk_le_of_injective f.injective
        rcases lt_or_eq_of_le hMle with hMlt | hMeqM
        · exact hstr_lt_dir hLSA ihM ihS f hMlt hN hAf
        · have hAM : A.mem M := (A.mem_of_strong f hAf).1
          have hAN : A.mem N := (A.mem_of_strong f hAf).2
          have hBN : B.mem N := hMeq N hN hAN
          have hposM : (0 : Cardinal.{w}) < #M := by
            rw [hMeqM]
            exact lt_of_le_of_lt (lsLe_aleph0_le hLSA) hκ |>.trans_le' (le_of_lt Cardinal.aleph0_pos)
          obtain ⟨instLO, hneM, R, hRmono, hRtop, _, hRstr, hRcard⟩ :=
            exists_strong_chain A hLSA hAM (hMeqM ▸ hκ) ∅ (by simpa using hposM)
          letI : LinearOrder M := instLO
          letI : Nonempty M := hneM
          let S : M → L.Substructure N := fun i => mapSubstructure f (R i)
          have hSmono : Monotone S := fun _ _ h => mapSubstructure_mono f (hRmono h)
          have hScard : ∀ i, #(S i) < κ := by
            intro i
            have hce : #(S i) = #(R i) := Cardinal.mk_congr (equivMapSubstructure f (R i)).toEquiv.symm
            rw [hce, ← hMeqM]
            exact hRcard i
          have hASsub : ∀ i, A.strong (S i).subtype := by
            intro i
            have hcomp : A.strong (f.comp (R i).subtype) := A.strong_comp _ _ (hRstr i) hAf
            rw [← mapSubstructure_subtype_comp f (R i), strong_comp_equiv_left] at hcomp
            exact hcomp
          have hBSsub : ∀ i, B.strong (S i).subtype := fun i =>
            hstr_lt_dir hLSA ihM ihS (S i).subtype (hScard i) hN (hASsub i)
          have hBS : ∀ i, B.mem (S i) := fun i => (B.mem_of_strong _ (hBSsub i)).1
          have hBinc : ∀ i j (h : i ≤ j), B.strong (Substructure.inclusion (hSmono h)) := fun i j h =>
            ihS _ (hScard j) (strong_inclusion_of_subtype A (hSmono h) (hASsub i) (hASsub j))
          have hch := B.chain N M S hSmono hBS hBinc
          have hBsup_top := hch.2.2 ⊤ ((mem_top_iff B).2 hBN) (fun i =>
            ⟨le_top, (strong_inclusion_top_iff B).2 (hBSsub i)⟩)
          obtain ⟨hle_top, hBsup_inc⟩ := hBsup_top
          have hBsup_sub : B.strong (⨆ i, S i).subtype :=
            (strong_inclusion_top_iff B).1 hBsup_inc
          have hsup_eq_range : ((⨆ i, S i : L.Substructure N) : Set N) = Set.range f := by
            rw [coe_iSup_of_monotone S hSmono]
            ext y
            simp only [Set.mem_iUnion, Set.mem_range]
            constructor
            · rintro ⟨i, a, _, rfl⟩
              exact ⟨a, rfl⟩
            · rintro ⟨a, rfl⟩
              have ha : a ∈ ((⨆ i, R i : L.Substructure M) : Set M) := by
                rw [hRtop]
                trivial
              rw [coe_iSup_of_monotone R hRmono, Set.mem_iUnion] at ha
              obtain ⟨i, hi⟩ := ha
              exact ⟨i, a, hi, rfl⟩
          let heq_range : M ≃[L] ↥(⨆ i, S i) :=
            { toFun := fun a => ⟨f a, by rw [← SetLike.mem_coe, hsup_eq_range]; exact ⟨a, rfl⟩⟩
              invFun := fun y =>
                Classical.choose (show y.1 ∈ Set.range f by rw [← hsup_eq_range]; exact y.2)
              left_inv := fun a =>
                f.injective (Classical.choose_spec (show f a ∈ Set.range f from ⟨a, rfl⟩))
              right_inv := fun y =>
                Subtype.ext (Classical.choose_spec (show y.1 ∈ Set.range f by rw [← hsup_eq_range]; exact y.2))
              map_fun' := fun fn x => Subtype.ext (f.map_fun fn x)
              map_rel' := fun rel x => f.map_rel rel x }
          have hf_eq : f = (⨆ i, S i).subtype.comp heq_range.toEmbedding := by
            ext x; rfl
          rw [hf_eq, strong_comp_equiv_left]
          exact hBsup_sub
      refine ⟨hmem_κ, fun f hN => ?_⟩
      exact ⟨hstr_dir hLS₁ (fun _ _ h => (hmem_κ _ h).1) (fun _ _ h => ((ih _ h).1 _ rfl).1)
                (fun g h => ((ih _ h).2 g rfl).1) f hN,
             hstr_dir hLS₂ (fun _ _ h => (hmem_κ _ h).2) (fun _ _ h => ((ih _ h).1 _ rfl).2)
                (fun g h => ((ih _ h).2 g rfl).2) f hN⟩
  exact ⟨fun N _ => (hind #N).1 N rfl, fun f => (hind #_).2 f rfl⟩

structure LangEquiv (L₁ L₂ : FirstOrder.Language.{w, w}) where
  funEquiv : ∀ n, L₁.Functions n ≃ L₂.Functions n
  relEquiv : ∀ n, L₁.Relations n ≃ L₂.Relations n

def LangEquiv.symm {L₁ L₂ : FirstOrder.Language.{w, w}} (e : LangEquiv L₁ L₂) :
    LangEquiv L₂ L₁ where
  funEquiv n := (e.funEquiv n).symm
  relEquiv n := (e.relEquiv n).symm

lemma LangEquiv.card_eq {L₁ L₂ : FirstOrder.Language.{w, w}} (e : LangEquiv L₁ L₂) :
    L₁.card = L₂.card :=
  Cardinal.mk_congr (Equiv.sumCongr (Equiv.sigmaCongrRight e.funEquiv)
    (Equiv.sigmaCongrRight e.relEquiv))

def transportStruct {L₁ L₂ : FirstOrder.Language.{w, w}} (e : LangEquiv L₁ L₂)
    {M : Type w} (s : L₁.Structure M) : L₂.Structure M where
  funMap f x := @Structure.funMap L₁ M s _ ((e.funEquiv _).symm f) x
  RelMap r x := @Structure.RelMap L₁ M s _ ((e.relEquiv _).symm r) x

def transportEmb {L₁ L₂ : FirstOrder.Language.{w, w}} (e : LangEquiv L₁ L₂)
    {M N : Type w} {sM : L₁.Structure M} {sN : L₁.Structure N}
    (f : @FirstOrder.Language.Embedding L₁ M N sM sN) :
    @FirstOrder.Language.Embedding L₂ M N (transportStruct e sM) (transportStruct e sN) :=
  letI : L₂.Structure M := transportStruct e sM
  letI : L₂.Structure N := transportStruct e sN
  { toFun := f
    inj' := f.injective
    map_fun' := fun fn x => f.map_fun ((e.funEquiv _).symm fn) x
    map_rel' := fun rel x => f.map_rel ((e.relEquiv _).symm rel) x }

def transportEquiv {L₁ L₂ : FirstOrder.Language.{w, w}} (e : LangEquiv L₁ L₂)
    {M N : Type w} {sM : L₁.Structure M} {sN : L₁.Structure N}
    (f : @FirstOrder.Language.Equiv L₁ M N sM sN) :
    @FirstOrder.Language.Equiv L₂ M N (transportStruct e sM) (transportStruct e sN) :=
  letI : L₂.Structure M := transportStruct e sM
  letI : L₂.Structure N := transportStruct e sN
  { toFun := f
    invFun := f.symm
    left_inv := f.left_inv
    right_inv := f.right_inv
    map_fun' := fun fn x => f.map_fun ((e.funEquiv _).symm fn) x
    map_rel' := fun rel x => f.map_rel ((e.relEquiv _).symm rel) x }

def transportSub {L₁ L₂ : FirstOrder.Language.{w, w}} (e : LangEquiv L₁ L₂)
    {U : Type w} {sU : L₁.Structure U} (S : @FirstOrder.Language.Substructure L₁ U sU) :
    @FirstOrder.Language.Substructure L₂ U (transportStruct e sU) :=
  letI : L₂.Structure U := transportStruct e sU
  { carrier := S.carrier
    fun_mem := fun fn x hx => S.fun_mem ((e.funEquiv _).symm fn) x hx }

lemma transportStruct_symm {L₁ L₂ : FirstOrder.Language.{w, w}} (e : LangEquiv L₁ L₂)
    {M : Type w} (s : L₁.Structure M) :
    transportStruct e.symm (transportStruct e s) = s := by
  cases s
  unfold transportStruct LangEquiv.symm
  congr 1
  · funext n f x
    simp
  · funext n r x
    simp

def transportAEC {L₁ L₂ : FirstOrder.Language.{w, w}} (e : LangEquiv L₁ L₂) (K : AEC L₁) :
    AEC L₂ where
  mem M sM := @K.mem M (transportStruct e.symm sM)
  strong {M N} sM sN f :=
    @K.strong M N (transportStruct e.symm sM) (transportStruct e.symm sN) (transportEmb e.symm f)
  mem_of_strong := @fun M N sM sN f hf =>
    @AEC.mem_of_strong L₁ K M N (transportStruct e.symm sM) (transportStruct e.symm sN)
      (transportEmb e.symm f) hf
  mem_of_equiv := @fun M N sM sN hM eqv =>
    @AEC.mem_of_equiv L₁ K M N (transportStruct e.symm sM) (transportStruct e.symm sN) hM
      (transportEquiv e.symm eqv)
  strong_equiv := @fun M N sM sN eqv hM =>
    @AEC.strong_equiv L₁ K M N (transportStruct e.symm sM) (transportStruct e.symm sN)
      (transportEquiv e.symm eqv) hM
  strong_comp := @fun M N P sM sN sP f g hf hg =>
    @AEC.strong_comp L₁ K M N P (transportStruct e.symm sM) (transportStruct e.symm sN)
      (transportStruct e.symm sP) (transportEmb e.symm f) (transportEmb e.symm g) hf hg
  coherence := @fun M N P sM sN sP f g hM hN hg hgf =>
    @AEC.coherence L₁ K M N P (transportStruct e.symm sM) (transportStruct e.symm sN)
      (transportStruct e.symm sP) (transportEmb e.symm f) (transportEmb e.symm g) hM hN hg hgf
  chain U sU I instLO hneI S hS hmemS hstrS := by
    letI : L₁.Structure U := transportStruct e.symm sU
    let S' : I → L₁.Substructure U := fun i => transportSub e.symm (S i)
    have hS' : Monotone S' := fun _ _ h => hS h
    have hch := K.chain U I S' hS' hmemS hstrS
    have hsup_eq : (transportSub e.symm (⨆ i, S i)) = ⨆ i, S' i := by
      apply le_antisymm
      · change ((⨆ i, S i : L₂.Substructure U) : Set U) ≤ ((⨆ i, S' i : L₁.Substructure U) : Set U)
        rw [coe_iSup_of_monotone S hS, coe_iSup_of_monotone S' hS']
        rfl
      · exact iSup_le (fun i => le_iSup S i)
    refine ⟨?_, ?_, ?_⟩
    · have h1 := hch.1
      rw [← hsup_eq] at h1
      exact h1
    · intro i
      have h2 := hch.2.1 i
      have hinc : ∀ (A B : L₂.Substructure U) (h : A ≤ B),
          transportEmb e.symm (Substructure.inclusion h) =
          @Substructure.inclusion L₁ U (transportStruct e.symm sU)
            (transportSub e.symm A) (transportSub e.symm B) h := fun _ _ _ => rfl
      rw [hinc]
      clear hinc
      have key : ∀ (T : L₁.Substructure U) (_ : T = ⨆ i, S' i) (h : S' i ≤ T),
          K.strong (Substructure.inclusion h) := by
        intro T hT h
        subst hT
        exact h2
      exact key _ hsup_eq _
    · intro T hT hST
      have h3 := hch.2.2 (transportSub e.symm T) hT hST
      obtain ⟨h, hstr⟩ := h3
      have hle : (⨆ i, S i) ≤ T := by
        change (transportSub e.symm (⨆ i, S i)) ≤ transportSub e.symm T
        rw [hsup_eq]
        exact h
      refine ⟨hle, ?_⟩
      change @K.strong _ _ _ _ (@Substructure.inclusion L₁ U (transportStruct e.symm sU)
        (transportSub e.symm (⨆ i, S i)) (transportSub e.symm T) hle)
      have key : ∀ (V : L₁.Substructure U) (_ : V = ⨆ i, S' i)
          (hV : V ≤ transportSub e.symm T), K.strong (Substructure.inclusion hV) := by
        intro V hV hle'
        subst hV
        exact hstr
      exact key _ hsup_eq _

lemma transportAEC_lsLe {L₁ L₂ : FirstOrder.Language.{w, w}} (e : LangEquiv L₁ L₂)
    {K : AEC L₁} {lam : Cardinal.{w}} (hLS : K.LSLe lam) :
    (transportAEC e K).LSLe lam := by
  refine ⟨e.card_eq ▸ hLS.1, ?_⟩
  intro N sN hN A
  letI : L₁.Structure N := transportStruct e.symm sN
  obtain ⟨S, hAS, hSstr, hScard⟩ := hLS.2 N hN A
  let S₂ : L₂.Substructure N :=
    { carrier := S.carrier
      fun_mem := fun fn x hx => by
        have h := S.fun_mem ((e.funEquiv _).symm fn) x hx
        have h' : @Structure.funMap L₂ N sN _ (e.funEquiv _ ((e.funEquiv _).symm fn)) x
            ∈ S.carrier := h
        rw [Equiv.apply_symm_apply] at h'
        exact h' }
  refine ⟨S₂, hAS, ?_, hScard⟩
  exact hSstr

lemma transportAEC_categorical_iff {L₁ L₂ : FirstOrder.Language.{w, w}} (e : LangEquiv L₁ L₂)
    (K : AEC L₁) (κ : Cardinal.{w}) :
    (transportAEC e K).Categorical κ ↔ K.Categorical κ := by
  constructor
  · rintro ⟨⟨M, sM, hM, hcard⟩, huniq⟩
    refine ⟨⟨M, transportStruct e.symm sM, hM, hcard⟩, ?_⟩
    intro M₁ M₂ s₁ s₂ h₁ h₂ hc₁ hc₂
    have h₁' : @AEC.mem L₂ (transportAEC e K) M₁ (transportStruct e s₁) := by
      change @K.mem M₁ (transportStruct e.symm (transportStruct e s₁))
      rwa [transportStruct_symm]
    have h₂' : @AEC.mem L₂ (transportAEC e K) M₂ (transportStruct e s₂) := by
      change @K.mem M₂ (transportStruct e.symm (transportStruct e s₂))
      rwa [transportStruct_symm]
    obtain ⟨eqv⟩ := @huniq M₁ M₂ (transportStruct e s₁) (transportStruct e s₂) h₁' h₂' hc₁ hc₂
    have eqv₁ := transportEquiv e.symm eqv
    rw [transportStruct_symm, transportStruct_symm] at eqv₁
    exact ⟨eqv₁⟩
  · rintro ⟨⟨M, sM, hM, hcard⟩, huniq⟩
    refine ⟨⟨M, transportStruct e sM, ?_, hcard⟩, ?_⟩
    · change @K.mem M (transportStruct e.symm (transportStruct e sM))
      rwa [transportStruct_symm]
    · intro M₁ M₂ s₁ s₂ h₁ h₂ hc₁ hc₂
      obtain ⟨eqv⟩ := @huniq M₁ M₂ (transportStruct e.symm s₁) (transportStruct e.symm s₂) h₁ h₂ hc₁ hc₂
      have eqv₂ := transportEquiv e eqv
      have h1 : transportStruct e (transportStruct e.symm s₁) = s₁ := transportStruct_symm e.symm s₁
      have h2 : transportStruct e (transportStruct e.symm s₂) = s₂ := transportStruct_symm e.symm s₂
      rw [h1, h2] at eqv₂
      exact ⟨eqv₂⟩

abbrev CanonSpec (lam : Cardinal.{w}) : Type w :=
  (ℕ → Set lam.out) × (ℕ → Set lam.out)

def canonLang {lam : Cardinal.{w}} (c : CanonSpec lam) : FirstOrder.Language.{w, w} where
  Functions n := ↥(c.1 n)
  Relations n := ↥(c.2 n)

lemma exists_canonLang {lam : Cardinal.{w}} (L : FirstOrder.Language.{w, w}) (hL : L.card ≤ lam) :
    ∃ (c : CanonSpec lam), Nonempty (LangEquiv L (canonLang c)) := by
  have hfun : ∀ n, ∃ S : Set lam.out, Nonempty (L.Functions n ≃ ↥S) := by
    intro n
    have hle : #(L.Functions n) ≤ #lam.out := by
      rw [Cardinal.mk_out]
      have h1 : #(L.Functions n) ≤ #L.Symbols :=
        Cardinal.mk_le_of_injective (f := fun x : L.Functions n => (Sum.inl ⟨n, x⟩ : L.Symbols))
          (by intro a b h; simpa using h)
      exact le_trans h1 hL
    obtain ⟨f⟩ := (Cardinal.le_def _ _).1 hle
    exact ⟨Set.range f, ⟨Equiv.ofInjective f f.injective⟩⟩
  have hrel : ∀ n, ∃ S : Set lam.out, Nonempty (L.Relations n ≃ ↥S) := by
    intro n
    have hle : #(L.Relations n) ≤ #lam.out := by
      rw [Cardinal.mk_out]
      have h1 : #(L.Relations n) ≤ #L.Symbols :=
        Cardinal.mk_le_of_injective (f := fun x : L.Relations n => (Sum.inr ⟨n, x⟩ : L.Symbols))
          (by intro a b h; simpa using h)
      exact le_trans h1 hL
    obtain ⟨f⟩ := (Cardinal.le_def _ _).1 hle
    exact ⟨Set.range f, ⟨Equiv.ofInjective f f.injective⟩⟩
  choose F hF using hfun
  choose R hR using hrel
  refine ⟨(F, R), ⟨⟨fun n => Classical.choice (hF n), fun n => Classical.choice (hR n)⟩⟩⟩

structure SmallTrace (lam : Cardinal.{w}) (L₀ : FirstOrder.Language.{w, w}) : Type w where
  mem : ∀ (A : Set lam.out), L₀.Structure ↥A → Prop
  strong : ∀ (A B : Set lam.out) (sA : L₀.Structure ↥A) (sB : L₀.Structure ↥B),
    @FirstOrder.Language.Embedding L₀ ↥A ↥B sA sB → Prop

def smallTraceOf (lam : Cardinal.{w}) {L₀ : FirstOrder.Language.{w, w}} (K : AEC L₀) :
    SmallTrace lam L₀ where
  mem A sA := @K.mem ↥A sA
  strong A B sA sB f := @K.strong ↥A ↥B sA sB f

def equivPushStruct {L : FirstOrder.Language.{w, w}} {M N : Type w}
    (sM : L.Structure M) (e : M ≃ N) : L.Structure N where
  funMap f x := e (@Structure.funMap L M sM _ f (e.symm ∘ x))
  RelMap r x := @Structure.RelMap L M sM _ r (e.symm ∘ x)

def equivToLangEquiv {L : FirstOrder.Language.{w, w}} {M N : Type w}
    (sM : L.Structure M) (e : M ≃ N) :
    @FirstOrder.Language.Equiv L M N sM (equivPushStruct sM e) :=
  letI : L.Structure N := equivPushStruct sM e
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_fun' := fun f x => by
      change e (@Structure.funMap L M sM _ f x) = e (@Structure.funMap L M sM _ f (e.symm ∘ e ∘ x))
      congr 2
      funext k
      simp
    map_rel' := fun r x => by
      change @Structure.RelMap L M sM _ r (e.symm ∘ e ∘ x) ↔ @Structure.RelMap L M sM _ r x
      have h : e.symm ∘ e ∘ x = x := by funext k; simp
      rw [h] }

lemma aec_mem_iff_of_smallTrace_eq {lam : Cardinal.{w}} {L₀ : FirstOrder.Language.{w, w}}
    {K₁ K₂ : AEC L₀} (hLS₁ : K₁.LSLe lam) (hLS₂ : K₂.LSLe lam)
    (htr : smallTraceOf lam K₁ = smallTraceOf lam K₂) :
    ∀ (N : Type w) [L₀.Structure N], K₁.mem N ↔ K₂.mem N := by
  have hmem_tr : ∀ (A : Set lam.out) (sA : L₀.Structure ↥A), @K₁.mem ↥A sA ↔ @K₂.mem ↥A sA := by
    intro A sA
    have h := congrArg (fun t => t.mem A sA) htr
    exact iff_of_eq h
  have hstr_tr : ∀ (A B : Set lam.out) (sA : L₀.Structure ↥A) (sB : L₀.Structure ↥B)
      (f : @FirstOrder.Language.Embedding L₀ ↥A ↥B sA sB),
      @K₁.strong ↥A ↥B sA sB f ↔ @K₂.strong ↥A ↥B sA sB f := by
    intro A B sA sB f
    have h := congrArg (fun t => t.strong A B sA sB f) htr
    exact iff_of_eq h
  have hsmall_mem : ∀ (M : Type w) [L₀.Structure M], #M ≤ lam → (K₁.mem M ↔ K₂.mem M) := by
    intro M sM hM
    have hle : #M ≤ #lam.out := by rwa [Cardinal.mk_out]
    obtain ⟨emb⟩ := (Cardinal.le_def _ _).1 hle
    let A : Set lam.out := Set.range emb
    let e : M ≃ ↥A := Equiv.ofInjective emb emb.injective
    letI sA : L₀.Structure ↥A := equivPushStruct sM e
    let eL : M ≃[L₀] ↥A := equivToLangEquiv sM e
    exact ⟨fun h => K₂.mem_of_equiv ((hmem_tr A sA).1 (K₁.mem_of_equiv h eL)) eL.symm,
           fun h => K₁.mem_of_equiv ((hmem_tr A sA).2 (K₂.mem_of_equiv h eL)) eL.symm⟩
  have hsmall_str : ∀ {M N : Type w} [L₀.Structure M] [L₀.Structure N] (f : M ↪[L₀] N),
      #M ≤ lam → #N ≤ lam → (K₁.strong f ↔ K₂.strong f) := by
    intro M N sM sN f hM hN
    obtain ⟨embM⟩ := (Cardinal.le_def _ _).1 (show #M ≤ #lam.out by rwa [Cardinal.mk_out])
    obtain ⟨embN⟩ := (Cardinal.le_def _ _).1 (show #N ≤ #lam.out by rwa [Cardinal.mk_out])
    let A : Set lam.out := Set.range embM
    let B : Set lam.out := Set.range embN
    let eM : M ≃ ↥A := Equiv.ofInjective embM embM.injective
    let eN : N ≃ ↥B := Equiv.ofInjective embN embN.injective
    letI sA : L₀.Structure ↥A := equivPushStruct sM eM
    letI sB : L₀.Structure ↥B := equivPushStruct sN eN
    let eML : M ≃[L₀] ↥A := equivToLangEquiv sM eM
    let eNL : N ≃[L₀] ↥B := equivToLangEquiv sN eN
    let g : ↥A ↪[L₀] ↥B := eNL.toEmbedding.comp (f.comp eML.symm.toEmbedding)
    have hsq : g.comp eML.toEmbedding = eNL.toEmbedding.comp f := by
      ext x; simp [g]
    rw [strong_iff_of_square K₁ f g eML eNL hsq, strong_iff_of_square K₂ f g eML eNL hsq]
    exact hstr_tr A B sA sB g
  exact (aec_eq_of_small_eq hLS₁ hLS₂ hsmall_mem hsmall_str).1

lemma categorical_iff_of_mem_iff {L : FirstOrder.Language.{w, w}} {K₁ K₂ : AEC L}
    (hmem : ∀ (N : Type w) [L.Structure N], K₁.mem N ↔ K₂.mem N) (κ : Cardinal.{w}) :
    K₁.Categorical κ ↔ K₂.Categorical κ := by
  unfold AEC.Categorical
  simp_rw [hmem]

/-- Uniformity reduction: Shelah's eventual categoricity conjecture with a uniform threshold `μ(λ)`
reduces completely to per-AEC eventual categoricity. -/
theorem uniformity_reduction {lam : Cardinal.{w}}
    (hper : ∀ (L : FirstOrder.Language.{w, w}) (K : AEC L), K.LSLe lam →
      ∃ μ : Cardinal.{w}, (∃ κ, μ < κ ∧ K.Categorical κ) → ∀ κ, μ < κ → K.Categorical κ) :
    ∃ μ : Cardinal.{w},
      ∀ (L : FirstOrder.Language.{w, w}) (K : AEC L), K.LSLe lam →
      (∃ κ, μ < κ ∧ K.Categorical κ) → ∀ κ, μ < κ → K.Categorical κ := by
  classical
  let Idx : Type w := Σ (c : CanonSpec lam), SmallTrace lam (canonLang c)
  let μOf : Idx → Cardinal.{w} := fun idx =>
    if h : ∃ K : AEC (canonLang idx.1), K.LSLe lam ∧ smallTraceOf lam K = idx.2 then
      Classical.choose (hper (canonLang idx.1) (Classical.choose h) (Classical.choose_spec h).1)
    else 0
  refine ⟨Cardinal.sum μOf, ?_⟩
  intro L K hLS ⟨κ₀, hκ₀_gt, hcat₀⟩ κ hκ_gt
  obtain ⟨c, ⟨eL⟩⟩ := exists_canonLang L (lsLe_card_le hLS)
  let K' : AEC (canonLang c) := transportAEC eL K
  have hLS' : K'.LSLe lam := transportAEC_lsLe eL hLS
  let idx : Idx := ⟨c, smallTraceOf lam K'⟩
  have hex : ∃ K₀ : AEC (canonLang idx.1), K₀.LSLe lam ∧ smallTraceOf lam K₀ = idx.2 :=
    ⟨K', hLS', rfl⟩
  let K₀ : AEC (canonLang idx.1) := Classical.choose hex
  have hK₀_spec := Classical.choose_spec hex
  have hmem_iff : ∀ (N : Type w) [ (canonLang c).Structure N ], K'.mem N ↔ K₀.mem N :=
    aec_mem_iff_of_smallTrace_eq hLS' hK₀_spec.1 hK₀_spec.2.symm
  have hμ_le : μOf idx ≤ Cardinal.sum μOf := Cardinal.le_sum μOf idx
  have hμ_spec : (∃ κ, μOf idx < κ ∧ K₀.Categorical κ) → ∀ κ, μOf idx < κ → K₀.Categorical κ := by
    have hdef : μOf idx = Classical.choose (hper (canonLang idx.1) K₀ hK₀_spec.1) :=
      dif_pos hex
    rw [hdef]
    exact Classical.choose_spec (hper (canonLang idx.1) K₀ hK₀_spec.1)
  have hcat₀' : K₀.Categorical κ₀ :=
    (categorical_iff_of_mem_iff hmem_iff κ₀).1 ((transportAEC_categorical_iff eL K κ₀).2 hcat₀)
  have hcat' : K₀.Categorical κ :=
    hμ_spec ⟨κ₀, lt_of_le_of_lt hμ_le hκ₀_gt, hcat₀'⟩ κ (lt_of_le_of_lt hμ_le hκ_gt)
  exact (transportAEC_categorical_iff eL K κ).1 ((categorical_iff_of_mem_iff hmem_iff κ).2 hcat')

/-- Downward existence from the Loewenheim-Skolem axiom: below a member `N`, there is a member
of every cardinality `κ` with `lam ≤ κ ≤ #N`. -/
lemma exists_mem_card_of_le {L : FirstOrder.Language.{w, w}} (K : AEC L) {lam : Cardinal.{w}}
    (hLS : K.LSLe lam) {N : Type w} [L.Structure N] (hN : K.mem N)
    {κ : Cardinal.{w}} (hlam : lam ≤ κ) (hκ : κ ≤ #N) :
    ∃ (M : Type w) (_ : L.Structure M), K.mem M ∧ #M = κ := by
  obtain ⟨A, hA⟩ := Cardinal.le_mk_iff_exists_set.1 hκ
  obtain ⟨S, hAS, hstr, hcard⟩ := hLS.2 N hN A
  refine ⟨↥S, inferInstance, (K.mem_of_strong _ hstr).1, le_antisymm ?_ ?_⟩
  · calc #↥S ≤ #↥A + lam := hcard
      _ = κ + lam := by rw [hA]
      _ = κ := Cardinal.add_eq_left (le_trans (lsLe_aleph0_le hLS) hlam) hlam
  · rw [← hA]
    exact Cardinal.mk_le_mk_of_subset hAS

/-- If `K` is categorical in unboundedly many cardinals, it has a member of every cardinality
`κ ≥ lam` (existence half of categoricity on the tail above `lam`). -/
lemma exists_mem_card_of_unbounded {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {lam : Cardinal.{w}} (hLS : K.LSLe lam)
    (hunb : ∀ μ : Cardinal.{w}, ∃ κ, μ < κ ∧ K.Categorical κ)
    {κ : Cardinal.{w}} (hlam : lam ≤ κ) :
    ∃ (M : Type w) (_ : L.Structure M), K.mem M ∧ #M = κ := by
  obtain ⟨κ₀, hκ₀, ⟨⟨N, sN, hN, hcard⟩, _⟩⟩ := hunb κ
  exact @exists_mem_card_of_le L K lam hLS N sN hN κ hlam (by rw [hcard]; exact hκ₀.le)

/-- The Loewenheim-Skolem axiom gives a strong substructure of every cardinality `κ` with
`lam ≤ κ ≤ #N`. -/
lemma exists_strong_sub_card_of_le {L : FirstOrder.Language.{w, w}} (K : AEC L) {lam : Cardinal.{w}}
    (hLS : K.LSLe lam) {N : Type w} [L.Structure N] (hN : K.mem N)
    {κ : Cardinal.{w}} (hlam : lam ≤ κ) (hκ : κ ≤ #N) :
    ∃ S : L.Substructure N, K.strong S.subtype ∧ #S = κ := by
  obtain ⟨A, hA⟩ := Cardinal.le_mk_iff_exists_set.1 hκ
  obtain ⟨S, hAS, hstr, hcard⟩ := hLS.2 N hN A
  refine ⟨S, hstr, le_antisymm ?_ ?_⟩
  · calc #↥S ≤ #↥A + lam := hcard
      _ = κ + lam := by rw [hA]
      _ = κ := Cardinal.add_eq_left (le_trans (lsLe_aleph0_le hLS) hlam) hlam
  · rw [← hA]
    exact Cardinal.mk_le_mk_of_subset hAS

/-- Universality at a categoricity cardinal: a member of categorical cardinality `κ ≥ lam`
strongly embeds into every member of cardinality at least `κ`. -/
lemma strong_embedding_of_categorical {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {lam : Cardinal.{w}} (hLS : K.LSLe lam) {κ : Cardinal.{w}} (hlam : lam ≤ κ)
    (hcat : K.Categorical κ) {M N : Type w} [L.Structure M] [L.Structure N]
    (hM : K.mem M) (hN : K.mem N) (hMκ : #M = κ) (hκN : κ ≤ #N) :
    ∃ f : M ↪[L] N, K.strong f := by
  obtain ⟨S, hstr, hcard⟩ := exists_strong_sub_card_of_le K hLS hN hlam hκN
  obtain ⟨e⟩ := hcat.2 M ↥S hM (K.mem_of_strong _ hstr).1 hMκ hcard
  exact ⟨S.subtype.comp e.toEmbedding, K.strong_comp _ _ (K.strong_equiv e hM) hstr⟩

/-- The restriction of an AEC to its members of cardinality at least `θ` (with the strong
embeddings between such members). -/
def restrictGE {L : FirstOrder.Language.{w, w}} (K : AEC L) (θ : Cardinal.{w}) : AEC L where
  mem M _ := K.mem M ∧ θ ≤ #M
  strong {M _} _ _ f := K.strong f ∧ θ ≤ #M
  mem_of_strong := fun f hf =>
    ⟨⟨(K.mem_of_strong f hf.1).1, hf.2⟩,
     ⟨(K.mem_of_strong f hf.1).2, le_trans hf.2 (Cardinal.mk_le_of_injective f.injective)⟩⟩
  mem_of_equiv := fun hM e =>
    ⟨K.mem_of_equiv hM.1 e, le_of_le_of_eq hM.2 (Cardinal.mk_congr e.toEquiv)⟩
  strong_equiv := fun e hM => ⟨K.strong_equiv e hM.1, hM.2⟩
  strong_comp := fun f g hf hg => ⟨K.strong_comp f g hf.1 hg.1, hf.2⟩
  coherence := fun f g hM hN hg hgf => ⟨K.coherence f g hM.1 hN.1 hg.1 hgf.1, hM.2⟩
  chain := fun U _ I _ hne S hS hmem hstr => by
    have hch := K.chain U I S hS (fun i => (hmem i).1) (fun i j h => (hstr i j h).1)
    obtain ⟨i₀⟩ := hne
    have hcard : θ ≤ #↥(⨆ i, S i) :=
      le_trans (hmem i₀).2
        (Cardinal.mk_le_of_injective (Substructure.inclusion (le_iSup S i₀)).injective)
    refine ⟨⟨hch.1, hcard⟩, fun i => ⟨hch.2.1 i, (hmem i).2⟩, fun T hT hST => ?_⟩
    obtain ⟨h, hs⟩ := hch.2.2 T hT.1 (fun i => by
      obtain ⟨h, hs⟩ := hST i
      exact ⟨h, hs.1⟩)
    exact ⟨h, hs, hcard⟩

lemma restrictGE_card_le {L : FirstOrder.Language.{w, w}} (K : AEC L) (θ : Cardinal.{w})
    {M : Type w} [L.Structure M] (hM : (restrictGE K θ).mem M) : θ ≤ #M :=
  hM.2

lemma restrictGE_lsLe {L : FirstOrder.Language.{w, w}} (K : AEC L) {lam θ : Cardinal.{w}}
    (hLS : K.LSLe lam) (hθ : lam ≤ θ) : (restrictGE K θ).LSLe θ := by
  refine ⟨le_trans hLS.1 hθ, ?_⟩
  intro N _ hN A
  obtain ⟨B, hB⟩ := Cardinal.le_mk_iff_exists_set.1 hN.2
  obtain ⟨S, hABS, hstr, hcard⟩ := hLS.2 N hN.1 (A ∪ B)
  have hinf : ℵ₀ ≤ θ := le_trans (lsLe_aleph0_le hLS) hθ
  refine ⟨S, fun x hx => hABS (Or.inl hx), ⟨hstr, ?_⟩, ?_⟩
  · rw [← hB]
    exact Cardinal.mk_le_mk_of_subset (fun x hx => hABS (Or.inr hx))
  · calc #↥S ≤ #↥(A ∪ B : Set N) + lam := hcard
      _ ≤ (#↥A + #↥B) + lam := add_le_add (Cardinal.mk_union_le A B) le_rfl
      _ = #↥A + (θ + lam) := by rw [hB, add_assoc]
      _ = #↥A + θ := by rw [Cardinal.add_eq_left hinf hθ]

lemma restrictGE_categorical_iff {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {θ κ : Cardinal.{w}} (hκ : θ ≤ κ) :
    (restrictGE K θ).Categorical κ ↔ K.Categorical κ := by
  constructor
  · rintro ⟨⟨M, sM, hM, hc⟩, huniq⟩
    refine ⟨⟨M, sM, hM.1, hc⟩, ?_⟩
    intro M₁ M₂ _ _ h₁ h₂ hc₁ hc₂
    exact huniq M₁ M₂ ⟨h₁, hc₁ ▸ hκ⟩ ⟨h₂, hc₂ ▸ hκ⟩ hc₁ hc₂
  · rintro ⟨⟨M, sM, hM, hc⟩, huniq⟩
    refine ⟨⟨M, sM, ⟨hM, hc ▸ hκ⟩, hc⟩, ?_⟩
    intro M₁ M₂ _ _ h₁ h₂ hc₁ hc₂
    exact huniq M₁ M₂ h₁.1 h₂.1 hc₁ hc₂

/-- Chain axiom, subtype form: inside a member, the union of a chain of strong substructures is a
strong substructure. -/
lemma chain_strong_subtype {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {N : Type w} [L.Structure N] (hN : K.mem N)
    {I : Type w} [LinearOrder I] [Nonempty I] (S : I → L.Substructure N) (hS : Monotone S)
    (hstr : ∀ i, K.strong (S i).subtype) :
    K.strong (⨆ i, S i).subtype := by
  obtain ⟨_, _, h3⟩ := K.chain N I S hS (fun i => (K.mem_of_strong _ (hstr i)).1)
    (fun i j h => strong_inclusion_of_subtype K (hS h) (hstr i) (hstr j))
  obtain ⟨h, hs⟩ := h3 ⊤ ((mem_top_iff K).2 hN)
    (fun i => ⟨le_top, (strong_inclusion_top_iff K).2 (hstr i)⟩)
  exact (strong_inclusion_top_iff K).1 hs

/-- The three chain conclusions for a family of members that has a greatest member. -/
lemma directed_chain_of_top {L : FirstOrder.Language.{w, w}} (K : AEC L)
    (U : Type w) [L.Structure U] {I : Type w} (S : I → L.Substructure U)
    (hmem : ∀ i, K.mem (S i))
    (hstr : ∀ i j (h : S i ≤ S j), K.strong (Substructure.inclusion h))
    (i₀ : I) (htop : ∀ i, S i ≤ S i₀) :
    K.mem ↥(⨆ i, S i) ∧
    (∀ i, K.strong (Substructure.inclusion (le_iSup S i))) ∧
    (∀ T : L.Substructure U, K.mem T → (∀ i, ∃ h : S i ≤ T, K.strong (Substructure.inclusion h)) →
      ∃ h : (⨆ i, S i) ≤ T, K.strong (Substructure.inclusion h)) := by
  have hsup : (⨆ i, S i) = S i₀ := le_antisymm (iSup_le htop) (le_iSup S i₀)
  have key : ∀ (V : L.Substructure U), V = S i₀ → (K.mem V ∧
      (∀ i (h : S i ≤ V), K.strong (Substructure.inclusion h)) ∧
      ∀ T : L.Substructure U, K.mem T →
        (∀ i, ∃ h : S i ≤ T, K.strong (Substructure.inclusion h)) →
        ∃ h : V ≤ T, K.strong (Substructure.inclusion h)) := by
    intro V hV
    subst hV
    refine ⟨hmem i₀, fun i h => hstr i i₀ h, fun T _ hT => hT i₀⟩
  obtain ⟨k1, k2, k3⟩ := key _ hsup
  exact ⟨k1, fun i => k2 i _, k3⟩

/-- Directed unions, countable case (first step of the directed form of the chain axioms). -/
lemma directed_chain_countable {L : FirstOrder.Language.{w, w}} (K : AEC L)
    (U : Type w) [L.Structure U] {I : Type w} [Nonempty I] [Countable I]
    (S : I → L.Substructure U) (hdir : Directed (· ≤ ·) S)
    (hmem : ∀ i, K.mem (S i))
    (hstr : ∀ i j (h : S i ≤ S j), K.strong (Substructure.inclusion h)) :
    K.mem ↥(⨆ i, S i) ∧
    (∀ i, K.strong (Substructure.inclusion (le_iSup S i))) ∧
    (∀ T : L.Substructure U, K.mem T → (∀ i, ∃ h : S i ≤ T, K.strong (Substructure.inclusion h)) →
      ∃ h : (⨆ i, S i) ≤ T, K.strong (Substructure.inclusion h)) := by
  obtain ⟨e, he⟩ := exists_surjective_nat I
  let step : I → I → I := fun a b => Classical.choose (hdir a b)
  have hstep1 : ∀ a b, S a ≤ S (step a b) := fun a b => (Classical.choose_spec (hdir a b)).1
  have hstep2 : ∀ a b, S b ≤ S (step a b) := fun a b => (Classical.choose_spec (hdir a b)).2
  let c : ℕ → I := fun n => Nat.rec (e 0) (fun k ck => step ck (e (k + 1))) n
  have hc_succ : ∀ n, c (n + 1) = step (c n) (e (n + 1)) := fun n => rfl
  have hcmono : Monotone (fun n => S (c n)) :=
    monotone_nat_of_le_succ (fun n => by rw [hc_succ]; exact hstep1 _ _)
  have hec : ∀ n, S (e n) ≤ S (c n) := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ k => rw [hc_succ]; exact hstep2 _ _
  let C : ULift.{w} ℕ → L.Substructure U := fun n => S (c n.down)
  have hC : Monotone C := fun a b hab => hcmono (show a.down ≤ b.down from hab)
  have hsup : (⨆ n, C n) = ⨆ i, S i :=
    le_antisymm (iSup_le fun n => le_iSup S (c n.down))
      (iSup_le fun i => by
        obtain ⟨n, rfl⟩ := he i
        exact (hec n).trans (le_iSup C ⟨n⟩))
  obtain ⟨h1, h2, h3⟩ := K.chain U (ULift.{w} ℕ) C hC (fun n => hmem _)
    (fun a b h => hstr _ _ _)
  have key : ∀ (V : L.Substructure U), V = ⨆ n, C n → (K.mem V ∧
      (∀ i (h : S i ≤ V), K.strong (Substructure.inclusion h)) ∧
      ∀ T : L.Substructure U, K.mem T →
        (∀ i, ∃ h : S i ≤ T, K.strong (Substructure.inclusion h)) →
        ∃ h : V ≤ T, K.strong (Substructure.inclusion h)) := by
    intro V hV
    subst hV
    refine ⟨h1, ?_, fun T hT hTS => h3 T hT (fun n => hTS (c n.down))⟩
    intro i h
    obtain ⟨n, rfl⟩ := he i
    have hc := K.strong_comp (Substructure.inclusion (hec n))
      (Substructure.inclusion (le_iSup C ⟨n⟩)) (hstr _ _ _) (h2 ⟨n⟩)
    have heq : Substructure.inclusion h = (Substructure.inclusion (le_iSup C ⟨n⟩)).comp
        (Substructure.inclusion (hec n)) := by
      ext x; rfl
    rw [heq]
    exact hc
  obtain ⟨k1, k2, k3⟩ := key _ hsup.symm
  exact ⟨k1, fun i => k2 i _, k3⟩

/-- Closure of a set under a binary operation: a closed superset of cardinality at most
`max #X ℵ₀` contained in every closed superset. -/
lemma exists_closed_superset {I : Type w} (ub : I → I → I) (X : Set I) :
    ∃ J : Set I, X ⊆ J ∧ (∀ a ∈ J, ∀ b ∈ J, ub a b ∈ J) ∧ #J ≤ max #X ℵ₀ ∧
      (∀ J' : Set I, X ⊆ J' → (∀ a ∈ J', ∀ b ∈ J', ub a b ∈ J') → J ⊆ J') := by
  let lev : ℕ → Set I := fun n => Nat.rec X (fun _ s => s ∪ Set.image2 ub s s) n
  have hlev0 : lev 0 = X := rfl
  have hlevs : ∀ n, lev (n + 1) = lev n ∪ Set.image2 ub (lev n) (lev n) := fun n => rfl
  have hmono : Monotone lev :=
    monotone_nat_of_le_succ (fun n => by rw [hlevs]; exact Set.subset_union_left)
  refine ⟨⋃ n : ULift.{w} ℕ, lev n.down, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact Set.mem_iUnion.2 ⟨⟨0⟩, hx⟩
  · intro a ha b hb
    obtain ⟨⟨m⟩, hm⟩ := Set.mem_iUnion.1 ha
    obtain ⟨⟨n⟩, hn⟩ := Set.mem_iUnion.1 hb
    refine Set.mem_iUnion.2 ⟨⟨max m n + 1⟩, ?_⟩
    show ub a b ∈ lev (max m n + 1)
    rw [hlevs]
    exact Or.inr (Set.mem_image2_of_mem (hmono (le_max_left m n) hm)
      (hmono (le_max_right m n) hn))
  · have hinf : ℵ₀ ≤ max #X ℵ₀ := le_max_right _ _
    have hl : ∀ n, #↥(lev n) ≤ max #X ℵ₀ := by
      intro n
      induction n with
      | zero => exact le_max_left _ _
      | succ k ih =>
        rw [hlevs]
        refine le_trans (Cardinal.mk_union_le _ _) ?_
        refine le_trans (add_le_add ih (le_trans Cardinal.mk_image2_le
          (le_trans (mul_le_mul' ih ih) (le_of_eq (Cardinal.mul_eq_self hinf))))) ?_
        exact le_of_eq (Cardinal.add_eq_self hinf)
    refine le_trans Cardinal.mk_iUnion_le_sum_mk ?_
    refine le_trans (Cardinal.sum_le_sum _ (fun _ => max #X ℵ₀) (fun n => hl n.down)) ?_
    rw [Cardinal.sum_const']
    have hU : #(ULift.{w} ℕ) ≤ max #X ℵ₀ := by
      rw [Cardinal.mk_uLift, Cardinal.mk_nat]; simpa using hinf
    exact le_trans (mul_le_mul' hU le_rfl) (le_of_eq (Cardinal.mul_eq_self hinf))
  · intro J' hX hJ' x hx
    obtain ⟨⟨n⟩, hn⟩ := Set.mem_iUnion.1 hx
    have : ∀ n, lev n ⊆ J' := by
      intro n
      induction n with
      | zero => exact hX
      | succ k ih =>
        rw [hlevs]
        rintro y (hy | ⟨a, ha, b, hb, rfl⟩)
        · exact ih hy
        · exact hJ' a (ih ha) b (ih hb)
    exact this n hn

/-- Directed unions: the three chain conclusions hold for every nonempty directed family of
members with strong inclusions (directed form of the Tarski-Vaught chain axioms). -/
theorem directed_chain {L : FirstOrder.Language.{w, w}} (K : AEC L)
    (U : Type w) [L.Structure U] {I : Type w} [Nonempty I]
    (S : I → L.Substructure U) (hdir : Directed (· ≤ ·) S)
    (hmem : ∀ i, K.mem (S i))
    (hstr : ∀ i j (h : S i ≤ S j), K.strong (Substructure.inclusion h)) :
    K.mem ↥(⨆ i, S i) ∧
    (∀ i, K.strong (Substructure.inclusion (le_iSup S i))) ∧
    (∀ T : L.Substructure U, K.mem T → (∀ i, ∃ h : S i ≤ T, K.strong (Substructure.inclusion h)) →
      ∃ h : (⨆ i, S i) ≤ T, K.strong (Substructure.inclusion h)) := by
  classical
  suffices H : ∀ (κ : Cardinal.{w}) (I : Type w) [Nonempty I], #I = κ →
      ∀ (S : I → L.Substructure U), Directed (· ≤ ·) S → (∀ i, K.mem (S i)) →
      (∀ i j (h : S i ≤ S j), K.strong (Substructure.inclusion h)) →
      (K.mem ↥(⨆ i, S i) ∧
      (∀ i, K.strong (Substructure.inclusion (le_iSup S i))) ∧
      (∀ T : L.Substructure U, K.mem T →
        (∀ i, ∃ h : S i ≤ T, K.strong (Substructure.inclusion h)) →
        ∃ h : (⨆ i, S i) ≤ T, K.strong (Substructure.inclusion h))) by
    exact H _ I rfl S hdir hmem hstr
  intro κ
  induction κ using WellFoundedLT.induction with
  | _ κ ih =>
  intro I _ hI S hdir hmem hstr
  by_cases hκ : κ ≤ ℵ₀
  · haveI : Countable I := Cardinal.mk_le_aleph0_iff.1 (hI ▸ hκ)
    exact directed_chain_countable K U S hdir hmem hstr
  have hκ' : ℵ₀ < κ := lt_of_not_ge hκ
  have hinfN : ℵ₀ ≤ #I := hI ▸ hκ'.le
  let ub : I → I → I := fun a b => Classical.choose (hdir a b)
  have hub1 : ∀ a b, S a ≤ S (ub a b) := fun a b => (Classical.choose_spec (hdir a b)).1
  have hub2 : ∀ a b, S b ≤ S (ub a b) := fun a b => (Classical.choose_spec (hdir a b)).2
  obtain ⟨r, hr, htype⟩ := Cardinal.exists_ord_eq I
  letI instWO : IsWellOrder I r := hr
  letI instLO : LinearOrder I := @linearOrderOfWellOrder I r instWO
  have hle_lt : ∀ i : I, #{k : I // instLO.le k i} < #I := by
    intro i
    have hseg_lt : #{j : I // r j i} < #I := by
      have hord_lt : Ordinal.typein r i < (#I).ord := by
        rw [htype]
        exact Ordinal.typein_lt_type r i
      have hcard_lt : (Ordinal.typein r i).card < #I := Cardinal.lt_ord.1 hord_lt
      simpa [Ordinal.card_typein] using hcard_lt
    have hsub : {k : I | instLO.le k i} ⊆ {k : I | r k i} ∪ {i} := by
      intro k hk
      rcases hk with hlt | rfl
      · exact Or.inl hlt
      · exact Or.inr rfl
    refine lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) ?_
    refine lt_of_le_of_lt (Cardinal.mk_union_le _ _) ?_
    rw [Cardinal.mk_singleton]
    exact Cardinal.add_lt_of_lt hinfN hseg_lt (lt_of_lt_of_le Cardinal.one_lt_aleph0 hinfN)
  let J : I → Set I := fun i => Classical.choose (exists_closed_superset ub {k | instLO.le k i})
  have hJspec := fun i => Classical.choose_spec (exists_closed_superset ub {k | instLO.le k i})
  have hJX : ∀ i, {k | instLO.le k i} ⊆ J i := fun i => (hJspec i).1
  have hJcl : ∀ i, ∀ a ∈ J i, ∀ b ∈ J i, ub a b ∈ J i := fun i => (hJspec i).2.1
  have hJcard : ∀ i, #↥(J i) < κ := by
    intro i
    refine lt_of_le_of_lt (hJspec i).2.2.1 (max_lt ?_ hκ')
    rw [← hI]
    exact hle_lt i
  have hJmono : ∀ {i i' : I}, i ≤ i' → J i ⊆ J i' := by
    intro i i' h
    exact (hJspec i).2.2.2 (J i') (fun k hk => hJX i' (le_trans hk h)) (hJcl i')
  have hIH : ∀ i, (K.mem ↥(⨆ j : ↥(J i), S j.1) ∧
      (∀ j : ↥(J i), K.strong (Substructure.inclusion (le_iSup (fun j : ↥(J i) => S j.1) j))) ∧
      (∀ T : L.Substructure U, K.mem T →
        (∀ j : ↥(J i), ∃ h : S j.1 ≤ T, K.strong (Substructure.inclusion h)) →
        ∃ h : (⨆ j : ↥(J i), S j.1) ≤ T, K.strong (Substructure.inclusion h))) := by
    intro i
    haveI : Nonempty ↥(J i) := ⟨⟨i, hJX i (le_refl i)⟩⟩
    exact ih _ (hJcard i) ↥(J i) rfl (fun j => S j.1)
      (fun a b => ⟨⟨ub a.1 b.1, hJcl i _ a.2 _ b.2⟩, hub1 _ _, hub2 _ _⟩)
      (fun j => hmem _) (fun a b h => hstr _ _ h)
  let V : I → L.Substructure U := fun i => ⨆ j : ↥(J i), S j.1
  have hVle : Monotone V := by
    intro i i' h
    exact iSup_le fun j => le_iSup (fun j : ↥(J i') => S j.1) ⟨j.1, hJmono h j.2⟩
  have hVstr : ∀ i i' (h : i ≤ i'), K.strong (Substructure.inclusion (hVle h)) := by
    intro i i' h
    obtain ⟨_, hs⟩ := (hIH i).2.2 (V i') (hIH i').1
      (fun j => ⟨_, (hIH i').2.1 ⟨j.1, hJmono h j.2⟩⟩)
    exact hs
  obtain ⟨c1, c2, c3⟩ := K.chain U I V hVle (fun i => (hIH i).1) hVstr
  have hsup : (⨆ i, V i) = ⨆ j, S j :=
    le_antisymm (iSup_le fun i => iSup_le fun j => le_iSup S j.1)
      (iSup_le fun j => (le_iSup (fun k : ↥(J j) => S k.1) ⟨j, hJX j (le_refl j)⟩).trans
        (le_iSup V j))
  have key : ∀ (V₀ : L.Substructure U), V₀ = ⨆ i, V i → (K.mem V₀ ∧
      (∀ i (h : S i ≤ V₀), K.strong (Substructure.inclusion h)) ∧
      ∀ T : L.Substructure U, K.mem T →
        (∀ i, ∃ h : S i ≤ T, K.strong (Substructure.inclusion h)) →
        ∃ h : V₀ ≤ T, K.strong (Substructure.inclusion h)) := by
    intro V₀ hV₀
    subst hV₀
    refine ⟨c1, ?_, fun T hT hTS => c3 T hT (fun i => (hIH i).2.2 T hT (fun k => hTS k.1))⟩
    intro j h
    have hj : j ∈ J j := hJX j (le_refl j)
    have hc := K.strong_comp (Substructure.inclusion (le_iSup (fun k : ↥(J j) => S k.1) ⟨j, hj⟩))
      (Substructure.inclusion (le_iSup V j)) ((hIH j).2.1 ⟨j, hj⟩) (c2 j)
    have heq : Substructure.inclusion h = (Substructure.inclusion (le_iSup V j)).comp
        (Substructure.inclusion (le_iSup (fun k : ↥(J j) => S k.1) ⟨j, hj⟩)) := by
      ext x; rfl
    rw [heq]
    exact hc
  obtain ⟨k1, k2, k3⟩ := key _ hsup.symm
  exact ⟨k1, fun i => k2 i _, k3⟩

/-- Directed unions, subtype form: inside a member, the union of a directed family of strong
substructures is a strong substructure. -/
theorem directed_strong_subtype {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {N : Type w} [L.Structure N] (hN : K.mem N) {I : Type w} [Nonempty I]
    (S : I → L.Substructure N) (hdir : Directed (· ≤ ·) S)
    (hstr : ∀ i, K.strong (S i).subtype) :
    K.strong (⨆ i, S i).subtype := by
  obtain ⟨_, _, h3⟩ := directed_chain K N S hdir (fun i => (K.mem_of_strong _ (hstr i)).1)
    (fun i j h => strong_inclusion_of_subtype K h (hstr i) (hstr j))
  obtain ⟨h, hs⟩ := h3 ⊤ ((mem_top_iff K).2 hN)
    (fun i => ⟨le_top, (strong_inclusion_top_iff K).2 (hstr i)⟩)
  exact (strong_inclusion_top_iff K).1 hs

/-- The strong substructures of size at most `lam` of a member form a nonempty directed family
whose union is everything. -/
lemma small_strong_subs_directed {L : FirstOrder.Language.{w, w}} (K : AEC L) {lam : Cardinal.{w}}
    (hLS : K.LSLe lam) {N : Type w} [L.Structure N] (hN : K.mem N) :
    Nonempty {S : L.Substructure N // K.strong S.subtype ∧ #S ≤ lam} ∧
    Directed (· ≤ ·) (fun S : {S : L.Substructure N // K.strong S.subtype ∧ #S ≤ lam} => S.1) ∧
    (⨆ S : {S : L.Substructure N // K.strong S.subtype ∧ #S ≤ lam}, S.1) = ⊤ := by
  have hinf : ℵ₀ ≤ lam := lsLe_aleph0_le hLS
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨S, -, hS, hc⟩ := hLS.2 N hN ∅
    refine ⟨⟨S, hS, ?_⟩⟩
    simpa using hc
  · rintro ⟨S₁, h₁, c₁⟩ ⟨S₂, h₂, c₂⟩
    obtain ⟨S, hsub, hS, hc⟩ := hLS.2 N hN ((S₁ : Set N) ∪ S₂)
    refine ⟨⟨S, hS, ?_⟩, fun x hx => hsub (Or.inl hx), fun x hx => hsub (Or.inr hx)⟩
    calc #S ≤ #(((S₁ : Set N) ∪ S₂ : Set N)) + lam := hc
      _ ≤ (lam + lam) + lam := by
          gcongr
          exact le_trans (Cardinal.mk_union_le _ _) (add_le_add c₁ c₂)
      _ = lam := by rw [Cardinal.add_eq_self hinf, Cardinal.add_eq_self hinf]
  · rw [eq_top_iff]
    intro x _
    obtain ⟨S, hsub, hS, hc⟩ := hLS.2 N hN {x}
    have hc' : #S ≤ lam := by
      calc #S ≤ #({x} : Set N) + lam := hc
        _ = 1 + lam := by rw [Cardinal.mk_singleton]
        _ ≤ lam + lam := add_le_add (le_trans Cardinal.one_le_aleph0 hinf) le_rfl
        _ = lam := Cardinal.add_eq_self hinf
    exact (le_iSup (fun S : {S : L.Substructure N // K.strong S.subtype ∧ #S ≤ lam} => S.1)
      ⟨S, hS, hc'⟩) (hsub rfl)

lemma strong_iff_range_subtype {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {M N : Type w} [L.Structure M] [L.Structure N] (g : M ↪[L] N) :
    K.strong g ↔ K.strong g.toHom.range.subtype := by
  have heq : g = g.toHom.range.subtype.comp g.equivRange.toEmbedding := by
    ext x; rfl
  conv_lhs => rw [heq]
  exact strong_comp_equiv_left K _ _

/-- Direct limits of strong maps, lift part. -/
theorem directLimit_lift_strong {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {ι : Type w} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {G : ι → Type w} [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h => f i j h]
    (P : Type w) [L.Structure P] (g : ∀ i, G i ↪[L] P)
    (Hg : ∀ i j hij x, g j (f i j hij x) = g i x) (hg : ∀ i, K.strong (g i)) :
    K.strong (FirstOrder.Language.DirectLimit.lift L ι G f g Hg) := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hP : K.mem P := (K.mem_of_strong _ (hg i₀)).2
  have hT : ∀ i, K.strong (g i).toHom.range.subtype := fun i =>
    (strong_iff_range_subtype K (g i)).1 (hg i)
  have hdir : Directed (· ≤ ·) (fun i => (g i).toHom.range) := by
    intro i j
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    refine ⟨k, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨f i k hik x, Hg i k hik x⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨f j k hjk x, Hg j k hjk x⟩
  have hsup := directed_strong_subtype K hP (fun i => (g i).toHom.range) hdir hT
  rw [strong_iff_range_subtype, DirectLimit.range_lift]
  exact hsup

/-- Direct limits of strong maps, membership and canonical maps. -/
theorem directLimit_mem_of_strong {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {ι : Type w} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {G : ι → Type w} [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h => f i j h]
    (hmem : ∀ i, K.mem (G i)) (hstr : ∀ i j (h : i ≤ j), K.strong (f i j h)) :
    K.mem (FirstOrder.Language.DirectLimit G f) ∧
    (∀ i, K.strong (FirstOrder.Language.DirectLimit.of L ι G f i)) := by
  set D := FirstOrder.Language.DirectLimit G f
  let R : ι → L.Substructure D := fun i => (DirectLimit.of L ι G f i).toHom.range
  let eR : ∀ i, G i ≃[L] ↥(R i) := fun i => (DirectLimit.of L ι G f i).equivRange
  have hRmem : ∀ i, K.mem (R i) := fun i => K.mem_of_equiv (hmem i) (eR i)
  have hle : ∀ i j, i ≤ j → R i ≤ R j := by
    rintro i j h _ ⟨x, rfl⟩
    exact ⟨f i j h x, DirectLimit.of_f⟩
  have hsq : ∀ i j (h : i ≤ j),
      K.strong (Substructure.inclusion (hle i j h)) := by
    intro i j h
    refine (strong_iff_of_square K (f i j h) (Substructure.inclusion (hle i j h)) (eR i) (eR j)
      ?_).1 (hstr i j h)
    ext x
    simp only [eR, R, Embedding.comp_apply, Substructure.coe_inclusion, Equiv.coe_toEmbedding]
    exact DirectLimit.of_f.symm
  have hdir : Directed (· ≤ ·) R := by
    intro i j
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    exact ⟨k, hle i k hik, hle j k hjk⟩
  have hall : ∀ i j (h : R i ≤ R j), K.strong (Substructure.inclusion h) := by
    intro i j h
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    apply K.coherence (Substructure.inclusion h) (Substructure.inclusion (hle j k hjk))
      (hRmem i) (hRmem j) (hsq j k hjk)
    have hc : (Substructure.inclusion (hle j k hjk)).comp (Substructure.inclusion h) =
        Substructure.inclusion (hle i k hik) := by
      ext x; rfl
    rw [hc]
    exact hsq i k hik
  obtain ⟨h1, h2, -⟩ := directed_chain K D R hdir hRmem hall
  have key : ∀ V : L.Substructure D, V = ⨆ i, R i →
      K.mem V ∧ ∀ i, ∃ h : R i ≤ V, K.strong (Substructure.inclusion h) := by
    intro V hV
    subst hV
    exact ⟨h1, fun i => ⟨le_iSup R i, h2 i⟩⟩
  obtain ⟨k1, k2⟩ := key ⊤ (DirectLimit.iSup_range_of_eq_top).symm
  refine ⟨(mem_top_iff K).1 k1, fun i => ?_⟩
  rw [strong_iff_range_subtype]
  obtain ⟨h, hs⟩ := k2 i
  exact (strong_inclusion_top_iff K).1 hs

/-- Direct limits of strong maps: a nonempty directed system of members and strong maps has its
direct limit in the class, the canonical maps are strong, and a compatible family of strong maps
into a structure induces a strong map from the direct limit. -/
theorem directLimit_strong {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {ι : Type w} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {G : ι → Type w} [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) [DirectedSystem G fun i j h => f i j h]
    (hmem : ∀ i, K.mem (G i)) (hstr : ∀ i j (h : i ≤ j), K.strong (f i j h)) :
    K.mem (FirstOrder.Language.DirectLimit G f) ∧
    (∀ i, K.strong (FirstOrder.Language.DirectLimit.of L ι G f i)) ∧
    (∀ (P : Type w) [L.Structure P] (g : ∀ i, G i ↪[L] P)
       (Hg : ∀ i j hij x, g j (f i j hij x) = g i x),
       (∀ i, K.strong (g i)) → K.strong (FirstOrder.Language.DirectLimit.lift L ι G f g Hg)) :=
  ⟨(directLimit_mem_of_strong K f hmem hstr).1, (directLimit_mem_of_strong K f hmem hstr).2,
    fun P _ g Hg hg => directLimit_lift_strong K f P g Hg hg⟩

/-- In the reduced setting the model of size `lam` is prime: it strongly embeds into every member. -/
lemma base_model_embeds {L : FirstOrder.Language.{w, w}} (K : AEC L) {lam : Cardinal.{w}}
    (hLS : K.LSLe lam) (hge : ∀ (M : Type w) [L.Structure M], K.mem M → lam ≤ #M)
    (hcatlam : K.Categorical lam) {M N : Type w} [L.Structure M] [L.Structure N]
    (hM : K.mem M) (hN : K.mem N) (hMlam : #M = lam) : ∃ f : M ↪[L] N, K.strong f :=
  strong_embedding_of_categorical K hLS le_rfl hcatlam hM hN hMlam (hge N hN)

/-- No maximal model at a categoricity cardinal when the categoricity spectrum is unbounded. -/
lemma exists_proper_strong_extension {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {lam : Cardinal.{w}} (hLS : K.LSLe lam)
    (hunb : ∀ μ : Cardinal.{w}, ∃ κ, μ < κ ∧ K.Categorical κ)
    {κ : Cardinal.{w}} (hlam : lam ≤ κ) (hcat : K.Categorical κ)
    {M : Type w} [L.Structure M] (hM : K.mem M) (hMκ : #M = κ) :
    ∃ (N : Type w) (_ : L.Structure N) (f : M ↪[L] N), K.mem N ∧ K.strong f ∧ #M < #N := by
  obtain ⟨κ', hκ', ⟨⟨N, sN, hN, hcN⟩, _⟩⟩ := hunb κ
  obtain ⟨f, hf⟩ := strong_embedding_of_categorical K hLS hlam hcat hM hN hMκ (hcN ▸ hκ'.le)
  exact ⟨N, sN, f, hN, hf, by rw [hMκ, hcN]; exact hκ'⟩

def HomogeneousOn {α C : Type w} (c : Finset α → C) (k : ℕ) (H : Set α) : Prop :=
  ∀ s t : Finset α, s.card = k → t.card = k → (↑s : Set α) ⊆ H → (↑t : Set α) ⊆ H → c s = c t

lemma homogeneousOn_zero {α C : Type w} (c : Finset α → C) (H : Set α) :
    HomogeneousOn c 0 H := by
  intro s t hs ht _ _
  rw [Finset.card_eq_zero.1 hs, Finset.card_eq_zero.1 ht]

lemma homogeneousOn_mono {α C : Type w} {c : Finset α → C} {k : ℕ} {H H' : Set α}
    (h : HomogeneousOn c k H) (hH : H' ⊆ H) : HomogeneousOn c k H' :=
  fun s t hs ht hsH htH => h s t hs ht (hsH.trans hH) (htH.trans hH)

lemma exists_homogeneous_card_zero (ξ ν : Cardinal.{w}) :
    ∃ R : Cardinal.{w}, ∀ (α C : Type w), #C ≤ ξ → R ≤ #α → ∀ c : Finset α → C,
      ∃ H : Set α, ν ≤ #H ∧ HomogeneousOn c 0 H :=
  ⟨ν, fun α _ _ hR c => ⟨Set.univ, by rw [Cardinal.mk_univ]; exact hR, homogeneousOn_zero c _⟩⟩

lemma mk_finset_le_max (β : Type w) : #(Finset β) ≤ max #β ℵ₀ := by
  rcases finite_or_infinite β with h | h
  · have := Fintype.ofFinite β
    exact (Cardinal.mk_le_aleph0).trans (le_max_right _ _)
  · rw [Cardinal.mk_finset_of_infinite]; exact le_max_left _ _

open Classical in
/-- The partition lemma reduces to the end-homogeneous sequence lemma (stated as a hypothesis). -/
theorem exists_homogeneous_card_of_end
    (hEnd : ∀ {α C : Type w} (μ : Cardinal.{w}), ℵ₀ ≤ μ → #C ≤ μ → 2 ^ μ < #α →
      ∀ (k : ℕ) (c : Finset α → C),
      ∃ (J : Type w) (_ : LinearOrder J) (_ : WellFoundedLT J) (a : J → α),
        #J = Order.succ μ ∧ Function.Injective a ∧
        ∀ (s : Finset J) (j j' : J), s.card = k → (∀ i ∈ s, i < j) → (∀ i ∈ s, i < j') →
          c (insert (a j) (s.image a)) = c (insert (a j') (s.image a)))
    (k : ℕ) (ξ ν : Cardinal.{w}) :
    ∃ R : Cardinal.{w}, ∀ (α C : Type w), #C ≤ ξ → R ≤ #α → ∀ c : Finset α → C,
      ∃ H : Set α, ν ≤ #H ∧ HomogeneousOn c k H := by
  induction k generalizing ξ ν with
  | zero => exact exists_homogeneous_card_zero ξ ν
  | succ k ih =>
    obtain ⟨R₀, hR₀⟩ := ih ξ ν
    refine ⟨Order.succ (2 ^ max (max ξ R₀) ℵ₀), fun α C hC hR c => ?_⟩
    obtain ⟨J, _, _, a, hJ, ha, hend⟩ := hEnd (max (max ξ R₀) ℵ₀) (le_max_right _ _)
      (hC.trans ((le_max_left _ _).trans (le_max_left _ _))) (Order.succ_le_iff.1 hR) k c
    let c' : Finset J → C := fun s =>
      if h : ∃ j, ∀ i ∈ s, i < j then c (insert (a h.choose) (s.image a)) else c ∅
    obtain ⟨H', hH'ν, hH'⟩ := hR₀ J C hC (by
      rw [hJ]; exact ((le_max_right ξ R₀).trans (le_max_left _ _)).trans (Order.le_succ _)) c'
    refine ⟨a '' H', by rw [Cardinal.mk_image_eq ha]; exact hH'ν, ?_⟩
    have key : ∀ t : Finset α, t.card = k + 1 → (↑t : Set α) ⊆ a '' H' →
        ∃ s : Finset J, s.card = k ∧ (↑s : Set J) ⊆ H' ∧ c t = c' s := by
      intro t ht htH
      have hsub : (↑t : Set α) ⊆ Set.range a := htH.trans (Set.image_subset_range _ _)
      set t' := t.preimage a ha.injOn
      have himg : t'.image a = t := by
        rw [Finset.image_preimage, Finset.filter_true_of_mem]
        intro x hx; exact hsub hx
      have hcard : t'.card = k + 1 := by
        rw [← Finset.card_image_of_injective t' ha, himg, ht]
      have hne : t'.Nonempty := by rw [← Finset.card_pos, hcard]; omega
      set m := t'.max' hne
      have hm : m ∈ t' := Finset.max'_mem _ _
      refine ⟨t'.erase m, by rw [Finset.card_erase_of_mem hm, hcard]; rfl, ?_, ?_⟩
      · intro i hi
        have hi' : i ∈ t' := Finset.mem_of_mem_erase hi
        have : a i ∈ t := Finset.mem_preimage.1 hi'
        obtain ⟨h, hh, hah⟩ := htH this
        exact ha hah ▸ hh
      · have hlt : ∀ i ∈ t'.erase m, i < m := fun i hi => Finset.lt_max'_of_mem_erase_max' _ hne hi
        have hex : ∃ j, ∀ i ∈ t'.erase m, i < j := ⟨m, hlt⟩
        have ht2 : t = insert (a m) ((t'.erase m).image a) := by
          rw [← Finset.image_insert, Finset.insert_erase hm, himg]
        simp only [c', dif_pos hex]
        rw [ht2]
        exact hend _ _ _ (by rw [Finset.card_erase_of_mem hm, hcard]; rfl) hlt hex.choose_spec
    intro t u ht hu htH huH
    obtain ⟨s, hs, hsH, hts⟩ := key t ht htH
    obtain ⟨s', hs', hsH', hus⟩ := key u hu huH
    rw [hts, hus]; exact hH' s s' hs hs' hsH hsH'

lemma succ_mul_two_pow_le {μ : Cardinal.{w}} (hμ : ℵ₀ ≤ μ) : Order.succ μ * 2 ^ μ ≤ 2 ^ μ := by
  have h1 : Order.succ μ ≤ 2 ^ μ := Order.succ_le_of_lt (Cardinal.cantor μ)
  have h2 : ℵ₀ ≤ 2 ^ μ := hμ.trans (Cardinal.cantor μ).le
  calc Order.succ μ * 2 ^ μ ≤ 2 ^ μ * 2 ^ μ := by gcongr
    _ = 2 ^ μ := Cardinal.mul_eq_self h2

lemma exists_wellOrder_succ (μ : Cardinal.{w}) :
    ∃ (J : Type w) (_ : LinearOrder J) (_ : WellFoundedLT J),
      #J = Order.succ μ ∧ ∀ j : J, #{i : J // i < j} ≤ μ := by
  refine ⟨(Order.succ μ).ord.ToType, inferInstance, inferInstance, by
    rw [Cardinal.mk_toType, Cardinal.card_ord], fun j => ?_⟩
  have := Cardinal.mk_Iio_toType_ord_lt j
  exact Order.lt_succ_iff.1 this

lemma mk_finset_below_le {J : Type w} [LinearOrder J] {μ : Cardinal.{w}} (hμ : ℵ₀ ≤ μ) (j : J)
    (h : #{i : J // i < j} ≤ μ) : #{s : Finset J // ∀ i ∈ s, i < j} ≤ μ := by
  have hinj : Function.Injective (fun s : {s : Finset J // ∀ i ∈ s, i < j} =>
      (s.1.subtype (fun i => i < j))) := by
    intro s t hst
    apply Subtype.ext
    have e1 := Finset.subtype_map (p := fun i => i < j) (s := s.1)
    have e2 := Finset.subtype_map (p := fun i => i < j) (s := t.1)
    simp only at hst
    rw [Finset.filter_true_of_mem s.2] at e1
    rw [Finset.filter_true_of_mem t.2] at e2
    rw [← e1, ← e2, hst]
  calc _ ≤ #(Finset {i : J // i < j}) := Cardinal.mk_le_of_injective hinj
    _ ≤ max #{i : J // i < j} ℵ₀ := mk_finset_le_max _
    _ ≤ μ := max_le h hμ

lemma mk_fun_option_le_two_pow {S C : Type w} {μ : Cardinal.{w}} (hμ : ℵ₀ ≤ μ)
    (hS : #S ≤ μ) (hC : #C ≤ μ) : #(S → Option C) ≤ 2 ^ μ := by
  have hO : #(Option C) ≤ μ := by
    rw [Cardinal.mk_option]
    exact (add_le_add hC (le_refl (1 : Cardinal.{w}))).trans (Cardinal.add_one_eq hμ).le
  have hμ0 : μ ≠ 0 := fun h0 => by
    rw [h0] at hμ; exact Cardinal.aleph0_ne_zero (le_zero_iff.1 hμ)
  rw [← Cardinal.power_def]
  calc #(Option C) ^ #S ≤ μ ^ #S := Cardinal.power_le_power_right hO
    _ ≤ μ ^ μ := Cardinal.power_le_power_left hμ0 hS
    _ = 2 ^ μ := Cardinal.power_self_eq hμ

/-- Joint embedding for members whose cardinalities are categoricity cardinals at least `lam`. -/
lemma jep_of_categorical_cards {L : FirstOrder.Language.{w, w}} (K : AEC L) {lam : Cardinal.{w}}
    (hLS : K.LSLe lam) {κ₁ κ₂ : Cardinal.{w}} (h₁ : lam ≤ κ₁) (h₂ : lam ≤ κ₂)
    (hc₁ : K.Categorical κ₁) (hc₂ : K.Categorical κ₂)
    {M₁ M₂ : Type w} [L.Structure M₁] [L.Structure M₂] (hM₁ : K.mem M₁) (hM₂ : K.mem M₂)
    (hk₁ : #M₁ = κ₁) (hk₂ : #M₂ = κ₂) :
    ∃ (N : Type w) (_ : L.Structure N) (f₁ : M₁ ↪[L] N) (f₂ : M₂ ↪[L] N),
      K.strong f₁ ∧ K.strong f₂ := by
  rcases le_total κ₁ κ₂ with h | h
  · obtain ⟨f, hf⟩ := strong_embedding_of_categorical K hLS h₁ hc₁ hM₁ hM₂ hk₁ (hk₂ ▸ h)
    exact ⟨M₂, inferInstance, f, Embedding.refl L M₂, hf, strong_refl K hM₂⟩
  · obtain ⟨f, hf⟩ := strong_embedding_of_categorical K hLS h₂ hc₂ hM₂ hM₁ hk₂ (hk₁ ▸ h)
    exact ⟨M₁, inferInstance, Embedding.refl L M₁, f, strong_refl K hM₁, hf⟩

/-- In the reduced setting every subset of size at most `lam` of a member lies in a strong
substructure of size exactly `lam` (a copy of the base model). -/
lemma exists_base_copy_containing {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {lam : Cardinal.{w}}
    (hLS : K.LSLe lam) (hge : ∀ (M : Type w) [L.Structure M], K.mem M → lam ≤ #M)
    {N : Type w} [L.Structure N] (hN : K.mem N) (A : Set N) (hA : #A ≤ lam) :
    ∃ S : L.Substructure N, A ⊆ S ∧ K.strong S.subtype ∧ #S = lam := by
  obtain ⟨S, hAS, hstr, hcard⟩ := hLS.2 N hN A
  refine ⟨S, hAS, hstr, le_antisymm ?_ ?_⟩
  · calc #↥S ≤ #↥A + lam := hcard
      _ ≤ lam + lam := by gcongr
      _ = lam := Cardinal.add_eq_self (lsLe_aleph0_le hLS)
  · exact hge ↥S (K.mem_of_strong _ hstr).1

section PartitionBranch
open Classical
noncomputable def branchB {α C J : Type w} [LinearOrder J] [WellFoundedLT J] (k : ℕ)
    (c : Finset α → C) (x : α) : J → α :=
  (wellFounded_lt (α := J)).fix (fun j prev =>
    if ∃ y, (∀ i (hi : i < j), y ≠ prev i hi) ∧ (∀ s : Finset J, s.card = k → ∀ hs : (∀ i ∈ s, i < j),
        c (insert y (s.attach.image (fun i => prev i.1 (hs i.1 i.2)))) =
        c (insert x (s.attach.image (fun i => prev i.1 (hs i.1 i.2)))))
    then @Classical.epsilon α ⟨x⟩ (fun y => (∀ i (hi : i < j), y ≠ prev i hi) ∧
      (∀ s : Finset J, s.card = k → ∀ hs : (∀ i ∈ s, i < j),
        c (insert y (s.attach.image (fun i => prev i.1 (hs i.1 i.2)))) =
        c (insert x (s.attach.image (fun i => prev i.1 (hs i.1 i.2))))))
    else x)

def bP {α C J : Type w} [LinearOrder J] [WellFoundedLT J] (k : ℕ)
    (c : Finset α → C) (x : α) (j : J) (y : α) : Prop :=
  (∀ i, i < j → y ≠ branchB k c x i) ∧ (∀ s : Finset J, s.card = k → (∀ i ∈ s, i < j) →
    c (insert y (s.image (branchB k c x))) = c (insert x (s.image (branchB k c x))))

lemma attach_image_eq {α J : Type w} (s : Finset J) (f : J → α) :
    s.attach.image (fun i => f i.1) = s.image f := by
  ext a; simp

lemma branchB_eq {α C J : Type w} [LinearOrder J] [WellFoundedLT J] (k : ℕ)
    (c : Finset α → C) (x : α) (j : J) :
    branchB k c x j = if ∃ y, bP k c x j y then @Classical.epsilon α ⟨x⟩ (bP k c x j) else x := by
  have hP : (fun y => (∀ i (hi : i < j), y ≠ branchB k c x i) ∧
      (∀ s : Finset J, s.card = k → ∀ hs : (∀ i ∈ s, i < j),
        c (insert y (s.attach.image (fun i => branchB k c x i.1))) =
        c (insert x (s.attach.image (fun i => branchB k c x i.1))))) = bP k c x j := by
    funext y
    simp only [attach_image_eq, bP]
  rw [branchB, WellFounded.fix_eq]
  change (if h : ∃ y, (fun y => (∀ i (hi : i < j), y ≠ branchB k c x i) ∧
      (∀ s : Finset J, s.card = k → ∀ hs : (∀ i ∈ s, i < j),
        c (insert y (s.attach.image (fun i => branchB k c x i.1))) =
        c (insert x (s.attach.image (fun i => branchB k c x i.1))))) y then
      @Classical.epsilon α ⟨x⟩ (fun y => (∀ i (hi : i < j), y ≠ branchB k c x i) ∧
      (∀ s : Finset J, s.card = k → ∀ hs : (∀ i ∈ s, i < j),
        c (insert y (s.attach.image (fun i => branchB k c x i.1))) =
        c (insert x (s.attach.image (fun i => branchB k c x i.1))))) else x) = _
  rw [hP]
  simp

lemma branchB_spec {α C J : Type w} [LinearOrder J] [WellFoundedLT J] (k : ℕ)
    (c : Finset α → C) (x : α) (j : J) (hne : ∀ i, i < j → branchB k c x i ≠ x) :
    bP k c x j (branchB k c x j) := by
  have hex : ∃ y, bP k c x j y := ⟨x, fun i hi h => hne i hi h.symm, fun _ _ _ => rfl⟩
  rw [branchB_eq k c x j, if_pos hex]
  exact Classical.epsilon_spec hex

lemma branchB_agree {α C J : Type w} [LinearOrder J] [WellFoundedLT J] (k : ℕ)
    (c : Finset α → C) (x x' : α) (j : J)
    (hx : ∀ l, l < j → branchB k c x l ≠ x) (hx' : ∀ l, l < j → branchB k c x' l ≠ x')
    (hc : ∀ s : Finset J, s.card = k → (∀ i ∈ s, i < j) →
      c (insert x (s.image (branchB k c x))) = c (insert x' (s.image (branchB k c x')))) :
    ∀ i, i ≤ j → branchB k c x i = branchB k c x' i := by
  intro i
  induction i using WellFoundedLT.induction with
  | _ i ih =>
  intro hij
  have hagree : ∀ l, l < i → branchB k c x l = branchB k c x' l :=
    fun l hl => ih l hl (hl.le.trans hij)
  have himg : ∀ s : Finset J, (∀ l ∈ s, l < i) →
      s.image (branchB k c x) = s.image (branchB k c x') :=
    fun s hs => Finset.image_congr (fun l hl => hagree l (hs l hl))
  have hPeq : bP k c x i = bP k c x' i := by
    funext y
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun l hl => (hagree l hl) ▸ h1 l hl, fun s hs hsi => ?_⟩
      rw [← himg s hsi, h2 s hs hsi, hc s hs (fun l hl => (hsi l hl).trans_le hij), himg s hsi]
    · rintro ⟨h1, h2⟩
      refine ⟨fun l hl => (hagree l hl).symm ▸ h1 l hl, fun s hs hsi => ?_⟩
      rw [himg s hsi, h2 s hs hsi, ← hc s hs (fun l hl => (hsi l hl).trans_le hij), himg s hsi]
  have hex : ∃ y, bP k c x i y :=
    ⟨x, fun l hl h => hx l (hl.trans_le hij) h.symm, fun _ _ _ => rfl⟩
  have hex' : ∃ y, bP k c x' i y :=
    ⟨x', fun l hl h => hx' l (hl.trans_le hij) h.symm, fun _ _ _ => rfl⟩
  rw [branchB_eq k c x i, branchB_eq k c x' i, if_pos hex, if_pos hex', hPeq]

end PartitionBranch

open Classical in
/-- End-homogeneous sequences (branch-per-point counting argument). -/
theorem exists_end_homogeneous {α C : Type w} (μ : Cardinal.{w}) (hμ : ℵ₀ ≤ μ) (hC : #C ≤ μ)
    (hα : 2 ^ μ < #α) (k : ℕ) (c : Finset α → C) :
    ∃ (J : Type w) (_ : LinearOrder J) (_ : WellFoundedLT J) (a : J → α),
      #J = Order.succ μ ∧ Function.Injective a ∧
      ∀ (s : Finset J) (j j' : J), s.card = k → (∀ i ∈ s, i < j) → (∀ i ∈ s, i < j') →
        c (insert (a j) (s.image a)) = c (insert (a j') (s.image a)) := by
  obtain ⟨J, _, _, hJcard, hJ⟩ := exists_wellOrder_succ μ
  have hB : ∃ x : α, ∀ j : J, branchB k c x j ≠ x := by
    by_contra hcon
    push_neg at hcon
    let jx : α → J := fun x => (wellFounded_lt (α := J)).min {j | branchB k c x j = x} (hcon x)
    have hjx : ∀ x, branchB k c x (jx x) = x :=
      fun x => (wellFounded_lt (α := J)).min_mem {j | branchB k c x j = x} (hcon x)
    have hjxmin : ∀ x l, l < jx x → branchB k c x l ≠ x :=
      fun x l hl h => (wellFounded_lt (α := J)).not_lt_min {j | branchB k c x j = x} h hl
    let code : α → Σ j : J, ({s : Finset J // ∀ i ∈ s, i < j} → Option C) :=
      fun x => ⟨jx x, fun s => some (c (insert x (s.1.image (branchB k c x))))⟩
    have key : ∀ (j j' : J) (hjj : j = j') (f : {s : Finset J // ∀ i ∈ s, i < j} → Option C)
        (f' : {s : Finset J // ∀ i ∈ s, i < j'} → Option C), HEq f f' →
        ∀ s (hs : ∀ i ∈ s, i < j), f ⟨s, hs⟩ = f' ⟨s, hjj ▸ hs⟩ := by
      intro j j' hjj
      subst hjj
      intro f f' hff s hs
      rw [eq_of_heq hff]
    have hinj : Function.Injective code := by
      intro x x' h
      obtain ⟨hj, hf⟩ := Sigma.mk.inj_iff.mp h
      have hagree := branchB_agree k c x x' (jx x) (hjxmin x)
        (fun l hl => hjxmin x' l (hj ▸ hl))
        (fun s _ hsi => Option.some.inj (key _ _ hj _ _ hf s hsi))
      calc x = branchB k c x (jx x) := (hjx x).symm
        _ = branchB k c x' (jx x) := hagree (jx x) le_rfl
        _ = branchB k c x' (jx x') := by rw [hj]
        _ = x' := hjx x'
    have hle : #α ≤ 2 ^ μ := by
      calc #α ≤ #(Σ j : J, ({s : Finset J // ∀ i ∈ s, i < j} → Option C)) :=
            Cardinal.mk_le_of_injective hinj
        _ = Cardinal.sum (fun j : J => #({s : Finset J // ∀ i ∈ s, i < j} → Option C)) :=
            Cardinal.mk_sigma _
        _ ≤ Cardinal.sum (fun _ : J => 2 ^ μ) :=
            Cardinal.sum_le_sum _ _ (fun j => mk_fun_option_le_two_pow hμ
              (mk_finset_below_le hμ j (hJ j)) hC)
        _ = #J * 2 ^ μ := Cardinal.sum_const' _ _
        _ ≤ 2 ^ μ := by rw [hJcard]; exact succ_mul_two_pow_le hμ
    exact absurd hα (not_lt_of_ge hle)
  obtain ⟨x, hx⟩ := hB
  have hspec : ∀ j, bP k c x j (branchB k c x j) := fun j => branchB_spec k c x j (fun i _ => hx i)
  refine ⟨J, inferInstance, inferInstance, branchB k c x, hJcard, ?_, ?_⟩
  · intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij.symm ((hspec j).1 i h)
    · exact h
    · exact absurd hij ((hspec i).1 j h)
  · intro s j j' hs hj hj'
    rw [(hspec j).2 s hs hj, (hspec j').2 s hs hj']

/-- Finite-arity partition lemma (Erdos-Rado style). -/
theorem exists_homogeneous_card (k : ℕ) (ξ ν : Cardinal.{w}) :
    ∃ R : Cardinal.{w}, ∀ (α C : Type w), #C ≤ ξ → R ≤ #α → ∀ c : Finset α → C,
      ∃ H : Set α, ν ≤ #H ∧ HomogeneousOn c k H :=
  exists_homogeneous_card_of_end (fun μ hμ hC hα k c => exists_end_homogeneous μ hμ hC hα k c) k ξ ν

/-- Pigeonhole over a set of colours: if every cardinal threshold is met by some colour and the
property is downward closed in the threshold, then one colour meets all thresholds. -/
lemma exists_unbounded_colour {Col : Type w} (P : Col → Cardinal.{w} → Prop)
    (hanti : ∀ e θ θ', θ ≤ θ' → P e θ' → P e θ) (h : ∀ θ : Cardinal.{w}, ∃ e, P e θ) :
    ∃ e, ∀ θ, P e θ := by
  by_contra hne
  push_neg at hne
  choose θe hθe using hne
  obtain ⟨e, he⟩ := h (⨆ e, θe e)
  exact hθe e (hanti e _ _ (le_ciSup (Cardinal.bddAbove_range θe) e) he)

/-- Simultaneous homogeneity in all arities up to `n` (last assertion of the partition lemma). -/
theorem exists_homogeneous_card_upto (n : ℕ) (ξ ν : Cardinal.{w}) :
    ∃ R : Cardinal.{w}, ∀ (α C : Type w), #C ≤ ξ → R ≤ #α → ∀ c : Finset α → C,
      ∃ H : Set α, ν ≤ #H ∧ ∀ k, k ≤ n → HomogeneousOn c k H := by
  induction n generalizing ν with
  | zero =>
    obtain ⟨R, hR⟩ := exists_homogeneous_card 0 ξ ν
    refine ⟨R, fun α C hC hα c => ?_⟩
    obtain ⟨H, hH, hhom⟩ := hR α C hC hα c
    exact ⟨H, hH, fun k hk => by rw [Nat.le_zero.mp hk]; exact hhom⟩
  | succ n ih =>
    obtain ⟨R₁, hR₁⟩ := exists_homogeneous_card (n+1) ξ ν
    obtain ⟨R₀, hR₀⟩ := ih R₁
    refine ⟨R₀, fun α C hC hα c => ?_⟩
    obtain ⟨H₀, hH₀, hhom₀⟩ := hR₀ α C hC hα c
    obtain ⟨H₁, hH₁, hhom₁⟩ := hR₁ (↥H₀) C hC hH₀
      (fun s => c (s.map (Function.Embedding.subtype _)))
    have hsub : Subtype.val '' H₁ ⊆ H₀ := by
      rintro _ ⟨x, -, rfl⟩; exact x.2
    refine ⟨Subtype.val '' H₁, ?_, fun k hk => ?_⟩
    · rw [Cardinal.mk_image_eq Subtype.val_injective]; exact hH₁
    · rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · exact homogeneousOn_mono (hhom₀ k (Nat.lt_succ_iff.mp hk)) hsub
      · intro s t hs ht hsH htH
        classical
        have key : ∀ u : Finset α, (↑u : Set α) ⊆ Subtype.val '' H₁ →
            (u.subtype (· ∈ H₀)).map (Function.Embedding.subtype _) = u ∧
            (↑(u.subtype (· ∈ H₀)) : Set ↥H₀) ⊆ H₁ := by
          intro u hu
          refine ⟨Finset.subtype_map_of_mem (fun x hx => hsub (hu hx)), ?_⟩
          intro x hx
          rw [Finset.mem_coe, Finset.mem_subtype] at hx
          obtain ⟨y, hy, hyx⟩ := hu hx
          rwa [← Subtype.ext hyx]
        obtain ⟨es, hs1⟩ := key s hsH
        obtain ⟨et, ht1⟩ := key t htH
        have hcs : (s.subtype (· ∈ H₀)).card = n + 1 := by
          have := congrArg Finset.card es; rw [Finset.card_map] at this; omega
        have hct : (t.subtype (· ∈ H₀)).card = n + 1 := by
          have := congrArg Finset.card et; rw [Finset.card_map] at this; omega
        have := hhom₁ _ _ hcs hct hs1 ht1
        simp only at this
        rw [es, et] at this
        exact this

/-- Finite-support system of small strong submodels (first step of the order presentation). -/
theorem exists_finite_support_system {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {lam : Cardinal.{w}} (hLS : K.LSLe lam) {M : Type w} [L.Structure M] (hM : K.mem M)
    {A : Type w} (a : A → M) :
    ∃ Msub : Finset A → L.Substructure M,
      (∀ s, K.strong (Msub s).subtype) ∧ (∀ s, #(Msub s) ≤ lam) ∧
      (∀ s, ∀ i ∈ s, a i ∈ Msub s) ∧ (∀ s t, s ⊆ t → Msub s ≤ Msub t) ∧
      (∀ s t (hle : Msub s ≤ Msub t), K.strong (Substructure.inclusion hle)) := by
  classical
  have hlam : ℵ₀ ≤ lam := lsLe_aleph0_le hLS
  set P : Finset A → L.Substructure M → Prop := fun s S =>
    K.strong S.subtype ∧ #S ≤ lam ∧ a '' (↑s : Set A) ⊆ S
  let gen : ∀ s : Finset A, (∀ t ⊂ s, {S // P t S}) → Set M := fun s prev =>
    a '' (↑s : Set A) ∪ ⋃ t : {t : Finset A // t ⊂ s}, (↑(prev t.1 t.2).1 : Set M)
  have hgen : ∀ s prev, #(gen s prev) ≤ lam := by
    intro s prev
    haveI : Finite {t : Finset A // t ⊂ s} :=
      Finite.of_injective (fun t : {t : Finset A // t ⊂ s} =>
        (⟨t.1, Finset.mem_powerset.2 t.2.1⟩ : s.powerset)) (by
          intro x y hxy; have h := congrArg Subtype.val hxy; exact Subtype.ext h)
    refine (Cardinal.mk_union_le _ _).trans ?_
    have h1 : #(a '' (↑s : Set A)) ≤ lam :=
      (Cardinal.mk_image_le).trans ((Cardinal.lt_aleph0_of_finite _).le.trans hlam)
    have h2 : #(⋃ t : {t : Finset A // t ⊂ s}, (↑(prev t.1 t.2).1 : Set M)) ≤ lam := by
      refine (Cardinal.mk_iUnion_le _).trans ?_
      refine (mul_le_mul' ((Cardinal.lt_aleph0_of_finite _).le.trans hlam)
        (ciSup_le' fun t => by exact (prev t.1 t.2).2.2.1)).trans ?_
      rw [Cardinal.mul_eq_self hlam]
    calc _ ≤ lam + lam := add_le_add h1 h2
      _ = lam := Cardinal.add_eq_self hlam
  let step : ∀ s : Finset A, (∀ t ⊂ s, {S // P t S}) → {S // P s S} := fun s prev =>
    ⟨Classical.choose (hLS.2 M hM (gen s prev)), by
      obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (hLS.2 M hM (gen s prev))
      exact ⟨h2, h3.trans ((add_le_add (hgen s prev) le_rfl).trans
        (Cardinal.add_eq_self hlam).le), fun x hx => h1 (Or.inl hx)⟩⟩
  have hstep : ∀ s prev t (ht : t ⊂ s), (prev t ht).1 ≤ (step s prev).1 := by
    intro s prev t ht x hx
    exact (Classical.choose_spec (hLS.2 M hM (gen s prev))).1
      (Or.inr (Set.mem_iUnion.2 ⟨⟨t, ht⟩, hx⟩))
  let F : ∀ s : Finset A, {S // P s S} := fun s => Finset.strongInduction step s
  have hmono : ∀ s t, s ⊆ t → (F s).1 ≤ (F t).1 := by
    intro s t hst
    rcases eq_or_ssubset_of_subset hst with rfl | hlt
    · exact le_rfl
    · have := hstep t (fun u _ => F u) s hlt
      have e : F t = step t (fun u _ => F u) := Finset.strongInduction_eq step t
      rw [e]; exact this
  refine ⟨fun s => (F s).1, fun s => (F s).2.1, fun s => (F s).2.2.1,
    fun s i hi => (F s).2.2.2 ⟨i, hi, rfl⟩, hmono, fun s t hle => ?_⟩
  exact strong_inclusion_of_subtype K hle (F s).2.1 (F t).2.1

/-- Recovery of membership from small models: a structure is a member iff it is the union of a
nonempty directed family of members of size at most `lam` with strong inclusions. -/
theorem mem_iff_directed_small {L : FirstOrder.Language.{w, w}} (K : AEC L) {lam : Cardinal.{w}}
    (hLS : K.LSLe lam) (N : Type w) [L.Structure N] :
    K.mem N ↔ ∃ (I : Type w) (_ : Nonempty I) (S : I → L.Substructure N),
      Directed (· ≤ ·) S ∧ (∀ i, K.mem (S i) ∧ #(S i) ≤ lam) ∧
      (∀ i j (h : S i ≤ S j), K.strong (Substructure.inclusion h)) ∧ (⨆ i, S i) = ⊤ := by
  constructor
  · intro hN
    obtain ⟨hne, hdir, htop⟩ := small_strong_subs_directed K hLS hN
    refine ⟨{S : L.Substructure N // K.strong S.subtype ∧ #S ≤ lam}, hne, fun S => S.1, hdir,
      fun S => ⟨(K.mem_of_strong _ S.2.1).1, S.2.2⟩, fun S T h => ?_, htop⟩
    exact strong_inclusion_of_subtype K h S.2.1 T.2.1
  · rintro ⟨I, hI, S, hdir, hS, hstr, htop⟩
    have h := (directed_chain K N S hdir (fun i => (hS i).1) hstr).1
    rw [htop] at h
    exact (mem_top_iff K).1 h

/-- Sequential choice of a coherent colour sequence: if the realizability predicate `Q n` only
depends on the first `n` colours, holds at stage `0`, and can always be extended by one more
colour, then some infinite colour sequence satisfies every `Q n`. -/
lemma exists_colour_sequence {Col : ℕ → Type w} (d₀ : ∀ k, Col k)
    (Q : ℕ → (∀ k, Col k) → Prop)
    (hcongr : ∀ n d d', (∀ k, k < n → d k = d' k) → Q n d → Q n d')
    (h0 : Q 0 d₀)
    (hstep : ∀ n d, Q n d → ∃ e : Col n, Q (n + 1) (Function.update d n e)) :
    ∃ d : ∀ k, Col k, ∀ n, Q n d := by
  classical
  let seq : ∀ n, {d : ∀ k, Col k // Q n d} := fun n =>
    Nat.rec (motive := fun n => {d : ∀ k, Col k // Q n d}) ⟨d₀, h0⟩
      (fun n p => ⟨Function.update p.1 n (Classical.choose (hstep n p.1 p.2)),
        Classical.choose_spec (hstep n p.1 p.2)⟩) n
  have hsucc : ∀ n, (seq (n + 1)).1 = Function.update (seq n).1 n
      (Classical.choose (hstep n (seq n).1 (seq n).2)) := fun n => rfl
  have hstab : ∀ n m, n ≤ m → ∀ k, k < n → (seq m).1 k = (seq n).1 k := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => intro k _; rfl
    | succ m hnm ih =>
      intro k hk
      rw [hsucc, Function.update_of_ne (by omega)]
      exact ih k hk
  refine ⟨fun k => (seq (k + 1)).1 k, fun n => ?_⟩
  refine hcongr n (seq n).1 _ (fun k hk => ?_) (seq n).2
  exact hstab (k + 1) n (by omega) k (by omega)

/-- A finite-support sample on a member `M`: a linear order on `M`, small strong substructures
`Msub s` indexed by the finite subsets of `M` (monotone, containing `s`), and enumerations of the
`Msub s` (for nonempty `s`) by a fixed set of size `lam`. -/
structure SupportSample {L : FirstOrder.Language.{w, w}} (K : AEC L) (lam : Cardinal.{w})
    (M : Type w) [L.Structure M] where
  lo : LinearOrder M
  Msub : Finset M → L.Substructure M
  strong : ∀ s, K.strong (Msub s).subtype
  card_le : ∀ s, #(Msub s) ≤ lam
  mem : ∀ s, ∀ i ∈ s, i ∈ Msub s
  mono : ∀ s t, s ⊆ t → Msub s ≤ Msub t
  enum : Finset M → lam.out → M
  enum_range : ∀ s, s.Nonempty → Set.range (enum s) = (Msub s : Set M)

/-- Every nonempty member carries a finite-support sample. -/
lemma exists_supportSample {L : FirstOrder.Language.{w, w}} (K : AEC L) {lam : Cardinal.{w}}
    (hLS : K.LSLe lam) {M : Type w} [L.Structure M] (hM : K.mem M) [Nonempty M] :
    Nonempty (SupportSample K lam M) := by
  classical
  obtain ⟨Msub, hstr, hcard, hmem, hmono, -⟩ := exists_finite_support_system K hLS hM (id : M → M)
  have hex : ∀ s : Finset M, s.Nonempty →
      ∃ f : lam.out → M, Set.range f = (Msub s : Set M) := by
    intro s hs
    obtain ⟨i, hi⟩ := hs
    haveI : Nonempty ↥(Msub s) := ⟨⟨i, hmem s i hi⟩⟩
    have hle : #↥(Msub s) ≤ #lam.out := by rw [Cardinal.mk_out]; exact hcard s
    obtain ⟨g⟩ := (Cardinal.le_def _ _).1 hle
    refine ⟨fun x => (Function.invFun g x).1, ?_⟩
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact (Function.invFun g x).2
    · intro hy
      obtain ⟨x, hx⟩ := Function.invFun_surjective g.injective ⟨y, hy⟩
      exact ⟨x, by simp only [hx]⟩
  let enum : Finset M → lam.out → M := fun s =>
    if h : s.Nonempty then Classical.choose (hex s h) else fun _ => Classical.arbitrary M
  refine ⟨{ lo := linearOrderOfWellOrder (WellOrderingRel : M → M → Prop)
            Msub := Msub, strong := hstr, card_le := hcard, mem := hmem, mono := hmono,
            enum := enum, enum_range := fun s hs => ?_ }⟩
  simp only [enum, dif_pos hs]
  exact Classical.choose_spec (hex s hs)

/-- Morley-method core of the order presentation: for any system of colourings of the finite
subsets of finite-support samples, there is one colour sequence `d` such that for every `n` and
every cardinal `θ` some sample has a set `H` of size at least `θ` all of whose `k`-subsets, for
every `k < n`, have colour `d k`. -/
theorem exists_template {L : FirstOrder.Language.{w, w}} (K : AEC L) {lam : Cardinal.{w}}
    (hLS : K.LSLe lam)
    (hlarge : ∀ θ : Cardinal.{w}, ∃ (M : Type w) (_ : L.Structure M), K.mem M ∧ θ ≤ #M)
    (Col : ℕ → Type w)
    (col : ∀ (k : ℕ) (M : Type w) [L.Structure M], SupportSample K lam M → Finset M → Col k) :
    ∃ d : ∀ k, Col k, ∀ (n : ℕ) (θ : Cardinal.{w}),
      ∃ (M : Type w) (_ : L.Structure M) (_ : K.mem M) (σ : SupportSample K lam M) (H : Set M),
        θ ≤ #H ∧ ∀ k, k < n → ∀ s : Finset M, s.card = k → (↑s : Set M) ⊆ H →
          col k M σ s = d k := by
  classical
  have hsample : ∀ θ : Cardinal.{w}, ∃ (M : Type w) (_ : L.Structure M) (_ : K.mem M)
      (_ : SupportSample K lam M), θ ≤ #M := by
    intro θ
    obtain ⟨M, str, hM, hθ⟩ := hlarge (max θ 1)
    have hne : Nonempty M :=
      Cardinal.mk_ne_zero_iff.1 (Cardinal.one_le_iff_ne_zero.1 ((le_max_right θ 1).trans hθ))
    exact ⟨M, str, hM, (exists_supportSample K hLS hM).some, (le_max_left θ 1).trans hθ⟩
  obtain ⟨M₀, str₀, hM₀, σ₀, -⟩ := hsample 1
  let Q : ℕ → (∀ k, Col k) → Prop := fun n d => ∀ θ : Cardinal.{w},
      ∃ (M : Type w) (_ : L.Structure M) (_ : K.mem M) (σ : SupportSample K lam M) (H : Set M),
        θ ≤ #H ∧ ∀ k, k < n → ∀ s : Finset M, s.card = k → (↑s : Set M) ⊆ H →
          col k M σ s = d k
  have hcongr : ∀ n d d', (∀ k, k < n → d k = d' k) → Q n d → Q n d' := by
    intro n d d' hdd hQ θ
    obtain ⟨M, str, hM, σ, H, hH, hc⟩ := hQ θ
    exact ⟨M, str, hM, σ, H, hH, fun k hk s hs hsH => (hc k hk s hs hsH).trans (hdd k hk)⟩
  have h0 : Q 0 (fun k => @col k M₀ str₀ σ₀ ∅) := by
    intro θ
    obtain ⟨M, str, hM, σ, hθ⟩ := hsample θ
    refine ⟨M, str, hM, σ, Set.univ, by rw [Cardinal.mk_univ]; exact hθ, ?_⟩
    intro k hk; omega
  have hstep : ∀ n d, Q n d → ∃ e : Col n, Q (n + 1) (Function.update d n e) := by
    intro n d hQ
    let P : Col n → Cardinal.{w} → Prop := fun e θ =>
      ∃ (M : Type w) (_ : L.Structure M) (_ : K.mem M) (σ : SupportSample K lam M) (H : Set M),
        θ ≤ #H ∧ (∀ k, k < n → ∀ s : Finset M, s.card = k → (↑s : Set M) ⊆ H →
          col k M σ s = d k) ∧
        (∀ s : Finset M, s.card = n → (↑s : Set M) ⊆ H → col n M σ s = e)
    have hanti : ∀ e θ θ', θ ≤ θ' → P e θ' → P e θ := by
      intro e θ θ' hle ⟨M, str, hM, σ, H, hH, h1, h2⟩
      exact ⟨M, str, hM, σ, H, hle.trans hH, h1, h2⟩
    have hP : ∀ θ : Cardinal.{w}, ∃ e, P e θ := by
      intro θ
      obtain ⟨R, hR⟩ := exists_homogeneous_card n (#(Col n)) θ
      obtain ⟨M, str, hM, σ, H, hH, hc⟩ := hQ R
      obtain ⟨H₁, hH₁, hhom⟩ := hR (↥H) (Col n) le_rfl hH
        (fun s => @col n M str σ (s.map (Function.Embedding.subtype _)))
      have hsub : Subtype.val '' H₁ ⊆ H := by
        rintro _ ⟨x, -, rfl⟩; exact x.2
      have key : ∀ u : Finset M, (↑u : Set M) ⊆ Subtype.val '' H₁ →
          (u.subtype (· ∈ H)).map (Function.Embedding.subtype _) = u ∧
          (↑(u.subtype (· ∈ H)) : Set ↥H) ⊆ H₁ := by
        intro u hu
        refine ⟨Finset.subtype_map_of_mem (fun x hx => hsub (hu hx)), ?_⟩
        intro x hx
        rw [Finset.mem_coe, Finset.mem_subtype] at hx
        obtain ⟨y, hy, hyx⟩ := hu hx
        rwa [← Subtype.ext hyx]
      have hcard : ∀ u : Finset M, (↑u : Set M) ⊆ Subtype.val '' H₁ → u.card = n →
          (u.subtype (· ∈ H)).card = n := by
        intro u hu hun
        have := congrArg Finset.card (key u hu).1; rw [Finset.card_map] at this; omega
      by_cases hex : ∃ s₀ : Finset M, s₀.card = n ∧ (↑s₀ : Set M) ⊆ Subtype.val '' H₁
      · obtain ⟨s₀, hs₀, hs₀H⟩ := hex
        refine ⟨@col n M str σ s₀, M, str, hM, σ, Subtype.val '' H₁, ?_,
          fun k hk s hs hsH => hc k hk s hs (hsH.trans hsub), ?_⟩
        · rw [Cardinal.mk_image_eq Subtype.val_injective]; exact hH₁
        · intro s hs hsH
          have := hhom _ _ (hcard s hsH hs) (hcard s₀ hs₀H hs₀) (key s hsH).2 (key s₀ hs₀H).2
          simp only at this
          rw [(key s hsH).1, (key s₀ hs₀H).1] at this
          exact this
      · refine ⟨@col n M str σ ∅, M, str, hM, σ, Subtype.val '' H₁, ?_,
          fun k hk s hs hsH => hc k hk s hs (hsH.trans hsub), ?_⟩
        · rw [Cardinal.mk_image_eq Subtype.val_injective]; exact hH₁
        · intro s hs hsH
          exact absurd ⟨s, hs, hsH⟩ hex
    obtain ⟨e, he⟩ := exists_unbounded_colour P hanti hP
    refine ⟨e, fun θ => ?_⟩
    obtain ⟨M, str, hM, σ, H, hH, h1, h2⟩ := he θ
    refine ⟨M, str, hM, σ, H, hH, fun k hk s hs hsH => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [Function.update_of_ne (by omega)]; exact h1 k hk s hs hsH
    · rw [Function.update_self]; exact h2 s hs hsH
  exact exists_colour_sequence _ Q hcongr h0 hstep

/-- Names of arity `k`: a nonempty set of positions together with an index of the enumeration. -/
abbrev Nm (lam : Cardinal.{w}) (k : ℕ) : Type w :=
  {t : Finset (Fin k) // t.Nonempty} × lam.out

/-- A colour of arity `k`: a complete atomic diagram on the names of arity `k`. -/
structure Colour (L : FirstOrder.Language.{w, w}) (lam : Cardinal.{w}) (k : ℕ) : Type w where
  eq : Nm lam k → Nm lam k → Prop
  rel : ∀ m : ℕ, L.Relations m → (Fin m → Nm lam k) → Prop
  fn : ∀ m : ℕ, L.Functions m → (Fin m → Nm lam k) → Nm lam k → Prop

/-- The element named by a name of arity `k` over a `k`-element set `s` of a sample. -/
noncomputable def nmOf {L : FirstOrder.Language.{w, w}} {K : AEC L} {lam : Cardinal.{w}}
    {M : Type w} [L.Structure M] (σ : SupportSample K lam M) (s : Finset M) {k : ℕ}
    (h : s.card = k) : Nm lam k → M :=
  fun p => σ.enum (p.1.1.map (@Finset.orderEmbOfFin M σ.lo s k h).toEmbedding) p.2

/-- The colour of a finite set of a sample (junk colour if the cardinality is not `k`). -/
noncomputable def colourOf {L : FirstOrder.Language.{w, w}} (K : AEC L) (lam : Cardinal.{w})
    (k : ℕ) (M : Type w) [L.Structure M] (σ : SupportSample K lam M) (s : Finset M) :
    Colour L lam k :=
  open Classical in
  if h : s.card = k then
    { eq := fun p q => nmOf σ s h p = nmOf σ s h q
      rel := fun m R x => Structure.RelMap R (fun i => nmOf σ s h (x i))
      fn := fun m f x y => Structure.funMap f (fun i => nmOf σ s h (x i)) = nmOf σ s h y }
  else ⟨fun _ _ => False, fun _ _ _ => False, fun _ _ _ _ => False⟩

lemma colourOf_of_card {L : FirstOrder.Language.{w, w}} (K : AEC L) (lam : Cardinal.{w})
    {k : ℕ} {M : Type w} [L.Structure M] (σ : SupportSample K lam M) (s : Finset M)
    (h : s.card = k) :
    colourOf K lam k M σ s =
      { eq := fun p q => nmOf σ s h p = nmOf σ s h q
        rel := fun m R x => Structure.RelMap R (fun i => nmOf σ s h (x i))
        fn := fun m f x y => Structure.funMap f (fun i => nmOf σ s h (x i)) = nmOf σ s h y } := by
  unfold colourOf
  rw [dif_pos h]

/-- Every named element lies in the piece of the whole set. -/
lemma nmOf_mem {L : FirstOrder.Language.{w, w}} {K : AEC L} {lam : Cardinal.{w}}
    {M : Type w} [L.Structure M] (σ : SupportSample K lam M) (s : Finset M) {k : ℕ}
    (h : s.card = k) (p : Nm lam k) : nmOf σ s h p ∈ σ.Msub s := by
  letI := σ.lo
  set t' := p.1.1.map (Finset.orderEmbOfFin s h).toEmbedding with ht'
  have hne : t'.Nonempty := p.1.2.map
  have hsub : t' ⊆ s := by
    intro x hx
    rw [ht', Finset.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact Finset.orderEmbOfFin_mem s h i
  have hmem : σ.enum t' p.2 ∈ (σ.Msub t' : Set M) := by
    rw [← σ.enum_range t' hne]; exact ⟨p.2, rfl⟩
  exact σ.mono t' s hsub hmem

/-- The names with full support enumerate the whole piece. -/
lemma exists_nmOf_univ {L : FirstOrder.Language.{w, w}} {K : AEC L} {lam : Cardinal.{w}}
    {M : Type w} [L.Structure M] (σ : SupportSample K lam M) (s : Finset M) {k : ℕ}
    (h : s.card = k) (hk : (Finset.univ : Finset (Fin k)).Nonempty) (x : M) (hx : x ∈ σ.Msub s) :
    ∃ η : lam.out, nmOf σ s h (⟨Finset.univ, hk⟩, η) = x := by
  letI := σ.lo
  have hmap : (Finset.univ : Finset (Fin k)).map (Finset.orderEmbOfFin s h).toEmbedding = s :=
    Finset.map_orderEmbOfFin_univ s h
  have hne : s.Nonempty := by rw [← hmap]; exact hk.map
  have hx' : x ∈ Set.range (σ.enum s) := by rw [σ.enum_range s hne]; exact hx
  obtain ⟨η, hη⟩ := hx'
  refine ⟨η, ?_⟩
  unfold nmOf
  simp only
  rw [hmap]; exact hη

/-- The concrete colour template: one sequence of colours (atomic diagrams) realized, for every
`n`, in arbitrarily large homogeneous sets of samples. -/
theorem exists_concrete_template {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {lam : Cardinal.{w}} (hLS : K.LSLe lam)
    (hlarge : ∀ θ : Cardinal.{w}, ∃ (M : Type w) (_ : L.Structure M), K.mem M ∧ θ ≤ #M) :
    ∃ d : ∀ k, Colour L lam k, ∀ (n : ℕ) (θ : Cardinal.{w}),
      ∃ (M : Type w) (_ : L.Structure M) (_ : K.mem M) (σ : SupportSample K lam M) (H : Set M),
        θ ≤ #H ∧ ∀ k, k < n → ∀ s : Finset M, s.card = k → (↑s : Set M) ⊆ H →
          colourOf K lam k M σ s = d k :=
  exists_template K hLS hlarge (Colour L lam) (fun k M _ σ s => colourOf K lam k M σ s)

/-- Pieces of equal colour (possibly in different samples) are isomorphic by the map that preserves
names: this is how a colour determines the isomorphism type of its finite-support piece. -/
theorem colour_eq_equiv {L : FirstOrder.Language.{w, w}} {K : AEC L} {lam : Cardinal.{w}}
    {M M' : Type w} [L.Structure M] [L.Structure M']
    (σ : SupportSample K lam M) (σ' : SupportSample K lam M')
    {k : ℕ} (hk : (Finset.univ : Finset (Fin k)).Nonempty)
    (s : Finset M) (s' : Finset M') (h : s.card = k) (h' : s'.card = k)
    (hcol : colourOf K lam k M σ s = colourOf K lam k M' σ' s') :
    ∃ e : ↥(σ.Msub s) ≃[L] ↥(σ'.Msub s'),
      ∀ p : Nm lam k,
        e ⟨nmOf σ s h p, nmOf_mem σ s h p⟩ = ⟨nmOf σ' s' h' p, nmOf_mem σ' s' h' p⟩ := by
  classical
  rw [colourOf_of_card K lam σ s h, colourOf_of_card K lam σ' s' h'] at hcol
  have hE : ∀ p q, nmOf σ s h p = nmOf σ s h q ↔ nmOf σ' s' h' p = nmOf σ' s' h' q :=
    fun p q => iff_of_eq (congrFun (congrFun (congrArg Colour.eq hcol) p) q)
  have hR : ∀ m (R : L.Relations m) (x : Fin m → Nm lam k),
      Structure.RelMap R (fun i => nmOf σ s h (x i)) ↔
        Structure.RelMap R (fun i => nmOf σ' s' h' (x i)) :=
    fun m R x => iff_of_eq (congrFun (congrFun (congrFun (congrArg Colour.rel hcol) m) R) x)
  have hF : ∀ m (f : L.Functions m) (x : Fin m → Nm lam k) (y : Nm lam k),
      Structure.funMap f (fun i => nmOf σ s h (x i)) = nmOf σ s h y ↔
        Structure.funMap f (fun i => nmOf σ' s' h' (x i)) = nmOf σ' s' h' y :=
    fun m f x y =>
      iff_of_eq (congrFun (congrFun (congrFun (congrFun (congrArg Colour.fn hcol) m) f) x) y)
  have hname : ∀ x : ↥(σ.Msub s), ∃ p : Nm lam k, nmOf σ s h p = x := fun x =>
    let ⟨η, hη⟩ := exists_nmOf_univ σ s h hk x.1 x.2
    ⟨(⟨Finset.univ, hk⟩, η), hη⟩
  have hname' : ∀ x : ↥(σ'.Msub s'), ∃ p : Nm lam k, nmOf σ' s' h' p = x := fun x =>
    let ⟨η, hη⟩ := exists_nmOf_univ σ' s' h' hk x.1 x.2
    ⟨(⟨Finset.univ, hk⟩, η), hη⟩
  choose nameOf hnameOf using hname
  choose nameOf' hnameOf' using hname'
  let toF : ↥(σ.Msub s) → ↥(σ'.Msub s') := fun x =>
    ⟨nmOf σ' s' h' (nameOf x), nmOf_mem σ' s' h' _⟩
  let invF : ↥(σ'.Msub s') → ↥(σ.Msub s) := fun y =>
    ⟨nmOf σ s h (nameOf' y), nmOf_mem σ s h _⟩
  have key : ∀ p, toF ⟨nmOf σ s h p, nmOf_mem σ s h p⟩ = ⟨nmOf σ' s' h' p, nmOf_mem σ' s' h' p⟩ := by
    intro p
    apply Subtype.ext
    exact (hE _ _).1 (hnameOf ⟨nmOf σ s h p, nmOf_mem σ s h p⟩)
  have key' : ∀ p, invF ⟨nmOf σ' s' h' p, nmOf_mem σ' s' h' p⟩ = ⟨nmOf σ s h p, nmOf_mem σ s h p⟩ := by
    intro p
    apply Subtype.ext
    exact (hE _ _).2 (hnameOf' ⟨nmOf σ' s' h' p, nmOf_mem σ' s' h' p⟩)
  have hx : ∀ x : ↥(σ.Msub s), x = ⟨nmOf σ s h (nameOf x), nmOf_mem σ s h _⟩ :=
    fun x => Subtype.ext (hnameOf x).symm
  have hx' : ∀ x : ↥(σ'.Msub s'), x = ⟨nmOf σ' s' h' (nameOf' x), nmOf_mem σ' s' h' _⟩ :=
    fun x => Subtype.ext (hnameOf' x).symm
  refine ⟨{ toFun := toF, invFun := invF, left_inv := ?_, right_inv := ?_,
            map_fun' := ?_, map_rel' := ?_ }, key⟩
  · intro x
    show invF (toF x) = x
    rw [hx x, key, key']
  · intro y
    show toF (invF y) = y
    rw [hx' y, key', key]
  · intro m f x
    apply Subtype.ext
    have h1 : Structure.funMap f (fun i => nmOf σ s h (nameOf (x i))) =
        nmOf σ s h (nameOf (Structure.funMap f x)) := by
      simp only [hnameOf]; rfl
    have h2 := (hF m f (fun i => nameOf (x i)) _).1 h1
    exact h2.symm
  · intro m R x
    have h3 := hR m R (fun i => nameOf (x i))
    simp only [hnameOf] at h3
    exact h3.symm

/-- Transport of names along an order embedding of positions. -/
def Nm.map {lam : Cardinal.{w}} {j k : ℕ} (q : Fin j ↪o Fin k) (p : Nm lam j) : Nm lam k :=
  (⟨p.1.1.map q.toEmbedding, p.1.2.map⟩, p.2)

/-- Restriction of a colour of arity `k` to the positions selected by `q`. -/
def Colour.restrict {L : FirstOrder.Language.{w, w}} {lam : Cardinal.{w}} {j k : ℕ}
    (c : Colour L lam k) (q : Fin j ↪o Fin k) : Colour L lam j where
  eq p p' := c.eq (Nm.map q p) (Nm.map q p')
  rel m R x := c.rel m R (fun i => Nm.map q (x i))
  fn m f x y := c.fn m f (fun i => Nm.map q (x i)) (Nm.map q y)

/-- Names over a subset are names over the whole set, moved along the position embedding. -/
lemma nmOf_restrict {L : FirstOrder.Language.{w, w}} {K : AEC L} {lam : Cardinal.{w}}
    {M : Type w} [L.Structure M] (σ : SupportSample K lam M) (s s₁ : Finset M) {j k : ℕ}
    (h : s.card = k) (h₁ : s₁.card = j) (q : Fin j ↪o Fin k)
    (hq : ∀ i, (@Finset.orderEmbOfFin M σ.lo s k h) (q i) =
      (@Finset.orderEmbOfFin M σ.lo s₁ j h₁) i)
    (p : Nm lam j) : nmOf σ s₁ h₁ p = nmOf σ s h (Nm.map q p) := by
  unfold nmOf Nm.map
  simp only
  congr 1
  rw [Finset.map_map]
  congr 1
  ext i
  exact (hq i).symm

/-- The colour of a subset is the restriction of the colour of the whole set. -/
lemma colourOf_restrict {L : FirstOrder.Language.{w, w}} {K : AEC L} {lam : Cardinal.{w}}
    {M : Type w} [L.Structure M] (σ : SupportSample K lam M) (s s₁ : Finset M) {j k : ℕ}
    (h : s.card = k) (h₁ : s₁.card = j) (q : Fin j ↪o Fin k)
    (hq : ∀ i, (@Finset.orderEmbOfFin M σ.lo s k h) (q i) =
      (@Finset.orderEmbOfFin M σ.lo s₁ j h₁) i) :
    colourOf K lam j M σ s₁ = (colourOf K lam k M σ s).restrict q := by
  rw [colourOf_of_card K lam σ s₁ h₁, colourOf_of_card K lam σ s h]
  simp only [Colour.restrict, nmOf_restrict σ s s₁ h h₁ q hq]

/-- The subset of a `k`-element set at the positions selected by an order embedding `q`: it has
`j` elements and its increasing enumeration is the enumeration of the whole set composed with `q`. -/
lemma exists_subset_at_positions {M : Type w} (lo : LinearOrder M) (s : Finset M) {j k : ℕ}
    (h : s.card = k) (q : Fin j ↪o Fin k) :
    ∃ (s₁ : Finset M) (h₁ : s₁.card = j), s₁ ⊆ s ∧
      ∀ i, (@Finset.orderEmbOfFin M lo s k h) (q i) = (@Finset.orderEmbOfFin M lo s₁ j h₁) i := by
  letI := lo
  let s₁ : Finset M := Finset.univ.map (q.toEmbedding.trans (s.orderEmbOfFin h).toEmbedding)
  have h₁ : s₁.card = j := by simp [s₁]
  refine ⟨s₁, h₁, ?_, ?_⟩
  · intro x hx
    simp only [s₁, Finset.mem_map, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Finset.orderEmbOfFin_mem s h _
  · have hmono : StrictMono (fun i => s.orderEmbOfFin h (q i)) :=
      (s.orderEmbOfFin h).strictMono.comp q.strictMono
    have hmem : ∀ i, (fun i => s.orderEmbOfFin h (q i)) i ∈ s₁ := by
      intro i
      simp only [s₁, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨i, rfl⟩
    have := Finset.orderEmbOfFin_unique h₁ hmem hmono
    intro i
    exact congrFun this i

/-- The colour template can be chosen coherent: besides being realized in arbitrarily large
homogeneous sets, the colour of arity `j` is the restriction of the colour of arity `k` along
every order embedding of positions. -/
theorem exists_coherent_template {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {lam : Cardinal.{w}} (hLS : K.LSLe lam)
    (hlarge : ∀ θ : Cardinal.{w}, ∃ (M : Type w) (_ : L.Structure M), K.mem M ∧ θ ≤ #M) :
    ∃ d : ∀ k, Colour L lam k,
      (∀ (n : ℕ) (θ : Cardinal.{w}),
        ∃ (M : Type w) (_ : L.Structure M) (_ : K.mem M) (σ : SupportSample K lam M) (H : Set M),
          θ ≤ #H ∧ ∀ k, k < n → ∀ s : Finset M, s.card = k → (↑s : Set M) ⊆ H →
            colourOf K lam k M σ s = d k) ∧
      (∀ (j k : ℕ) (q : Fin j ↪o Fin k), d j = (d k).restrict q) := by
  obtain ⟨d, hd⟩ := exists_concrete_template K hLS hlarge
  refine ⟨d, hd, ?_⟩
  intro j k q
  have hjk : j ≤ k := by
    simpa using Fintype.card_le_of_embedding q.toEmbedding
  obtain ⟨M, inst, hM, σ, H, hH, hcol⟩ := hd (k + 1) Cardinal.aleph0
  have hinf : H.Infinite := by
    rw [← Set.infinite_coe_iff, ← Cardinal.aleph0_le_mk_iff]
    exact hH
  obtain ⟨s, hsH, hs⟩ := hinf.exists_subset_card_eq k
  obtain ⟨s₁, h₁, hsub, hq⟩ := exists_subset_at_positions σ.lo s hs q
  have e1 : colourOf K lam j M σ s₁ = d j :=
    hcol j (by omega) s₁ h₁ ((Finset.coe_subset.mpr hsub).trans hsH)
  have e2 : colourOf K lam k M σ s = d k := hcol k (by omega) s hs hsH
  rw [← e1, ← e2]
  exact colourOf_restrict σ s s₁ hs h₁ q hq

/-- Each colour of the template is realized by a piece: a small member with a naming map. Between
the pieces of arities `j` and `k` there is, for every order embedding of positions, a strong
embedding that moves names along the embedding. -/
theorem exists_piece_map {L : FirstOrder.Language.{w, w}} (K : AEC L) {lam : Cardinal.{w}}
    (d : ∀ k, Colour L lam k)
    {j k : ℕ} (hj : (Finset.univ : Finset (Fin j)).Nonempty) (q : Fin j ↪o Fin k)
    {M₁ M₂ : Type w} [L.Structure M₁] [L.Structure M₂]
    (σ₁ : SupportSample K lam M₁) (σ₂ : SupportSample K lam M₂)
    (s₁ : Finset M₁) (s₂ : Finset M₂) (h₁ : s₁.card = j) (h₂ : s₂.card = k)
    (hc₁ : colourOf K lam j M₁ σ₁ s₁ = d j) (hc₂ : colourOf K lam k M₂ σ₂ s₂ = d k)
    (hcoh : d j = (d k).restrict q) :
    ∃ g : ↥(σ₁.Msub s₁) ↪[L] ↥(σ₂.Msub s₂), K.strong g ∧
      ∀ p : Nm lam j, g ⟨nmOf σ₁ s₁ h₁ p, nmOf_mem σ₁ s₁ h₁ p⟩ =
        ⟨nmOf σ₂ s₂ h₂ (Nm.map q p), nmOf_mem σ₂ s₂ h₂ (Nm.map q p)⟩ := by
  obtain ⟨s', h', hsub, hq⟩ := exists_subset_at_positions σ₂.lo s₂ h₂ q
  have hcol : colourOf K lam j M₁ σ₁ s₁ = colourOf K lam j M₂ σ₂ s' := by
    rw [colourOf_restrict σ₂ s₂ s' h₂ h' q hq, hc₂, ← hcoh, hc₁]
  obtain ⟨e, he⟩ := colour_eq_equiv σ₁ σ₂ hj s₁ s' h₁ h' hcol
  have hle : σ₂.Msub s' ≤ σ₂.Msub s₂ := σ₂.mono _ _ hsub
  refine ⟨(Substructure.inclusion hle).comp e.toEmbedding, ?_, ?_⟩
  · exact K.strong_comp _ _ (K.strong_equiv e (K.mem_of_strong _ (σ₁.strong s₁)).1)
      (strong_inclusion_of_subtype K hle (σ₂.strong s') (σ₂.strong s₂))
  · intro p
    apply Subtype.ext
    have := congrArg Subtype.val (he p)
    simp only [Embedding.comp_apply, Substructure.coe_inclusion, Set.inclusion] at this ⊢
    exact this.trans (nmOf_restrict σ₂ s₂ s' h₂ h' q hq p)

/-- Every colour of a template realized in arbitrarily large homogeneous sets is the colour of an
actual `k`-element set of some sample. -/
lemma exists_piece {L : FirstOrder.Language.{w, w}} (K : AEC L) {lam : Cardinal.{w}}
    (d : ∀ k, Colour L lam k)
    (hreal : ∀ (n : ℕ) (θ : Cardinal.{w}),
        ∃ (M : Type w) (_ : L.Structure M) (_ : K.mem M) (σ : SupportSample K lam M) (H : Set M),
          θ ≤ #H ∧ ∀ k, k < n → ∀ s : Finset M, s.card = k → (↑s : Set M) ⊆ H →
            colourOf K lam k M σ s = d k) (k : ℕ) :
    ∃ (M : Type w) (_ : L.Structure M) (_ : K.mem M) (σ : SupportSample K lam M) (s : Finset M),
      s.card = k ∧ colourOf K lam k M σ s = d k := by
  obtain ⟨M, inst, hM, σ, H, hH, hcol⟩ := hreal (k + 1) Cardinal.aleph0
  have hinf : H.Infinite := by
    rw [← Set.infinite_coe_iff, ← Cardinal.aleph0_le_mk_iff]
    exact hH
  obtain ⟨s, hsH, hs⟩ := hinf.exists_subset_card_eq k
  exact ⟨M, inst, hM, σ, s, hs, hcol k (by omega) s hs hsH⟩

/-- Two maps out of a piece that agree on all named elements are equal. -/
lemma piece_hom_ext {L : FirstOrder.Language.{w, w}} {K : AEC L} {lam : Cardinal.{w}}
    {M N : Type w} [L.Structure M] [L.Structure N] (σ : SupportSample K lam M) (s : Finset M)
    {k : ℕ} (h : s.card = k) (hk : (Finset.univ : Finset (Fin k)).Nonempty)
    (g g' : ↥(σ.Msub s) ↪[L] N)
    (hgg : ∀ p : Nm lam k, g ⟨nmOf σ s h p, nmOf_mem σ s h p⟩ =
      g' ⟨nmOf σ s h p, nmOf_mem σ s h p⟩) :
    g = g' := by
  apply DFunLike.ext
  rintro ⟨x, hx⟩
  obtain ⟨η, rfl⟩ := exists_nmOf_univ σ s h hk x hx
  exact hgg _

lemma Nm.map_map {lam : Cardinal.{w}} {i j k : ℕ} (q : Fin i ↪o Fin j) (q' : Fin j ↪o Fin k)
    (p : Nm lam i) : Nm.map q' (Nm.map q p) = Nm.map (q.trans q') p := by
  unfold Nm.map
  refine Prod.ext (Subtype.ext ?_) rfl
  simp only [Finset.map_map]
  rfl

lemma Nm.map_refl {lam : Cardinal.{w}} {k : ℕ} (p : Nm lam k) :
    Nm.map (RelEmbedding.refl (fun x y : Fin k => x ≤ y)) p = p := by
  unfold Nm.map
  refine Prod.ext (Subtype.ext ?_) rfl
  exact Finset.map_refl

/-- Name-preserving maps between pieces compose: the composite of the maps for `q` and `q'` moves
names along `q.trans q'` (so by `piece_hom_ext` it is the piece map of the composite). -/
lemma piece_map_comp_names {L : FirstOrder.Language.{w, w}} {K : AEC L} {lam : Cardinal.{w}}
    {M₁ M₂ M₃ : Type w} [L.Structure M₁] [L.Structure M₂] [L.Structure M₃]
    (σ₁ : SupportSample K lam M₁) (σ₂ : SupportSample K lam M₂) (σ₃ : SupportSample K lam M₃)
    (s₁ : Finset M₁) (s₂ : Finset M₂) (s₃ : Finset M₃) {i j k : ℕ}
    (h₁ : s₁.card = i) (h₂ : s₂.card = j) (h₃ : s₃.card = k)
    (q : Fin i ↪o Fin j) (q' : Fin j ↪o Fin k)
    (g : ↥(σ₁.Msub s₁) ↪[L] ↥(σ₂.Msub s₂)) (g' : ↥(σ₂.Msub s₂) ↪[L] ↥(σ₃.Msub s₃))
    (hg : ∀ p : Nm lam i, g ⟨nmOf σ₁ s₁ h₁ p, nmOf_mem σ₁ s₁ h₁ p⟩ =
      ⟨nmOf σ₂ s₂ h₂ (Nm.map q p), nmOf_mem σ₂ s₂ h₂ (Nm.map q p)⟩)
    (hg' : ∀ p : Nm lam j, g' ⟨nmOf σ₂ s₂ h₂ p, nmOf_mem σ₂ s₂ h₂ p⟩ =
      ⟨nmOf σ₃ s₃ h₃ (Nm.map q' p), nmOf_mem σ₃ s₃ h₃ (Nm.map q' p)⟩) :
    ∀ p : Nm lam i, (g'.comp g) ⟨nmOf σ₁ s₁ h₁ p, nmOf_mem σ₁ s₁ h₁ p⟩ =
      ⟨nmOf σ₃ s₃ h₃ (Nm.map (q.trans q') p), nmOf_mem σ₃ s₃ h₃ (Nm.map (q.trans q') p)⟩ := by
  intro p
  rw [Embedding.comp_apply, hg, hg']
  apply Subtype.ext
  simp only [Nm.map_map]

/-- A realized coherent template: coherent colours together with, for every arity, a chosen piece
(a `k`-element set of a sample) realizing the colour of that arity. -/
structure PieceSys {L : FirstOrder.Language.{w, w}} (K : AEC L) (lam : Cardinal.{w}) where
  d : ∀ k, Colour L lam k
  coh : ∀ (j k : ℕ) (q : Fin j ↪o Fin k), d j = (d k).restrict q
  M : ℕ → Type w
  str : ∀ k, L.Structure (M k)
  mem : ∀ k, @AEC.mem L K (M k) (str k)
  σ : ∀ k, @SupportSample L K lam (M k) (str k)
  s : ∀ k, Finset (M k)
  card : ∀ k, (s k).card = k
  col : ∀ k, @colourOf L K lam k (M k) (str k) (σ k) (s k) = d k

/-- If the class has arbitrarily large members, a realized coherent template exists. -/
theorem exists_pieceSys {L : FirstOrder.Language.{w, w}} (K : AEC L) {lam : Cardinal.{w}}
    (hLS : K.LSLe lam)
    (hlarge : ∀ θ : Cardinal.{w}, ∃ (M : Type w) (_ : L.Structure M), K.mem M ∧ θ ≤ #M) :
    Nonempty (PieceSys K lam) := by
  obtain ⟨d, hreal, hcoh⟩ := exists_coherent_template K hLS hlarge
  choose M str mem σ s card col using exists_piece K d hreal
  exact ⟨⟨d, hcoh, M, str, mem, σ, s, card, col⟩⟩

/-- The piece of arity `k` of a realized template (a strong substructure of size at most `lam`). -/
abbrev PieceSys.P {L : FirstOrder.Language.{w, w}} {K : AEC L} {lam : Cardinal.{w}}
    (T : PieceSys K lam) (k : ℕ) : Type w :=
  ↥(@SupportSample.Msub L K lam (T.M k) (T.str k) (T.σ k) (T.s k))

noncomputable instance PieceSys.instStructureP {L : FirstOrder.Language.{w, w}} {K : AEC L}
    {lam : Cardinal.{w}} (T : PieceSys K lam) (k : ℕ) : L.Structure (T.P k) :=
  letI := T.str k; inferInstance

lemma PieceSys.P_mem {L : FirstOrder.Language.{w, w}} {K : AEC L} {lam : Cardinal.{w}}
    (T : PieceSys K lam) (k : ℕ) : K.mem (T.P k) := by
  letI := T.str k
  exact (K.mem_of_strong _ ((T.σ k).strong (T.s k))).1

lemma PieceSys.P_card_le {L : FirstOrder.Language.{w, w}} {K : AEC L} {lam : Cardinal.{w}}
    (T : PieceSys K lam) (k : ℕ) : #(T.P k) ≤ lam := by
  letI := T.str k
  exact (T.σ k).card_le (T.s k)

/-- For every order embedding of positions there is a strong embedding between the pieces that
moves names along the embedding. -/
lemma PieceSys.exists_pmap {L : FirstOrder.Language.{w, w}} {K : AEC L} {lam : Cardinal.{w}}
    (T : PieceSys K lam) {j k : ℕ}
    (hj : (Finset.univ : Finset (Fin j)).Nonempty) (q : Fin j ↪o Fin k) :
    ∃ g : T.P j ↪[L] T.P k, K.strong g ∧ ∀ p : Nm lam j,
      g ⟨@nmOf L K lam (T.M j) (T.str j) (T.σ j) (T.s j) j (T.card j) p,
          @nmOf_mem L K lam (T.M j) (T.str j) (T.σ j) (T.s j) j (T.card j) p⟩ =
        ⟨@nmOf L K lam (T.M k) (T.str k) (T.σ k) (T.s k) k (T.card k) (Nm.map q p),
          @nmOf_mem L K lam (T.M k) (T.str k) (T.σ k) (T.s k) k (T.card k) (Nm.map q p)⟩ := by
  letI := T.str j
  letI := T.str k
  exact exists_piece_map K T.d hj q (T.σ j) (T.σ k) (T.s j) (T.s k) (T.card j) (T.card k)
    (T.col j) (T.col k) (T.coh j k q)

/-- Position embedding: for finite sets `u ⊆ v` of a linear order, the order embedding of positions
through which the increasing enumeration of `u` factors. -/
lemma exists_posEmb {I : Type w} [LinearOrder I] (u v : Finset I) (huv : u ⊆ v) :
    ∃ q : Fin u.card ↪o Fin v.card,
      ∀ i, (v.orderEmbOfFin rfl) (q i) = (u.orderEmbOfFin rfl) i := by
  refine ⟨OrderEmbedding.ofStrictMono (fun i => (v.orderIsoOfFin rfl).symm
      ⟨u.orderEmbOfFin rfl i, huv (Finset.orderEmbOfFin_mem u rfl i)⟩) ?_, ?_⟩
  · intro a b hab
    apply (v.orderIsoOfFin rfl).symm.strictMono
    exact Subtype.mk_lt_mk.mpr ((u.orderEmbOfFin rfl).strictMono hab)
  · intro i
    show (v.orderEmbOfFin rfl) ((v.orderIsoOfFin rfl).symm
      ⟨u.orderEmbOfFin rfl i, huv (Finset.orderEmbOfFin_mem u rfl i)⟩) = _
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

/-- A chosen strong embedding between pieces along an order embedding of positions. -/
noncomputable def PieceSys.pmap {L : FirstOrder.Language.{w, w}} {K : AEC L} {lam : Cardinal.{w}}
    (T : PieceSys K lam) {j k : ℕ} (hj : (Finset.univ : Finset (Fin j)).Nonempty)
    (q : Fin j ↪o Fin k) : T.P j ↪[L] T.P k :=
  Classical.choose (T.exists_pmap hj q)

lemma PieceSys.pmap_strong {L : FirstOrder.Language.{w, w}} {K : AEC L} {lam : Cardinal.{w}}
    (T : PieceSys K lam) {j k : ℕ} (hj : (Finset.univ : Finset (Fin j)).Nonempty)
    (q : Fin j ↪o Fin k) : K.strong (T.pmap hj q) :=
  (Classical.choose_spec (T.exists_pmap hj q)).1

lemma PieceSys.pmap_names {L : FirstOrder.Language.{w, w}} {K : AEC L} {lam : Cardinal.{w}}
    (T : PieceSys K lam) {j k : ℕ} (hj : (Finset.univ : Finset (Fin j)).Nonempty)
    (q : Fin j ↪o Fin k) (p : Nm lam j) :
    T.pmap hj q ⟨@nmOf L K lam (T.M j) (T.str j) (T.σ j) (T.s j) j (T.card j) p,
        @nmOf_mem L K lam (T.M j) (T.str j) (T.σ j) (T.s j) j (T.card j) p⟩ =
      ⟨@nmOf L K lam (T.M k) (T.str k) (T.σ k) (T.s k) k (T.card k) (Nm.map q p),
        @nmOf_mem L K lam (T.M k) (T.str k) (T.σ k) (T.s k) k (T.card k) (Nm.map q p)⟩ :=
  (Classical.choose_spec (T.exists_pmap hj q)).2 p

lemma PieceSys.pmap_comp {L : FirstOrder.Language.{w, w}} {K : AEC L} {lam : Cardinal.{w}}
    (T : PieceSys K lam) {i j k : ℕ} (hi : (Finset.univ : Finset (Fin i)).Nonempty)
    (hj : (Finset.univ : Finset (Fin j)).Nonempty) (q : Fin i ↪o Fin j) (q' : Fin j ↪o Fin k) :
    (T.pmap hj q').comp (T.pmap hi q) = T.pmap hi (q.trans q') := by
  letI := T.str i
  letI := T.str k
  refine piece_hom_ext (T.σ i) (T.s i) (T.card i) hi _ _ (fun p => ?_)
  rw [FirstOrder.Language.Embedding.comp_apply, T.pmap_names hi q p,
    T.pmap_names hj q' (Nm.map q p), T.pmap_names hi (q.trans q') p, Nm.map_map]

/-- The position embedding of `exists_posEmb` is unique. -/
lemma posEmb_unique {I : Type w} [LinearOrder I] (u v : Finset I)
    (q q' : Fin u.card ↪o Fin v.card)
    (hq : ∀ i, (v.orderEmbOfFin rfl) (q i) = (u.orderEmbOfFin rfl) i)
    (hq' : ∀ i, (v.orderEmbOfFin rfl) (q' i) = (u.orderEmbOfFin rfl) i) : q = q' :=
  RelEmbedding.ext fun i => (v.orderEmbOfFin rfl).injective ((hq i).trans (hq' i).symm)

lemma PieceSys.pmap_refl {L : FirstOrder.Language.{w, w}} {K : AEC L} {lam : Cardinal.{w}}
    (T : PieceSys K lam) {k : ℕ} (hk : (Finset.univ : Finset (Fin k)).Nonempty) :
    T.pmap hk (RelEmbedding.refl (fun x y : Fin k => x ≤ y)) = Embedding.refl L (T.P k) := by
  letI := T.str k
  refine piece_hom_ext (T.σ k) (T.s k) (T.card k) hk _ _ (fun p => ?_)
  rw [T.pmap_names hk _ p, Nm.map_refl]
  rfl

/-- Position embeddings compose (with `posEmb_unique`: the composite is the position embedding of
the composite inclusion). -/
lemma posEmb_trans {I : Type w} [LinearOrder I] (u v x : Finset I)
    (q : Fin u.card ↪o Fin v.card) (q' : Fin v.card ↪o Fin x.card)
    (hq : ∀ i, (v.orderEmbOfFin rfl) (q i) = (u.orderEmbOfFin rfl) i)
    (hq' : ∀ i, (x.orderEmbOfFin rfl) (q' i) = (v.orderEmbOfFin rfl) i) :
    ∀ i, (x.orderEmbOfFin rfl) ((q.trans q') i) = (u.orderEmbOfFin rfl) i := by
  intro i
  show (x.orderEmbOfFin rfl) (q' (q i)) = (u.orderEmbOfFin rfl) i
  rw [hq', hq]

/-- On a categorical tail every member strongly embeds into every member of at least its
cardinality (so the tail has joint embedding and no maximal models). -/
lemma tail_universal {L : FirstOrder.Language.{w, w}} (K : AEC L) {lam μ : Cardinal.{w}}
    (hLS : K.LSLe lam) (htail : ∀ κ, μ < κ → K.Categorical κ)
    {M N : Type w} [L.Structure M] [L.Structure N] (hM : K.mem M) (hN : K.mem N)
    (hμM : max μ lam < #M) (hMN : #M ≤ #N) : ∃ f : M ↪[L] N, K.strong f :=
  strong_embedding_of_categorical K hLS (le_of_lt (lt_of_le_of_lt (le_max_right μ lam) hμM))
    (htail _ (lt_of_le_of_lt (le_max_left μ lam) hμM)) hM hN rfl hMN

/-- The canonical position embedding of a finite subset inside a larger finite set. -/
noncomputable def posEmb {I : Type w} [LinearOrder I] (u v : Finset I) (huv : u ⊆ v) :
    Fin u.card ↪o Fin v.card :=
  Classical.choose (exists_posEmb u v huv)

lemma posEmb_spec {I : Type w} [LinearOrder I] (u v : Finset I) (huv : u ⊆ v) (i : Fin u.card) :
    (v.orderEmbOfFin rfl) (posEmb u v huv i) = (u.orderEmbOfFin rfl) i :=
  Classical.choose_spec (exists_posEmb u v huv) i

lemma posEmb_comp {I : Type w} [LinearOrder I] (u v x : Finset I) (huv : u ⊆ v) (hvx : v ⊆ x) :
    (posEmb u v huv).trans (posEmb v x hvx) = posEmb u x (huv.trans hvx) :=
  posEmb_unique u x _ _
    (posEmb_trans u v x _ _ (posEmb_spec u v huv) (posEmb_spec v x hvx))
    (posEmb_spec u x (huv.trans hvx))

lemma posEmb_self {I : Type w} [LinearOrder I] (u : Finset I) :
    posEmb u u (Finset.Subset.refl u) = RelEmbedding.refl (fun a b : Fin u.card => a ≤ b) :=
  posEmb_unique u u _ _ (posEmb_spec u u (Finset.Subset.refl u)) (fun _ => rfl)

lemma univ_fin_card_nonempty {I : Type w} {u : Finset I} (hu : u.Nonempty) :
    (Finset.univ : Finset (Fin u.card)).Nonempty :=
  ⟨⟨0, Finset.card_pos.2 hu⟩, Finset.mem_univ _⟩

/-- The map of the order-presentation system from the piece at `u` to the piece at `v ⊇ u`. -/
noncomputable def PieceSys.sysMap {L : FirstOrder.Language.{w, w}} {K : AEC L}
    {lam : Cardinal.{w}} (T : PieceSys K lam) {I : Type w} [LinearOrder I]
    (u v : {u : Finset I // u.Nonempty}) (h : u.1 ⊆ v.1) : T.P u.1.card ↪[L] T.P v.1.card :=
  T.pmap (univ_fin_card_nonempty u.2) (posEmb u.1 v.1 h)

lemma PieceSys.sysMap_strong {L : FirstOrder.Language.{w, w}} {K : AEC L}
    {lam : Cardinal.{w}} (T : PieceSys K lam) {I : Type w} [LinearOrder I]
    (u v : {u : Finset I // u.Nonempty}) (h : u.1 ⊆ v.1) : K.strong (T.sysMap u v h) :=
  T.pmap_strong _ _

lemma PieceSys.sysMap_self {L : FirstOrder.Language.{w, w}} {K : AEC L}
    {lam : Cardinal.{w}} (T : PieceSys K lam) {I : Type w} [LinearOrder I]
    (u : {u : Finset I // u.Nonempty}) :
    T.sysMap u u (Finset.Subset.refl _) = Embedding.refl L (T.P u.1.card) := by
  unfold PieceSys.sysMap
  rw [posEmb_self]
  exact T.pmap_refl _

lemma PieceSys.sysMap_comp {L : FirstOrder.Language.{w, w}} {K : AEC L}
    {lam : Cardinal.{w}} (T : PieceSys K lam) {I : Type w} [LinearOrder I]
    (u v x : {u : Finset I // u.Nonempty}) (huv : u.1 ⊆ v.1) (hvx : v.1 ⊆ x.1) :
    (T.sysMap v x hvx).comp (T.sysMap u v huv) = T.sysMap u x (huv.trans hvx) := by
  unfold PieceSys.sysMap
  rw [T.pmap_comp, posEmb_comp]

/-- The order presentation of a realized template on a nonempty linear order: the direct limit of
the pieces over the nonempty finite subsets is a member of the class. -/
theorem PieceSys.exists_orderModel {L : FirstOrder.Language.{w, w}} {K : AEC L}
    {lam : Cardinal.{w}} (T : PieceSys K lam) (I : Type w) [LinearOrder I] [Nonempty I] :
    ∃ (E : Type w) (_ : L.Structure E), K.mem E ∧
      ∀ u : {u : Finset I // u.Nonempty}, ∃ g : T.P u.1.card ↪[L] E, K.strong g := by
  have : IsDirectedOrder {u : Finset I // u.Nonempty} :=
    ⟨fun a b => ⟨⟨a.1 ∪ b.1, a.2.mono Finset.subset_union_left⟩,
      Finset.subset_union_left, Finset.subset_union_right⟩⟩
  haveI : Nonempty {u : Finset I // u.Nonempty} :=
    ⟨⟨{Classical.arbitrary I}, Finset.singleton_nonempty _⟩⟩
  let G : {u : Finset I // u.Nonempty} → Type w := fun u => T.P u.1.card
  let f : ∀ i j : {u : Finset I // u.Nonempty}, i ≤ j → G i ↪[L] G j :=
    fun i j h => T.sysMap i j h
  haveI : DirectedSystem G fun i j h => f i j h :=
    { map_self := fun i x => by
        show T.sysMap i i _ x = x
        rw [T.sysMap_self]
        rfl
      map_map := by
        intro _ _ _ hij hjk x
        exact DFunLike.congr_fun (T.sysMap_comp _ _ _ hij hjk) x }
  obtain ⟨hmem, hof, -⟩ := directLimit_strong K f (fun i => T.P_mem _)
    (fun i j h => T.sysMap_strong i j h)
  exact ⟨_, inferInstance, hmem, fun u => ⟨_, hof u⟩⟩

instance finsetNonempty_isDirectedOrder (I : Type w) [LinearOrder I] :
    IsDirectedOrder {u : Finset I // u.Nonempty} :=
  ⟨fun a b => ⟨⟨a.1 ∪ b.1, a.2.mono Finset.subset_union_left⟩,
    Finset.subset_union_left, Finset.subset_union_right⟩⟩

instance finsetNonempty_nonempty (I : Type w) [Nonempty I] :
    Nonempty {u : Finset I // u.Nonempty} :=
  ⟨⟨{Classical.arbitrary I}, Finset.singleton_nonempty _⟩⟩

instance PieceSys.directedSystem {L : FirstOrder.Language.{w, w}} {K : AEC L}
    {lam : Cardinal.{w}} (T : PieceSys K lam) (I : Type w) [LinearOrder I] :
    DirectedSystem (fun u : {u : Finset I // u.Nonempty} => T.P u.1.card)
      fun u v (h : u ≤ v) => T.sysMap u v h :=
  { map_self := fun i x => by
      show T.sysMap i i _ x = x
      rw [T.sysMap_self]
      rfl
    map_map := by
      intro _ _ _ hij hjk x
      exact DFunLike.congr_fun (T.sysMap_comp _ _ _ hij hjk) x }

/-- The order presentation `E(I)` of a realized template on a nonempty linear order `I`. -/
noncomputable def PieceSys.E {L : FirstOrder.Language.{w, w}} {K : AEC L} {lam : Cardinal.{w}}
    (T : PieceSys K lam) (I : Type w) [LinearOrder I] [Nonempty I] : Type w :=
  FirstOrder.Language.DirectLimit (fun u : {u : Finset I // u.Nonempty} => T.P u.1.card)
    (fun u v (h : u ≤ v) => T.sysMap u v h)

noncomputable instance PieceSys.E_structure {L : FirstOrder.Language.{w, w}} {K : AEC L}
    {lam : Cardinal.{w}} (T : PieceSys K lam) (I : Type w) [LinearOrder I] [Nonempty I] :
    L.Structure (T.E I) :=
  inferInstanceAs (L.Structure (FirstOrder.Language.DirectLimit
    (fun u : {u : Finset I // u.Nonempty} => T.P u.1.card)
    (fun u v (h : u ≤ v) => T.sysMap u v h)))

theorem PieceSys.E_mem {L : FirstOrder.Language.{w, w}} {K : AEC L} {lam : Cardinal.{w}}
    (T : PieceSys K lam) (I : Type w) [LinearOrder I] [Nonempty I] : K.mem (T.E I) := by
  haveI := T.directedSystem I
  exact (directLimit_strong K (fun u v (h : u ≤ v) => T.sysMap u v h) (fun i => T.P_mem _)
    (fun i j h => T.sysMap_strong i j h)).1

/-- The canonical strong map from the piece at a finite set `u` into `E(I)`. -/
noncomputable def PieceSys.ofPiece {L : FirstOrder.Language.{w, w}} {K : AEC L}
    {lam : Cardinal.{w}} (T : PieceSys K lam) (I : Type w) [LinearOrder I] [Nonempty I]
    (u : {u : Finset I // u.Nonempty}) : T.P u.1.card ↪[L] T.E I :=
  FirstOrder.Language.DirectLimit.of L _ (fun u : {u : Finset I // u.Nonempty} => T.P u.1.card)
    (fun u v (h : u ≤ v) => T.sysMap u v h) u

theorem PieceSys.ofPiece_strong {L : FirstOrder.Language.{w, w}} {K : AEC L}
    {lam : Cardinal.{w}} (T : PieceSys K lam) (I : Type w) [LinearOrder I] [Nonempty I]
    (u : {u : Finset I // u.Nonempty}) : K.strong (T.ofPiece I u) := by
  haveI := T.directedSystem I
  exact (directLimit_strong K (fun u v (h : u ≤ v) => T.sysMap u v h) (fun i => T.P_mem _)
    (fun i j h => T.sysMap_strong i j h)).2.1 u

theorem PieceSys.ofPiece_sysMap {L : FirstOrder.Language.{w, w}} {K : AEC L}
    {lam : Cardinal.{w}} (T : PieceSys K lam) (I : Type w) [LinearOrder I] [Nonempty I]
    (u v : {u : Finset I // u.Nonempty}) (h : u ≤ v) (x : T.P u.1.card) :
    T.ofPiece I v (T.sysMap u v h x) = T.ofPiece I u x :=
  FirstOrder.Language.DirectLimit.of_f

/-- OPEN CORE, reduced form (the only gap). Uniqueness half of Shelah eventual categoricity for
one AEC after the standard reduction: every member has cardinality at least `lam`, `K` is
categorical in `lam` (so the model of size `lam` is prime: it strongly embeds into every member),
and `K` is categorical in unboundedly many cardinals. Then above some `μ` any two members of the
same cardinality are isomorphic. This is Theorem 1.3 of the OpenAI manuscript
(Eventual categoricity for abstract elementary classes, 2026, openai/math family 240, 121 pages,
no Lean), and it contains the Morley-Shelah categoricity transfer for first-order theories. -/
lemma core_base_categorical {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {lam : Cardinal.{w}} (hLS : K.LSLe lam)
    (hge : ∀ (M : Type w) [L.Structure M], K.mem M → lam ≤ #M)
    (hcatlam : K.Categorical lam)
    (hunb : ∀ μ : Cardinal.{w}, ∃ κ, μ < κ ∧ K.Categorical κ) :
    ∃ μ : Cardinal.{w}, ∀ κ, μ < κ →
      ∀ (M N : Type w) [L.Structure M] [L.Structure N],
        K.mem M → K.mem N → #M = κ → #N = κ → Nonempty (M ≃[L] N) := by
  sorry

/-- Uniqueness half of Shelah eventual categoricity for one AEC: if `K` (with `LS(K) ≤ lam`) is
categorical in unboundedly many cardinals of the universe, then above some `μ` any two members of
the same cardinality are isomorphic. Proved from the reduced core by restricting `K` to its
members of size at least a categoricity cardinal `θ > lam`. -/
lemma core_unbounded_unique {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {lam : Cardinal.{w}} (hLS : K.LSLe lam)
    (hunb : ∀ μ : Cardinal.{w}, ∃ κ, μ < κ ∧ K.Categorical κ) :
    ∃ μ : Cardinal.{w}, ∀ κ, μ < κ →
      ∀ (M N : Type w) [L.Structure M] [L.Structure N],
        K.mem M → K.mem N → #M = κ → #N = κ → Nonempty (M ≃[L] N) := by
  obtain ⟨θ, hθ, hcatθ⟩ := hunb lam
  have hLS' : (restrictGE K θ).LSLe θ := restrictGE_lsLe K hLS hθ.le
  have hunb' : ∀ μ : Cardinal.{w}, ∃ κ, μ < κ ∧ (restrictGE K θ).Categorical κ := by
    intro μ
    obtain ⟨κ, hκ, hcat⟩ := hunb (max μ θ)
    exact ⟨κ, lt_of_le_of_lt (le_max_left _ _) hκ,
      (restrictGE_categorical_iff K (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hκ))).2 hcat⟩
  obtain ⟨μ, hμ⟩ := core_base_categorical (restrictGE K θ) hLS' (fun M _ hM => hM.2)
    ((restrictGE_categorical_iff K le_rfl).2 hcatθ) hunb'
  refine ⟨max μ θ, fun κ hκ M N _ _ hM hN hcM hcN => ?_⟩
  have hθκ : θ ≤ κ := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hκ)
  exact hμ κ (lt_of_le_of_lt (le_max_left _ _) hκ) M N ⟨hM, hcM ▸ hθκ⟩ ⟨hN, hcN ▸ hθκ⟩ hcM hcN

/-- Per-AEC eventual categoricity, from the open core: the bounded-spectrum case is trivial and
the existence half on the tail is `exists_mem_card_of_unbounded`. -/
lemma per_aec_of_core {L : FirstOrder.Language.{w, w}} (K : AEC L)
    {lam : Cardinal.{w}} (hLS : K.LSLe lam) :
    ∃ μ : Cardinal.{w}, (∃ κ, μ < κ ∧ K.Categorical κ) → ∀ κ, μ < κ → K.Categorical κ := by
  by_cases hunb : ∀ μ : Cardinal.{w}, ∃ κ, μ < κ ∧ K.Categorical κ
  · obtain ⟨μ, hμ⟩ := core_unbounded_unique K hLS hunb
    refine ⟨max μ lam, fun _ κ hκ => ⟨?_, ?_⟩⟩
    · exact exists_mem_card_of_unbounded K hLS hunb
        (le_of_lt (lt_of_le_of_lt (le_max_right μ lam) hκ))
    · intro M N _ _ hM hN hcM hcN
      exact hμ κ (lt_of_le_of_lt (le_max_left μ lam) hκ) M N hM hN hcM hcN
  · push_neg at hunb
    obtain ⟨μ, hμ⟩ := hunb
    exact ⟨μ, fun ⟨κ, hκ, hcat⟩ => absurd hcat (hμ κ hκ)⟩

end OMA.WpAec

theorem OMA.solution : type_of% @OMA.S_wp_aec.main := by
  intro lam
  by_cases hlam : lam < Cardinal.aleph0
  · exact OMA.WpAec.vacuous_lt_aleph0 hlam
  · exact OMA.WpAec.uniformity_reduction (fun L K hLS => OMA.WpAec.per_aec_of_core K hLS)
